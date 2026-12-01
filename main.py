import json, os, sys, urllib.request
from urllib.error import HTTPError

# ---- tunables ----
NODES = 12000      # fixed node budget per move (determinism: never a clock)
MAXD = 40          # max iterative-deepening depth
KVAL = 260         # king value (man = 100)
QW = 1             # quiet-ply draw pull, centipawns per ply
MATE = 100000

ENV = os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
FILES = "abcdefgh"

# ---- geometry tables (square = rank*4 + file//2) ----
RANK = [s >> 2 for s in range(32)]
FILE = [((s & 3) << 1) | ((s >> 2) & 1) for s in range(32)]
STEP = []
JUMP = []
for s in range(32):
    r, f = RANK[s], FILE[s]
    for dr, df in ((1, -1), (1, 1), (-1, -1), (-1, 1)):
        r1, f1 = r + dr, f + df
        STEP.append(r1 * 4 + (f1 >> 1) if 0 <= r1 < 8 and 0 <= f1 < 8 else -1)
        r2, f2 = r + 2 * dr, f + 2 * df
        JUMP.append(r2 * 4 + (f2 >> 1) if 0 <= r2 < 8 and 0 <= f2 < 8 else -1)
EVEN = 0x0F0F0F0F
ODD = 0xF0F0F0F0
FH = 0x08080808
FA = 0x01010101
FH2 = 0x80808080
M32 = 0xFFFFFFFF

# ---- piece-square tables, Black perspective; White mirrors via 31-sq ----
ADV = [0, 0, 2, 4, 7, 11, 16, 0]
PMAN = [0] * 32
PKING = [0] * 32
for s in range(32):
    r, f = RANK[s], FILE[s]
    m = ADV[r]
    if 2 <= r <= 5 and 2 <= f <= 5:
        m += 3
    if f == 0 or f == 7:
        m -= 1
    if r == 0:
        m += 8 if f in (2, 6) else 4 if f == 4 else 0
    PMAN[s] = m
    PKING[s] = 3 * (min(f, 7 - f) + min(r, 7 - r)) - 6

# ---- zobrist keys, deterministic splitmix64 ----
def _sm(x):
    x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return x ^ (x >> 31)

_Z = [_sm(i + 1) for i in range(4 * 32 + 1)]
Z = _Z[:128]
ZSIDE = _Z[128]

# ---- search state (globals for speed) ----
B = W = K = 0       # bitboards: black, white, kings
SIDE = 0            # 0 black, 1 white
QUIET = 0           # plies since last capture
PLY = 0             # plies played in this game
MAT = 0             # material, Black perspective (man 100, king KVAL)
POS = 0             # pst sum, Black perspective
NPC = 0             # piece count
HASH = 0
NODES_USED = 0
LIMIT = 0
ABORT = False
TT = {}
KILL = [0] * (2 * 200)
HIST = [[0] * 1024, [0] * 1024]
ML = [[0] * 64 for _ in range(200)]
MC = [[0] * 64 for _ in range(200)]
UNDO = [None] * 200


def sq_name(s):
    return FILES[FILE[s]] + str(RANK[s] + 1)


def setup(pos_str, plies):
    """Load a position string: 32 letters + side + quiet."""
    global B, W, K, SIDE, QUIET, PLY, MAT, POS, NPC, HASH
    b = w = k = 0
    mat = pos = npc = 0
    h = 0
    fields = pos_str.split()
    for s, ch in enumerate(fields[0]):
        if ch == '.':
            continue
        npc += 1
        if ch == 'b' or ch == 'B':
            b |= 1 << s
            mat += KVAL if ch == 'B' else 100
            pos += PKING[s] if ch == 'B' else PMAN[s]
            if ch == 'B':
                k |= 1 << s
            h ^= Z[(0 if ch == 'b' else 1) * 32 + s]
        else:
            w |= 1 << s
            mat -= KVAL if ch == 'W' else 100
            pos -= PKING[31 - s] if ch == 'W' else PMAN[31 - s]
            if ch == 'W':
                k |= 1 << s
            h ^= Z[(2 if ch == 'w' else 3) * 32 + s]
    B, W, K = b, w, k
    SIDE = 0 if fields[1] == 'b' else 1
    QUIET = int(fields[2])
    PLY = plies
    MAT, POS, NPC = mat, pos, npc
    HASH = h ^ (ZSIDE if SIDE else 0)


def jumps(start, sq, king, first, last, occ, them, taken, crown, ply, n, path, out):
    """Recursive multi-jump generation. Returns new n."""
    any_j = False
    base = sq * 4
    for d in range(first, last + 1):
        land = JUMP[base + d]
        if land < 0 or (occ >> land) & 1:
            continue
        mid = STEP[base + d]
        if not (them >> mid) & 1:
            continue
        any_j = True
        t = taken | (1 << mid)
        if not king and (crown >> land) & 1:
            if path is not None:
                path.append(land)
            n = add_jump(start, land, True, t, ply, n, path, out)
            if path is not None:
                path.pop()
        else:
            if path is not None:
                path.append(land)
            n = jumps(start, land, king, first, last, occ & ~(1 << mid),
                      them & ~(1 << mid), t, crown, ply, n, path, out)
            if path is not None:
                path.pop()
    if not any_j and taken:
        n = add_jump(start, sq, False, taken, ply, n, path, out)
    return n


def add_jump(start, land, crowns, taken, ply, n, path, out):
    m = start | (land << 5) | (1 << 10 if crowns else 0)
    if out is not None:
        txt = "".join(sq_name(x) for x in path)
        for (mm, cc, tt) in out:
            if mm == m and cc == taken:
                return n
        out.append((m, taken, txt))
        return n
    lst = ML[ply]
    cap = MC[ply]
    for i in range(n - 1, -1, -1):
        if (lst[i] & 31) != start:
            break
        if lst[i] == m and cap[i] == taken:
            return n
    lst[n] = m
    cap[n] = taken
    return n + 1


def quiet(us, occ):
    """Quiet (non-capture) moves of the side to move, via bitboard shifts.

    Even ranks hold even files, odd ranks odd files, so a step is +4/+5 (NE),
    +3/+4 (NW), -4/-3 (SE), -5/-4 (SW) by the source rank's parity; an
    odd-rank target came from an even-rank source and back.
    """
    kg = us & K
    e = us & EVEN
    o = us & ODD
    ke = kg & EVEN
    ko = kg & ODD
    out = []
    if SIDE == 0:
        crown = 0xF0000000
        t = ((e << 4 | (o & ~FH2) << 5) & ~occ & M32)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to - 4 if (to >> 2) & 1 else to - 5
            out.append(frm | (to << 5) | (1 << 10 if (not (K >> frm) & 1 and to >= 28) else 0))
        t = (((e & ~FA) << 3 | o << 4) & ~occ & M32)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to - 3 if (to >> 2) & 1 else to - 4
            out.append(frm | (to << 5) | (1 << 10 if (not (K >> frm) & 1 and to >= 28) else 0))
        t = ((ke >> 4 | (ko & ~FH2) >> 3) & ~occ)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to + 4 if (to >> 2) & 1 else to + 3
            out.append(frm | (to << 5))
        t = (((ke & ~FA) >> 5 | ko >> 4) & ~occ)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to + 5 if (to >> 2) & 1 else to + 4
            out.append(frm | (to << 5))
    else:
        crown = 15
        t = ((e >> 4 | (o & ~FH2) >> 3) & ~occ)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to + 4 if (to >> 2) & 1 else to + 3
            out.append(frm | (to << 5) | (1 << 10 if (not (K >> frm) & 1 and to < 4) else 0))
        t = (((e & ~FA) >> 5 | o >> 4) & ~occ)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to + 5 if (to >> 2) & 1 else to + 4
            out.append(frm | (to << 5) | (1 << 10 if (not (K >> frm) & 1 and to < 4) else 0))
        t = ((ke << 4 | (ko & ~FH2) << 5) & ~occ & M32)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to - 4 if (to >> 2) & 1 else to - 5
            out.append(frm | (to << 5))
        t = (((ke & ~FA) << 3 | ko << 4) & ~occ & M32)
        while t:
            lsb = t & -t
            to = lsb.bit_length() - 1
            t ^= lsb
            frm = to - 3 if (to >> 2) & 1 else to - 4
            out.append(frm | (to << 5))
    return out


def gen(ply):
    """Generate legal moves of side to move into ML[ply]/MC[ply]."""
    us = B if SIDE == 0 else W
    them = W if SIDE == 0 else B
    occ = us | them
    crown = 0xF0000000 if SIDE == 0 else 15
    first = 0 if SIDE == 0 else 2
    n = 0
    pcs = us
    while pcs:
        lsb = pcs & -pcs
        sq = lsb.bit_length() - 1
        pcs ^= lsb
        king = (K >> sq) & 1
        f = 0 if king else first
        l = 3 if king else first + 1
        n = jumps(sq, sq, king, f, l, occ & ~lsb, them, 0, crown, ply, n, None, None)
    if n:
        return n
    for m in quiet(us, occ):
        ML[ply][n] = m
        MC[ply][n] = 0
        n += 1
    return n


def gen_root():
    """Root move generation with full path text."""
    us = B if SIDE == 0 else W
    them = W if SIDE == 0 else B
    occ = us | them
    crown = 0xF0000000 if SIDE == 0 else 15
    first = 0 if SIDE == 0 else 2
    out = []
    pcs = us
    while pcs:
        lsb = pcs & -pcs
        sq = lsb.bit_length() - 1
        pcs ^= lsb
        king = (K >> sq) & 1
        f = 0 if king else first
        l = 3 if king else first + 1
        jumps(sq, sq, king, f, l, occ & ~lsb, them, 0, crown, 0, 0, [sq], out)
    if out:
        return out
    for m in quiet(us, occ):
        out.append((m, 0, sq_name(m & 31) + sq_name((m >> 5) & 31)))
    return out


def make(m, taken, ply):
    global B, W, K, SIDE, QUIET, PLY, MAT, POS, NPC, HASH
    UNDO[ply] = (B, W, K, SIDE, QUIET, MAT, POS, NPC, HASH)
    frm = m & 31
    to = (m >> 5) & 31
    crowned = (m >> 10) & 1
    us = SIDE
    was_king = (K >> frm) & 1
    t = taken
    while t:
        lsb = t & -t
        s = lsb.bit_length() - 1
        t ^= lsb
        ck = (K >> s) & 1
        HASH ^= Z[(2 + ck) * 32 + s] if us == 0 else Z[ck * 32 + s]
        if us == 0:
            MAT += KVAL if ck else 100
            POS += PKING[31 - s] if ck else PMAN[31 - s]
        else:
            MAT -= KVAL if ck else 100
            POS -= PKING[s] if ck else PMAN[s]
    NPC -= taken.bit_count()
    HASH ^= Z[(us * 2 + was_king) * 32 + frm]
    now_king = was_king or crowned
    HASH ^= Z[(us * 2 + now_king) * 32 + to]
    HASH ^= ZSIDE
    if us == 0:
        POS -= PKING[frm] if was_king else PMAN[frm]
        POS += PKING[to] if now_king else PMAN[to]
        if not was_king and now_king:
            MAT += KVAL - 100
        B = (B ^ (1 << frm)) | (1 << to)
        W &= ~taken
    else:
        POS += PKING[31 - frm] if was_king else PMAN[31 - frm]
        POS -= PKING[31 - to] if now_king else PMAN[31 - to]
        if not was_king and now_king:
            MAT -= KVAL - 100
        W = (W ^ (1 << frm)) | (1 << to)
        B &= ~taken
    if was_king:
        K ^= (1 << frm) | (1 << to)
    elif now_king:
        K |= 1 << to
    K &= ~taken
    QUIET = 0 if taken else QUIET + 1
    SIDE = us ^ 1
    PLY += 1


def unmake(ply):
    global B, W, K, SIDE, QUIET, PLY, MAT, POS, NPC, HASH
    B, W, K, SIDE, QUIET, MAT, POS, NPC, HASH = UNDO[ply]
    PLY -= 1


def evaluate():
    """Score from side-to-move perspective."""
    t = MAT * (24 - NPC)
    tr = t // 96 if t >= 0 else -((-t) // 96)
    s = MAT + POS + tr
    if SIDE:
        s = -s
    if s > 0:
        s -= QUIET * QW
    elif s < 0:
        s += QUIET * QW
    return s


def order(ply, n, tt_m, tt_c):
    """Sort ML[ply]/MC[ply] best-first, in place."""
    ml = ML[ply]
    mc = MC[ply]
    hist = HIST[SIDE]
    k0 = KILL[ply * 2]
    k1 = KILL[ply * 2 + 1]
    scored = []
    for i in range(n):
        m = ml[i]
        c = mc[i]
        if m == tt_m and c == tt_c:
            s = 600000
        elif c:
            s = 500000 + (c.bit_count() + 2 * (c & K).bit_count()) * 10 + ((m >> 10) & 1)
        elif (m >> 10) & 1:
            s = 400000
        elif m == k0:
            s = 300001
        elif m == k1:
            s = 300000
        else:
            s = hist[m & 1023]
        scored.append((-s, i))
    scored.sort()
    nm = [ml[i] for _, i in scored]
    nc = [mc[i] for _, i in scored]
    ML[ply][:n] = nm
    MC[ply][:n] = nc


def negamax(depth, alpha, beta, ply):
    global NODES_USED, ABORT
    NODES_USED += 1
    if LIMIT and NODES_USED >= LIMIT:
        ABORT = True
        return 0
    if QUIET >= 40:
        return 0
    n = gen(ply)
    if n == 0:
        return -MATE + ply
    if PLY >= 400:
        return 0
    capture = MC[ply][0] != 0
    if depth <= 0 and not capture:
        return evaluate()
    if depth < 0:
        depth = 0
    if depth <= 2 and not capture:
        ev = evaluate()
        if ev + (150 if depth == 1 else 300) < alpha:
            return ev
    key = HASH ^ (QUIET * 0x9E3779B9)
    ent = TT.get(key)
    tt_m = -1
    tt_c = 0
    if ent is not None:
        sc = ((ent >> 8) & 524287) - 262144
        fl = (ent >> 6) & 3
        tt_m = (ent >> 27) & 2047
        tt_c = (ent >> 38) & 0xFFFFFFFF
        if (ent & 63) >= depth:
            if sc > MATE - 200:
                sc -= ply
            elif sc < -MATE + 200:
                sc += ply
            if fl == 1:
                return sc
            if fl == 2 and sc >= beta:
                return sc
            if fl == 3 and sc <= alpha:
                return sc
    if n > 1:
        order(ply, n, tt_m, tt_c)
    ml = ML[ply]
    mc = MC[ply]
    a0 = alpha
    best = -MATE - 1
    bm = ml[0]
    bc = mc[0]
    k0 = KILL[ply * 2]
    k1 = KILL[ply * 2 + 1]
    for i in range(n):
        m = ml[i]
        c = mc[i]
        make(m, c, ply)
        if i == 0:
            sc = -negamax(depth - 1, -beta, -alpha, ply + 1)
        else:
            red = 1 if (depth >= 3 and i >= 3 and c == 0 and not (m >> 10) & 1
                        and m != k0 and m != k1) else 0
            sc = -negamax(depth - 1 - red, -alpha - 1, -alpha, ply + 1)
            if not ABORT and sc > alpha:
                sc = -negamax(depth - 1, -beta, -alpha, ply + 1)
        unmake(ply)
        if ABORT:
            return 0
        if sc > best:
            best = sc
            bm = m
            bc = c
        if sc > alpha:
            alpha = sc
        if alpha >= beta:
            if c == 0 and not (m >> 10) & 1:
                if KILL[ply * 2] != m:
                    KILL[ply * 2 + 1] = KILL[ply * 2]
                    KILL[ply * 2] = m
                HIST[SIDE][m & 1023] += depth * depth + 1
            break
    sc_store = best + ply if best > MATE - 200 else best - ply if best < -MATE + 200 else best
    fl = 3 if best <= a0 else 2 if best >= beta else 1
    TT[key] = depth | fl << 6 | (sc_store + 262144) << 8 | bm << 27 | bc << 38
    return best


def choose(position, plies, legal):
    """Pick a move string. Returns (move_text, score)."""
    global LIMIT, NODES_USED, ABORT, BUD
    setup(position, plies)
    root = gen_root()
    if len(root) == 1:
        return root[0][2], 0
    order_list = [(m, c, txt, 0) for (m, c, txt) in root]
    best_txt = order_list[0][2]
    best_sc = 0
    NODES_USED = 0
    BUD = 20000 if NPC <= 12 else 12000
    if len(TT) > 400000:
        TT.clear()
    for d in range(1, MAXD + 1):
        LIMIT = BUD if d > 1 else 0
        ABORT = False
        alpha = -MATE - 1
        scored = []
        for (m, c, txt, _) in order_list:
            make(m, c, 0)
            sc = -negamax(d - 1, -MATE - 1, -alpha, 1)
            unmake(0)
            if ABORT:
                break
            scored.append((m, c, txt, sc))
            if sc > alpha:
                alpha = sc
        if ABORT or not scored:
            break
        scored.sort(key=lambda x: -x[3])
        order_list = scored
        best_txt = scored[0][2]
        best_sc = scored[0][3]
        if best_sc >= MATE - 200:
            break
    return best_txt, best_sc


# ---- env driver ----
def post(path, body):
    req = urllib.request.Request(
        ENV + path,
        data=json.dumps(body).encode(),
        headers={"content-type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req) as res:
            return json.load(res)
    except HTTPError as e:
        sys.exit(f"{path}: HTTP {e.code} {e.read().decode(errors='replace')}")


def main():
    while True:
        g = post("/game", {})
        if g["status"] == "done":
            break
        while g["status"] == "your_move":
            mv, sc = choose(g["position"], g["plies"], g["legal_moves"])
            if mv not in g["legal_moves"]:
                print(f"WARN chosen {mv} not in legal {g['legal_moves']} pos {g['position']}",
                      file=sys.stderr)
                mv = g["legal_moves"][0]
            g = post("/move", {"game": g["game"], "move": mv})
        print(f"game {g['game']}: {g.get('outcome')} by {g.get('reason')}",
              file=sys.stderr)
    print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost",
          file=sys.stderr)


if __name__ == "__main__":
    main()
