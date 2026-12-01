import json,os,sys,urllib.request
from urllib.error import HTTPError
D=40
V=180
Q=3
M=100000
U=os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
F="abcdefgh"
R=[s>>2 for s in range(32)]
L=[((s&3)<<1)|((s>>2)&1) for s in range(32)]
S=[]
J=[]
for s in range(32):
 r,f=R[s],L[s]
 for dr,df in ((1,-1),(1,1),(-1,-1),(-1,1)):
  r1,f1=r+dr,f+df;S.append(r1*4+(f1>>1) if 0<=r1<8 and 0<=f1<8 else -1)
  r2,f2=r+2*dr,f+2*df;J.append(r2*4+(f2>>1) if 0<=r2<8 and 0<=f2<8 else -1)
A=[0,0,2,4,7,11,16,0]
P=[0]*32
I=[0]*32
for s in range(32):
 r,f=R[s],L[s];m=A[r]
 if 2<=r<=5 and 2<=f<=5:m+=3
 if f==0 or f==7:m-=1
 if r==0:m+=8 if f in (2,6) else 4 if f==4 else 0
 P[s]=m;I[s]=3*(min(f,7-f)+min(r,7-r))-6
def _z(x):
 x=(x+0x9E3779B97F4A7C15)&0xFFFFFFFFFFFFFFFF
 x=((x^(x>>30))*0xBF58476D1CE4E5B9)&0xFFFFFFFFFFFFFFFF
 x=((x^(x>>27))*0x94D049BB133111EB)&0xFFFFFFFFFFFFFFFF
 return x^(x>>31)
_Z=[_z(i+1) for i in range(129)]
Z=_Z[:128]
Y=_Z[128]
CK=[i*0x9E3779B9 for i in range(41)]
B=W=K=0
d=0
c=0
y=0
m=0
v=0
u=0
z=0
N=0
T=0
X=False
G=16000
TT={}
KL=[0]*400
H=[[0]*1024,[0]*1024]
ML=[[0]*64 for _ in range(200)]
MC=[[0]*64 for _ in range(200)]
E=[None]*200
EVEN=0x0F0F0F0F
ODD=0xF0F0F0F0
FA=0x01010101
FH2=0x80808080
M32=0xFFFFFFFF
def f(s):return F[L[s]]+str(R[s]+1)
def S_(p,pl):
 global B,W,K,d,c,y,m,v,u,z
 b=w=k=0;ma=po=np=0;h=0
 t=p.split()
 for s,ch in enumerate(t[0]):
  if ch=='.':continue
  np+=1
  if ch=='b' or ch=='B':
   b|=1<<s;ma+=V if ch=='B' else 100;po+=I[s] if ch=='B' else P[s]
   if ch=='B':k|=1<<s
   h^=Z[(0 if ch=='b' else 1)*32+s]
  else:
   w|=1<<s;ma-=V if ch=='W' else 100;po-=I[31-s] if ch=='W' else P[31-s]
   if ch=='W':k|=1<<s
   h^=Z[(2 if ch=='w' else 3)*32+s]
 B,W,K=b,w,k;d=0 if t[1]=='b' else 1;c=int(t[2]);y=pl;m,v,u=ma,po,np;z=h^(Y if d else 0)
def j(a,sq,kg,fi,la,oc,th,ta,cr,pl,n,pa,ou):
 an=False;base=sq*4
 for dd in range(fi,la+1):
  ln=J[base+dd]
  if ln<0 or (oc>>ln)&1:continue
  md=S[base+dd]
  if not (th>>md)&1:continue
  an=True;t=ta|(1<<md)
  if not kg and (cr>>ln)&1:
   if pa is not None:pa.append(ln)
   n=w_(a,ln,True,t,pl,n,pa,ou)
   if pa is not None:pa.pop()
  else:
   if pa is not None:pa.append(ln)
   n=j(a,ln,kg,fi,la,oc&~(1<<md),th&~(1<<md),t,cr,pl,n,pa,ou)
   if pa is not None:pa.pop()
 if not an and ta:n=w_(a,sq,False,ta,pl,n,pa,ou)
 return n
def w_(a,ln,cr,ta,pl,n,pa,ou):
 mm=a|(ln<<5)|(1<<10 if cr else 0)
 if ou is not None:
  tx="".join(f(x) for x in pa)
  for mm2,cc,tt in ou:
   if mm2==mm and cc==ta:return n
  ou.append((mm,ta,tx));return n
 ls=ML[pl];cp=MC[pl]
 for i in range(n-1,-1,-1):
  if (ls[i]&31)!=a:break
  if ls[i]==mm and cp[i]==ta:return n
 ls[n]=mm;cp[n]=ta;return n+1
def t_(us,oc):
 kg=us&K;e=us&EVEN;o=us&ODD;ke=kg&EVEN;ko=kg&ODD;ou=[]
 if d==0:
  t=((e<<4|(o&~FH2)<<5)&~oc&M32)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to-4 if (to>>2)&1 else to-5;ou.append(fr|(to<<5)|(1<<10 if (not (K>>fr)&1 and to>=28) else 0))
  t=(((e&~FA)<<3|o<<4)&~oc&M32)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to-3 if (to>>2)&1 else to-4;ou.append(fr|(to<<5)|(1<<10 if (not (K>>fr)&1 and to>=28) else 0))
  t=((ke>>4|(ko&~FH2)>>3)&~oc)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to+4 if (to>>2)&1 else to+3;ou.append(fr|(to<<5))
  t=(((ke&~FA)>>5|ko>>4)&~oc)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to+5 if (to>>2)&1 else to+4;ou.append(fr|(to<<5))
 else:
  t=((e>>4|(o&~FH2)>>3)&~oc)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to+4 if (to>>2)&1 else to+3;ou.append(fr|(to<<5)|(1<<10 if (not (K>>fr)&1 and to<4) else 0))
  t=(((e&~FA)>>5|o>>4)&~oc)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to+5 if (to>>2)&1 else to+4;ou.append(fr|(to<<5)|(1<<10 if (not (K>>fr)&1 and to<4) else 0))
  t=((ke<<4|(ko&~FH2)<<5)&~oc&M32)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to-4 if (to>>2)&1 else to-5;ou.append(fr|(to<<5))
  t=(((ke&~FA)<<3|ko<<4)&~oc&M32)
  while t:
   lb=t&-t;to=lb.bit_length()-1;t^=lb;fr=to-3 if (to>>2)&1 else to-4;ou.append(fr|(to<<5))
 return ou
def n_(pl):
 us=B if d==0 else W;th=W if d==0 else B;oc=us|th;cr=0xF0000000 if d==0 else 15;fi=0 if d==0 else 2;n=0;pc=us
 while pc:
  lb=pc&-pc;sq=lb.bit_length()-1;pc^=lb;kg=(K>>sq)&1;ff=0 if kg else fi;ll=3 if kg else fi+1;n=j(sq,sq,kg,ff,ll,oc&~lb,th,0,cr,pl,n,None,None)
 if n:return n
 for mm in t_(us,oc):ML[pl][n]=mm;MC[pl][n]=0;n+=1
 return n
def r_():
 us=B if d==0 else W;th=W if d==0 else B;oc=us|th;cr=0xF0000000 if d==0 else 15;fi=0 if d==0 else 2;ou=[];pc=us
 while pc:
  lb=pc&-pc;sq=lb.bit_length()-1;pc^=lb;kg=(K>>sq)&1;ff=0 if kg else fi;ll=3 if kg else fi+1;j(sq,sq,kg,ff,ll,oc&~lb,th,0,cr,0,0,[sq],ou)
 if ou:return ou
 for mm in t_(us,oc):ou.append((mm,0,f(mm&31)+f((mm>>5)&31)))
 return ou
def k_(mm,ta,pl):
 global B,W,K,d,c,y,m,v,u,z
 E[pl]=(B,W,K,d,c,m,v,u,z);fr=mm&31;to=(mm>>5)&31;cr=(mm>>10)&1;us=d;wk=(K>>fr)&1;t=ta
 while t:
  lb=t&-t;s=lb.bit_length()-1;t^=lb;ck=(K>>s)&1;z^=Z[(2+ck)*32+s] if us==0 else Z[ck*32+s]
  if us==0:m+=V if ck else 100;v+=I[31-s] if ck else P[31-s]
  else:m-=V if ck else 100;v-=I[s] if ck else P[s]
 u-=ta.bit_count();z^=Z[(us*2+wk)*32+fr];nk=wk or cr;z^=Z[(us*2+nk)*32+to];z^=Y
 if us==0:
  v-=I[fr] if wk else P[fr];v+=I[to] if nk else P[to]
  if not wk and nk:m+=V-100
  B=(B^(1<<fr))|(1<<to);W&=~ta
 else:
  v+=I[31-fr] if wk else P[31-fr];v-=I[31-to] if nk else P[31-to]
  if not wk and nk:m-=V-100
  W=(W^(1<<fr))|(1<<to);B&=~ta
 if wk:K^=(1<<fr)|(1<<to)
 elif nk:K|=1<<to
 K&=~ta;c=0 if ta else c+1;d=us^1;y+=1
def x_(pl):
 global B,W,K,d,c,y,m,v,u,z
 B,W,K,d,c,m,v,u,z=E[pl];y-=1
def e_():
 t=m*(24-u);tr=t//96 if t>=0 else -((-t)//96);s=m+v+tr
 if d:s=-s
 if s>0:s-=c*Q
 elif s<0:s+=c*Q
 return s
def o_(pl,n,tm,tc):
 ml=ML[pl];mc=MC[pl];hi=H[d];k0=KL[pl*2];k1=KL[pl*2+1];sc=[]
 for i in range(n):
  mm=ml[i];cc=mc[i]
  if mm==tm and cc==tc:s=600000
  elif cc:s=500000+(cc.bit_count()+2*(cc&K).bit_count())*10+((mm>>10)&1)
  elif (mm>>10)&1:s=400000
  elif mm==k0:s=300001
  elif mm==k1:s=300000
  else:s=hi[mm&1023]
  sc.append((-s,i))
 sc.sort();nm=[ml[i] for _,i in sc];nc=[mc[i] for _,i in sc];ML[pl][:n]=nm;MC[pl][:n]=nc
def q_():
 us=B if d==0 else W;th=W if d==0 else B;oc=us|th;fi=0 if d==0 else 2;mo=False;pc=us
 while pc:
  lb=pc&-pc;sq=lb.bit_length()-1;pc^=lb;kg=(K>>sq)&1;ff=0 if kg else fi;ll=3 if kg else fi+1;base=sq*4
  for dd in range(ff,ll+1):
   md=S[base+dd];ln=J[base+dd]
   if md>=0:
    if (th>>md)&1 and ln>=0 and not (oc>>ln)&1:return 1
    if not (oc>>md)&1:mo=True
 return 2 if mo else 0
def s_(de,al,be,pl):
 global N,X
 N+=1
 if T and N>=T:X=True;return 0
 if c>=40:return 0
 if y>=400:return 0
 ky=z^CK[c];en=TT.get(ky);tm=-1;tc=0
 if en is not None:
  sc=((en>>8)&524287)-262144;fl=(en>>6)&3;tm=(en>>27)&2047;tc=(en>>38)&0xFFFFFFFF
  if (en&63)>=de:
   if sc>M-200:sc-=pl
   elif sc<-M+200:sc+=pl
   if fl==1:return sc
   if fl==2 and sc>=be:return sc
   if fl==3 and sc<=al:return sc
 if de<=0:
  qp=q_()
  if qp==0:return -M+pl
  if qp==2:return e_()
 n=n_(pl)
 if n==0:return -M+pl
 cp=MC[pl][0]!=0
 if de<0:de=0
 if de<=2 and not cp:
  ev=e_()
  if ev+(150 if de==1 else 300)<al:return ev
 if n>1:o_(pl,n,tm,tc)
 ml=ML[pl];mc=MC[pl];a0=al;be2=-M-1;bm=ml[0];bc=mc[0];k0=KL[pl*2];k1=KL[pl*2+1]
 for i in range(n):
  mm=ml[i];cc=mc[i];k_(mm,cc,pl)
  if i==0:sc=-s_(de-1,-be,-al,pl+1)
  else:
   rd=1 if (de>=3 and i>=3 and cc==0 and not (mm>>10)&1 and mm!=k0 and mm!=k1) else 0
   sc=-s_(de-1-rd,-al-1,-al,pl+1)
   if not X and sc>al:sc=-s_(de-1,-be,-al,pl+1)
  x_(pl)
  if X:return 0
  if sc>be2:be2=sc;bm=mm;bc=cc
  if sc>al:al=sc
  if al>=be:
   if cc==0 and not (mm>>10)&1:
    if KL[pl*2]!=mm:KL[pl*2+1]=KL[pl*2];KL[pl*2]=mm
    H[d][mm&1023]+=de*de+1
   break
 ss=be2+pl if be2>M-200 else be2-pl if be2<-M+200 else be2
 fl=3 if be2<=a0 else 2 if be2>=be else 1
 TT[ky]=de|fl<<6|(ss+262144)<<8|bm<<27|bc<<38
 return be2
def h_(po,pl,le):
 global T,N,X
 S_(po,pl);ro=r_()
 if len(ro)==1:return ro[0][2],0
 ol=[(mm,cc,tx,0) for (mm,cc,tx) in ro];bt=ol[0][2];bs=0;N=0;pm=0
 if len(TT)>400000:TT.clear()
 for dd in range(1,D+1):
  if dd>2 and N+2*pm>G:break
  N0=N;T=G if dd>1 else 0;X=False;al=-M-1;sc2=[]
  for (mm,cc,tx,_) in ol:
   k_(mm,cc,0);sc=-s_(dd-1,-M-1,-al,1);x_(0)
   if X:break
   sc2.append((mm,cc,tx,sc))
   if sc>al:al=sc
  if X or not sc2:break
  pm=N-N0
  sc2.sort(key=lambda x:-x[3]);ol=sc2;bt=sc2[0][2];bs=sc2[0][3]
  if bs>=M-200:break
 return bt,bs
def p_(pa,bo):
 rq=urllib.request.Request(U+pa,data=json.dumps(bo).encode(),headers={"content-type":"application/json"})
 try:
  with urllib.request.urlopen(rq) as r:return json.load(r)
 except HTTPError as e:sys.exit(f"{pa}: HTTP {e.code} {e.read().decode(errors='replace')}")
def main():
 while True:
  g=p_("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   mv,sc=h_(g["position"],g["plies"],g["legal_moves"])
   if mv not in g["legal_moves"]:
    print(f"WARN {mv} not in {g['legal_moves']} {g['position']}",file=sys.stderr);mv=g["legal_moves"][0]
   g=p_("/move",{"game":g["game"],"move":mv})
  print(f"game {g['game']}: {g.get('outcome')} by {g.get('reason')}",file=sys.stderr)
 print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost",file=sys.stderr)
if __name__=="__main__":main()
