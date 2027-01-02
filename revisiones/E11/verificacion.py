"""Comprobaciones propias de la auditoría de E11.16. Ver README.md."""
import numpy as np, itertools as it, math
from fractions import Fraction as F
from collections import Counter, defaultdict
# ---------- own implementation, vectorised over rows; arrays shape (B,N)
def R(x,k): return np.roll(x,k,axis=-1)      # value at i-k
def phys(A,C,p):
    a=R(A,3); q=R(p,1); df=(q!=p)
    kill=a&C&df
    r=np.where(a&~C&df,-1,1)
    p2=p*r*R(r,1)*R(r,2)
    return R(a&~kill,-2),R(C&~kill,-2),R(p2,-2)
def lat(a,c,d,s=1):   # signed latent, step s
    a=R(a,s); k=a*c<0; a=np.where(k,0,a); c=np.where(k,0,c)
    return a,c,np.where(a!=0,a,np.where(c!=0,c,d))
def micro(A,C,p):
    A1=R(A,1)                                   # round 1
    a=R(A1,1); c=R(C,-1); pn=R(p,-1); df=pn!=p  # round 2, register for i=j+1
    kill=a&c&df; r=np.where(a&~c&df,-1,1)
    Ar,Cr,pr=a&~kill,c&~kill,pn
    return R(Ar,-1),R(Cr,-1),R(pr,-1)*R(r,-1)*r*R(r,1)  # round 3
def enc(Z): return Z*R(Z,1)*R(Z,2)
allw=lambda n: np.array(list(it.product((1,-1),repeat=n)),dtype=np.int8)
# 1) lane lemma: every cyclic window of length m strictly positive => output + from 2m-2 on, no negatives from m-1
bad=0;cases=0;tight=Counter()
for n in range(1,15):
    Y=allw(n); ext=np.concatenate([Y,Y],1).astype(int); cs=np.concatenate([np.zeros((len(Y),1),int),ext.cumsum(1)],1)
    hist=[]; a=c=d=Y
    for t in range(2*n+1):
        hist.append(((d==1).all(1),((a>=0)&(c>=0)).all(1))); a,c,d=lat(a,c,d)
    for m in range(1,n+1):
        ok=((cs[:,m:m+n]-cs[:,:n])>0).all(1)
        cases+=ok.sum()
        for t in range(m-1,2*n+1):
            bad+=(ok&~hist[t][1]).sum()
            if t>=2*m-2: bad+=(ok&~hist[t][0]).sum()
print('lane lemma cases',cases,'fails',bad)
# 2) physical rule = latent (3 lanes) and micro=phys, all Z of N=6..15 (3|N), random occupancy-free: real trajectories
mis=0;tot=0
for N in (6,9,12,15):
    Z=allw(N); A=C=np.ones_like(Z,bool); p=enc(Z); a=c=d=Z
    for t in range(2*N):
        mA,mC,mp=micro(A,C,p); A,C,p=phys(A,C,p)
        a,c,d=[R(x,-2) for x in lat(a,c,d,3)]
        mis+=(p!=enc(d)).sum()+((a!=0)!=A).sum()+((c!=0)!=C).sum()+(mp!=p).sum()+(mA!=A).sum()+(mC!=C).sum(); tot+=p.size
print('rule mismatches',mis,'of',tot)
# 3) author's 36-site toy instance: three scattered sites
def toy():
    for s in it.product((1,-1),repeat=3):
        for pads in it.product((1,-1),repeat=6):
            z=[]
            for i in range(36):
                j,r=divmod(i,3);q,t=divmod(j,4)
                z.append(s[r] if r==q else pads[2*q+(r-q)%3-1]*(-1)**t)
            yield s[0]*s[1]*s[2],z
prep=[(b,enc(np.array(z))) for b,z in toy()]
b=np.array([x[0] for x in prep]);Y=np.array([x[1] for x in prep])
def info(S,shifts=(0,)):
    c={1:Counter(),-1:Counter()}
    for sh in shifts:
        V=np.roll(Y,sh,1)[:,S]
        for bb,v in zip(b,map(tuple,V)): c[bb][v]+=1
    return sum(abs(c[1][k]-c[-1][k]) for k in set(c[1])|set(c[-1]))/(2*256*len(shifts))
print('toy b vs Y1*Y12*Y13:',Counter((b*Y[:,1]*Y[:,12]*Y[:,13]).tolist()))
print('TV pairs max (fixed phase)',max(info(list(S)) for S in it.combinations(range(36),2)))
T3=[(info(list(S)),S) for S in it.combinations(range(36),3)]
print('TV triples >0:',sum(t>0 for t,_ in T3),sorted(T3,reverse=True)[:6])
print('TV {1,12,13} random translation',info([1,12,13],range(36)))


def paths(l,lo,hi,s):
    """number of ±1 paths with prefixes in[lo,hi], end s; (float log-safe via python ints)"""
    v={0:1}
    for _ in range(l):
        w=defaultdict(int)
        for x,c in v.items():
            for y in (x-1,x+1):
                if lo<=y<=hi: w[y]+=c
        v=w
    return v.get(s,0)
def active(l,d):      # returns count, and E[first], E[last]
    n=f=0
    for s in range(6*d+1,l+1):
        if (s-l)%2: continue
        lo,hi=-d,s+d          # suffix s-S_j>=-d
        c=paths(l,lo,hi,s); n+=c
        up=paths(l-1,lo-1,hi-1,s-1); f+=2*up-c
    return n,F(f,n) if n else None
def inactive(l,d):
    n=cor=0; pre=0
    for s in range(-d,d+1):
        if (s-l)%2: continue
        lo,hi=max(-d,s-d),min(d,s+d)
        n+=paths(l,lo,hi,s)
        for a in(1,-1):
            for z in(1,-1):
                if lo<=a<=hi and lo<=s-z<=hi: cor+=a*z*paths(l-2,lo-a,hi-a,s-z-a)
        pre+=paths(l,-d,d,s)
    return n,F(cor,n),pre
from math import comb,log2
print('k d  P(falla inactivo) cota4P(S>=d)  falla_solo_prefijos  bits_inact bits_act')
for k in (43,64,144,256,400):
    d=math.isqrt(k-1)+1; l=k
    ni,c,pre=inactive(l,d); na,mu=active(l,d)
    fi=1-F(ni,2**l); bound=4*F(sum(comb(l,j) for j in range(l+1) if 2*j-l>=d),2**l)
    bi=-log2(F(ni,2**l)); ba=l-log2(na)
    print(k,d,round(float(fi),4),round(float(bound),4),round(float(1-F(pre,2**l)),4),round(bi,3),round(ba,2))
    print('   edge mean mu',float(mu),' corr first-last c',float(c),' three-site bias mu^3*c =',float(mu**3*c))


import random
print('coeficiente D*T/N:',{k:round(8/3*(ba+2*bi),1) for k,ba,bi in((43,43.0,1.216),(64,34.61,1.506),(144,31.94,1.657),(256,31.15,1.74),(400,30.78,1.792))})
rng=random.Random(20270102)
def table(l,lo,hi,s):
    g=[dict() for _ in range(l+1)]; g[l]={s:1}
    for t in range(l-1,-1,-1):
        for x in range(lo,hi+1):
            c=g[t+1].get(x-1,0)+g[t+1].get(x+1,0)
            if c: g[t][x]=c
    return g
def sampler(l,d,act):
    tabs=[]
    for s in (range(6*d+1,l+1) if act else range(-d,d+1)):
        if (s-l)%2: continue
        lo,hi=(-d,s+d) if act else (max(-d,s-d),min(d,s+d))
        g=table(l,lo,hi,s); tabs.append((g[0].get(0,0),g))
    W=[w for w,_ in tabs]; T=sum(W)
    def draw():
        u=rng.randrange(T)
        for w,g in tabs:
            if u<w: break
            u-=w
        x=0;out=[]
        for t in range(l):
            up=g[t+1].get(x+1,0); e=1 if rng.randrange(up+g[t+1].get(x-1,0))<up else -1
            out.append(e); x+=e
        return out
    return draw
k=64;d=8;T=512;M=9;n=k*M;N=3*n
SA,SI=sampler(k,d,True),sampler(k,d,False)
def prepare(b):
    s=[rng.choice((1,-1)),rng.choice((1,-1))]; s.append(b*s[0]*s[1])
    L=np.zeros((3,n),int)
    for q in range(M):
        for r in range(3):
            L[r,q*k:(q+1)*k]=s[r]*np.array(SA()) if r==q%3 else SI()
    return L.T.reshape(-1)
B=np.array([1,-1]*150); Z=np.array([prepare(x) for x in B]); Y=enc(Z)
# window majorities
m=4*k+1; lanes=Z.reshape(len(B),n,3); cs=np.concatenate([np.zeros((len(B),1,3),int),np.concatenate([lanes,lanes[:,:m]],1).cumsum(1)],1)
w=np.abs(cs[:,m:m+n]-cs[:,:n]).min(); print('min |suma| ventana m',w)
def run(Y,B,Tmax,rule=phys):
    A=C=np.ones_like(Y,bool);p=Y.copy();last=np.zeros(len(Y),int)
    for t in range(1,Tmax+1):
        A,C,p=rule(A,C,p); wrong=(p!=B[:,None]).any(1); last[wrong]=t
    return last+1,(p!=B[:,None]).mean(1)
st,e=run(Y,B,2*T); print('ronda de acierto definitivo: max',st.max(),'mediana',np.median(st),' T=',T,' error final',e.max())
# micro with 3T
def run3(Y,B,Tm): return run(Y,B,Tm,micro)
st3,e3=run(Y[:40],B[:40],T,micro); print('radio uno (macropasos) max',st3.max(),e3.max())
# flip one sign
for nf in (1,2,3):
    Yf=Y.copy()
    for i in range(len(B)):
        for j in rng.sample(range(N),nf): Yf[i,j]*=-1
    stf,ef=run(Yf,B,6*T)
    print('flips',nf,'fraccion prep. con algun sitio erroneo en 6T:',(ef>0).mean(),' fraccion media de sitios erroneos',ef.mean(),'max',ef.max())
# flip after convergence: uniform p, corrupt one sign of p at time T


# brute-force instance l=3, M=3, N=27, nontrivial active blocks
l=3
W=list(it.product((1,-1),repeat=l))
def ps(w): return [sum(w[:i]) for i in range(1,l+1)]+[sum(w[i:]) for i in range(l)]
Ain=[w for w in W if max(map(abs,ps(w)))<=1]; Act=[w for w in W if sum(w)>=1]
print('inactivos',len(Ain),'activos',len(Act))
def ens(b):
    out=[]
    for s0,s1 in it.product((1,-1),repeat=2):
        s=(s0,s1,b*s0*s1)
        slots=[(q,r) for q in range(3) for r in range(3)]
        ch=[[tuple(s[r]*x for x in w) for w in Act] if q==r else Ain for q,r in slots]
        for c in it.product(*ch):
            z=np.zeros(27,np.int8)
            for (q,r),w in zip(slots,c): z[[3*(q*l+t)+r for t in range(l)]]=w
            out.append(z)
    return enc(np.array(out))
E={b:ens(b) for b in (1,-1)}; n1=len(E[1]); print('palabras',n1)
def TV(S):
    S=[x%27 for x in S]; w=1<<np.arange(len(S))
    h=[np.bincount(((E[b][:,S]>0)*w).sum(1),minlength=1<<len(S)) for b in (1,-1)]
    return abs(h[0]-h[1]).sum()/(2*n1)
for s in range(1,15): print('intervalo',s,'TV max',max(TV(range(i,i+s)) for i in range(27)))
print('parejas',max(TV(S) for S in it.combinations(range(27),2)))
tr=[(TV(S),S) for S in it.combinations(range(27),3)]; print('ternas con fuga',[x for x in tr if x[0]>0])
# conservation: ratios of class products
rg=np.random.default_rng(1); N=27; A=C=np.ones((2000,N),bool); p=rg.choice((1,-1),size=(2000,N)); viol=0
def cl(p): return np.stack([p[:,r::3].prod(1) for r in range(3)],1)
q0=cl(p); 
for t in range(60):
    A,C,p=phys(A,C,p); q=cl(p); viol+=((q[:,0]*q[:,1]*0+q[:,0]==q[:,1])&(q[:,1]==q[:,2])!=((q0[:,0]==q0[:,1])&(q0[:,1]==q0[:,2]))).sum()
print('violaciones de la ley de clases',viol)


pats=".11100... 11100.... .00100... 00100.... ..001010. .001010.. ...0110.. ..0110... ...11101. 111010... 1110111.. ..1110110".split()
pats=[p.replace('•','.') for p in pats]; assert all(len(p)==9 for p in pats)
import re
flip=np.array([any(re.fullmatch(p,format(v,'09b')) for p in pats) for v in range(512)])
for N in (9,11,13,15):
    X=((np.arange(2**N)[:,None]>>np.arange(N))&1).astype(int); par=X.sum(1)%2; x=X.copy(); t=0
    while t<40*N and not (x==par[:,None]).all():
        code=sum(np.roll(x,4-i,1)*2**(8-i) for i in range(9)); x=x^flip[code]; t+=1
    print(N,'todas correctas:',(x==par[:,None]).all(),'rondas max',t)

