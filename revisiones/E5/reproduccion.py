# Auditoria de E5, nacho09021973/informational-autonomy af1a4dd3cf3ad353a27702d813dd90b1f6067c13
# Reproduccion: 4 reglas, 1024/114/0, longitud 6, controlador de un bit, caso sin Apart. Uso: python3 reproduccion.py
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
C=[[(x+1)%4 for x in range(4)],[(x-1)%4 for x in range(4)]]
K=[[(x+1)%4 for x in range(4)],[1,3,0,2]]
y=lambda x:int(x>=2)
print("C AB:",[C[1][C[0][x]] for x in range(4)],"K AB:",[K[1][K[0][x]] for x in range(4)])
# rules
rules=[]
for g in permutations(range(4)):
    f={}
    ok=all(f.setdefault((p[x],y(x),u),p[W[u][x]])==p[W[u][x]] for W,p in((C,(0,1,2,3)),(K,g)) for x in range(4) for u in(0,1))
    if ok: rules.append((g,f))
print("rules",[(g,len(f)) for g,f in rules])
def analyse(W,p,step,states):
    """hits all, cycles, maxtime"""
    tmax=0;hit=True;cyc=set()
    for s in states:
        seen=[];t=s;h=None
        while t not in seen:
            if h is None and p[t[0]]==t[1]: h=len(seen)
            seen.append(t);t=step(W,t)
        cyc.add(frozenset(seen[seen.index(t):]))
        if h is None: hit=False
        else:tmax=max(tmax,h)
    cov=[len({s[0] for s in c})==4 for c in cyc]
    return hit,all(cov),cov,tmax,cyc
cnt=Counter();per=Counter()
for g,f in rules:
    for pol in product((0,1),repeat=8):
        st=lambda W,s:(W[pol[2*s[1]+y(s[0])]][s[0]],f[s[1],y(s[0]),pol[2*s[1]+y(s[0])]])
        sts=list(product(range(4),repeat=2))
        a=analyse(C,(0,1,2,3),st,sts);b=analyse(K,g,st,sts)
        cnt['tot']+=1;cnt['hitC']+=a[0];cnt['hitK']+=b[0]
        if a[0] and b[0]:
            cnt['both']+=1;per[g]+=1
            cnt['+covC']+=a[1];cnt['+covK']+=b[1];cnt['+cov both']+=a[1] and b[1];cnt['+some cov']+=a[1] or b[1]
print(cnt,per)
# shortest separating closed covering word, both directions
def sep(W,V,dmax):
    for d in range(1,dmax+1):
        n=0;s=0;ex=None
        for x0 in range(4):
            for w in product((0,1),repeat=d):
                xs=[x0]
                for u in w: xs.append(W[u][xs[-1]])
                if xs[-1]!=x0 or len(set(xs))<4: continue
                n+=1;good=False
                for z in range(4):
                    z0=z;ok=True
                    for _ in range(5):
                        for t in range(d):
                            ok&=y(z0)==y(xs[t]);z0=V[w[t]][z0]
                    good|=ok
                if not good: s+=1;ex=ex or (x0,w,xs)
        print(' d',d,'covering closed',n,'separating',s,ex)
print("C copied in K?");sep(C,K,7);print("K copied in C?");sep(K,C,7)
# 1-bit controller, table from docstring/README
F=[[1,3,1,2],[2,0,2,0],[3,3,3,1],[0,1,0,2]]
P={0:"01000110",1:"11010010"}
def st1(W,s):
    x,q,b=s;o=y(x);u=int(P[b][2*q+o]);return(W[u][x],F[q][2*o+u],b^o)
S=list(product(range(4),range(4),(0,1)))
for n,W,p in(("C",C,(0,1,2,3)),("K",K,(2,3,0,1))):
    h,c,cov,t,cy=analyse(W,p,st1,S)
    # invariance and hits per start, cover window, collision
    img=len({st1(W,s) for s in S})
    print(n,"hits",h,"covers",c,"tmax",t,"cycle lens",[len(x) for x in cy],"visits",[sorted(Counter(s[0] for s in x).items()) for x in cy],"image",img,"of",len(S),"inv",all(p[st1(W,s)[0]]==st1(W,s)[1] for s in S if p[s[0]]==s[1]))
# random-action zero-aux: E4
for g,f in rules:
    r=[]
    for W,p in((C,(0,1,2,3)),(K,g)):
        good={(x,p[x]) for x in range(4)}
        while 1:
            n={(x,q) for x in range(4) for q in range(4) if any((W[u][x],f[q,y(x),u]) in good for u in(0,1))}
            if n<=good:break
            good|=n
        r.append(len(good))
    print("random actions a.s. sync, 0 aux",g,r)
# A-only: zero aux without Apart
for tab in product(range(4),repeat=4):
    m=[(q,1-y(q)) for q in range(4)]
    f={(q,y(q)):(q+1)%4 for q in range(4)};f.update(zip(m,tab))
    st=lambda W,s:(W[0][s[0]],f[s[1],y(s[0])])
    a=analyse(C,(0,1,2,3),st,list(product(range(4),repeat=2)));b=analyse(K,(0,1,2,3),st,list(product(range(4),repeat=2)))
    if a[0]and a[1]and b[0]and b[1]: print("NO-APART counterexample",f,a[3],b[3]);break
