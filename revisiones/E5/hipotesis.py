# Auditoria de E5, nacho09021973/informational-autonomy af1a4dd3cf3ad353a27702d813dd90b1f6067c13
# Contraejemplos al retirar cada hipotesis. Uso: python3 hipotesis.py
import random
from itertools import product
random.seed(1)
C=[[1,2,3,0],[3,0,1,2]];K=[[1,2,3,0],[1,3,0,2]];Y=lambda x:int(x>=2);r=(2,3,0,1)
def orb(st,s):
    seen=[]
    while s not in seen: seen.append(s);s=st(s)
    return seen,seen[seen.index(s):]
def test(X,Z,W,V,yx,yz,T,p,r,Q):
    sw=lambda s:(W[T[s[1],yx[s[0]]][0]][s[0]],T[s[1],yx[s[0]]][1]); sv=lambda s:(V[T[s[1],yz[s[0]]][0]][s[0]],T[s[1],yz[s[0]]][1])
    return dict(Apart=all(yx[x]!=yz[z] or p[x]!=r[z] for x in range(X) for z in range(Z)),
     InvW=all(sw((x,p[x]))[1]==p[sw((x,p[x]))[0]] for x in range(X)),
     HitsV=all(any(r[a]==q for a,q in orb(sv,(z,q0))[0]) for z in range(Z) for q0 in range(Q)),
     HitsW=all(any(p[a]==q for a,q in orb(sw,(z,q0))[0]) for z in range(X) for q0 in range(Q)),
     CoversW=all(len({a for a,_ in orb(sw,(z,q0))[1]})==X for z in range(X) for q0 in range(Q)))
y4=[0,0,1,1]
n=0
for i in range(3000000):
    T={(q,o):(random.randrange(2),random.randrange(4)) for q in range(4) for o in(0,1)}
    t=test(4,4,C,K,y4,y4,T,(0,1,2,3),r,4) if i<400000 else None
    if t is None: break
    if t['HitsV'] and t['CoversW']: print("drop Inv:",T,t);break
else: print('none')
# drop third
W=[[1,0],[1,0]];V=[[1,0,2,3],[0,1,3,2]]
q=2;T={(0,0):(0,1),(1,1):(1,0),(0,1):(0,2),(1,0):(0,2),(2,0):(0,2),(2,1):(0,2)}
print("drop third (Z=2 copies)",test(2,4,W,V,[0,1],[0,1,0,1],T,(0,1),(2,2,2,2),3))
# drop back: X=3, A=B=3-cycle; V primed/unprimed
W=[[1,2,0],[1,2,0]];V=[[1,2,0,3,4,5],[0,1,2,4,5,3]]
T={}
act=[0,1,0]
for q in range(4):
    for o in range(3): T[q,o]=(act[o],(o+1)%3 if q==o else 3)
print("drop back",test(3,6,W,V,[0,1,2],[0,1,2]*2,T,(0,1,2),(3,)*6,4))
# drop copy: V with A frozen
W=[[1,2,3,0],[3,0,1,2]];V=[[0,1,2,3],[0,1,2,3]]
T={(q,o):(0,(q+1)%4 if q<4 and o==q//2 else 4) for q in range(5) for o in (0,1)}
print("drop copy",test(4,4,W,V,y4,y4,T,(0,1,2,3),(4,)*4,5))
# drop Hits / Covers with a rule F
F=[[1,3,1,2],[2,0,2,0],[3,3,3,1],[0,1,0,2]]
T={(q,o):(0,F[q][2*o]) for q in range(4) for o in(0,1)}
print("drop Hits",test(4,4,C,K,y4,y4,T,(0,1,2,3),r,4))
for pol in product((0,1),repeat=8):
    T={(q,o):(pol[2*q+o],F[q][2*o+pol[2*q+o]]) for q in range(4) for o in(0,1)}
    t=test(4,4,C,K,y4,y4,T,(0,1,2,3),r,4)
    if t['HitsV'] and t['HitsW']: print("drop Covers",pol,t);break
