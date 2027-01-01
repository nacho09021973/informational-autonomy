from exp2_data import *
from verify_cycle import step_ctrl
from collections import defaultdict
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]

def orbit(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seen={}; seq=[]
    while (x,s,q) not in seen:
        seen[(x,s,q)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append((PAIRS[a],q))
        x,s,q=nx,ns,delta[q][a]
    return seq, seen[(x,s,q)]

views=[(p,q) for p in PAIRS for q in (0,1)]
occ=defaultdict(lambda:{0:0,1:0})
runs=[]
for q0 in (0,1):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        seq,cyc=orbit(q0,s0,i,x0)
        vs=set(seq)
        runs.append((q0,s0,i,x0,vs))
        for v in vs:
            occ[v][q0]+=1

# stationary predicate on (pair,q): sound if never occurs from q0=1; live if every q0=0 run hits it
cands=[]
for v in views:
    if occ[v][1]==0 and occ[v][0]>0:
        cands.append(v)
print('vistas que solo aparecen con q0=0:', cands)
for v in cands:
    miss=[]
    for q0,s0,i,x0,vs in runs:
        if q0==0 and v not in vs:
            miss.append((s0,i,x0))
    print(v,'runs preparados que no la ven:',len(miss),'de 40')

# any subset of views: a stationary certificate is a set of views. Sound => subset of views never seen from q0=1.
# live => every prepared run hits the set.
sound_views=[v for v in views if occ[v][1]==0]
print('vistas nunca vistas desde q0=1:', sound_views)
miss_all=[]
for q0,s0,i,x0,vs in runs:
    if q0==0 and not (vs & set(sound_views)):
        miss_all.append((s0,'K' if i else 'C',x0))
print('runs preparados que no ven ninguna vista segura:', len(miss_all), miss_all[:8])
