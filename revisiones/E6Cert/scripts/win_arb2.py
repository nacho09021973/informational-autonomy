from exp2_data import *
from verify_cycle import step_ctrl
from itertools import product
from collections import defaultdict
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
BLANK='⊥'
w=3
occ=defaultdict(list)
for s0 in range(5):
  for i in (0,1):
    for x0 in range(4):
      x,s=x0,s0
      buf=tuple([BLANK]*w)
      seen={}; seq=[]; t=0
      while (x,s,buf) not in seen:
        seen[(x,s,buf)]=t
        nx,ns,corr,p=step_ctrl(i,x,s)
        nbuf=buf[1:]+(p,)
        seq.append((nbuf,corr))
        x,s,buf=nx,ns,nbuf; t+=1
      cyc=seen[(x,s,buf)]; n=len(seq)
      cyc_bad=any(not seq[u][1] for u in range(cyc,n))
      suffix=[False]*(n+1)
      for u in range(n-1,-1,-1):
        suffix[u]=(not seq[u][1]) or suffix[u+1]
      for t,(wd,corr) in enumerate(seq):
        occ[wd].append((not cyc_bad) and not suffix[t])
safe={wd for wd,v in occ.items() if all(v)}

# inspect arbitrary init, count fires at t=0
fires0=0
early=[]
for init in product(PAIRS, repeat=3):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        x,s=x0,s0
        buf=tuple(init)
        # first step
        nx,ns,corr,p=step_ctrl(i,x,s)
        nbuf=buf[1:]+(p,)
        if nbuf in safe:
          fires0+=1
          early.append((init,s0,i,x0,nbuf,corr))
print('fires at t=0 under arbitrary init', fires0)
print(early[:5])

# Maybe safe windows require a symbol that cannot be... 
# Check if the predicate 'window in safe' depends on previous contents that at t=0 are arbitrary.
# If fires0=0, then arbitrary prefix never completes a safe window at t=0? That would be surprising unless safe windows have constraints.
print('safe list:')
for wd in sorted(safe, key=str):
    print(wd)
