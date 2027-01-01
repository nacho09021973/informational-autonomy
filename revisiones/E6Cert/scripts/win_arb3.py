from exp2_data import *
from verify_cycle import step_ctrl
from itertools import product
from collections import defaultdict
BLANK=-1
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
print('safe',len(safe))

bad=[]; live_fail=[]; fires0=0; fires0_bad=0
for init in product(range(10), repeat=3):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        x,s=x0,s0
        buf=tuple(init)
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
        fires=[]
        for t,(wd,corr) in enumerate(seq):
          if wd in safe:
            ok=(not cyc_bad) and not suffix[t]
            fires.append((t,ok))
            if t==0:
              fires0+=1
              if not ok: fires0_bad+=1
        if any(not ok for _,ok in fires):
          bad.append((init,s0,i,x0,fires[:3]))
        if not fires:
          live_fail.append((init,s0,i,x0))
print('unsafe cases',len(bad),'example',bad[0] if bad else None)
print('not live',len(live_fail))
print('fires at t=0',fires0,'of which unsafe',fires0_bad)
