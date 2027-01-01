from exp2_data import *
from verify_cycle import step_ctrl
from itertools import product
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
BLANK='⊥'

def safe_windows_prepared(w=3):
    # recompute safe set from prepared blank starts, exact cycles
    from collections import defaultdict
    occ=defaultdict(list)
    runs_info=[]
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
    return {wd for wd,v in occ.items() if all(v)}

safe=safe_windows_prepared(3)
print('safe prepared windows', len(safe))

# arbitrary initial buffer of 3 symbols from PAIRS (no blank). At each time, buffer shifts in current observation.
# Check whether firing on 'safe' patterns is safe for every initial buffer.
symbols=PAIRS
bad=[]
live_fail=[]
for init in product(symbols, repeat=3):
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
        if any(not ok for _,ok in fires):
          bad.append((init,s0,i,x0,fires[:3]))
        if not fires:
          live_fail.append((init,s0,i,x0))
print('unsafe cases', len(bad), 'example', bad[0] if bad else None)
print('not live cases', len(live_fail))

# Also: is there ANY output predicate on arbitrary-initialized window of length 3 that works?
# That is a finite-state machine whose state is the window, with arbitrary initial state.
# General theorem covers it if every window state is an admissible initial state.
# Check t=0: for each possible buffer after including current obs, if it equals a firing pattern, unsafe somewhere.
