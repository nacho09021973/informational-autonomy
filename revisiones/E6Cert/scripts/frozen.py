from exp2_data import *
from verify_cycle import step_ctrl
# Frozen register r = initial controller memory, reliable.
# Stationary signal may depend on (controller memory, sensor, r).
# For each fixed r, starts are those with s0=r. Enumerate all 2^10 functions of (m,sensor) for each r.
PAIRS=[(m,b) for m in range(5) for b in (False,True)]

def analyze(r):
    runs=[]
    for i in (0,1):
      for x0 in range(4):
        x,s=x0,r
        seen={}
        seq=[]
        t=0
        while (x,s) not in seen:
            seen[(x,s)]=t
            nx,ns,corr,a=step_ctrl(i,x,s)
            seq.append((PAIRS.index((s, y(x))), corr))
            x,s=nx,ns
            t+=1
        cyc=seen[(x,s)]
        n=len(seq)
        cyc_bad=any(not seq[u][1] for u in range(cyc,n))
        suffix=[False]*(n+1)
        for u in range(n-1,-1,-1):
            suffix[u]=(not seq[u][1]) or suffix[u+1]
        fut=[]
        for t,(a,corr) in enumerate(seq):
            fut_ok=(not cyc_bad) and not suffix[t]
            fut.append((a,fut_ok))
        runs.append(fut)
    safe_and_live=[]
    safe_only=0
    for mask in range(1024):
        safe=True; live=True
        for fut in runs:
            fired=[ok for a,ok in fut if (mask>>a)&1]
            if any(not ok for ok in fired): safe=False
            if not fired: live=False
        if safe: safe_only+=1
        if safe and live: safe_and_live.append(mask)
    return safe_only, safe_and_live

for r in range(5):
    so, sl = analyze(r)
    print('frozen r', r, 'safe signals', so, 'safe&live', len(sl))
