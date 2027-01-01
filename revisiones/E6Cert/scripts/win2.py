from exp2_data import *
from collections import defaultdict
BLANK='⊥'

def step_ctrl(i,x,s):
    b=y(x); act,ns,ew,ep=T[(s,b)]
    return move(i,x,act), ns, ((ew==i) and (ep==x)), (s,b)

def check_window(w, pad=True):
    # enumerate product (i,x,s, buffer) from starts with blank buffer
    runs=[]
    for s0 in range(5):
      for i in (0,1):
        for x0 in range(4):
          x,s=x0,s0
          buf=tuple([BLANK]*w)
          seen={}
          seq=[]
          t=0
          while (x,s,buf) not in seen:
            seen[(x,s,buf)]=t
            nx,ns,corr,p=step_ctrl(i,x,s)
            nbuf=buf[1:]+(p,)
            seq.append((t,nbuf,corr,(x,s)))
            x,s,buf=nx,ns,nbuf
            t+=1
          runs.append((s0,i,x0,seq,seen[(x,s,buf)]))
    # window value at time t is buffer after including current observation: nbuf
    occ=defaultdict(list)
    for s0,i,x0,seq,cyc in runs:
        n=len(seq)
        cyc_bad=any(not seq[u][2] for u in range(cyc,n))
        suffix=[False]*(n+1)
        for u in range(n-1,-1,-1):
            suffix[u]=(not seq[u][2]) or suffix[u+1]
        for t,wd,corr,_ in seq:
            fut_ok=(not cyc_bad) and (not suffix[t])
            occ[wd].append(fut_ok)
    safe={wd for wd,v in occ.items() if all(v)}
    live_fail=[]
    unsafe=[]
    for s0,i,x0,seq,cyc in runs:
        fired=[wd for t,wd,corr,_ in seq if wd in safe]
        if not fired: live_fail.append((s0,i,x0))
    return safe, live_fail, len(occ)

for w in range(1,6):
    safe,lf,n=check_window(w)
    print('w',w,'reachable windows',n,'safe',len(safe),'live_fail',lf)
    if w==3:
        for wd in sorted(safe, key=str):
            print('  ',wd)
