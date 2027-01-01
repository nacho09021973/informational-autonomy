
from exp2_data import traj, y, move, T
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
PIDX={p:i for i,p in enumerate(PAIRS)}

def step_ctrl(i,x,s):
    b=y(x); act,ns,ew,ep=T[(s,b)]
    return move(i,x,act), ns, ((ew==i) and (ep==x)), PIDX[(s,b)]

def check(delta, out, moore, inits, frozen=False):
    """Exact check via product graph cycles. If frozen, signal input includes nothing extra;
    frozen handled by caller baking r into machine. Returns (ok, details)."""
    k=len(delta)
    bad=[]
    for q0 in inits:
      for s0 in range(5):
        for i in (0,1):
          for x0 in range(4):
            x,s,q=x0,s0,q0
            seen={}
            seq=[]
            t=0
            while (x,s,q) not in seen:
                seen[(x,s,q)]=t
                nx,ns,corr,a=step_ctrl(i,x,s)
                on = out[q] if moore else out[q][a]
                seq.append((t,on,corr))
                x,s,q=nx,ns,delta[q][a]
                t+=1
            start=seen[(x,s,q)]
            # infinite correctness suffix: compute for each t whether all future correct
            n=len(seq)
            # future bad exists after t if some corr false at u>=t in prefix or in cycle
            suffix_bad=[False]*(n+1)
            for u in range(n-1,-1,-1):
                suffix_bad[u] = (not seq[u][2]) or suffix_bad[u+1]
            # if cycle contains a bad corr, then every t has future bad
            cyc_bad = any(not seq[u][2] for u in range(start,n))
            fires=[]
            safe=True
            for (tt,on,corr) in seq:
                if on:
                    fut_ok = (not cyc_bad) and (not suffix_bad[tt])
                    fires.append((tt,fut_ok))
                    if not fut_ok: safe=False
            live=len(fires)>0
            # if not live, check cycle never fires: seq already includes full cycle, and any later state repeats one in cycle which is included. OK
            if not (safe and live):
                bad.append((q0,s0,i,x0,safe,live,fires[:4]))
    return len(bad)==0, bad

if __name__=="__main__":
    delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
    out=[[False]*10, [False]*8+[True, True]]
    print("k2 fixed q0=0 exact:", check(delta,out,False,[0]))
    print("k2 both q0 exact:", check(delta,out,False,[0,1]))
