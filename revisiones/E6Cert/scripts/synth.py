
import sys, itertools
import z3
from exp2_data import traj

PAIRS=[(m,b) for m in range(5) for b in (False,True)]
PIDX={p:i for i,p in enumerate(PAIRS)}
H=int(sys.argv[2]) if len(sys.argv)>2 else 80

RUNS=[]
for s in range(5):
    for i in (0,1):
        for x in range(4):
            tr=traj(i,x,s,H+1)
            obs=[PIDX[p] for p,_ in tr]
            good=[all(c for _,c in tr[t:H+1]) for t in range(H)]
            RUNS.append((s,i,x,obs,good))

def solve(k, mode="fixed", moore=False, timeout_ms=None):
    S=z3.Solver()
    if timeout_ms: S.set("timeout", timeout_ms)
    d=[[z3.Int(f"d_{q}_{a}") for a in range(10)] for q in range(k)]
    for q in range(k):
        for a in range(10):
            S.add(d[q][a]>=0, d[q][a]<k)
    if moore:
        o=[z3.Bool(f"o_{q}") for q in range(k)]
    else:
        o=[[z3.Bool(f"o_{q}_{a}") for a in range(10)] for q in range(k)]
    # symmetry breaking: states numbered by first visit order along... skip
    inits = range(k) if mode=="all" else [0]
    for q0 in inits:
        for (s,i,x,obs,good) in RUNS:
            qs=[z3.Int(f"q_{q0}_{s}_{i}_{x}_{t}") for t in range(H+1)]
            S.add(qs[0]==q0)
            fired=[]
            for t in range(H):
                a=obs[t]
                S.add(qs[t+1]==z3.Sum([z3.If(qs[t]==q, d[q][a], 0) for q in range(k)]))
                out = z3.Or([z3.And(qs[t]==q, o[q]) for q in range(k)]) if moore else \
                      z3.Or([z3.And(qs[t]==q, o[q][a]) for q in range(k)])
                fired.append(out)
                if not good[t]:
                    S.add(z3.Not(out))
            S.add(z3.Or(fired))
    r=S.check()
    model=None
    if r==z3.sat:
        m=S.model()
        delta=[[m.evaluate(d[q][a]).as_long() for a in range(10)] for q in range(k)]
        if moore:
            out=[z3.is_true(m.evaluate(o[q])) for q in range(k)]
        else:
            out=[[z3.is_true(m.evaluate(o[q][a])) for a in range(10)] for q in range(k)]
        model=(delta,out)
    return str(r), model

def simulate(model, moore, q0, s, i, x, H2=400):
    delta,out=model
    tr=traj(i,x,s,H2+1)
    q=q0; fires=[]
    for t in range(H2):
        a=PIDX[tr[t][0]]
        on = out[q] if moore else out[q][a]
        if on:
            fut=all(c for _,c in tr[t:])
            fires.append((t,fut))
        q=delta[q][a]
    return fires

def verify(model, moore, mode, k):
    inits=range(k) if mode=="all" else [0]
    ok=True; report=[]
    for q0 in inits:
        for s in range(5):
            for i in (0,1):
                for x in range(4):
                    f=simulate(model, moore, q0, s, i, x)
                    live=len(f)>0
                    safe=all(fu for _,fu in f)
                    if not (live and safe):
                        ok=False; report.append((q0,s,i,x,f[:5]))
    return ok, report

if __name__=="__main__":
    k=int(sys.argv[1]); mode=sys.argv[3] if len(sys.argv)>3 else "fixed"
    moore = len(sys.argv)>4 and sys.argv[4]=="moore"
    r,model=solve(k,mode,moore)
    print("k",k,"mode",mode,"moore",moore,"H",H,"->",r)
    if model:
        print("delta",model[0]); print("out",model[1])
        print("verify", verify(model,moore,mode,k))
