import sys, z3
from exp2_data import *
from verify_cycle import step_ctrl
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta_sig=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]

def sig_orbit(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seen={}; seq=[]
    while (x,s,q) not in seen:
        seen[(x,s,q)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append((a,q))
        x,s,q=nx,ns,delta_sig[q][a]
    cyc=seen[(x,s,q)]
    return seq,cyc

RUNS=[]
for q0 in (0,1):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        seq,cyc=sig_orbit(q0,s0,i,x0)
        RUNS.append((q0,seq,cyc))

def solve(k, mode):
    S=z3.Solver()
    # monitor input alphabet: 10 pairs * 2 q = 20
    d=[[z3.Int(f'd_{m}_{a}') for a in range(20)] for m in range(k)]
    o=[[z3.Bool(f'o_{m}_{a}') for a in range(20)] for m in range(k)]
    for m in range(k):
        for a in range(20):
            S.add(d[m][a]>=0, d[m][a]<k)
    inits=range(k) if mode=='all' else [0]
    for m0 in inits:
      for ri,(q0,seq,cyc) in enumerate(RUNS):
        n=len(seq)
        ms=[z3.Int(f'm_{m0}_{ri}_{t}') for t in range(n+1)]
        S.add(ms[0]==m0)
        fired=[]
        for t in range(n):
            a,q=seq[t]
            inp=a*2+q
            S.add(ms[t+1]==z3.Sum([z3.If(ms[t]==m, d[m][inp], 0) for m in range(k)]))
            out=z3.Or([z3.And(ms[t]==m, o[m][inp]) for m in range(k)])
            fired.append(out)
            if q0==1:
                S.add(z3.Not(out))
        # cycle: state at n equals state at cyc, so fired after repeats. If q0==0, need some fire in seq.
        if q0==0:
            S.add(z3.Or(fired))
    r=S.check()
    model=None
    if r==z3.sat:
        mm=S.model()
        delta=[[mm.evaluate(d[m][a]).as_long() for a in range(20)] for m in range(k)]
        out=[[z3.is_true(mm.evaluate(o[m][a])) for a in range(20)] for m in range(k)]
        model=(delta,out)
    return str(r), model

if __name__=='__main__':
    k=int(sys.argv[1]); mode=sys.argv[2]
    r,model=solve(k,mode)
    print('k',k,'mode',mode,'->',r)
    if model:
        print('delta',model[0]); print('out',model[1])
