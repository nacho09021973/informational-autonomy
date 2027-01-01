from exp2_data import *
from verify_cycle import step_ctrl
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]

# Monitor of preparation.
# States: S = start (prepared), P = recorded prepared, U = recorded unprepared, plus maybe others.
# At first step, if in S, record q==0 and emit iff q==0. Afterwards stay in recorded state and emit iff recorded prepared.
# Input: (pair, q_signal)

def simulate(mon0, q0, s0, i, x0):
    x,s,q=x0,s0,q0
    m=mon0
    seen={}; seq=[]
    while (x,s,q,m) not in seen:
        seen[(x,s,q,m)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        pair=PAIRS[a]
        if m=='S':
            emit = (q==0)
            nm = 'P' if q==0 else 'U'
        elif m=='P':
            emit=True; nm='P'
        else:
            emit=False; nm='U'
        seq.append((len(seq), pair, q, m, emit, q0==0))
        x,s,q,m=nx,ns,delta[q][a],nm
    return seq, seen[(x,s,q,m)]

def check(mon_inits):
    bad=[]
    for mon0 in mon_inits:
      for q0 in (0,1):
        for s0 in range(5):
          for i in (0,1):
            for x0 in range(4):
              seq,cyc=simulate(mon0,q0,s0,i,x0)
              fires=[(t,emit,prep) for t,pair,q,m,emit,prep in seq]
              # sound: every emission implies preparation q0==0
              # live: if prepared, some emission
              unsound=[f for f in fires if f[1] and not f[2]]
              live_ok = (q0!=0) or any(f[1] for f in fires)
              # also if unprepared, should not emit. included in unsound
              if unsound or not live_ok:
                bad.append((mon0,q0,s0,i,x0,unsound[:2],live_ok))
    return bad

b=check(['S'])
print('monitor preparado S: fallos', len(b), b[:3])
b=check(['S','P','U'])
print('monitor con estado inicial arbitrario: fallos', len(b))
from collections import Counter
print(Counter((x[0],x[1]) for x in b))
print('ejemplos', b[:4])

# stationary: emit iff q==0
bad=[]
for q0 in (0,1):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        x,s,q=x0,s0,q0
        seen={}; seq=[]
        while (x,s,q) not in seen:
          seen[(x,s,q)]=len(seq)
          nx,ns,corr,a=step_ctrl(i,x,s)
          seq.append((q==0, q0==0))
          x,s,q=nx,ns,delta[q][a]
        uns=[t for t,(on,prep) in enumerate(seq) if on and not prep]
        live=(q0!=0) or any(on for on,prep in seq)
        if uns or not live:
          bad.append((q0,s0,i,x0,uns[:3],live))
print('estacionaria q==0: fallos', len(bad), 'ej', bad[:3])
