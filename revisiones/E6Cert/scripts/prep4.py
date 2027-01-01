from exp2_data import *
from verify_cycle import step_ctrl
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
out=[[False]*10, [False]*8+[True, True]]

def orbit(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seen={}; seq=[]
    while (x,s,q) not in seen:
        seen[(x,s,q)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append((PAIRS[a],q,out[q][a],corr))
        x,s,q=nx,ns,delta[q][a]
    return seq, seen[(x,s,q)]

def infinite_word(seq,cyc):
    return seq, cyc

# For runs where q never coincides, check whether the observable (pair,q,on) of q0=1 is a shift of q0=0 or otherwise distinguishable by a finite observer without clock.
for s0 in range(5):
  for i in (0,1):
    for x0 in range(4):
      A,ca=orbit(0,s0,i,x0)
      B,cb=orbit(1,s0,i,x0)
      # extend
      def ext(seq,cyc,n=40):
        outp=[]
        for t in range(n):
          if t < len(seq):
            outp.append(seq[t])
          else:
            outp.append(seq[cyc+(t-cyc)%(len(seq)-cyc)])
        return outp
      EA=ext(A,ca); EB=ext(B,cb)
      # compare observable (pair,q)
      obsA=[(p,q) for p,q,on,c in EA]
      obsB=[(p,q) for p,q,on,c in EB]
      # eventual equality
      eq_from=None
      for t in range(40):
        if all(obsA[u]==obsB[u] for u in range(t,40)):
          eq_from=t; break
      # is B a shift of A?
      shift=None
      for d in range(0,12):
        if all(obsB[t]==obsA[t+d] for t in range(0,28)):
          shift=('B=A shift',d); break
        if all(obsA[t]==obsB[t+d] for t in range(0,28)):
          shift=('A=B shift',d); break
      if eq_from is None:
        print('nunca coinciden', s0, 'K' if i else 'C', x0, 'shift', shift)
        print('  A', obsA[:16])
        print('  B', obsB[:16])

# exclusive prepared views: only s0=0 and q0=0, early
print('--- liveness of exclusive views over prepared runs ---')
for s0 in range(5):
  hit=False
  for i in (0,1):
    for x0 in range(4):
      seq,cyc=orbit(0,s0,i,x0)
      if any(q==0 and p[0]==0 for p,q,on,c in seq):
        hit=True
  print('start',s0,'some exclusive view in some world?', hit)
