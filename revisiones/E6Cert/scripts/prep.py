from exp2_data import *
from verify_cycle import step_ctrl
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
out=[[False]*10, [False]*8+[True, True]]

def run(q0,s0,i,x0,H=40):
    x,s,q=x0,s0,q0
    rows=[]
    for t in range(H):
        nx,ns,corr,a=step_ctrl(i,x,s)
        rows.append((t,PAIRS[a],q,out[q][a],corr,(x,s)))
        x,s,q=nx,ns,delta[q][a]
    return rows

# For each initial condition, compare q0=0 and q0=1: observable trace (pair, q, output)
merge_times=[]
for s0 in range(5):
  for i in (0,1):
    for x0 in range(4):
      A=run(0,s0,i,x0); B=run(1,s0,i,x0)
      # first time the full observable (pair,q) coincides and stays coincident? find times where (pair,q,out) equal
      same=[t for t in range(40) if (A[t][1],A[t][2])==(B[t][1],B[t][2])]
      # time after which q trajectories coincide forever
      tm=None
      for t in range(40):
        if all(A[u][2]==B[u][2] for u in range(t,40)):
          tm=t; break
      fa=[(t,c) for t,_,_,on,c,_ in A if on]
      fb=[(t,c) for t,_,_,on,c,_ in B if on]
      print(s0,'K' if i else 'C',x0,'q coincide desde',tm,'| q0=0 fires',fa[:3],'| q0=1 fires',fb[:3])
