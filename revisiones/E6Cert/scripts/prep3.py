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
        seq.append((len(seq),PAIRS[a],q,out[q][a],corr))
        x,s,q=nx,ns,delta[q][a]
    return seq, seen[(x,s,q)]

for q0 in (0,1):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        seq,cyc=orbit(q0,s0,i,x0)
        hits=[(t,p) for t,p,q,on,c in seq if q==0 and p[0]==0]
        if hits:
            print('q0',q0,'s',s0,'K' if i else 'C','x',x0,'hits',hits,'trace',[(p,q) for t,p,q,on,c in seq[:8]])

# reachable q states from q0=1 after t>=1
print('--- preimages of q=0 ---')
for q in (0,1):
  for a in range(10):
    if delta[q][a]==0:
      print('delta',q,PAIRS[a],'-> 0')
