from exp2_data import *
from verify_cycle import step_ctrl
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta_sig=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
delta=[[0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0]]
out=[[False, False, False, False, True, False, True, False, True, False, True, False, True, False, False, False, True, False, False, False], [True, True, True, True, False, True, False, True, False, True, False, True, False, True, False, True, False, True, False, True]]

def check(mon_inits):
    bad=[]
    stats=[]
    for m0 in mon_inits:
      for q0 in (0,1):
        for s0 in range(5):
          for i in (0,1):
            for x0 in range(4):
              x,s,q,m=x0,s0,q0,m0
              seen={}; seq=[]
              while (x,s,q,m) not in seen:
                seen[(x,s,q,m)]=len(seq)
                nx,ns,corr,a=step_ctrl(i,x,s)
                inp=a*2+q
                emit=out[m][inp]
                seq.append((len(seq),PAIRS[a],q,m,emit))
                x,s,q,m=nx,ns,delta_sig[q][a],delta[m][inp]
              fires=[(t,pair,q,m) for t,pair,q,m,e in seq if e]
              unsound = q0==1 and len(fires)>0
              notlive = q0==0 and len(fires)==0
              if unsound or notlive:
                bad.append((m0,q0,s0,i,x0,fires[:3]))
              if m0==mon_inits[0] and q0==0:
                stats.append((s0,i,x0,fires[0][0] if fires else None))
    return bad, stats

b,st=check([0])
print('monitor k=2 inicio 0: fallos',len(b), b[:3])
print('primeras emisiones en runs preparados (s,i,x,t):', st)
b,st=check([0,1])
print('monitor k=2 inicio arbitrario: fallos',len(b))
from collections import Counter
print(Counter((x[0],x[1]) for x in b))
print(b[:4])

# interpret: input index = a*2+q
print('tabla salida estado 0:')
for a in range(10):
  for q in (0,1):
    inp=a*2+q
    if out[0][inp]:
      print('  par',PAIRS[a],'q',q,'-> emite; sig',delta[0][inp])
print('tabla salida estado 1:')
for a in range(10):
  for q in (0,1):
    inp=a*2+q
    if out[1][inp]:
      print('  par',PAIRS[a],'q',q,'-> emite; sig',delta[1][inp])
