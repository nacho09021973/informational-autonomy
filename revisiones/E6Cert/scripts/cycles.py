from exp2_data import *
# reachable joint states from t>=7 and their observation cycles
for i in (0,1):
  states=set()
  for s in range(5):
    for x in range(4):
      xx,ss=x,s
      seq=[]
      for t in range(20):
        seq.append((xx,ss))
        b=y(xx); act,ns,_,_=T[(ss,b)]
        xx=move(i,xx,act); ss=ns
      for p in seq[7:]: states.add(p)
  print('K' if i else 'C', 'states from t>=7:', sorted(states))
  # cycles
  seen=set()
  for st in sorted(states):
    if st in seen: continue
    cyc=[]; xx,ss=st
    while (xx,ss) not in cyc:
      cyc.append((xx,ss))
      b=y(xx); act,ns,_,_=T[(ss,b)]
      xx=move(i,xx,act); ss=ns
    seen.update(cyc)
    print('  cycle', [(p, f"{p[1]}{'T' if y(p[0]) else 'F'}") for p in cyc])

# all reachable (x,s) from any start, including transient
for i in (0,1):
  reach=set()
  for s in range(5):
    for x in range(4):
      xx,ss=x,s
      for t in range(30):
        reach.add((xx,ss))
        b=y(xx); act,ns,_,_=T[(ss,b)]
        xx=move(i,xx,act); ss=ns
  print('K' if i else 'C','all reachable',len(reach),sorted(reach))
