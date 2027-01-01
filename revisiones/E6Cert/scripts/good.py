from exp2_data import *
# good(i,x,s): correct now and forever, determined by the joint state
def good(i,x,s):
    xx,ss=x,s
    seen=set()
    while (xx,ss) not in seen:
        seen.add((xx,ss))
        b=y(xx); act,ns,ew,ep=T[(ss,b)]
        if not ((ew==i) and (ep==xx)): return False
        xx=move(i,xx,act); ss=ns
    return True
G={}
for i in (0,1):
  gs=[(x,s) for x in range(4) for s in range(5) if good(i,x,s)]
  G[i]=set(gs)
  print('K' if i else 'C','good',len(gs),gs)
  bad=[(x,s) for x in range(4) for s in range(5) if (x,s) not in G[i]]
  print('  bad',bad)

# observation of (x,s)
def obs(x,s): return (s,y(x))
# For each observation pair, which worlds/states produce it, and are they good?
from collections import defaultdict
by=defaultdict(list)
for i in (0,1):
  for x in range(4):
    for s in range(5):
      by[obs(x,s)].append((i,x,s,(x,s) in G[i]))
for p in sorted(by):
  print(p, by[p])
