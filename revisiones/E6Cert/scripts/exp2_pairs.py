from exp2_data import *
H=40
occ={}
for s in range(5):
  for i in (0,1):
    for x in range(4):
      tr=traj(i,x,s,H)
      for t in range(H):
        fut=all(c for _,c in tr[t:])
        occ.setdefault(tr[t][0],[]).append((s,'K' if i else 'C',x,t,fut))
for p in sorted(occ):
    bad=[o for o in occ[p] if not o[4]]
    print(p, 'occ', len(occ[p]), 'bad', len(bad), bad[:4])

# For each start, which pairs safe
for s in range(5):
    good=[]
    for p,L in occ.items():
        Ls=[o for o in L if o[0]==s]
        if Ls and all(o[4] for o in Ls):
            good.append(p)
    print('start',s,'safe pairs',sorted(good))
