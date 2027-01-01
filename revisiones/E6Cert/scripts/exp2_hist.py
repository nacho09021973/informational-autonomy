from exp2_data import *
H=30
# map history tuple -> list of (start, world, x, t, safe_future)
hists={}
for s in range(5):
  for i in (0,1):
    for x in range(4):
      tr=traj(i,x,s,H)
      obs=[p for p,_ in tr]
      for t in range(H):
        fut=all(c for _,c in tr[t:])
        h=tuple(obs[:t+1])
        hists.setdefault(h,[]).append((s,'K' if i else 'C',x,t,fut))
# For each history, can a full-history observer fire? yes iff all occurrences safe
unsafe_hist=0
safe_hist=0
mixed=0
for h,L in hists.items():
    vals=set(o[4] for o in L)
    if len(vals)>1: mixed+=1
    elif True in vals: safe_hist+=1
    else: unsafe_hist+=1
print('histories', len(hists), 'all safe', safe_hist, 'all unsafe', unsafe_hist, 'mixed', mixed)

# earliest safe time along each trajectory for full history
for s in range(5):
  for i in (0,1):
    for x in range(4):
      tr=traj(i,x,s,H)
      obs=[p for p,_ in tr]
      first=None
      for t in range(H):
        h=tuple(obs[:t+1])
        if all(o[4] for o in hists[h]):
            first=t; break
      print(s,'K' if i else 'C',x,'first history-safe',first)
