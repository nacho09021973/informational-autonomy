from exp2_data import *
from collections import defaultdict
H=60
BLANK='⊥'
runs=[]
for s in range(5):
  for i in (0,1):
    for x in range(4):
      tr=traj(i,x,s,H+1)
      obs=[p for p,_ in tr]
      good=[all(c for _,c in tr[t:]) for t in range(H)]
      runs.append((s,i,x,obs,good))

def window(obs,t,w):
    # last w observations ending at t, padded on the left by BLANK
    seq=[]
    for j in range(t-w+1, t+1):
        seq.append(obs[j] if j>=0 else BLANK)
    return tuple(seq)

for w in range(1,10):
    occ=defaultdict(list)
    for (s,i,x,obs,good) in runs:
        for t in range(H):
            occ[window(obs,t,w)].append(good[t])
    safe_windows={wd for wd,v in occ.items() if all(v)}
    # live: every run has some t with window safe
    live=True
    misses=[]
    for (s,i,x,obs,good) in runs:
        if not any(window(obs,t,w) in safe_windows for t in range(H)):
            live=False; misses.append((s,i,x))
    print(f"w={w}: distinct windows {len(occ)}, safe windows {len(safe_windows)}, live {live}, misses {len(misses)}")

# windows without blank: only defined when t>=w-1; for t<w-1 the available history is shorter.
# If the device cannot tell that history is short, an arbitrary initial buffer is the issue.
print('--- no padding, only full windows, and early times never fire ---')
for w in range(1,12):
    occ=defaultdict(list)
    for (s,i,x,obs,good) in runs:
        for t in range(w-1,H):
            wd=tuple(obs[t-w+1:t+1])
            occ[wd].append(good[t])
    safe={wd for wd,v in occ.items() if all(v)}
    live=True
    for (s,i,x,obs,good) in runs:
        if not any(tuple(obs[t-w+1:t+1]) in safe for t in range(w-1,H)):
            live=False
    print(f"w={w}: safe full windows {len(safe)}, live {live}")
