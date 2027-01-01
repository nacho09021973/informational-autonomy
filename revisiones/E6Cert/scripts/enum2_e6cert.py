
exec(open("enum.py").read().split("okper=True")[0])
# For each start, list pairs that are ever emitted and whether each occurrence is correct now and forever
for s in range(5):
    print("start", s)
    info = {p: [] for p in PAIRS}
    for i in (False, True):
        for x in range(4):
            tr = trajectory(i, x, s, 40)
            for t in range(40):
                fut = all(tr[u][1] for u in range(t, 40))
                info[tr[t][0]].append((("K" if i else "C"), x, t, tr[t][1], fut))
    for p in PAIRS:
        occ = info[p]
        bad = [o for o in occ if not o[4]]
        print(f"  pair {p}: occurrences {len(occ)}, unsafe occurrences {len(bad)}", ("e.g. "+str(bad[0])) if bad else "", "never occurs" if not occ else "")

# horizon robustness: recompute safe&live with horizon 30 vs 60 already; check tail periodicity of correctness implicitly done.

# General impossibility check: every pair (s,b) occurs at t=0 in both worlds for suitable x.
for b in (False, True):
    x = 2 if b else 0
    print("sensor at x", x, "C:", y(x), "K:", y(x))

# Does the controller, from prepared starts, ever have memory 4 while incorrect? already in traces.
# Recurrent pulses: gaps between pulses for prepared starts
for s in (1,2):
  for i in (False, True):
    for x in range(4):
      tr = trajectory(i, x, s, 40)
      fires = [t for t in range(40) if tr[t][0][0]==4]
      gaps = [b-a for a,b in zip(fires, fires[1:])]
      print("recurrence", s, "K" if i else "C", x, "gaps", gaps)
