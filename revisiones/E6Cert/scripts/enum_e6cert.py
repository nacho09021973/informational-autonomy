
# Independent reimplementation of E5/E6 C4/K4 and the five-state controller.
# Positions 0..3. sensor y(x) = x>=2.
def y(x): return x >= 2
def a(x): return (x+1) % 4
def c(x): return (x+3) % 4
KMAP = {0:1, 1:3, 2:0, 3:2}
def move(i, x, u):  # i False=C4, True=K4; u True = B
    if not u: return a(x)
    return KMAP[x] if i else c(x)

# table: (mem, sensor) -> (action, next mem, est world(False=C), est pos)
T = {
 (0,False): (True, 4, False, 0),
 (0,True):  (False,0, False, 3),
 (1,False): (False,2, False, 0),
 (1,True):  (False,0, False, 2),
 (2,False): (False,1, False, 1),
 (2,True):  (False,3, True,  2),
 (3,False): (True, 4, True,  0),
 (3,True):  (False,3, True,  3),
 (4,False): (False,2, True,  1),
 (4,True):  (False,1, False, 3),
}
PAIRS = [(m,b) for m in range(5) for b in (False,True)]
IDX = {p:k for k,p in enumerate(PAIRS)}

def trajectory(i, x, s, horizon):
    out = []
    for t in range(horizon):
        b = y(x)
        act, ns, ew, ep = T[(s,b)]
        correct = (ew == i) and (ep == x)
        out.append(((s,b), correct, x))
        x = move(i, x, act); s = ns
    return out

H = 60
def analyze(s):
    trajs = {}
    for i in (False, True):
        for x in range(4):
            trajs[(i,x)] = trajectory(i, x, s, H)
    # sanity: periodic from 7 with period 6 (C) / 4 (K) on (pos, mem)
    return trajs

def safe_and_live(mask, s, trajs):
    on = lambda p: (mask >> IDX[p]) & 1
    # safety: for each traj, each emission t, all later correctness.
    # horizon H is large; also check eventual periodicity to justify infinite tail:
    for key, tr in trajs.items():
        for t in range(H):
            if on(tr[t][0]):
                if not all(tr[u][1] for u in range(t, H)):
                    return False, False
    live = True
    for key, tr in trajs.items():
        if not any(on(tr[t][0]) for t in range(H)):
            live = False
    return True, live

# verify periodicity claim: (pos,mem) at t+7+L = at 7
def state_seq(i,x,s,H):
    seq=[]
    for t in range(H):
        seq.append((x,s))
        b=y(x); act,ns,_,_=T[(s,b)]
        x=move(i,x,act); s=ns
    return seq

okper=True
for s in range(5):
  for i in (False,True):
    L = 4 if i else 6
    for x in range(4):
      seq=state_seq(i,x,s,H)
      for t in range(7,H-L):
        if seq[t+L]!=seq[t]: okper=False
print("periodicity from t=7 holds:", okper)

# correctness from 7
okc=True
for s in range(5):
  for i in (False,True):
    for x in range(4):
      tr=trajectory(i,x,s,H)
      if not all(tr[t][1] for t in range(7,H)): okc=False
print("correct from t=7 for all starts:", okc)

pulse_mask = sum(1<<IDX[(4,b)] for b in (False,True))
for s in range(5):
    trajs = analyze(s)
    safe_only=[]; both=[]
    for mask in range(1024):
        sf, lv = safe_and_live(mask, s, trajs)
        if sf: safe_only.append(mask)
        if sf and lv: both.append(mask)
    def fmt(m):
        return "{" + ",".join(f"{p[0]}{'T' if p[1] else 'F'}" for p in PAIRS if (m>>IDX[p])&1) + "}"
    print(f"start {s}: safe signals = {len(safe_only)}; safe&live = {len(both)} -> {[fmt(m) for m in both]}; safe masks: {[fmt(m) for m in safe_only]}")

print("\nPulse traces (memory sequence and correctness), starts 0..4:")
for s in range(5):
  for i in (False,True):
    for x in range(4):
      tr = trajectory(i,x,s,20)
      mems = "".join(str(p[0][0]) for p in tr)
      corr = "".join("1" if p[1] else "0" for p in tr)
      fires = [t for t in range(20) if tr[t][0][0]==4]
      first = fires[0] if fires else None
      print(f"s={s} {'K' if i else 'C'} x0={x}: mem {mems} correct {corr} pulse times {fires} first {first} 5-x0={5-x}")
