from exp2_data import *
from verify_cycle import step_ctrl
from collections import defaultdict
from itertools import product
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta_sig=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
BLANK=(-1,-1)
OBS=[(p,q) for p in PAIRS for q in (0,1)]

def orbit_obs(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seq=[]
    # generate long sequence
    for t in range(80):
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append((PAIRS[a],q))
        x,s,q=nx,ns,delta_sig[q][a]
    return seq

def prepared_safe(w):
    occ=defaultdict(lambda:{0:0,1:0})
    runs=[]
    for q0 in (0,1):
      for s0 in range(5):
        for i in (0,1):
          for x0 in range(4):
            seq=orbit_obs(q0,s0,i,x0)
            ws=[]
            for t in range(60):
                win=tuple(seq[j] if j>=0 else BLANK for j in range(t-w+1,t+1))
                ws.append(win)
            runs.append((q0,ws))
            for wd in set(ws):
                occ[wd][q0]+=1
    sound=set(wd for wd,c in occ.items() if c[1]==0 and c[0]>0)
    return sound

sound=prepared_safe(2)
print('w=2 sound windows', len(sound))
for wd in sorted(sound, key=str):
    print(' ', wd)

# arbitrary initial buffer of length 2 over OBS, no blank. At time t, buffer shifts in current observation.
bad=0; miss=0; examples=[]
for init in product(OBS, repeat=2):
  for q0 in (0,1):
    for s0 in range(5):
      for i in (0,1):
        for x0 in range(4):
          seq=orbit_obs(q0,s0,i,x0)
          buf=tuple(init)
          fires=[]
          for t in range(60):
            buf=buf[1:]+(seq[t],)
            if buf in sound:
                fires.append(t)
          if q0==1 and fires:
            bad+=1
            if len(examples)<2: examples.append((init,s0,i,x0,fires[:3]))
          if q0==0 and not fires:
            miss+=1
print('arbitrary buffer unsound cases', bad, 'prepared not live', miss, 'ej', examples)
