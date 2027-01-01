from exp2_data import *
from verify_cycle import step_ctrl
from collections import defaultdict
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta_sig=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
BLANK=(-1,-1)

def orbit(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seen={}; seq=[]
    while (x,s,q) not in seen:
        seen[(x,s,q)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append((PAIRS[a],q))
        x,s,q=nx,ns,delta_sig[q][a]
    return seq, seen[(x,s,q)]

def windows_of(seq,cyc,w):
    # produce infinite windows by unfolding enough
    n=len(seq)
    L=n+ (n-cyc) + w + 2
    ext=[]
    for t in range(L):
        ext.append(seq[t] if t<n else seq[cyc+(t-cyc)%(n-cyc)])
    out=[]
    for t in range(n+(n-cyc)):
        win=[]
        for j in range(t-w+1,t+1):
            win.append(ext[j] if j>=0 else BLANK)
        out.append(tuple(win))
    return out

for w in range(1,8):
    occ=defaultdict(lambda:{0:0,1:0})
    runwins=[]
    for q0 in (0,1):
      for s0 in range(5):
        for i in (0,1):
          for x0 in range(4):
            seq,cyc=orbit(q0,s0,i,x0)
            ws=set(windows_of(seq,cyc,w))
            runwins.append((q0,ws))
            for wd in ws:
                occ[wd][q0]+=1
    sound=[wd for wd,c in occ.items() if c[1]==0 and c[0]>0]
    miss=0
    for q0,ws in runwins:
        if q0==0 and not (ws & set(sound)):
            miss+=1
    print(f'w={w}: ventanas solo de q0=0: {len(sound)}; runs preparados sin ninguna: {miss}')
