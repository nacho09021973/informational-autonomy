from exp2_data import *
from verify_cycle import step_ctrl
from collections import defaultdict
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
out=[[False]*10, [False]*8+[True, True]]

def orbit(q0,s0,i,x0):
    x,s,q=x0,s0,q0
    seen={}; seq=[]
    while (x,s,q) not in seen:
        seen[(x,s,q)]=len(seq)
        nx,ns,corr,a=step_ctrl(i,x,s)
        seq.append(dict(t=len(seq),pair=PAIRS[a],q=q,on=out[q][a],corr=corr,joint=(x,s)))
        x,s,q=nx,ns,delta[q][a]
    return seq, seen[(x,s,q)]

# local view = (pair, q). Collect occurrences labelled by q0, and whether emission would be safe (if on) and whether corr forever
views=defaultdict(lambda: {0:[],1:[]})
emis=defaultdict(lambda: {0:[],1:[]})
for q0 in (0,1):
  for s0 in range(5):
    for i in (0,1):
      for x0 in range(4):
        seq,cyc=orbit(q0,s0,i,x0)
        n=len(seq)
        cyc_bad=any(not seq[u]['corr'] for u in range(cyc,n))
        suffix=[False]*(n+1)
        for u in range(n-1,-1,-1):
            suffix[u]=(not seq[u]['corr']) or suffix[u+1]
        for t,row in enumerate(seq):
            fut=(not cyc_bad) and not suffix[t]
            v=(row['pair'],row['q'])
            views[v][q0].append((s0,i,x0,t,fut))
            if row['on']:
                emis[v][q0].append((s0,i,x0,t,fut))

print('Vistas locales (par,q) alcanzables:')
for v in sorted(views, key=str):
    a=views[v][0]; b=views[v][1]
    print(v, 'desde q0=0:', len(a), 'desde q0=1:', len(b), 'solo preparado' if not b else ('solo no preparado' if not a else 'ambos'))

print('\nEmisiones del certificado:')
for v in sorted(emis, key=str):
    a=emis[v][0]; b=emis[v][1]
    badb=[o for o in b if not o[4]]
    print(v,'emisiones q0=0',len(a),'todas seguras',all(o[4] for o in a),'| emisiones q0=1',len(b),'inseguras',len(badb), 'ejemplo', badb[:1])

# Does any local view occur ONLY from prepared starts? If yes, that view certifies preparation.
only=[v for v in views if views[v][0] and not views[v][1]]
print('\nvistas exclusivas de q0=0:', only)
only1=[v for v in views if views[v][1] and not views[v][0]]
print('vistas exclusivas de q0=1:', only1)
