from exp2_data import traj
PAIRS=[(m,b) for m in range(5) for b in (False,True)]
PIDX={p:i for i,p in enumerate(PAIRS)}
delta=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]
out=[[False]*10, [False]*8+[True, True]]
def lab(a):
    m,b=PAIRS[a]; return f"{m}{'T' if b else 'F'}"
print("pairs", [lab(a) for a in range(10)])
for s in range(5):
  for i in (0,1):
    for x in range(4):
      tr=traj(i,x,s,30)
      q=0; qs=[]; fires=[]
      for t in range(30):
        a=PIDX[tr[t][0]]
        qs.append(q)
        if out[q][a]:
          fut=all(c for _,c in tr[t:])
          fires.append((t,fut))
        q=delta[q][a]
      print(s,'K' if i else 'C',x,'obs',''.join(lab(PIDX[p]) for p,_ in tr[:12]),'q',''.join(map(str,qs[:12])),'corr',''.join('1' if c else '0' for _,c in tr[:12]),'fires',fires[:6])
