import sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from collections import defaultdict
from verify_cycle import step_ctrl, PAIRS
D=[[0, 0, 1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 1, 1, 1, 1, 0, 0]]

def step(i,z):
 x,s,q=z
 nx,ns,c,a=step_ctrl(i,x,s)
 return (nx,ns,D[q][a])
def obs(z):
 x,s,q=z
 return (s,int(x>=2),q)
def orbit(i,z):
 seq=[];seen={}
 while z not in seen:
  seen[z]=len(seq);seq.append(z);z=step(i,z)
 return seq,seen[z]

runs={}
for q in (0,1):
 for s in range(5):
  for i in (0,1):
   for x in range(4):
    k=(q,s,i,x)
    runs[k]=orbit(i,(x,s,q))

def equal_from(A,ta,B,tb):
 a=(A[3],A[1],A[0]); b=(B[3],B[1],B[0])
 ia=A[2]; ib=B[2]
 for _ in range(ta): a=step(ia,a)
 for _ in range(tb): b=step(ib,b)
 seen=set()
 while (a,b) not in seen:
  seen.add((a,b))
  if obs(a)!=obs(b): return False
  a=step(ia,a);b=step(ib,b)
 return True

if __name__=='__main__':
 matches=[]
 for P in runs:
  if P[0]!=0: continue
  sp,cp=runs[P]
  found=False
  for U in runs:
   if U[0]!=1: continue
   su,cu=runs[U]
   for tu,z in enumerate(su):
    if obs(z)==obs(sp[0]) and equal_from(U,tu,P,0):
     matches.append((P,U,tu));found=True;break
   if found:break

 print('prepared runs whose full trace is suffix of an unprepared run:',len(matches),'/40')
 for m in matches: print(m)

 print('\nAll runs:')
 for k,(seq,c) in runs.items():
  print(k,'cycle',c,'|',' '.join(f"{z[1]}{'T' if z[0]>=2 else 'F'}{z[2]}" for z in seq))
