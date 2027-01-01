
def y(x): return x >= 2
def a(x): return (x+1) % 4
def c(x): return (x+3) % 4
KMAP = {0:1, 1:3, 2:0, 3:2}
def move(i, x, u):
    if not u: return a(x)
    return KMAP[x] if i else c(x)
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
def traj(i, x, s, H):
    out=[]
    for t in range(H):
        b = y(x)
        act, ns, ew, ep = T[(s,b)]
        out.append(((s,b), (ew==i) and (ep==x)))
        x = move(i, x, act); s = ns
    return out
