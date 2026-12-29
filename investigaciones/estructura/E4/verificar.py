"""Enumeración exacta de reglas comunes, sin simular trayectorias aleatorias."""
from itertools import permutations, product
from collections import Counter

A = (1, 2, 3, 0)
C = (A, (3, 0, 1, 2))
K = (A, (1, 3, 0, 2))
I = tuple(range(4))
pares = set(product(I, repeat=2))

def fijar(f, mundo, p):
    for x in I:
        for u in range(2):
            clave = p[x], x//2, u
            v = p[mundo[u][x]]
            if f.setdefault(clave, v) != v:
                return False
    return True

def sincroniza(f, mundo, p):
    # Preimagen existencial de la diagonal codificada.
    buenos = set(enumerate(p))
    while True:
        nuevos = {(x,q) for x,q in pares-buenos
                  if any((mundo[u][x], f[q,x//2,u]) in buenos for u in range(2))}
        if not nuevos:
            return buenos == pares
        buenos |= nuevos

def palabra(f, mundo, p):
    # Segunda vía: una sola palabra para los 16 inicios simultáneamente.
    cola = [(frozenset(pares), '')]
    vistos = {cola[0][0]}
    for s,w in cola:
        if all(p[x]==q for x,q in s):
            return w
        for u in range(2):
            t = frozenset((mundo[u][x],f[q,x//2,u]) for x,q in s)
            if t not in vistos:
                vistos.add(t)
                cola.append((t,w+'AB'[u]))
    return None

cuenta = Counter()
ejemplo = None
for p in permutations(I):
    base = {}
    assert fijar(base,C,I)
    if not fijar(base,K,p):
        continue
    cuenta['alineaciones compatibles'] += 1
    libres = sorted(set(product(I,range(2),range(2)))-base.keys())
    for v in product(I,repeat=len(libres)):
        f = base.copy()
        f.update(zip(libres,v))
        cuenta['pares regla y alineación invariantes'] += 1
        if not (sincroniza(f,C,I) and sincroniza(f,K,p)):
            continue
        cuenta['reglas que sincronizan ambos'] += 1
        assert all(p[x]//2 != x//2 for x in I)
        assert palabra(f,C,I) and palabra(f,K,p)
        if all(p[x]//2==x//2 for x in I):
            cuenta['lectura común del sensor'] += 1
        if ejemplo is None:
            ejemplo = p, f
for k in ('alineaciones compatibles','pares regla y alineación invariantes',
          'reglas que sincronizan ambos','lectura común del sensor'):
    print(k, cuenta[k])
if ejemplo:
    p,f = ejemplo
    print('K',p)
    for q in I:
        print(q, [f[q,y,u] for y in range(2) for u in range(2)])
    for nombre,m,r in [('C',C,I),('K',K,p)]:
        w = palabra(f,m,r)
        assert w
        print(nombre,w)
    comun = palabra(f,C,I) + palabra(f,K,p)
    for i,(m,r) in enumerate([(C,I),(K,p)]):
        for x,q in sorted(pares):
            for a in comun:
                u = int(a=='B')
                x,q = m[u][x], f[q,x//2,u]
            assert q == r[x] and ((q//2) ^ (x//2)) == i
    print('Palabra común verificada desde los 32 inicios', comun)
