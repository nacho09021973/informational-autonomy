"""Contraste independiente por enumeración de todas las codificaciones."""
import csv
from itertools import permutations
from pathlib import Path

with Path(__file__).with_name('ensayos.csv').open() as f:
    filas = list(csv.DictReader(f))
assert len(filas) == 128
for nombre, b, aristas in [('C4', [3,0,1,2], 4), ('K4', [1,3,0,2], 6)]:
    acciones = [[1,2,3,0], b]
    assert len({tuple(sorted((x,y))) for a in acciones for x,y in enumerate(a)}) == aristas
    for a in acciones:
        assert sorted(2*(x//2)+y//2 for x,y in enumerate(a)) == list(range(4))
    modelos = {}
    for p in permutations(range(4)):
        t = (1 << p[2]) + (1 << p[3])
        for u,a in enumerate(acciones):
            for x,y in enumerate(a):
                t += p[y] * 16 * 4**(4*u+p[x])
        modelos[t] = p
    assert len(modelos) == 24
    datos = [{k:int(v) for k,v in r.items() if k!='mundo'} for r in filas if r['mundo']==nombre]
    assert [r['semilla'] for r in datos] == list(range(41273,41337))
    for r in datos:
        assert r['pasos']==2**21
        t = r['tabla']
        assert r['exacto']==(t in modelos and modelos[t][r['x']]==r['q'])
        assert r['lesiones_fallidas']==16*r['exacto']
    print(nombre, 'ensayos', len(datos), 'exactos', sum(r['exacto'] for r in datos),
          'control', sum(r['control'] for r in datos), 'lesiones que rompen la exactitud',
          sum(r['lesiones_fallidas'] for r in datos))

    print(nombre, "tasa agregada hasta el último error inclusive",
          format(sum(r["choques"] for r in datos)/sum(r["ultimo_choque"] for r in datos), ".6f"))

# Dos mundos con ocho lugares. Verificar la proyección y el grado.
for salto, grado in [(-1,2),(3,4)]:
    vecinos = [set() for _ in range(8)]
    for x in range(8):
        for d,signo in [(1,1),(salto,-1)]:
            y = (x+d)%8
            assert y%4 == (x%4+signo)%4
            vecinos[x].add(y)
            vecinos[y].add(x)
    assert all(len(v)==grado for v in vecinos)
    print('N=8, salto B', salto, 'grado no dirigido', grado, 'proyección a C4 verificada')
