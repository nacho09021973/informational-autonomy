"""Controles finitos de manuscrito/Q7.tex. No sustituyen a las pruebas. Solo requiere NumPy."""
import math
from fractions import Fraction as F
import numpy as np

# 1. Teorema 3: celda (x en {0,1}^M, puntero j). Recuento exhaustivo en anillos de L celdas, solo hacia delante.
def paso(x, j, ley):
    jn = np.roll(j, 1, axis=1)
    return (x if ley == 0 else x ^ (1 << j) ^ (1 << jn)), jn

def puntero(M, m, t, L):
    n = M * 2**M
    assert L >= t + m
    k = np.arange(n**L, dtype=np.int64)
    W = np.stack([(k // n**i) % n for i in range(L)], 1)
    x, j = W // M, W % M
    cod = lambda x, j: (x * M + j) @ np.array([n**i for i in range(L)], dtype=np.int64)
    if n**L <= 400_000:
        for ley in (0, 1):
            assert len(np.unique(cod(*paso(x, j, ley)))) == n**L
    ok = np.all((x[:, :m] >> j[:, :m]) & 1 == 0, axis=1)
    im = []
    for ley in (0, 1):
        a, b = x[ok], j[ok]
        for _ in range(t):
            a, b = paso(a, b, ley)
        im.append(np.unique(cod(a, b)))
        assert len(im[-1]) == ok.sum()
    return F(len(np.intersect1d(*im, assume_unique=True)), 2 * int(ok.sum()))

casos = [(2,1,1,2), (2,1,3,4), (2,2,2,4), (3,1,1,2), (3,1,2,3), (3,1,3,4), (3,2,1,3), (3,2,2,4),
         (3,3,1,4), (4,1,1,2), (4,1,2,3), (4,2,1,3), (5,1,1,2), (6,1,1,2)]
for M, m, t, L in casos:
    assert puntero(M, m, t, L) == F(1, 2 * M**m), (M, m, t)
print(f"Teorema 3: {len(casos)} recuentos exactos, error = 1/(2 M^m)")

# 2. Proposicion 6: celda (x en {0,1}^3, reloj c en Z_L), error exacto para t = 1..2L.
for L in (7, 13, 19, 31, 61):
    r = next(r for r in range(2, L) if len({pow(r, k, L) for k in range(L - 1)}) == L - 1)
    J = [0] * L
    for k in range(L - 1):
        J[pow(r, k, L)] = k % 3
    est = [(x, c) for x in range(8) for c in range(L)]
    ley0 = {(x, c): (x, (c + 1) % L) for x, c in est}
    ley1 = {(x, c): (x ^ (1 << J[c]) ^ (1 << J[(c + 1) % L]), (c + 1) % L) for x, c in est}
    assert len(set(ley1.values())) == 8 * L
    A = [(x, c) for x, c in est if not x >> J[c] & 1]
    i0, i1, peor = A, A, F(0)
    for t in range(1, 2 * L + 1):
        i0, i1 = [ley0[s] for s in i0], [ley1[s] for s in i1]
        p = F(len(set(i0) & set(i1)), 2 * len(A))
        if t % L == 0:
            assert p == F(1, 2)
        else:
            assert p <= F(L + 2, 6 * L)
            peor = max(peor, p)
    print(f"Proposicion 6: L={L}, d_R={8*L}, error maximo fuera de los multiplos de L = {peor}")

# 3. Teorema 5, pasos 2 y 3: leyes aleatorias en una celda y peor medicion comun M.
g = np.random.default_rng(7)

def haar(d):
    q, r = np.linalg.qr(g.normal(size=(d, d)) + 1j * g.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))

def orbita(U, A, ts):
    w, V = np.linalg.eig(U)
    Vi = np.linalg.inv(V)
    f = np.exp(1j * np.outer(ts, np.angle(w)))
    return V @ (f[:, :, None] * (Vi @ A @ V) * f.conj()[:, None, :]) @ Vi

margen = math.inf
for _ in range(1500):
    m = int(g.integers(1, 3)); d = 2**m * int(g.integers(1, 4)); a = 2.0**-m
    P = np.kron(np.diag([1.0] + [0.0] * (2**m - 1)), np.eye(d // 2**m)).astype(complex)
    tipo = g.integers(3)
    Us = [np.eye(d)[g.permutation(d)].astype(complex) if tipo == 1 else haar(d) for _ in range(2)]
    if tipo == 2:
        W = haar(d); Us[1] = W @ Us[0] @ W.conj().T
    h = int(g.integers(1, 7)); ts = np.sort(g.choice(400, 2**h, replace=False))
    cur = [orbita(U, P, ts) for U in Us]; mejor = (math.inf,)
    for j in range(h):
        dif = np.sqrt(sum((abs(c[0::2] - c[1::2])**2).sum((1, 2)) / d for c in cur))
        mejor = min(mejor, (dif.min(), j, int(dif.argmin())))
        cur = [(c[0::2] + c[1::2]) / 2 for c in cur]
    delta, j, k = mejor
    assert delta <= 2 * math.sqrt(2 * a * (1 - a) / h) + 1e-9
    A, B = ts[2*k * 2**j:(2*k + 1) * 2**j], ts[(2*k + 1) * 2**j:(2*k + 2) * 2**j]
    dif = (B[None, :] - A[:, None]).ravel()
    G = orbita(Us[0], P, dif).mean(0) - orbita(Us[1], P, dif).mean(0)
    media = (a - abs(np.linalg.eigvalsh((G + G.conj().T) / 2)).sum() / d / 2) / (2 * a)
    margen = min(margen, media - (a / 2 - delta / (2 * math.sqrt(2) * a)))
assert margen > -1e-9
print("Teorema 5: 1500 casos aleatorios, desigualdad de bloques y eleccion diadica sin violaciones")
