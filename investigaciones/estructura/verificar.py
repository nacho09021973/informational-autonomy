"""Contrastes finitos de E1. Sólo biblioteca estándar de Python >= 3.9."""
from math import gcd
from random import Random


def pasos(n, k):
    return (1, -1, k, -k)


def bola(n, k, r):
    vistos = {0}
    for _ in range(r):
        vistos |= {(i+s) % n for i in vistos for s in pasos(n, k)}
    return vistos


def comprobar_puerto(n, k, h):
    # Cambio de cables, no de celdas. Intertwining sobre cada factor.
    for s, t in zip(pasos(n, k), pasos(n, h)):
        f = [(i*t*pow(s, -1, n)) % n for i in range(n)]
        assert f[0] == 0 and sorted(f) == list(range(n))
        assert all(f[(i+s) % n] == (f[i]+t) % n for i in range(n))
        assert len({(s*i) % n for i in range(n)}) == n


def rotar(x, bits, inversa=False):
    if inversa:
        return (x >> 1) | ((x & 1) << (bits-1))
    return ((x << 1) & ((1 << bits)-1)) | (x >> (bits-1))


def descifrar(ida, vuelta, T):
    # El primer 1 insertado en la cinta es el de mayor índice al leer.
    p, q = (T+1-x.bit_length() for x in (ida, vuelta))
    if p % 2 or q % 2 or not (2 <= q < p <= T):
        return 0
    n, r = p//2, q//2
    if gcd(n, r) != 1:
        return 0
    return n*(T//2+1)+pow(r, -1, n)


# Celda = [A+, A-, B+, B-, lanzador, cinta A+, cinta B-, reloj, respuesta].
# Se usa reflexión B- para el salto k y A+ para el periodo.
def paso(red, k, T, inversa=False):
    n = len(red)
    y = [fila.copy() for fila in red]

    def mover(signo):
        prev = [fila.copy() for fila in y]
        for j, fila in enumerate(y):
            for i, s in enumerate(pasos(n, k)):
                fila[i] = prev[(j-signo*s) % n][i]
            if signo == 1:
                fila[4] = rotar((prev[j][4] & ~1) | (prev[j-1][4] & 1), T+1)
            else:
                fila[4] = (rotar(prev[j][4], T+1, True) & ~1) | ((prev[(j+1) % n][4] >> 1) & 1)

    def espejo():
        for fila in y:
            if fila[4] >> 1:
                fila[0], fila[1] = fila[1], fila[0]
                fila[2], fila[3] = fila[3], fila[2]

    def registrar():
        for f in y:
            for pista, cinta in [(0, 5), (3, 6)]:
                if inversa:
                    f[cinta] = rotar(f[cinta] ^ f[pista], T, True)
                else:
                    f[cinta] = rotar(f[cinta], T) ^ f[pista]
            f[7] = (f[7]+(-1 if inversa else 1)) % (T+1)

    def responder():
        for f in y:
            if f[7] == T:
                f[8] ^= descifrar(f[5], f[6], T)

    if inversa:
        responder()
        registrar()
        espejo()
        mover(-1)
    else:
        mover(1)
        espejo()
        registrar()
        responder()
    return y


def ensayo(n, k, cota, rng):
    T = 2*cota
    red = [[0]*9 for _ in range(n)]
    red[0][0] = red[0][2] = red[0][4] = 1
    inicial = [f.copy() for f in red]
    for _ in range(T):
        red = paso(red, k, T)
    _, _, _, _, _, ida, vuelta, reloj, respuesta = red[0]
    assert reloj == T
    assert T+1-ida.bit_length() == 2*n
    assert T+1-vuelta.bit_length() == 2*pow(k, -1, n)
    assert divmod(respuesta, cota+1) == (n, k)
    for _ in range(T):
        red = paso(red, k, T, True)
    assert red == inicial
    # Inversión fuera del sector de una sola señal.
    for f in red:
        f[:] = [rng.getrandbits(1) for _ in range(4)] + [
            rng.getrandbits(T+1), rng.getrandbits(T), rng.getrandbits(T),
            rng.randrange(T+1), rng.getrandbits(((cota+1)**2).bit_length())]
    assert paso(paso(red, k, T), k, T, True) == red
    assert paso(paso(red, k, T, True), k, T) == red


def main():
    cota = 37
    rng = Random(41271)
    pares = casos = 0
    for n in range(5, cota+1):
        saltos = [k for k in range(2, n-1) if gcd(n, k) == 1]
        for k in saltos:
            for h in saltos:
                if h > k:
                    comprobar_puerto(n, k, h)
                    pares += 1
            ensayo(n, k, cota, rng)
            casos += 1
    print('Pares de saltos distintos con conjugación que fija el puerto:', pares)
    print('Reconstrucciones e inversiones correctas para 5 <= N <= 37:', casos)
    for k in [2, 6]:
        tam = [len(bola(37, k, r)) for r in range(4)]
        vecinos = bola(37, k, 1)-{0}
        tri = sum((x-y) % 37 in vecinos for x in vecinos for y in vecinos)//2
        assert (tam, tri) == (([1,5,9,13],3) if k == 2 else ([1,5,13,25],0))
        # Caminos del grafo de un paso frente al transporte sin relés.
        capa = {0}
        for _ in range(3):
            capa = {(x+s) % 37 for x in capa for s in pasos(37,k)}
        assert len(capa) == (13 if k == 2 else 16)
        assert len({3*s % 37 for s in pasos(37,k)}) == 4
        print('N=37, k=%d. Bolas:' % k, tam, 'triángulos en origen:', tri,
              'destinos por caminos de longitud 3:', len(capa),
              'primeras llegadas A+ y B-:', 74, 2*pow(k,-1,37))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O')
    main()
