"""E2. Pistas en paralelo sobre un anillo. Python 3.9+, sin dependencias."""
from math import gcd
from random import Random


def candidatos(B):
    for n in range(5, B+1):
        for k in range(2, n-1):
            if gcd(n, k) == 1:
                yield n, k


def programa(B, k):
    # Cada entrada es (salto, banco de contadores, índice sumado).
    # Los dos últimos campos valen cero si no se consulta la etiqueta.
    return ([(1, 1, j) for j in range(1, B+1)] + [(-1, 0, 0)]*B
            + [(k, 0, 0)] + [(-1, 2, j) for j in range(1, B+1)]
            + [(1, 0, 0)]*B + [(-k, 0, 0)])


def respuesta(B, q, s, p, w):
    # Devuelve cero si la lectura no satisface las identidades necesarias.
    if not q or not p or (2*s) % (q*(q+1)):
        return 0
    n = 2*s//(q*(q+1))
    if not 5 <= n <= B or B//n != q:
        return 0
    z = w-n*p*(p-1)//2
    if z % p:
        return 0
    k = z//p
    if not 2 <= k < n-1 or gcd(n,k) != 1 or 1+(B-k)//n != p:
        return 0
    return (B+1)*n+k


def anchos(B):
    c = B.bit_length()
    s = (B*(B+1)//2).bit_length()
    r = ((B+1)**2-1).bit_length()
    return c, s, r


def trayectoria(B, k, etiquetas):
    # Seguimiento paso a paso del paquete del origen, sin fórmula de retornos.
    x = 0
    datos = [0]*4
    for salto, banco, j in programa(B,k):
        x = (x+salto) % len(etiquetas)
        if banco and etiquetas[x] == 0:
            datos[2*banco-2] += 1
            datos[2*banco-1] += j
    assert x == 0
    return datos


def directo(B, k, etiquetas):
    # Cálculo independiente por clases de residuos de cada celda marcada.
    n = len(etiquetas)
    datos = []
    for inicio, signo in [(0, 1), (k, -1)]:
        cuenta = suma = 0
        for x, etiqueta in enumerate(etiquetas):
            if etiqueta:
                continue
            j = ((x-inicio)*signo) % n or n
            veces = 1+(B-j)//n
            cuenta += veces
            suma += j*veces+n*veces*(veces-1)//2
        datos.extend((cuenta, suma))
    return datos


class Circuito:
    """Simula todas las celdas y fases, también los paquetes sin inicializar."""
    def __init__(self,B,k):
        self.B, self.k = B, k
        self.fases = programa(B,k)
        self.T = len(self.fases)
        self.c, self.s, self.r = anchos(B)
        self.p = 2*(self.c+self.s)+self.r
        self.mc = (1 << self.c)-1
        self.ms = (1 << self.s)-1

    def puerta(self, paquete, marca, fase, signo):
        _, banco, j = self.fases[fase]
        if banco and marca:
            b = (banco-1)*(self.c+self.s)
            q = (paquete >> b) & self.mc
            s = (paquete >> (b+self.c)) & self.ms
            paquete ^= (q ^ ((q+signo) & self.mc)) << b
            paquete ^= (s ^ ((s+signo*j) & self.ms)) << (b+self.c)
        if fase == self.T-1:
            assert not banco
            datos = []
            for b in (0, self.c+self.s):
                datos.extend(((paquete >> b) & self.mc,
                              (paquete >> (b+self.c)) & self.ms))
            paquete ^= respuesta(self.B,*datos) << (self.p-self.r)
        return paquete

    def paso(self, estado, etiqueta, inversa=False):
        # Estado organizado por fase y después por celda.
        n = len(etiqueta)
        nuevo = [None]*self.T
        for f,(salto,banco,_) in enumerate(self.fases):
            g = (f+1) % self.T
            d = salto % n
            fila = estado[g if inversa else f]
            if not inversa:
                fila = fila[-d:]+fila[:-d]
            if banco or f == self.T-1:
                fila = [self.puerta(v,e == 0,f,-1 if inversa else 1)
                        for v,e in zip(fila,etiqueta)]
            if inversa:
                fila = fila[d:]+fila[:d]
            nuevo[f if inversa else g] = fila
        return nuevo

    def ensayo(self, etiquetas, rng):
        red = [[rng.getrandbits(self.p) for _ in etiquetas] for _ in self.fases]
        red[0][0] = 0
        inicial = red
        reloj = 0
        for _ in range(self.T):
            red = self.paso(red,etiquetas)
            reloj = (reloj+1) % (1 << self.T.bit_length())
        assert reloj == self.T
        esperado = respuesta(self.B,*trayectoria(self.B,self.k,etiquetas))
        assert red[0][0] >> (self.p-self.r) == esperado
        for _ in range(self.T):
            red = self.paso(red,etiquetas,True)
            reloj = (reloj-1) % (1 << self.T.bit_length())
        assert red == inicial and reloj == 0
        assert self.paso(self.paso(red,etiquetas,True),etiquetas) == red


def main():
    B, m = 37, 16
    rng = Random(41272)
    total = 0
    for n,k in candidatos(B):
        marcas = [0]+[1]*(n-1)
        datos = trayectoria(B,k,marcas)
        assert datos == directo(B,k,marcas)
        assert divmod(respuesta(B,*datos),B+1) == (n,k)
        total += 1
    print('B=37. Pares reconstruidos sin colisiones:',total)
    for k in (2,6):
        circuito = Circuito(B,k)
        marcas = [0]+[rng.randrange(1,1 << m) for _ in range(B-1)]
        circuito.ensayo(marcas,rng)
        print('N=37, k=%d. Registro y respuesta:' % k, trayectoria(B,k,marcas),
              divmod(respuesta(B,*trayectoria(B,k,marcas)),B+1))
    print('Pasos, bits por paquete, bits preparados, bits por celda:',
          circuito.T,circuito.p,m+circuito.p+circuito.T.bit_length(),
          m+circuito.T*circuito.p+circuito.T.bit_length())
    from fractions import Fraction
    peor = 1-Fraction(2**m-1,2**m)**(B-1)
    assert peor <= Fraction(B-1,2**m)
    print('Error máximo exacto redondeado: %.10f' % float(peor))
    # Todas las configuraciones de etiqueta de un bit para tamaños pequeños.
    casos = fallos = falsos = 0
    for n,k in candidatos(10):
        for mask in range(1 << (n-1)):
            etiquetas = [0]+[(mask >> i)&1 for i in range(n-1)]
            datos = trayectoria(10,k,etiquetas)
            assert datos == directo(10,k,etiquetas)
            r = respuesta(10,*datos)
            assert (r == 11*n+k) == (etiquetas.count(0) == 1)
            if r != 11*n+k:
                assert etiquetas.count(0)>1
                fallos += 1
                falsos += int(r!=0)
            casos += 1
        circuito = Circuito(10,k)
        circuito.ensayo([0]*n,rng)
        circuito.ensayo([0]+[rng.getrandbits(1) for _ in range(n-1)],rng)
    print('B=10, etiqueta de un bit. Casos, fallos (incluido rechazo), respuestas falsas:',
          casos,fallos,falsos)
    # Dos mundos periódicos producen exactamente el mismo registro.
    a = trayectoria(10,3,[0,1,1,1,1]*2)
    b = trayectoria(10,3,[0,1,1,1,1])
    assert a == b and divmod(respuesta(10,*a),11)==(5,3)
    print('Colisión N=10 frente a N=5, k=3, B=10:',a)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O')
    main()
