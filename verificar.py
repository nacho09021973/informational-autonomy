"""Reproducción de los controles finitos de informational-autonomy."""
from itertools import product
from math import comb, lcm
import numpy as np


def iniciales():
    resultados = []
    for k in range(7):
        total = bien = 0
        for s, a, b, c in product((-1, 1), repeat=4):
            for mask in product((-1, 1), repeat=6):
                if mask.count(-1) != k:
                    continue
                x = [v*m for v,m in zip((a,a*s,b,b*s,c,c*s), mask)]
                bien += s*sum(x[j]*x[j+1] for j in (0,2,4)) > 0
                total += 1
        resultados.append((bien,total))
    assert [r[0] for r in resultados] == [16,96,48,192,48,96,16]
    print('I-III. Recuperaciones y casos por peso', resultados)


def toom():
    for L,periodico in [(4,False),(3,True),(4,True)]:
        n = L**2
        x = np.arange(2**n,dtype=np.int64)
        pesos = np.array([int(i).bit_count() for i in x])
        mascara = 2**n-1
        columna = mascara//(2**L-1)
        pasos = np.zeros_like(x)
        for _ in range(2*L-1):
            pasos += x!=0
            e, u = (x & ~columna)>>1, x>>L
            if periodico:
                e |= (x & columna)<<(L-1)
                u |= (x<<(n-L)) & mascara
            x = (x&e)|(x&u)|(e&u)
        if not periodico:
            h = np.bincount(pasos).tolist()
            assert not x.any() and h == [1,523,4486,9548,14436,14850,12446,9246]
            print('IV-A. Histograma de tiempos',h)
        else:
            assert not x[pesos<L].any()
            # Aquí se informa de supervivencia al corte, no de todo el futuro.
            print('IV-B. L, primer peso no borrado, casos', L,
                  pesos[x!=0].min(), np.count_nonzero(x[pesos==L]))


def transporte():
    for L in range(3,9):
        bits = np.array(list(product((-1,1), repeat=L)))
        q,p = np.repeat(bits,len(bits),axis=0), np.tile(bits,(len(bits),1))
        s = q.prod(axis=1)
        v = p.copy()
        registro = np.zeros(len(p),dtype=int)
        espera = np.full(len(p),-1)
        for t in range(2*L):
            if t<L:
                registro = 2*registro+(v[:,0]>0)
            espera[(v[:,0]>0)&(espera==-1)] = t+1
            v = np.roll(v*q,1,axis=1)
            if t==L-1:
                assert np.array_equal(v,p*s[:,None])
                for signo in (-1,1):
                    assert (np.bincount(registro[s==signo])==2**(L-1)).all()
        assert np.array_equal(v,p)
        assert np.all(espera[s==-1]>0) and espera[s==-1].max()==L+1
        assert (espera==-1).sum()==2**(L-1)
        print('IV-C/D. L, historias, bloqueos + y -',L,len(p),
              ((espera==-1)&(s==1)).sum(),((espera==-1)&(s==-1)).sum())


def retorno():
    for L in (4,6,8):
        s = np.repeat(np.array(list(product((-1,1),repeat=L)),dtype=np.int8),4,axis=0)
        base = s[:,:,None,None]
        q = np.broadcast_to(base,(len(s),L,L,L)).copy()
        p = np.zeros_like(q)
        idx = np.arange(len(s))
        for j,k in product(range(0,L,2),repeat=2):
            q[idx,((idx%4)*(j+1)+k*k+j*k)%L,j,k] *= -1
        for t in range(2*L+3):
            errores = (q!=base).sum(axis=(1,2,3))
            assert np.all(errores==np.where((t>L)&(s.prod(axis=1)<0),0,L*L//4))
            d = (q!=np.roll(q,-1,2)) & (q!=np.roll(q,-1,3))
            nuevo = np.roll(q*np.where(np.roll(d,1,2),-1,p),1,1)
            q = np.where(d & (np.roll(p,-1,2)==1),-q,q)
            p = nuevo
        print('IV-E. L, simulaciones',L,len(s))


def simetria():
    x = np.array(list(product((0,1),repeat=9)),dtype=np.int16).reshape(-1,3,3)
    deriva = np.zeros((512,512),dtype=np.int16)
    cambios = np.zeros_like(deriva)
    for eje in (1,2):
        for paso in (-1,1):
            w = 1+2*(x if paso==-1 else np.roll(x,1,eje))
            flujo = (np.roll(x,paso,eje)-x)[:,None]*w[None]
            deriva += flujo.sum(axis=(2,3),dtype=np.int16)
            cambios += abs(flujo).sum(axis=(2,3),dtype=np.int16)
    assert not deriva.any() and (cambios==0).sum()==1024
    adm = [f for f in range(256) if all((f>>u ^ f>>(u^(1<<j)))&1
           for u in range(8) for j in range(3))]
    assert len(adm)==2
    print('IV-F/V. Pares, absorbentes, tablas booleanas admisibles',deriva.size,
          (cambios==0).sum(),adm)
    for L in (101,1001,10001,1000001):
        cotas = []
        for t in range(4):
            m=(2*t+1)**2
            e=sum(comb(m,j)*.1**j*.9**(m-j) for j in range(m//2+1,m+1))
            cotas.append(round((1+(1-2*e)**L)/2,10))
        print('V-B. L, cotas para T de 0 a 3',L,cotas)


def record(w):
    alto = bajo = h = 0
    eventos = []
    for i,x in enumerate(w,1):
        h += int(x)
        if h>alto or h<bajo:
            eventos.append((i,int(x)))
        alto,bajo = max(alto,h), min(bajo,h)
    return eventos


def particulas(x,n,frente):
    B,L,_ = x.shape
    mov = np.stack([x==1,x==-1])
    trampa = ~mov
    if frente:
        v = np.zeros((2,B,L),bool)
        pared = v.copy()
        marca = np.zeros((B,L),bool)
        marca[:,0]=True
        h = np.ones((B,L),int)
        salida = np.ones(B,int)
    else:
        h = np.zeros_like(x)
        c = np.zeros(mov.shape,int)
        d = c.copy()
        salida = h.copy()
    for _ in range(n*2 if frente else n):
        mov = np.roll(mov,-1,axis=3)
        observado = mov[:,:,:,0] if frente else mov
        h = np.where(observado[0],1,np.where(observado[1],-1,h))
        mov,trampa = mov&~trampa,trampa&~mov
        if frente:
            v = np.roll(v,-1,axis=2)
            salida = np.where(v[0,:,0],1,np.where(v[1,:,0],-1,salida))
            v[:,:,0] = False
            v,pared = v&~pared,pared&~v
            marca = np.roll(marca,1,axis=1)
            w = np.stack([h==1,h==-1])
            v |= marca&w
            pared |= marca&~w
        else:
            u = d<np.stack([h,-h])
            c += u
            d += u.astype(int)-np.roll(u.astype(int),-1,axis=2)
            assert d.min()>=-2 and d.max()<=1
            assert np.array_equal(d,c-np.roll(c,-1,axis=2))
            salida = np.where(u[0]^u[1],np.where(u[0],1,-1),salida)
    return salida if frente else (c,salida)


def estimadores():
    for n in range(1,15):
        for w in product((-1,1),repeat=n):
            eventos = []
            for s in (-1,1):
                trampas = 0
                for j,x in enumerate(w,1):
                    if x!=s:
                        trampas += 1
                    elif trampas:
                        trampas -= 1
                    else:
                        eventos.append((j,s))
            assert sorted(eventos)==record(w)
    print('V-C. Palabras horizontales',2**15-2)
    for n in (4,5,8,12,16,24,32):
        B,L = (1024 if n==4 else 500),2*n+1
        x = np.random.default_rng(42).choice([-1,1],(B,L,L))
        if n==4:
            i,j = np.tril_indices(n)
            x[:,i+1,j+1] = list(product((-1,1),repeat=10))
        a = particulas(x,n,True)
        b = [record([record(z[j,1:j+1])[-1][1] for j in range(1,n+1)])[-1][1] for z in x]
        assert np.array_equal(a,b)
        print('V-C. Profundidad, casos',n,B)
    rng = np.random.default_rng(42)
    for t in (8,16,32,64):
        x = rng.choice([-1,1],(32,2*t+1,2*t+1),p=[.3,.7])
        c,salida = particulas(x,t,False)
        print('V-D. T, posiciones, fallos con empate adverso y última emisión',
              t,x.size,(c[0]<=c[1]).sum(),(salida!=1).sum())


def regla184():
    # Cada fila del lote contiene el cono 1-T,...,T. El par observado es 0,1.
    tabla = np.array([(184 >> i) & 1 for i in range(8)], dtype=np.int8)

    def emisiones(x):
        memoria = np.full(len(x), -1, dtype=np.int8)  # aún sin escritura
        while x.shape[1]:
            j = x.shape[1] // 2
            a, b = x[:, j-1], x[:, j]
            memoria = np.where(a == b, a, memoria)
            yield memoria
            x = tabla[4*x[:, :-2] + 2*x[:, 1:-1] + x[:, 2:]]

    total = constantes = cambios = 0
    for t in range(1, 10):
        for inicio in range(0, 4**t, 16384):
            ids = np.arange(inicio, min(inicio+16384, 4**t))
            x = ((ids[:, None] >> np.arange(2*t)) & 1).astype(np.int8)
            pasos = 2*x - 1
            izq = pasos[:, t-1::-1].cumsum(1)
            der = pasos[:, t:].cumsum(1)
            L = np.maximum(0, -izq.min(1))
            R = np.maximum(0, der.max(1))
            signo = pasos[:, t, None]
            fijo = ((izq*signo >= 0) & (der*signo >= 0)).all(1)
            for y in emisiones(x):
                assert np.array_equal(y[fijo], x[fijo, t])
            # Una decisión forzada debe haberse escrito incluso con memoria inicial adversa.
            assert (y[R > L] == 1).all() and (y[L > R] == 0).all()
            total += len(x)
            constantes += np.count_nonzero(fijo)
        assert constantes == 2*sum(comb(j, j//2)**2 for j in range(1, t+1))

    for t in range(4, 101):
        a = np.arange(3, t)
        pos = np.arange(1-t, t+1)
        x = ((pos >= 0) & (pos < a[:, None]-1)).astype(np.int8)
        for u, y in enumerate(emisiones(x), 1):
            assert np.array_equal(y, (u <= a).astype(np.int8))
        cambios += len(a)
    assert (total, constantes, cambios) == (349524, 45102, 4753)
    print('V-D/G. Regla 184, conos, historias constantes y cambios', total, constantes, cambios)


def historias():
    def caso(T,m,a,alternativo):
        n = T+m-1
        x = np.ones((n,T),int)
        h = n if alternativo else m+T-a-1
        x[:h,1:a:2] = -1
        x[:h,a:] = -1
        s = x.cumsum(1)
        top = np.maximum.accumulate(np.maximum(s,0),1)
        low = np.minimum.accumulate(np.minimum(s,0),1)
        flag = np.where(np.diff(top,axis=1,prepend=0)>0,1,
                        np.where(np.diff(low,axis=1,prepend=0)<0,-1,0))
        f,d = np.zeros(n,int),np.zeros((2,n),int)
        for t in range(T):
            f = np.where(flag[:,t]!=0,flag[:,t],f)
            u = d<np.stack((f,-f))
            assert (u[0,:m]==(t<a)).all() and (u[1,:m]==(t>=a)).all()
            d += u.astype(int)-np.roll(u.astype(int),-1,axis=1)
    total = 0
    for T in range(4,27):
        for n in range(2,T,2):
            for a in range(n,T,2):
                caso(T,1,n,True)
                caso(T,1,a,False)
                total += 2
    print('V-E. Historias individuales, con repeticiones',total)
    total = 0
    for T in range(4,41):
        for m,a,b in product((1,2,3,5,9),range(2,T,2),(False,True)):
            caso(T,m,a,b)
            total += 1
    print('V-F. Historias de grupos, con repeticiones',total)


def contador(w):
    b = c = 0
    for entrada in w:
        b,c = b^(c|entrada),(b&(c|entrada))<<1
    return b,c


def automatas():
    for n in range(1,17):
        for w in product((0,1),repeat=n):
            assert sum(contador(w))==sum(w)
            assert contador(w+(0,)*n.bit_length())==(sum(w),0)
    print('V-F. Palabras para el contador',2**17-2)
    for K in range(1,5):
        n = K+K%2
        inicio = 2*K*K+2*K+1
        def orbita(f,x):
            estados = [x]
            for _ in range(inicio+100):
                estados.append(f[estados[-1]])
            p = next(i for i in range(1,K+1) if estados[K+i]==estados[K])
            return estados,p
        pares = 0
        for A,B in product(product(range(K),repeat=K),repeat=2):
            u,p = orbita(A,0)
            v,q = orbita(B,u[n])
            P = 2*lcm(p,q)
            for T in [n+K,n+K+1,51,100,*range(inicio,inicio+24)]:
                k = K+(T-n-K)%P
                assert (T-k)%2==0 and u[T-k]==u[n] and v[k]==v[T-n]
                if inicio<=T<inicio+24:
                    assert T-k>n
            pares += 1
        print('V-E/G. Estados, pares, serie corta, serie ampliada',K,pares,4*pares,24*pares)


def registros_cuanticos():
    from functools import reduce

    I = np.eye(2)
    X, Z = I[::-1], np.diag([1, -1])

    def par(op, i, j):
        return reduce(np.kron, [op if k in (i, j) else I for k in range(4)])

    filas = [par(X, 0, 1), par(X, 2, 3)]
    columnas = [par(Z, 0, 2), par(Z, 1, 3)]
    H = par(Z, 0, 1) + 2*par(Z, 2, 3) + 3*par(X, 0, 2) + 5*par(X, 1, 3)
    V = np.zeros((16, 2))
    V[[0, 3, 12, 15]] = np.array([[1, 1], [1, -1], [1, -1], [1, 1]]) / 2
    assert np.array_equal(V.T @ V, I)
    for op, logico in zip(filas + columnas, [Z, Z, X, X]):
        assert np.array_equal(op @ V, V @ logico)
        assert np.array_equal(H @ op, op @ H)
    for r, c in product(filas, columnas):
        assert np.array_equal(r @ c, -c @ r)
    assert np.any(H @ V != V @ (V.T @ H @ V))

    def paso(estado, atras=False):
        a, b, m, n, carga, x = estado
        x -= int(atras)
        if carga != 2:  # 2 representa vacío
            if x == 0:
                carga ^= a
            if x == 1:
                m ^= carga
            if x == 2:
                n ^= carga
        return a, b, m, n, carga, x + int(not atras)

    casos = 0
    for s in product(range(2), range(2), range(2), range(2), range(3), range(-1, 5)):
        assert paso(paso(s), True) == paso(paso(s, True)) == s
        casos += 1
    for a, b in product(range(2), repeat=2):
        s = (a, b, 0, 0, 0, 0)
        for t in range(1, 101):
            s = paso(s)
            if t >= 3:
                assert s == (a, b, a, a, a, t)
    print('Q1-Q2. Cuatro registros conservados. Casos de inversión del portador', casos)


def identificabilidad_cuantica():
    def proy(v):
        return np.outer(v, v.conj())

    def igual(a, b):
        np.testing.assert_allclose(a, b, atol=1e-13, rtol=0)

    I = np.eye(4)
    entrada = proy(I[0] + I[1]) / 2
    lectura = proy(np.array([1, 1, -1, -1])) / 4
    salidas = []
    for z, prob in [(1, 0.5), (1j, 0.25)]:
        M = np.array([[1, 1, 1, 1], [1, z, -1, -z],
                      [1, -1, 1, -1], [1, -z, -1, z]], dtype=complex)
        U = M / 2
        igual(U.conj().T @ U, I)
        igual(abs(U)**2, np.ones((4, 4)) / 4)
        invariantes = {M[i,j]*M[k,l]*(M[i,l]*M[k,j]).conjugate()
                       for i,j,k,l in product(range(4), repeat=4)}
        assert invariantes == ({1, -1} if z == 1 else {1, -1, 1j, -1j})
        P = [proy(v) for v in I]
        Q = [proy(v) for v in U.T]
        assert np.linalg.matrix_rank(np.array(P + Q).reshape(8, 16)) == 7
        assert np.linalg.matrix_rank(np.array([p @ q for p in P for q in Q]).reshape(16, 16)) == 16
        igual(np.trace(Q[1] @ entrada), prob)

        W = U @ np.diag([1, 1j, -1, -1j]) @ U.conj().T
        igual(np.linalg.matrix_power(W, 4), I)
        potencias = [np.linalg.matrix_power(W, k) for k in range(4)]

        def canal(rho):
            return sum(w @ rho @ w.conj().T for w in potencias) / 4

        for i, j in product(range(4), repeat=2):
            E = np.outer(I[i], I[j])
            igual(canal(E), sum(q @ E @ q for q in Q))
            igual(canal(canal(E)), canal(E))
        for p in P:
            igual(canal(p), I / 4)
        salida = canal(entrada)
        igual(np.trace(lectura @ salida), prob)
        salidas.append(salida)
    espectro = np.linalg.eigvalsh(salidas[0] - salidas[1])
    igual(espectro, [-0.25, 0, 0, 0.25])
    igual(0.5 - sum(abs(espectro)) / 4, 3/8)
    print('Q3-Q4. Rangos 7 y 16. Error óptimo en el registro, base 1/2, superposición 3/8')


def cota_cuantica():
    """Q5. Desigualdad finita para todos los efectos y saturación de VI-C."""
    rng = np.random.default_rng(591)
    for d in (2, 4, 8):
        v = rng.normal(size=d) + 1j*rng.normal(size=d)
        v /= np.linalg.norm(v)
        P = np.outer(v, v.conj())
        # Entorno de dimensión 2. El promedio adjunto da todos los efectos a la vez.
        for n in (1, 2, 7):
            Z = rng.normal(size=(2*d, 2*d)) + 1j*rng.normal(size=(2*d, 2*d))
            U, _ = np.linalg.qr(Z)
            powers = [np.linalg.matrix_power(U, k*k) for k in range(n)]
            A = sum(V @ np.kron(P, np.eye(2)) @ V.conj().T for V in powers)/n
            R = sum(V.conj().T @ A @ V for V in powers)/n
            rho = R.reshape(d, 2, d, 2).trace(axis1=1, axis2=3)/2
            assert abs(np.trace(rho)-1) < 1e-13
            assert np.linalg.eigvalsh(rho-P/d).min() >= -1e-13

    for m in range(1, 5):
        d = 2**m
        for t in range(1, 7):
            counts = np.zeros(d, dtype=int)
            for x in product((0, 1), repeat=m+t-1):
                y = [0]*m
                for step in range(t):
                    for i in range(m):
                        y[i] ^= x[t-1-step+i]
                counts[sum(bit << i for i, bit in enumerate(y))] += 1
            assert np.all(counts == 2**(t-1))
            assert counts[0]/(2*counts.sum()) == 1/(2*d)
    # Circuito lineal sobre F_2. Cada fila es una entrada de la base canónica.
    for L in range(1, 9):
        basis = np.eye(3*L, dtype=np.uint8).reshape(3*L, 3, L)
        for law in (0, 1):
            state = basis.copy()
            x, y, z = state.transpose(1, 0, 2)
            for step in range(2*L):
                x[:], z[:] = z.copy(), x.copy()
                for i in range(L):
                    j = (i+1) % L
                    z[:, i], x[:, j] = x[:, j].copy(), z[:, i].copy()
                if law:
                    y ^= x
                if step == 0:
                    assert np.array_equal(x, np.roll(basis[:, 0], 1, axis=1))
                    assert np.array_equal(z, np.roll(basis[:, 2], -1, axis=1))
                    assert np.array_equal(y, basis[:, 1] ^ (law*x))
            assert np.array_equal(state, basis)
    print('Q5. Circuito y retorno a 2L pasos para ambas leyes en anillos de L=1 a 8.')
    print('Q5. 9 controles matriciales y 24 enumeraciones de VI-C.')


def lectura_ampliada():
    """Q6. Proyecciones complejas, desfasajes y lectura de ambas pistas."""
    rng = np.random.default_rng(692)
    for n, r in [(4, 2), (8, 2), (12, 3), (16, 2), (6, 5)]:
        a = r/n
        identity = np.eye(n)
        P = np.diag([1.]*r + [0.]*(n-r))
        def K(M):
            return a*(1-a)*(P@M+M@P) + a*a*(M-identity+P)
        for _ in range(12):
            states = []
            for law in range(2):
                U, _ = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
                vals = np.diag(U.conj().T@P@U).real
                states.append((U*vals)@U.conj().T)
            eig, vec = np.linalg.eigh(states[1]-states[0])
            W = vec[:, eig > 0]
            M = W@W.conj().T
            for B, F in zip((M, identity-M), states):
                for u in (0., a, 1., rng.random()):
                    D = a*a*(1-u)+(1-a)**2*u
                    H = u*B+a*a*(1-u)/D*(P-u*identity)-K(B)
                    X = D*B-a*(1-a)*P+a*(u-a)*identity
                    assert np.linalg.norm(H-X@X/D) < 1e-13
                vals, U = np.linalg.eigh(F)
                h = a*a*(1-vals)/(a*a+(1-2*a)*vals)
                assert abs(np.trace((P-F)@((U*h)@U.conj().T))) < 1e-13
                assert np.trace(B@F-K(B)).real >= -1e-13
            assert np.linalg.norm(K(M)+K(identity-M)-2*a*P+a*a*identity) < 1e-13
            assert .5-np.abs(eig).sum()/(4*r) >= a/2-1e-13

    # x contiene los controles iniciales desde 1-t hasta m-1.
    # Se observan x_1(t),...,x_m(t) y los m objetivos en ambas leyes.
    for m in range(1, 5):
        d = 2**m
        for t in range(1, 7):
            counts = np.zeros((2, d, d), dtype=int)
            for x in product((0, 1), repeat=m+t-1):
                visible = sum(x[i] << i for i in range(m))
                y = sum((sum(x[i:i+t]) % 2) << i for i in range(m))
                counts[0, visible, 0] += 1
                counts[1, visible, y] += 1
            assert np.minimum(*counts).sum()/(2*counts[0].sum()) == 1/(2*d)
    print('Q6. 60 pares de desfasajes complejos y 24 lecturas ampliadas con controles visibles.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O para conservar las aserciones')
    for prueba in (iniciales,toom,transporte,retorno,simetria,estimadores,regla184,historias,automatas,
                   registros_cuanticos,identificabilidad_cuantica,cota_cuantica,lectura_ampliada):
        prueba()
    print('OK. Controles finitos completados.')
