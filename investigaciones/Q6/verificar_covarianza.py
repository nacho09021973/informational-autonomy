"""Contrastes reproducibles del argumento por covarianza. NumPy y SymPy."""
import numpy as np
import sympy as sp


def exactos():
    u, m, w, b, a, n = sp.symbols("u m w b a n", real=True)
    s = b*(1-b)
    # Coincidencia del testigo cuadrático con el coste de la covarianza.
    left = u*m-2*s*(w+u*m)-b**2*m+b**2*(1-u)
    right = (1-b)**2*u*m+b**2*(1-u)*(1-m)-2*s*w
    assert sp.expand(left-right) == 0
    C = 1+(n-2)*(1-a)
    assert sp.factor(1-(1-a)**2/(1+(n-2)*a)-a*(n-a)/(1+(n-2)*a)) == 0
    assert sp.factor((2*a*b-C*b**2).subs(b,a/C)-a**2/C) == 0
    # Desfasajes en los ejes X y Z para una preparación sobre su bisectriz.
    X, Z, I = sp.Matrix([[0,1],[1,0]]), sp.diag(1,-1), sp.eye(2)
    P = (I+(X+Z)/sp.sqrt(2))/2
    assert sp.simplify(P*P-P) == sp.zeros(2)
    F, G = [(P+W*P*W)/2 for W in (X,Z)]
    assert F*G != G*F
    assert (F-G)**2 == I/4
    low = (1-1/sp.sqrt(2))/2
    for A in F,G:
        assert A.trace()==1 and sp.simplify(A.det()-low*(1-low))==0
    classical = sp.simplify(2*low/sp.sqrt(2))
    assert classical < sp.Rational(1,2)
    print("Identidades y cúbit exactos. Techo clásico con esos espectros:", classical)


def matrices():
    rng = np.random.default_rng(69201)
    def unitary(d):
        return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    def trace(A):
        return np.trace(A).real/len(A)
    count = 0
    for d in (2,4,8):
        I = np.eye(d)
        for n in (2,3,5):
            for trial in range(20):
                A = unitary(d)
                vals = (np.arange(d)<d//2).astype(float) if trial%2 else rng.random(d)
                P = (A*vals)@A.conj().T
                a = trace(P)
                v = unitary(n*d)[:,:d].reshape(n,d,d)
                effects = [W.conj().T@W for W in v]
                assert np.linalg.norm(sum(effects)-I)<1e-12
                total = 0.
                for M in effects:
                    U = unitary(d)
                    times = [np.linalg.matrix_power(U,t) for t in (1,3,7,10)]
                    def T(B):
                        return sum(V@B@V.conj().T for V in times)/len(times)
                    F, G = T(P), T(M)
                    x, y = trace(F@G), trace((I-F)@(I-G))
                    assert abs(trace(P@M)-x) <= np.sqrt(x*y)+1e-12
                    # Segunda vía: diferencias temporales sin usar T.
                    direct = 0.
                    for V in times:
                        for W in times:
                            R = W.conj().T@V
                            direct += trace(M@R@P@R.conj().T)
                    assert abs(x-direct/len(times)**2)<1e-12
                    total += x
                assert a*a/(1+(n-2)*(1-a))-1e-12 <= total
                assert total <= a*(n-a)/(1+(n-2)*a)+1e-12
                count += 1
    print(count, "familias complejas. Covarianza, diferencias temporales y dos cotas OK.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O")
    exactos()
    matrices()
