"""Contraste de la reducción a (31) de Scott y de las trazas normalizadas."""
import numpy as np


def comprobar():
    rng = np.random.default_rng(69202)
    def unitary(d):
        return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    def tr(A):
        return np.trace(A).real/len(A)
    def cerca(A,B):
        assert np.linalg.norm(A-B) < 1e-11
    casos = 0
    for d in (2,3,4):
        I = np.eye(d)
        for n in (2,3,5):
            for _ in range(10):
                H = unitary(d)
                P = (H*rng.random(d))@H.conj().T
                a = tr(P)
                X = 0.
                for i,V in enumerate(unitary(n*d)[:,:d].reshape(n,d,d)):
                    M = V.conj().T@V
                    k = i+1
                    # Transposición seguida de amplificación y mezcla de conjugaciones.
                    # Con una sola conjugación, T no es completamente positivo.
                    us = [unitary(d*k) for _ in range(1+i%3)]
                    def T(B):
                        C = np.kron(B.T,np.eye(k))
                        return sum(U@C@U.conj().T for U in us)/len(us)
                    def adj(C):
                        Y = sum(U.conj().T@C@U for U in us)/len(us)
                        return Y.reshape(d,k,d,k).trace(axis1=1,axis2=3).T/k
                    F = T(P)
                    vals,W = np.linalg.eigh(F)
                    effects = [adj(np.outer(w,w.conj())) for w in W.T]
                    cerca(sum(effects),I)
                    for E,u in zip(effects,vals):
                        assert np.linalg.eigvalsh(E).min() > -1e-12
                        cerca(np.trace(E),1/k)
                        cerca(np.trace(P@E)/np.trace(E),u)
                    S = sum(E*np.trace(P@E)/np.trace(E) for E in effects)
                    cerca(S,adj(F))
                    x = tr(F@T(M))
                    cerca(x,tr(S@M))
                    z,w = tr(P@M),tr((I-P)@(I-M))
                    assert z*z <= x*(z+w)+1e-12
                    X += x
                    casos += 1
                assert a*a/(1+(n-2)*(1-a))-1e-12 <= X <= a*(n-a)/(1+(n-2)*a)+1e-12
    print(casos, "mapas. Adjunto, efectos de igual traza, operador de Scott y cotas OK.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O')
    comprobar()
