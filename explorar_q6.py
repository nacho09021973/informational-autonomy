"""Exploración variacional Q6. Dos desfasajes reales de un proyector de rango r."""
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm, expm_frechet

def ensayo(d,r,seed):
    n=d*r
    p=np.diag([1.]*r+[0.]*(n-r))
    rng=np.random.default_rng(seed)
    bases=[np.linalg.qr(rng.normal(size=(n,n)))[0] for _ in range(2)]
    def objetivo(x):
        k=x.reshape(2,n,n)
        h=k-k.transpose(0,2,1)
        u,v=[expm(a)@b for a,b in zip(h,bases)]
        def pin(w):
            return (w*np.diag(w.T@p@w))@w.T
        e,z=np.linalg.eigh(pin(u)-pin(v))
        m=z[:,e>0]@z[:,e>0].T
        grad=[]
        for a,b,w,s in zip(h,bases,[u,v],[-1,1]):
            g=2*s*((m@w)*np.diag(w.T@p@w)+(p@w)*np.diag(w.T@m@w))
            t=expm_frechet(a.T,g@b.T,compute_expm=False)
            grad.append(t-t.T)
        return r-e[e>0].sum(),np.array(grad).ravel()
    res=minimize(objetivo,np.zeros(2*n*n),jac=True,method='L-BFGS-B',options=dict(ftol=1e-14,maxiter=500))
    return res.fun
if __name__=='__main__':
    for d,r in [(2,2),(4,2),(4,3),(8,2)]:
        print(d,r,r/d,min(ensayo(d,r,i) for i in range(10)),flush=True)
