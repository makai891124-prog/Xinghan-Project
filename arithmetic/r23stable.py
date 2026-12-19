"""Finite calibration experiment, independent of the Goldbach CLI. Python 3 and NumPy."""
import os,math
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
import numpy as np
def main():
    rows=[]
    for p in range(7759,15518):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)):continue
        t=math.gcd(23276-p,440895)
        if t>1 and math.gcd(t,30)==1:
            rows.append([int(t%d==0) for d in (7,13,17,19,91,119,133)])
    X=np.array(rows,dtype=float)
    n=len(X)
    assert n==100
    Q=np.eye(n)-X@np.linalg.solve(X.T@X,X.T)
    assert abs(Q.sum()-2709/1585)<1e-11
    i,j=np.triu_indices(n)
    x=np.eye(n)[i]
    x[np.arange(len(j)),j]=1
    def data(T):
        d=np.diag(T)
        t=d[i]+d[j]+2*T[i,j]
        v=T.sum(axis=1)
        g=v[i]+v[j]
        t[i==j]=d
        g[i==j]=v
        return t,g-t,T.sum()-2*g+t
    def polar(t):
        d=t[i==j]
        z=np.zeros((n,n))
        z[i,j]=(t-d[i]-d[j])/2
        z=z+z.T
        np.fill_diagonal(z,d)
        return z
    t,b,r=data(Q)
    assert np.max(np.abs(polar(t)-Q))<1e-13
    rng=np.random.default_rng(23276)
    eps=1e-8
    print('P',n,'targets',len(i),'initial',float(Q.sum()),'epsilon',eps)
    for k in (1,2,3,math.ceil(4*math.sqrt(2*n)),16*n*n):
        for a in [0,36,189,1043,3333,len(i)-1]:
            # k copies of a row compressed to one row with weight sqrt(k)
            new=np.append(1-x[a],math.sqrt(k))
            mat=np.column_stack([np.vstack([X,np.zeros(X.shape[1])]),new])
            y=np.append(np.ones(n),math.sqrt(k))
            z=y-mat@np.linalg.lstsq(mat,y,rcond=None)[0]
            assert abs(z@z-(t[a]-b[a]**2/(k+r[a])))<1e-9
    def observe(values):
        return values+rng.uniform(-eps,eps,size=len(i))
    S=[observe(t-b*b/(k+r)) for k in (1,2,3)]
    den=2*S[1]-S[0]-S[2]
    naive=S[0]+(S[1]-S[0])*(S[2]-S[0])/den
    print('naive 3',float(np.linalg.norm(polar(naive)-Q)),'nonpositive denominators',int(sum(den<=0)))
    k=math.ceil(4*math.sqrt(2*n))
    s=observe(t-b*b/(k+r))
    u=observe(r-b*b/(k+t))
    T=np.zeros(len(i))
    R=np.zeros(len(i))
    lo=np.maximum(-n/2,-np.sqrt((x.sum(axis=1))*(n-x.sum(axis=1))))
    for it in range(72):
        B=np.clip((Q.sum()-T-R)/2,lo,-lo)
        T,R=np.clip(s+B*B/(k+R),0,n),np.clip(u+B*B/(k+T),0,n)
    err=np.linalg.norm(polar(T)-Q)
    print('paired',k,'frobenius',float(err),'bound',24/7*n*eps)
    assert err < 24/7*n*eps
    k=16*n*n
    signal=observe(t-b*b/(k+r))
    J=np.zeros((n,n))
    for it in range(55):
        _,b0,r0=data(J)
        H=polar(signal+b0*b0/(k+r0))
        w,V=np.linalg.eigh(H)
        J=(V*np.clip(w,0,1))@V.T
    err=np.linalg.norm(J-Q)
    print('one',k,'frobenius',float(err),'bound',2.5*n*eps)
    assert err < 2.5*n*eps
if __name__=='__main__':main()