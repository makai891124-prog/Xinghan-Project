"""Restricted two-qubit Pauli channel, no access to the test probabilities in fitting."""
import numpy as np
from gf4_channel import BASES, WORDS, PAULIS, CHI
PARITY=np.array([[(-1)**((i&j).bit_count()) for i in range(4)] for j in range(4)],float)
PAIRS=8
def simplex(z):
    # Closest probability vector in Euclidean norm, including for batches.
    sr=np.sort(z,axis=-1)[...,::-1]
    tau=(np.cumsum(sr,axis=-1)-1)/np.arange(1,z.shape[-1]+1)
    ids=(sr>tau).sum(axis=-1)-1
    return np.maximum(0,z-np.take_along_axis(tau,ids[...,None],axis=-1))
def matrix(data,b,n):
    return np.stack([data[f'{b}_{n}_{i}'] for i in range(4)],axis=-2)
def mode(data,b,n):
    return np.einsum('...ij,ai,aj->...a',matrix(data,b,n),PARITY[1:],PARITY[1:])/4
def fit(training):
    assert set(training)=={f"{b}_{n}_{i}" for i in range(4) for n in (0,3) for b in BASES}
    a,b=(np.concatenate([mode(training,u,n) for u in BASES],axis=-1) for n in (0,3))
    assert np.min(a)>.2,"Reference basis fidelity too low for SPAM normalization."
    # lambda(0)=1 on identity. Projection restores a completely positive trace preserving map.
    raw=np.concatenate([np.ones_like(a[...,:1]),b/a],axis=-1)@CHI/16.
    p=simplex(raw)
    vals=p@CHI
    assert np.max(abs(p.sum(axis=-1)-1))<1e-9 and np.min(p)>=0
    return p,vals,raw
def forecast(data):
    training={k:data[k] for k in [f"{b}_{n}_{i}" for i in range(4) for n in (0,3) for b in BASES]}
    p,vals,raw=fit(training)
    out={}
    for b in BASES:
        mode_ix=[0]+[PAULIS.index(k) for k in WORDS[b]]
        # Shift the measured n=0 histogram by the Pauli bit-flip distribution of 3 returns.
        flip=(vals[...,mode_ix]**3)@PARITY/4
        assert np.min(flip)>-1e-9
        for i in range(4):
            zero=training[f"{b}_0_{i}"]
            out[f"{b}_9_{i}"]=sum(flip[...,j,None]*zero[...,np.arange(4)^j] for j in range(4))
    for b in "XYZ":
        # No use of the n=4 and n=10 observations. The two measured single-bit
        # marginals as well as the parity are damped by their respective eigenvalues.
        for n in (4,10):
            ix=[0]+[PAULIS.index(k) for k in WORDS[b]]
            init=data[f"Bell_{b}_1"]
            out[f"Bell_{b}_{n}"]=((init@PARITY)*vals[...,ix]**((n-1)//3))@PARITY/4
    return out,p,vals,raw
def verify():
    from gf4_channel import SPECS,ideal
    data={s['name']:np.stack([ideal(s)]*PAIRS) for s in SPECS}
    out,p,vals,_=forecast(data)
    assert len(out)==26
    for k in out: np.testing.assert_allclose(out[k],data[k],atol=1e-13)
    np.testing.assert_allclose(vals,1)
    rnd=np.random.default_rng(1707)
    known=rnd.dirichlet([125]+[2]*15,size=PAIRS)
    lam=known@CHI
    for j,b in enumerate(BASES):
        idx=[0]+[PAULIS.index(k) for k in WORDS[b]]
        flips=lam[:,idx]@PARITY/4
        for i in range(4):data[f"{b}_3_{i}"]=flips[:,np.arange(4)^i]
    out,found,vals,_=forecast(data)
    np.testing.assert_allclose(known,found,atol=1e-12)
    for j,b in enumerate(BASES):
        idx=[0]+[PAULIS.index(k) for k in WORDS[b]]
        flips=(lam[:,idx]**3)@PARITY/4
        for i in range(4):np.testing.assert_allclose(out[f"{b}_9_{i}"],flips[:,np.arange(4)^i],atol=1e-12)
    print("PASS 26 held-outs under ideal return, training-only recovery of 8 synthetic Pauli channels")
if __name__=='__main__':verify()
