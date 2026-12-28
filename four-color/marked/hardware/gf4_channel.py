"""GF(4) return experiment. All circuits are native on an IBM CZ device.
Bit i in an integer is logical qubit i. A Pauli word prints qubit 0 first.
Offline circuit construction and ideal checks only. No submission code.
"""
from __future__ import annotations
import math, random
import numpy as np
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator, Statevector, Pauli

BASES = ("Z","X","Y","Bp","Bm")
WORDS = {"Z": ("ZI","IZ","ZZ"), "X":("XI","IX","XX"),
         "Y":("YI","IY","YY"), "Bp":("XY","ZX","YZ"), "Bm":("XZ","ZY","YX")}
PAULIS = ["II"] + [w for b in BASES for w in WORDS[b]]
assert len(set(PAULIS))==16
CHI = np.array([[(-1)**sum(x!=y and "I" not in (x,y) for x,y in zip(p,q))
                 for q in PAULIS] for p in PAULIS],dtype=float)
assert np.array_equal(CHI@CHI,16*np.eye(16))
SHOTS = 320
SEED = 462812
def make_specs():
    spec = [dict(name=f"{basis}_{n}_{b}",kind="process",basis=basis,n=n,b=b)
            for basis in BASES for n in [0,3,9] for b in range(4)]
    spec += [dict(name=f"M_{b}",kind="M",n=1,b=b) for b in range(4)]
    spec += [dict(name=f"Bell_{basis}_{n}",kind="Bell",basis=basis,n=n,b=0)
             for basis in ["X","Y","Z"] for n in [1,4,10]]
    spec += [dict(name=f"{t}_{n}",kind=t,n=n,b=0) for t in ["before","after"] for n in [1,7]]
    random.Random(SEED).shuffle(spec)
    return spec
SPECS=make_specs()
assert len(SPECS)==77 and len({s['name'] for s in SPECS})==77

def step(x):
    a,b=x&1,x>>1
    return b | ((a^b)<<1)

def native(spec, width=2, pairs=((0,1),),measure=True):
    """Interleave pairs by gate, using only RZ, SX, CZ, X, barriers and measurement."""
    pairs=list(map(tuple,pairs))
    wires=[i for pair in pairs for i in pair]
    assert len(set(wires))==len(wires) and min(wires)>=0 and max(wires)<width
    c=QuantumCircuit(width,2*len(pairs),name=spec["name"])
    def layer():
        c.barrier(*wires)
    def one(g,i,*angles):
        for pair in pairs:
            getattr(c,g)(*angles,pair[i])
    def h(i):
        one("rz",i,math.pi/2)
        one("sx",i)
        one("rz",i,math.pi/2)
    def s(i,inv=False):
        one("rz",i,(-1 if inv else 1)*math.pi/2)
    def cx(i,j):
        h(j)
        for pair in pairs:
            c.cz(pair[i],pair[j])
        h(j)
    def change(basis,undo=False):
        if basis=="Z": return
        if basis in ("X","Y"):
            for i in (0,1):
                if basis=="Y" and undo: s(i,True)
                h(i)
                if basis=="Y" and not undo: s(i)
            return
        if not undo:
            h(0)
            cx(0,1)
        if (basis=="Bp") ^ undo:
            s(1)
            h(1)
        else:
            h(1)
            s(1,True)
        if undo:
            cx(0,1)
            h(0)
    for i in (0,1):
        if spec['b'] & (1<<i): one("x",i)
    if spec["kind"]=="process": change(spec["basis"])
    if spec["kind"]=="Bell": h(1)
    layer()
    for _ in range(spec["n"]):
        if spec["kind"]=="before": one("x",0)
        cx(0,1)
        cx(1,0)
        if spec["kind"]=="after": one("x",1)
        layer()
    if spec["kind"] in ("process","Bell"): change(spec['basis'],True)
    if measure:
        layer()
        for k,i in enumerate(wires): c.measure(i,k)
    return c

def ideal(s):
    if s['kind']=='Bell':
        return np.array([0,.5,.5,0]) if s['basis']=='Y' else np.array([.5,0,0,.5])
    i=s['b']
    for _ in range(s['n']):
        if s['kind']=='before': i^=1
        i=step(i)
        if s['kind']=='after': i^=2
    return np.eye(4)[i]

def audit():
    for s in SPECS:
        p=Statevector.from_instruction(native(s,measure=False)).probabilities()
        np.testing.assert_allclose(p,ideal(s),atol=1e-11)
        if s["kind"]=="process" and s["b"]==0 and s["n"]==0:
            c=native(s,measure=False)
            prep=QuantumCircuit(2)
            for op in c.data:
                if op.operation.name=="barrier":break
                prep.append(op.operation,[c.find_bit(q).index for q in op.qubits])
            U=Operator(prep).data
            for mask,word in enumerate(WORDS[s["basis"]],1):
                diag=np.diag([(-1)**((mask&i).bit_count()) for i in range(4)])
                observed=U@diag@U.conj().T
                target=Pauli(word[::-1]).to_matrix()
                assert min(np.linalg.norm(observed-a*target) for a in [-1,1])<1e-10
    for i in range(4):
        assert step(step(step(i)))==i
        for j in range(4): assert step(i^j)==(step(i)^step(j))
    for n in (1,7):
        left,right=[Operator(native(next(s for s in SPECS if s["name"]==f"{t}_{n}"),
                                   measure=False)) for t in ("before","after")]
        assert left.equiv(right)
    print("PASS 77 analytic outcomes, 15 Pauli labels, all addition pairs, affine unitary equivalence")
if __name__=="__main__":audit()
