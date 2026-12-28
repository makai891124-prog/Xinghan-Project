"""Local test of a chronological left action. No device or account required."""
import sys
from pathlib import Path
import numpy as np
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator,Statevector

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from action7 import decode, encode, cd, vector, short


def circuit(p):
    """D X(a) Z(b) D, multiplied by the common sign of the action."""
    c=QuantumCircuit(3)
    c.ccz(0,1,2)
    for i in range(3):
        if p>>(3+i)&1:
            c.z(i)
    for i in range(3):
        if p>>i&1:
            c.x(i)
    c.ccz(0,1,2)
    if p&64:
        c.global_phase=np.pi
    return c


def compare(p,q):
    """Apply controlled p, controlled inverse q, recombine the two paths."""
    c=QuantumCircuit(4)
    c.h(0)
    for t in (circuit(p),circuit(q).inverse()):
        c.append(t.to_gate().control(1),range(4))
    c.h(0)
    return Statevector.from_instruction(c).probabilities([0])


def verify():
    for p in range(128):
        M=Operator(circuit(p))
        expected=np.zeros((8,8))
        h=short(p)
        assert encode(h)==p
        for k in range(8):
            x=vector(k)
            for a in h:
                x=cd(vector(a),x)
            expected[:,k]=x
            assert x==vector(*decode(p,k))
        np.testing.assert_allclose(M.data,expected,atol=1e-11)
        assert M.equiv(Operator(circuit(p^64)))
    for p in (0,1,encode([4,2,1]),127):
        np.testing.assert_allclose(compare(p,p),[1,0],atol=1e-10)
        np.testing.assert_allclose(compare(p,p^64),[0,1],atol=1e-10)
    print('PASS 128 signed matrices, 1024 columns, 8 controlled comparisons')


if __name__=='__main__':
    verify()
