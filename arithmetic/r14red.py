"""Finite checks for r14red.md. No GRH, asymptotic or local supply tests."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product

def exponents():
    x=Q(1); D=Q(1,3);Y=x-D
    assert x*Q(5,4)+D/2+Y*Q(5,4)==Q(9,4)
    assert Q(9,4)-D-2*Y==Q(7,12)<Q(2,3)
    assert x+Y+D==2
    assert 2*D+2*Y==2
    # Fourier tail n>X^4, j=10, square summed over n
    j=10
    assert 2*(D+(2+j)*Y+D*j)+4*(1-2*j)<-30
    for eps in [Q(1,10),Q(1,10**3),Q(1,10**6)]:
        tau=eps/101;k=tau/4
        assert 4*tau<Q(1,4)
        for a in [Q('.20'),Q('.24')]:
            for shift in [0,k]:
                b=Q('.5')+shift-a
                assert Q('.19') < a < b < Q('.31')
                assert 1-a-b > Q('.5')-tau
                assert a+b>=Q('.5')
    for a,u in product([Q('.19'),Q('.31')],[Q('.339'),Q('.343')]):
        v=1-a-u
        assert v>=Q('.347')>u>Q(1,3)
    s=Q('1.003')
    assert Q('1.2')**2>Q('1.03')
    assert Q('.35')<Q('.46') and s*s*Q('.47')<Q('.65')
    assert Q('.35')<Q('.75')*Q('.57')<Q('.80')*Q('.62')<Q('.65')
    assert Q('.35')<Q('.75')**3<Q('.80')**3<Q('.65')
    assert Q('.65')<Q(2,3) and Q('.35')>Q('1.03')/3

def dilation():
    # Rational Fourier coefficients. Check the exact divisor identity,
    # the centred Cauchy bound, and the zero coefficient separately.
    for start in range(1,18):
        D=range(start,2*start+1)
        v={n:Q((n*n+7*n+11)%31-15,33) for n in range(-80,81)}
        w=defaultdict(Q)
        for d in D:
            for n,t in v.items():
                w[n*d]+=t
        for k,c in w.items():
            choices=[d for d in D if k%d==0]
            assert c==sum(v.get(k//d,0) for d in choices)
            assert c*c<=len(choices)*sum(v.get(k//d,0)**2 for d in choices)
        assert w[0]==len(D)*v[0]
        mult=max(sum(k%d==0 for d in D) for k in w if k!=0)
        assert sum(c*c for k,c in w.items() if k)!=0
        assert sum(c*c for k,c in w.items() if k)<=mult*len(D)*sum(c*c for c in v.values())
    # Counting displaced rational centres modulo one, dropping exact coincidences
    for m in range(1,33):
        for q in range(1,33):
            for h in [1,3,8,17]:
                count=0
                for a,b in product(range(m),range(q)):
                    k=(a*q-b*m)%(m*q)
                    count+=0<min(k,m*q-k)<=h
                assert count<=2*h


def shifted():
    for m in [10,31,200,223]:
        for a in sorted(set([1,3,m//2,m-4])):
            b=2*m
            s=3*m+a
            c=m+1
            assert m+a-2>=a and m+a-2<=b and 2*c+(m+a-2)==s
            for i in range(a,b):
                low=s-i
                assert 2*a<=low<low+1<=2*b
                assert max(a,low-b)<=min(b,low+1-a)
                assert max(a,s-b-i)==max(a,low-b)
                assert min(b,s+2-a-i-1)==min(b,low+1-a)
            for j in range(a,b+1):
                assert max(a,s-b-j)<=c<=min(b,s+2-a-j)
            assert 3*m+1-b==m+a+1-a==c
            assert 8*b*(16*b*b+2)*Q(1,1000*b**3)<Q(1,3)
            for k in range(3):
                assert a-Q('.54')<s+k-Q('.03')-Q(6*m+1,2)
                assert s+k+Q('.03')-Q(6*m+1,2)<a+Q('1.54')
            for k in range(2):
                assert a-Q('.54')<m+a+k-Q('.02')+Q('.03')-Q(6*m+1,6)
                assert m+a+k+Q('.02')+Q('.08')-Q(6*m+1,6)<a+Q('1.54')
    for u in [Q('.01'),Q('.001'),Q('.0001')]:
        tau=u/100;c=tau/4;delta=tau/10
        assert Q(9,16)+c/2+2*tau<Q(9,16)+u
        assert Q(1,4)+2*c+6*tau<Q(9,16)+u
        assert Q(1,2)+4*tau<Q(1,2)+u
        assert 2*c<tau and delta<tau
    for triple in ['big','smallCheap','smallCostly']:
        one=Q(1,3)
        if triple=='big':
            singles=3*one;pair=Q(0)
        else:
            singles=2*one
            pair=-one if triple=='smallCheap' else 2*one-1
        assert 1+pair-singles==0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required.')
    exponents();dilation();shifted()
    print('r14red OK: support, 7/12, centred dilations, grid coincidences, frequency thresholds')

