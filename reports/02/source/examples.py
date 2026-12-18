"""Small, reproducible checks for Sections 03, 10, 14-16. Standard Python 3."""
from itertools import combinations, product
from collections import Counter

def groups(n):
    for j in range(n+1):
        yield from combinations(range(n), j)

def joint(bag, columns):
    return Counter(tuple(row[i] for i in columns) for row in bag)

def cheapest(left, right, cost=len):
    """Each record is a binary tuple. Each tuple position is a permitted test."""
    if not left or len(left) != len(right):
        raise ValueError("Expected equal positive table sizes")
    n=len(left[0])
    if any(len(x)!=n or not set(x)<={0,1} for x in left+right):
        raise ValueError("Expected rectangular binary tables")
    best=(float("inf"), ())
    for cols in groups(n):
        g=sum(all(x[i] for i in cols) for x in left)-sum(all(x[i] for i in cols) for x in right)
        if g and cost(cols)<best[0]: best=(cost(cols),cols)
    return best

def parity(n, bit):
    return [x for x in product(range(2),repeat=n) if sum(x)%2==bit]

def price(cuts, S):
    return sum(w for q,w in cuts if len({q[i] for i in S})==2)

def rectangle(n,t):
    assert 0<=t<=n
    return list(zip([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
                     (1,1,0,0),(1,0,0,1),(1,0,1,0)],[t]*4+[3*n-t,2*n-t,n-t]))

def experiment():
    left,right=parity(4,0),parity(4,1)
    assert cheapest(left,right)==(4,(0,1,2,3))
    assert all(joint(left,s)==joint(right,s) for s in groups(4) if len(s)<4)
    print("Annulus (four local questions), columns numbered from 0:",cheapest(left,right))
    for row in left+right:
        h=[1+b for b in row]
        assert all(len({v,3,v^3})==3 and v^3^(v^3)==0 for v in h)
        assert (h[0]^h[1]^h[2]^h[3]==0)==(row in left)
    for t in range(2):
        cuts=rectangle(1,t)
        pairs=[price(cuts,s) for s in combinations(range(4),2)]
        triples=[price(cuts,s) for s in combinations(range(4),3)]
        assert pairs==[3,5,4,4,5,3] and triples==[6]*4
        fee=price(cuts,range(4))
        star=min(sum(w*sum(x!=v for x in q) for (q,w),v in zip(cuts,o))
                 for o in product(range(2),repeat=len(cuts)))
        assert fee==6+t and (star-10)==14-2*fee
        print("Rectangle:",pairs,triples,"four-site fee",fee,"best detour",star-10)
    for k in (2,4,6,8):
        s,t=([(row,1) for row in parity(k,b) if row[0]==0] for b in (0,1))
        assert all(price(s,i)==price(t,i) for i in groups(k) if len(i)<k)
        assert price(s,range(k))+1==price(t,range(k))==2**(k-2)
        print("First differing order",k,"cuts per side",len(s))
    print("PASS")
if __name__=="__main__":
    experiment()
