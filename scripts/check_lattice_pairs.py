"""Dependency-free exhaustive rational and integer controls for the lattice model."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

def move(p,d):
    e,w,n,s=p
    return e+d,w+d,n-d,s-d

def moments(p):
    e,w,n,s=p
    return sum(p),e-w,n-s

def pair(p):
    e,w,n,s=p
    return move(p,(min(n,s)-min(e,w))/F(2))

def rounded(p):
    e,w,n,s=p
    return move(p,min(n,s)//2-min(e,w)//2)

def lin(p):
    e,w,n,s=p
    return move(p,F(n+s-e-w,4))

def sq(p):
    return sum(x*x for x in p)

def main():
    for p in product(range(6),repeat=4):
        for f in [pair,rounded]:
            r=f(p)
            assert min(r)>=0 and moments(r)==moments(p)
        assert pair(pair(p))==pair(p)
        r=lin(p)
        assert moments(r)==moments(p)
        assert lin(r)==r
        e,w,n,s=p
        assert sq(p)-sq(r)==F((e+w-n-s)**2,4)
    a,b=(1,0,0,0),(0,1,0,0)
    assert pair(tuple(x+y for x,y in zip(a,b)))!=tuple(x+y for x,y in zip(pair(a),pair(b)))
    for h,v in product(range(11),repeat=2):
        assert pair((h,h,v,v))==(F(h+v,2),)*4
    # The advection of different channels is a permutation on each cyclic grid.
    sites=list(product(range(3),range(5)))
    for dx,dy in [(1,0),(-1,0),(0,1),(0,-1)]:
        assert set(((x+dx)%3,(y+dy)%5) for x,y in sites)==set(sites)
    print("PASS: 1296 local rational/rounded/linear states, 121 paired-subspace cases, four periodic permutations")

if __name__=="__main__":
    main()
