"""Dependency-free finite controls for the collision mean-field Jacobians."""
from fractions import Fraction as F
from itertools import product
if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

def tables(n):
    """Cyclic order; square HPP, six-direction PR #5 FHP-inspired variant."""
    if n not in (4, 6):
        raise ValueError("only four and six directions")
    d = {5: 10, 10: 5} if n == 4 else {
        9: 18, 18: 36, 36: 9, 54: 45, 45: 27, 27: 54, 21: 42, 42: 21}
    inv = {v: k for k, v in d.items()}
    return tuple(tuple(m.get(s, s) for s in range(1 << n)) for m in (d, inv))

def bit(s, i):
    return (s >> i) & 1

def jacobian(n, p=F(1, 2)):
    """Differentiate product-Bernoulli expectation; average both chiralities."""
    return tuple(tuple(sum(
        (bit(t[s], i) * (2*bit(s, j)-1)
         * p**sum(bit(s, k) for k in range(n) if k != j)
         * (1-p)**sum(1-bit(s,k) for k in range(n) if k != j))
        for t in tables(n) for s in range(1 << n))/2
        for j in range(n)) for i in range(n))

def main():
    for n, a in [(4,F(0)), (6,F(5,8))]:
        dirs = ((1,0),(0,1),(-1,0),(0,-1)) if n==4 else ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
        def moments(s):
            return (s.bit_count(), *(sum(bit(s,i)*v[j] for i,v in enumerate(dirs)) for j in (0,1)))
        plus, minus = tables(n)
        for s in range(1<<n):
            assert moments(plus[s]) == moments(minus[s]) == moments(s)
            assert minus[plus[s]] == s and plus[minus[s]] == s
        p0 = (F(3,4),F(1,4),F(-1,4),F(1,4)) if n==4 else (F(1,2),F(1,3),F(0),F(-1,6),F(0),F(1,3))
        j = jacobian(n)
        assert all(j[i][k] == (1-a)*p0[(k-i)%n]+a*(i==k) for i,k in product(range(n),repeat=2))
        assert sum(j[i][i] for i in range(n)) == 3+a*(n-3)
        for p in (F(1,4),F(1,2),F(3,4)):
            j=jacobian(n,p)
            for k in range(n):
                assert sum(j[i][k] for i in range(n))==1
                for u in (0,1):
                    assert sum(dirs[i][u]*j[i][k] for i in range(n))==dirs[k][u]
    for x,y in product(range(-5,6),repeat=2):
        # sixth moment in scaled coordinates; nonradial remainder survives.
        assert sum((a*x+b*y)**6 for a,b in ((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))) == 132*x**6+60*x**4*y**2+60*x**2*y**4+4*y**6
    print("PASS: exact Boolean local controls, Bernoulli Jacobians at three fillings, triangular sixth moment")

if __name__=="__main__":
    main()
