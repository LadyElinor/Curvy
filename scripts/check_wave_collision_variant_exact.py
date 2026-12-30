"""Dependency-free checks: reversible additional equal-moment triple swaps."""
from fractions import Fraction as F
from itertools import product
from check_wave_comparison_exact import tables, bit

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

AXIAL=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
TRIPLES=((11,38),(13,22),(19,37),(25,52),(26,44),(41,50))

def moments(s):
    return (s.bit_count(),*(sum(bit(s,i)*v[j] for i,v in enumerate(AXIAL)) for j in (0,1)))

def extended_tables():
    # The two chiral maps keep their original pair/hole cycles; the six
    # extra transpositions are disjoint from all original nontrivial cycles.
    ts=[list(t) for t in tables(6)]
    for a,b in TRIPLES:
        for t in ts:
            assert t[a]==a and t[b]==b and moments(a)==moments(b)
            t[a],t[b]=b,a
    return tuple(tuple(t) for t in ts)

def jacobian_from_table(ts,p=F(1,2)):
    n=6
    return tuple(tuple(sum(
        bit(t[s],i)*(2*bit(s,j)-1)
        * p**sum(bit(s,k) for k in range(n) if k!=j)
        * (1-p)**sum(1-bit(s,k) for k in range(n) if k!=j)
        for t in ts for s in range(64))/2
        for j in range(n)) for i in range(n))

def circulant(row):
    return tuple(tuple(row[(j-i)%6] for j in range(6)) for i in range(6))

def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(6)) for j in range(6)) for i in range(6))

def main():
    plus,minus=extended_tables()
    # Independent exhaustive enumeration of all equal-moment classes.
    classes={}
    for s in range(64): classes.setdefault(moments(s),[]).append(s)
    assert sorted(tuple(v) for v in classes.values() if len(v)==2 and moments(v[0])[1:]!=(0,0))==sorted(TRIPLES)
    for s in range(64):
        assert moments(plus[s])==moments(minus[s])==moments(s)
        assert plus[minus[s]]==minus[plus[s]]==s
        r=((s<<1)&63)|(s>>5)
        for t in (plus,minus):
            assert t[r]==((t[s]<<1)&63)|(t[s]>>5)
    P=circulant((F(1,2),F(1,3),F(0),F(-1,6),F(0),F(1,3)))
    R=circulant((F(1,3),F(-1,6),F(-1,6),F(1,3),F(-1,6),F(-1,6)))
    A=circulant(tuple(F((-1)**j,6) for j in range(6)))
    zero=tuple((F(0),)*6 for _ in range(6))
    for a,b in product((P,R,A),repeat=2): assert mm(a,b)==(a if a==b else zero)
    assert all(P[i][j]+R[i][j]+A[i][j]==(i==j) for i,j in product(range(6),repeat=2))
    J=jacobian_from_table((plus,minus))
    expected=circulant(tuple(F(z,16) for z in (9,4,2,-5,2,4)))
    assert J==expected
    assert all(J[i][j]==P[i][j]-R[i][j]/8+5*A[i][j]/8 for i,j in product(range(6),repeat=2))
    assert sum(J[i][i] for i in range(6))==F(27,8)
    for p in (F(1,10),F(1,4),F(1,2),F(3,4),F(9,10)):
        j=jacobian_from_table((plus,minus),p)
        for k in range(6):
            assert sum(j[i][k] for i in range(6))==1
            for u in range(2):
                assert sum(AXIAL[i][u]*j[i][k] for i in range(6))==AXIAL[k][u]
    print("PASS: 128 reversible conservation cases; six extra triple pairs; orthogonal sector decomposition; five filling fractions")

if __name__=="__main__":
    main()
