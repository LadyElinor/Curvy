"""Exact finite controls inspired by arithmetic tensor geometry; no BSD assumptions."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod, isqrt

def trace_power(a, p, j):
    """Frobenius power trace, NOT the Dirichlet coefficient at p**j."""
    if j < 0:
        raise ValueError("negative exponent")
    x, y = 2, a
    for _ in range(j):
        x, y = y, a*y - p*x
    return x

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

def point_counts(a, b, p):
    """Direct counts over F_p and F_(p^2), including infinity; p>3, good reduction."""
    if p <= 3 or not prime(p) or (4*a**3+27*b*b) % p == 0:
        raise ValueError("require a good prime p > 3")
    squares = {x*x % p for x in range(1,p)}
    count1 = 1 + sum(1 if (z := (x**3+a*x+b)%p) == 0 else 2 if z in squares else 0
                     for x in range(p))
    d = next(k for k in range(1,p) if k not in squares)
    elems = list(product(range(p), repeat=2))
    def mul(x,y):
        return ((x[0]*y[0]+d*x[1]*y[1])%p, (x[0]*y[1]+x[1]*y[0])%p)
    sq2 = {mul(y,y) for y in elems if y != (0,0)}
    count2 = 1
    for x in elems:
        u,v = mul(mul(x,x),x)
        z = ((u+a*x[0]+b)%p,(v+a*x[1])%p)
        count2 += 1 if z == (0,0) else 2 if z in sq2 else 0
    return count1,count2

def overlap_count(L, u):
    if L < 0: raise ValueError("negative length")
    return max(0, L-abs(u))

def determinant(a):
    if not a: return 1
    return sum((-1)**j * x * determinant([row[:j]+row[j+1:] for row in a[1:]])
               for j,x in enumerate(a[0]))

def smith_factors(a):
    """Small exact matrices only; gcd of minors gives determinantal divisors."""
    if not a or not a[0] or any(len(row)!=len(a[0]) for row in a):
        raise ValueError("nonempty rectangular matrix required")
    prev, factors = 1, []
    for k in range(1,min(len(a),len(a[0]))+1):
        g = 0
        for rows in combinations(range(len(a)),k):
            for cols in combinations(range(len(a[0])),k):
                g = gcd(g, abs(determinant([[a[i][j] for j in cols] for i in rows])))
        if g == 0: break
        assert g % prev == 0
        factors.append(g//prev); prev=g
    return factors

def valuation(d,p):
    if d <= 0 or not prime(p): raise ValueError("positive integer and prime required")
    v=0
    while d%p==0: d//=p; v+=1
    return v

def divisors_primes(n):
    ps=[]
    for p in range(2,isqrt(n)+1):
        if n % p == 0:
            ps.append(p)
            while n % p==0: n//=p
    if n>1: ps.append(n)
    return ps

def adelic_certificate(a, lam):
    """Integer scale lam>0; compare exp(sum losses), raised to rank, exactly."""
    if not isinstance(lam,int) or lam<=0: raise ValueError("positive integer scale")
    ds=smith_factors(a)
    if not ds: raise ValueError("nonzero matrix required")
    q=len(ds); D=prod(ds)
    loss_product=prod((Fraction(q,1)/sum(Fraction(1,p**(lam*valuation(d,p))) for d in ds)
                       for p in divisors_primes(D)), start=Fraction(1))
    f2=sum(x*x for row in a for x in row)
    # AM-GM on p-adic weights; Cauchy-Binet on minors and singular values.
    return {"rank":q, "smith":ds, "loss_product":loss_product,
            "local_global":loss_product**q <= D**lam,
            "height":D**2*q**q <= f2**q,
            "total":loss_product**(2*q)*q**(q*lam) <= f2**(q*lam)}

def cut_sum_counterexample(d):
    """Three collinear sites: adjacent wires in disjoint local blocks.
    Returns exp2(integrated log ranks of sum), exp2(max+width).
    """
    if d<=1: raise ValueError("d>1 required")
    return (d+1)**2, 4*d
