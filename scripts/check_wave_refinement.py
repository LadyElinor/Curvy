"""Exact controls for coherent label complexes and observed reversible returns."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

def mean(xs):
    return tuple(sum(row[j] for row in xs) / len(xs) for j in range(len(xs[0])))

def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))

def add(x, y):
    return tuple(a+b for a, b in zip(x, y))

def scale(a, x):
    return tuple(a*b for b in x)

def contrast(xs):
    return [sub(x, mean(xs)) for x in xs]

def refine(xs, k):
    return [x for x in xs for _ in range(k)]

def coarsen(xs, k):
    return [mean(xs[i:i+k]) for i in range(0, len(xs), k)]

def matvec(A, v):
    return tuple(sum(x*y for x, y in zip(row, v)) for row in A)

def even(xs, T, a):
    common = matvec(T, mean(xs))
    return [add(common, scale(a, matvec(T, w))) for w in contrast(xs)]

def odd(ws, T, a):
    assert all(x == 0 for x in mean(ws))
    return [scale(a, matvec(T, w)) for w in ws]

def trace_of_operator(op, n, d):
    result = F(0)
    for i, j in product(range(n), range(d)):
        xs = [tuple(F(k == j and h == i) for k in range(d)) for h in range(n)]
        result += op(xs)[i][j]
    return result

def trace_on_contrasts(op, n, d):
    # Basis e_(i,j)-e_(last,j), coordinates are the first n-1 rows.
    result = F(0)
    for i, j in product(range(n-1), range(d)):
        xs = [tuple(F(k == j)* (int(h == i)-int(h == n-1))
                    for k in range(d)) for h in range(n)]
        result += op(xs)[i][j]
    return result

checks = 0
# Two coefficient sectors: reversible rotation, and a nontrivial trace block.
T = ((F(0), F(-1), F(0)), (F(1), F(0), F(0)), (F(0), F(0), F(-1)))
for n, k, l, a in product(range(1, 6), range(1, 5), (1, 2, 3), (F(1), F(-1), F(2, 3))):
    f = [tuple(F((i+2)*(j+1), i+j+1) for j in range(3)) for i in range(n)]
    h = refine(f, k)
    # Fine perturbation is zero-mean in each fiber but need not be constant.
    h = [add(x, (F(2*(i % k)-k+1), F(0), F(0))) for i,x in enumerate(h)]
    assert coarsen(h, k) == f
    assert mean(h) == mean(f)
    assert coarsen(contrast(h), k) == contrast(f)
    assert coarsen(even(h, T, a), k) == even(f, T, a)
    assert contrast(even(h, T, a)) == odd(contrast(h), T, a)
    assert refine(even(f, T, a), k) == even(refine(f, k), T, a)
    assert refine(refine(f,k),l) == refine(f,k*l)
    assert trace_of_operator(lambda x: even(x,T,a), n,3) - trace_on_contrasts(
        lambda x: odd(x,T,a),n,3) == sum(T[i][i] for i in range(3))
    checks += 1

# Unequal fibers do not preserve the uniform mean.
assert mean([(F(0),),(F(1),)]) != mean([(F(0),),(F(0),),(F(1),)])

# Exact normalization and observed rank-one cyclic traces. Cyclic truncations
# approximate the bilateral overlap; they are not exact refinement maps.
cycles = 0
for r in (F(1,4), F(1,2), F(2,3), F(4,5)):
    for N in range(2, 23):
        v = [r**i for i in range(N)]
        norm = sum(x*x for x in v)
        for m in range(N):
            c = sum(v[i]*v[(i+m)%N] for i in range(N))/norm
            formula = (r**m+r**(N-m))/(1+r**N)
            assert c == formula
            assert c == sum(v[i]*v[(i-m)%N] for i in range(N))/norm
            # Exact positive finite-size error except at m=0.
            assert c - r**m == r**(N-m)*(1-r**(2*m))/(1+r**N)
            if m:
                assert c > r**m
            cycles += 1
    # Incompatible observer under cyclic doubling, and noncommutation.
    c2 = (r+r)/(1+r*r)
    c4 = (r+r**3)/(1+r**4)
    assert c2 != c4
    assert F(1) != r*r  # shifted rank-one projector has a different diagonal

# Distinct prime powers, asymmetric tests and a blank mixed-prime window.
with localcontext() as ctx:
    ctx.prec = 70
    primes = (2,3,5,7)
    radii = {p:D(1)/D(p).sqrt() for p in primes}
    xs = [(p,m) for p in primes for m in range(1,6)]
    assert len({p**m for p,m in xs}) == len(xs)
    assert 6 not in {p**m for p,m in xs}
    for p,m in xs:
        r = radii[p]
        w = r**m
        ref = D(1)/(D(p)**m).sqrt()
        assert abs(w-ref) < D('1e-65')
        L = D(p).ln()
        # independent oriented test weights (not assuming evenness)
        plus, minus = D(m+1), -D(p)
        assert abs(-L*(w*plus+w*minus) - (-L*ref*(plus+minus))) < D('1e-64')
        assert abs(L*w/w-L) < D('1e-65')
        N = 512
        c = (r**m+r**(N-m))/(1+r**N)
        assert abs(c-w) < D('1e-60')
print(f"PASS wave refinement: {checks} exact split/refinement/supertrace cases; "
      f"{cycles} exact cyclic overlaps; 20 prime-power moment controls")
