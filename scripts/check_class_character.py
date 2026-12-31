"""Independent exact arithmetic and matrix control for the 229 class character."""
from itertools import product
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")

# Eisenstein integers Z[z]/(z²+z+1); a pair encodes a+b*z.
Z = (0, 0)
O = (1, 0)
R = (0, 1)


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c-b*d)


def powr(x, n):
    v = O
    for _ in range(n):
        v = mul(v, x)
    return v


def mm(a, b):
    return tuple(tuple(add(mul(a[i][0], b[0][j]), mul(a[i][1], b[1][j]))
                       for j in range(2)) for i in range(2))


def trace(a):
    return add(a[0][0], a[1][1])


def det(a):
    return add(mul(a[0][0], a[1][1]), neg(mul(a[0][1], a[1][0])))


def denominator(a):
    return (O, neg(trace(a)), det(a))


def perm_mul(a, b):
    return tuple(a[b[i]] for i in range(3))


def standard(p):
    return tuple(tuple((int(p[j] == i)-int(p[2] == i), 0)
                       for j in range(2)) for i in range(2))


identity = (0, 1, 2)
swap = (1, 0, 2)
cycle = (1, 2, 0)
I = ((O, Z), (Z, O))
T = ((Z, O), (O, Z))
D = ((R, Z), (Z, powr(R, 2)))
S = ((R, O), (O, R))
assert powr(R, 3) == O and R != O and powr(R, 2) != O
assert det(S) != Z
pairs = {}
perm, mat = identity, I
for _ in range(3):
    pairs[perm] = mat
    pairs[perm_mul(swap, perm)] = mm(T, mat)
    perm, mat = perm_mul(perm, cycle), mm(mat, D)
assert len(pairs) == 6 and perm == identity and mat == I
for p, q in product(pairs, repeat=2):
    assert mm(pairs[p], pairs[q]) == pairs[perm_mul(p, q)]
for p, a in pairs.items():
    b = standard(p)
    assert mm(b, S) == mm(S, a)
    assert denominator(a) == denominator(b)
    A, B = I, I
    for k in range(13):
        assert trace(A) == trace(B)
        A, B = mm(A, a), mm(B, b)

# Norm and explicit ramified ideal identities in Z[w], w²=w+57.
def qmul(x, y):
    a, b = x
    c, d = y
    return (a*c+57*b*d, a*d+b*c+b*d)


def qnorm(x):
    a, b = x
    return a*a+a*b-57*b*b


for p, roots in [(2, []), (3, [0, 1]), (5, [2, 4]), (229, [115])]:
    assert [r for r in range(p) if (r*r-r-57) % p == 0] == roots
gamma = (-1, 2)
assert qnorm(gamma) == -229 and qmul(gamma, gamma) == (229, 0)
assert qmul((1, -1), gamma) == (-115, 1)
assert (229+2*(-115), 2) == gamma
# A distinct generator orientation must give the same rational-prime factor.
split = lambda a, b: (O, neg(add(a, b)), mul(a, b))
three = (O, O, O)
assert split(R, powr(R, 2)) == three == split(powr(R, 2), R)
# Inertia fixes a one-dimensional line; D=I acts trivially there.
fixed = lambda x: (x[1], x[0]) == x
assert fixed((O, O)) and not fixed((O, Z))
ramified = (O, neg(O))
# Reject intentionally wrong assignments: trivial character, same orientation
# twice, omitted bad factor, whole rank-two factor at bad, and inverted sign.
mutations = [
    split(O, O) == three,
    split(R, R) == three,
    (O,) == ramified,
    denominator(T) == ramified,
    (O, O) == ramified,
]
assert not any(mutations)
print("PASS class character: 36 group products, 6 intertwiners and determinants, "
      "78 power traces, 4 residue root sets, ramified certificates, 5 mutation rejections")
