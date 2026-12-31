"""Exact polynomial controls for shared zeros, repeated factors and finite traces."""
from itertools import product
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")


def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def build(orders):
    a = [1]
    for w, n in zip((-1, 0, 2), orders):
        for _ in range(n):
            a = mul(a, [-w, 1])
    return a


def order(a, w):
    # Repeated exact synthetic division independent of the factor list.
    if not any(a):
        raise ValueError("zero polynomial")
    n = 0
    while len(a) > 1:
        q = [a[-1]]
        for v in reversed(a[1:-1]):
            q.append(v + w*q[-1])
        if a[0] + w*q[-1]:
            break
        n += 1
        a = q[::-1]
    return n


cases = mutations = 0
for i, j, k in product(range(4), repeat=3):
    Q, B, U = build((i, j, 1)), build((j, k, 0)), build((k, i, 2))
    K = mul(Q, U)
    M = mul(mul(Q, B), mul(U, U))
    assert mul(M, Q) == mul(B, mul(K, K))
    wrong = mul(mul(Q, B), U)
    assert mul(wrong, Q) != mul(B, mul(K, K))
    mutations += 1
    lhs = rhs = 0
    for w in (-1, 0, 2, 3):
        q, b, u, c, m = (order(a, w) for a in (Q, B, U, K, M))
        assert c == q+u and m == q+b+2*u and m+q == b+2*c
        weight = w*w-2*w-1
        lhs += weight*(m+q)
        rhs += weight*(b+2*c)
        cases += 1
    assert lhs == rhs
try:
    order([0], 0)
except ValueError:
    pass
else:
    raise AssertionError("accepted infinite order")
print(f"PASS order transfer: {cases} point checks, {mutations} missing-copy rejections, zero symbol refused")
