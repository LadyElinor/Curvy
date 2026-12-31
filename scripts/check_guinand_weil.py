"""Independent finite coefficient and residue-matrix controls for the paper."""

from math import gcd, isqrt, lcm

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

# Encode -2 log(b)/sqrt(n) by b, with b=1 denoting zero. Compute b
# once by LCM jumps and separately by primitive lengths of repetitions.
limit = 1024
jumps = {}
current = 1
for n in range(2, limit + 1):
    updated = lcm(current, n)
    jumps[n] = updated // current
    current = updated

packets = dict.fromkeys(jumps, 1)
for p in range(2, limit + 1):
    if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        continue
    n = p
    while n <= limit:
        assert packets[n] == 1
        packets[n] = p
        n *= p
assert packets == jumps
assert [jumps[n] for n in (2, 4, 6)] == [2, 2, 1]
for n, bad in [(4, 4), (4, 1), (6, 6), (8, 8), (9, 9), (25, 1)]:
    assert {**packets, n: bad} != jumps

# Iterate the unscaled pullback as a sparse matrix (one column per row).
# Compare trace with a congruence count, including depth zero. Replacing
# the map by the identity must break this test at every positive depth.
for p in (2, 3, 5, 7):
    for d in range(5):
        size = p**d
        columns = list(range(size))
        for k in range(1, 10):
            columns = [(p * x) % size for x in columns]
            trace = sum(i == x for i, x in enumerate(columns))
            assert trace == gcd(p**k - 1, size) == 1
            if d:
                assert size != trace
print("PASS Guinand-Weil finite coefficients, mutations and residue traces")
