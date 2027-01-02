"""Finite set models of the one-width argument, independent of Lean."""
from itertools import permutations, product


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def image(f, mask):
    return sum(1 << y for y in {v for j, v in enumerate(f) if mask >> j & 1})


def pairs(f, g, ev):
    # Widths 0 <- 1 <- 2. Evaluate at width 1.
    def chain(m):
        middle = image(g, m)
        return image(f, middle), middle, m
    for a, b in product(range(8), repeat=2):
        x, y = chain(a), chain(b)
        yield x, y, image(ev, x[1]) == image(ev, y[1])


def main():
    perm = list(permutations(range(3)))
    inj = list(permutations(range(4), 3))
    tested = 0
    for f, g, ev in product(perm, perm, inj):
        for x, y, same in pairs(f, g, ev):
            check(same == (x == y), (f, g, ev, x, y))
            tested += 1
    check(tested == 55296, tested)
    identity, collapse = (0, 1, 2), (0, 0, 2)
    def collisions(g, ev):
        return sum(same and x != y for x, y, same in pairs(identity, g, ev))
    bad = [collisions(collapse, identity), collisions(identity, collapse)]
    check(bad == [12, 12], bad)
    # Both satisfy forward inclusion, but one cell disappears at width 2.
    x, y = (1, 1, 1), (1, 1, 0)
    check(all((z[i+1] & z[i]) == z[i+1] for z in (x, y) for i in (0, 1))
          and x[1] == y[1] and x[2] != y[2], "inclusion mutant")
    # S3 over its sign quotient. Inertia at 229 has a transposition.
    group = list(permutations(range(3)))
    def parity(p):
        return sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)) % 2
    def stable(mask):
        return all((mask >> i & 1) == (mask >> group.index((b,a,c)) & 1)
                   for i,(a,b,c) in enumerate(group))
    masks = {m for m in range(64) if stable(m)}
    pull = {sum(1 << i for i, p in enumerate(group) if m >> parity(p) & 1)
            for m in range(4)}
    check(len(masks) == 8 and masks & pull == {0, 63}, "inertia")
    print("PASS", tested, "comparisons, collisions", bad,
          "inclusion mutant, 8 inertia-stable masks, 2 stable sign pullbacks")


if __name__ == "__main__":
    main()
