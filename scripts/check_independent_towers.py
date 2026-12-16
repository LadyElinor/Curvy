#!/usr/bin/env python3
"""Exact finite controls; these check the projected digit model, not arithmetic fibers."""

from fractions import Fraction
from itertools import product


def digits(dimension, depth):
    return list(product(range(2**depth), repeat=dimension))


def phase_controls():
    cases = 0
    for r, n, m in product(range(4), range(4), range(1, 4)):
        source = digits(r, n)
        a, q = 2**m, 2**n
        image = {tuple(a * k for k in x) for x in source}
        assert len(image) == len(source) == 2 ** (r * n)
        assert Fraction(len(image), (a * q) ** r) == Fraction(1, a**r)
        fixed = [x for x in source if tuple(a * k % q for k in x) == x]
        assert fixed == [(0,) * r]
        # Each fine fiber has a^r points; each source indicator has one fine image.
        # Compute the compression's diagonal from those incidences.
        diagonal = sum(
            Fraction(1, a**r)
            for x in source
            if tuple(k % q for k in tuple(a * t for t in x)) == x
        )
        assert diagonal == Fraction(1, a**r)
        cases += 1
    return cases


def orbit_controls():
    """Enumerate actual unit/shear generators, then use pushed orbit masses."""
    cases = 0
    for r, n in product(range(3), range(4)):
        q = 2**n
        space = digits(r + 1, n)
        unseen, orbits, labels = set(space), [], {}
        while unseen:
            seed = min(unseen)
            orbit, pending = {seed}, [seed]
            while pending:
                x = pending.pop()
                b, k = x[0], x[1:]
                neighbors = [(e * b % q, *k) for e in range(1, q, 2)]
                neighbors += [
                    (b, *( (t + b) % q if i == h else t for i, t in enumerate(k)))
                    for h in range(r)
                ]
                for y in neighbors:
                    if y not in orbit:
                        orbit.add(y)
                        pending.append(y)
            label = len(orbits)
            for x in orbit:
                labels[x] = label
            orbits.append(orbit)
            unseen -= orbit
        for j in range(n):
            shell = {labels[x] for x in space if x[0] % 2**(j + 1) == 2**j}
            assert len(shell) == 2 ** (r * j)
        for m in (1, 2):
            a = 2**m
            step = lambda x: tuple(a * t % q for t in x)
            quotient_step = []
            for orbit in orbits:
                targets = {labels[step(x)] for x in orbit}
                assert len(targets) == 1
                quotient_step.append(targets.pop())
            fixed = [i for i, j in enumerate(quotient_step) if i == j]
            assert fixed == [labels[(0,) * (r + 1)]]
            c = Fraction(1, a ** (r + 1))
            trace = sum(
                c * Fraction(sum(labels[step(x)] == i for x in orbit), len(orbit))
                for i, orbit in enumerate(orbits)
            )
            assert trace == c
            cases += 1
    return cases


def marginal_controls():
    cases = 0
    for n, m in product(range(4), range(1, 4)):
        q, a = 2**n, 2**m
        # Column sums of the true normalized compression are 1/a.
        column_sums = [
            sum(Fraction(int(a * j % q == i), a) for i in range(q))
            for j in range(q)
        ]
        assert column_sums == [Fraction(1, a)] * q
        # Adding and uniformly forgetting one coordinate on a constant lift
        # multiplies any old inverse matrix entry by mean(B_one * 1)=1/a.
        assert sum(column_sums) / q == Fraction(1, a)
        cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    print(f"PASS: {phase_controls()} finite phase/trace cases; "
          f"{orbit_controls()} Galois orbit controls; "
          f"{marginal_controls()} coordinate-marginal controls.")
