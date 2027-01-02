"""Synthetic atomic measures, not samples of actual zeta zeros."""
from itertools import product


def check(ok, message):
    if not ok:
        raise ValueError(message)


# Integer ordinates, positive Fourier sign at a quarter turn.
# Gaussian integer weights stay exactly representable at these small sizes.
def wave(atoms, radius, mutation=""):
    total = 0j
    for x, count in atoms.items():
        if abs(x) > radius or (mutation == "open" and abs(x) == radius):
            continue
        if mutation == "positive only" and x < 0:
            continue
        weight = (1j if mutation != "reflect" else -1j) ** (x % 4)
        mass_in_turns = 1 if mutation == "simple" and count else count
        if mutation == "half turn":
            mass_in_turns *= 2
        total -= mass_in_turns * weight
    return -total if mutation == "sign" else total


def run():
    mutants = {"open", "positive only", "reflect", "simple", "half turn", "sign"}
    rejected = set()
    cases = 0
    for a, b, c, d, e in product(range(4), repeat=5):
        atoms = dict(enumerate((a, b, c, d, e), -2))
        for radius, expected in enumerate((-c, -c + (b-d)*1j, a+e-c + (b-d)*1j)):
            cases += 1
            check(wave(atoms, radius) == expected, (atoms, radius))
            rejected.update(m for m in mutants if wave(atoms, radius, m) != expected)
    check(rejected == mutants, mutants - rejected)
    # The symmetric case alone is blind to reflection.
    symmetric = {-1: 2, 0: 1, 1: 2}
    check(wave(symmetric, 1) == wave(symmetric, 1, "reflect"), "symmetry")
    # A line-only list loses a formal off-line pair at the same height.
    # Real coordinates are quarters. These fixtures assert no actual zeros.
    line = [(2, 1)]
    strip = line + [(1, 1), (3, 1)]
    project = lambda points: [y for x, y in points if x == 2]
    check(project(strip) == project(line) and len(strip) != len(line), "projection")
    print(f"PASS cases={cases} rejected={len(rejected)} symmetry and projection controls")


if __name__ == "__main__":
    run()
