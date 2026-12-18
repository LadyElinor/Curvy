"""Exact finite conditional-product and running-intersection controls."""
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def words(scope, domains):
    return tuple(product(*(range(domains[v]) for v in scope)))


def project(word, scope, target):
    return tuple(word[scope.index(v)] for v in target)


def marginal(scope, law, target, domains):
    out = dict.fromkeys(words(target, domains), Q(0))
    for state, value in law.items():
        out[project(state, scope, target)] += value
    return out


def check_law(scope, law, domains):
    if len(set(scope)) != len(scope) or set(law) != set(words(scope, domains)):
        raise ValueError("table domain mismatch")
    if any(not isinstance(w, Q) or w < 0 for w in law.values()) or sum(law.values()) != 1:
        raise ValueError("expected normalized nonnegative rational table")


def glue(left, right, domains):
    """Join two tables, using the entire overlap; zero fibres stay zero."""
    s, f = left
    t, g = right
    check_law(s, f, domains)
    check_law(t, g, domains)
    b = tuple(v for v in s if v in t)
    u = s + tuple(v for v in t if v not in s)
    m = marginal(s, f, b, domains)
    if m != marginal(t, g, b, domains):
        raise ValueError("incompatible overlap marginals")
    out = {}
    for state in words(u, domains):
        x = m[project(state, u, b)]
        out[state] = (f[project(state, u, s)] * g[project(state, u, t)] / x
                      if x else Q(0))
    return u, out


def join_tree(tables, parent, domains):
    """Parent-before-child order; check running intersection at every step."""
    if not tables or len(parent) != len(tables) or parent[0] is not None:
        raise ValueError("expected nonempty rooted tree")
    current = tables[0]
    check_law(*current, domains)
    for i in range(1, len(tables)):
        p = parent[i]
        if not isinstance(p, int) or not 0 <= p < i:
            raise ValueError("invalid parent order")
        scope = tables[i][0]
        if not set(scope).intersection(current[0]).issubset(tables[p][0]):
            raise ValueError("running intersection fails")
        current = glue(current, tables[i], domains)
    return current


def check_extension(joint, tables, domains):
    """Independent marginal computation: filter whole assignments per cell."""
    u, h = joint
    check_law(u, h, domains)
    for s, law in tables:
        for state, value in law.items():
            coordinates = tuple((u.index(v), x) for v, x in zip(s, state))
            assert sum(weight for full, weight in h.items()
                       if all(full[i] == x for i, x in coordinates)) == value


def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for n in range(total + 1):
        for tail in compositions(total - n, count - 1):
            yield (n, *tail)


def must_reject(call, reason):
    try:
        call()
    except ValueError as error:
        assert str(error) == reason
    else:
        raise AssertionError("invalid input was accepted")


def controls():
    domains = dict.fromkeys("abcdef", 2)
    s, t = ("a", "b"), ("b", "c")
    compatible = incompatible = zero_fibres = cells = 0
    for total in range(1, 5):
        fs = [dict(zip(words(s, domains), (Q(k, total) for k in row)))
              for row in compositions(total, 4)]
        gs = [dict(zip(words(t, domains), (Q(k, total) for k in row)))
              for row in compositions(total, 4)]
        for f, g in product(fs, gs):
            m0 = f[(0, 0)] + f[(1, 0)]
            if m0 != g[(0, 0)] + g[(0, 1)]:
                must_reject(lambda: glue((s, f), (t, g), domains),
                            "incompatible overlap marginals")
                incompatible += 1
                continue
            joint = glue((s, f), (t, g), domains)
            check_extension(joint, [(s, f), (t, g)], domains)
            if m0 in (0, 1):
                absent = int(m0 == 1)
                assert all(w == 0 for state, w in joint[1].items() if state[1] == absent)
                zero_fibres += 1
            compatible += 1
            cells += len(joint[1])

    # Multi-coordinate separator, branching tree, and empty separator.
    # Independently supply local conditional rows on positive overlap fibres.
    domains["c"] = 3
    root = ("a", "b", "c")
    root_states = words(root, domains)
    trees = 0
    tree_cells = 0
    for seed in range(12):
        w = [Q((i * (seed + 1) + i // 3 + seed) % 7) if i % 4 else Q(0)
             for i in range(len(root_states))]
        f = {state: x / sum(w) for state, x in zip(root_states, w)}
        tables = [(root, f)]
        # Parent indices form a branch with multi-coordinate and empty separators.
        scopes = [("b", "c", "d"), ("a", "e"), ("c", "d", "f")]
        parents = [None, 0, 0, 1]
        for scope, parent in zip(scopes, parents[1:]):
            old, law = tables[parent]
            sep = tuple(v for v in scope if v in old)
            new = tuple(v for v in scope if v not in old)
            m = marginal(old, law, sep, domains)
            weights = {}
            for y, mass in m.items():
                states = words(new, domains)
                cond = [Q(1 + (i + sum(y) + seed) % 4) for i in range(len(states))]
                for z, q in zip(states, cond):
                    assignment = dict(zip(sep + new, y + z))
                    weights[tuple(assignment[v] for v in scope)] = mass * q / sum(cond)
            tables.append((scope, weights))
        joint = join_tree(tables, parents, domains)
        check_extension(joint, tables, domains)
        trees += 1
        tree_cells += len(joint[1])
        # Empty overlap: attach a separate one-variable independent distribution.
        domains["g"] = 2
        extra = (("g",), {(0,): Q(1, 3), (1,): Q(2, 3)})
        extended = join_tree(tables + [extra], parents + [0], domains)
        check_extension(extended, tables + [extra], domains)
        trees += 1
        tree_cells += len(extended[1])

    # Opposite AB and BC imply AC equal; all pairwise overlap checks alone
    # cannot force the third incompatible cycle, but a positive cycle exists.
    domains["c"] = 2
    opp = {(0, 0): Q(0), (0, 1): Q(1, 2), (1, 0): Q(1, 2), (1, 1): Q(0)}
    eq = {(0, 0): Q(1, 2), (0, 1): Q(0), (1, 0): Q(0), (1, 1): Q(1, 2)}
    ac = ("a", "c")
    joint = glue((s, opp), (t, opp), domains)
    check_extension(joint, [(s, opp), (t, opp), (ac, eq)], domains)
    must_reject(lambda: glue(joint, (ac, opp), domains), "incompatible overlap marginals")
    must_reject(lambda: join_tree([(s, opp), (t, opp), (ac, eq)], [None, 0, 1], domains),
                "running intersection fails")
    # A positive cyclic model remains extendable; the join-tree criterion is
    # sufficient for all compatible laws, not necessary for a particular family.
    check_extension(glue(joint, (ac, eq), domains), [(s, opp), (t, opp), (ac, eq)], domains)

    # Pair with a non-coordinate restriction map (parity) and a singleton overlap.
    # Computed directly by the fibre formula; preserves each original table.
    f = {(0, 0): Q(1, 10), (0, 1): Q(2, 10), (1, 0): Q(3, 10), (1, 1): Q(4, 10)}
    g = {0: Q(1, 2), 1: Q(1, 2)}
    parity = lambda a: (a[0] + a[1]) % 2
    m = {b: sum(w for a, w in f.items() if parity(a) == b) for b in g}
    j = {(a, c): f[a] * g[c] / m[c] if parity(a) == c else Q(0)
         for a in f for c in g}
    assert all(sum(j[a, c] for c in g) == f[a] for a in f)
    assert all(sum(j[a, c] for a in f) == g[c] for c in g)
    assert sum(j.values()) == 1

    print(f"PASS probability_gluing: {compatible} compatible pairs ({zero_fibres} zero fibres), "
          f"{incompatible} rejected pairs, {cells} joint cells; "
          f"{trees} join trees, {tree_cells} tree cells; cyclic and arbitrary-map controls")


if __name__ == "__main__":
    controls()
