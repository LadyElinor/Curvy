# Shared zeros and the regular multiplicity comparison

[OrderTransfer.lean](../Curvy/Cubic/OrderTransfer.lean) uses the cubic product
of [PR #16](https://github.com/LadyElinor/Curvy/pull/16), commit
`3e07f67c690b5ac7f9cd78d6d2804bba3b3de2f6`. See the
[written class-field factorization](cubic-class-field.md#3-continuation-completion-and-multiplicities)
and [completion hypotheses](cubic-hecke-completion.md).

## What is supplied

Write Q, K, M for the completed zeta functions of the rational, cubic and
splitting fields, each multiplied by the same pole-clearing factor s(s−1).
B denotes the entire quadratic character factor. These are intended
interpretations. The Lean inputs are four EntireLayers symbols, each
entire and nonzero at a witness point. No theorem constructs those four
arithmetic symbols here. For a level assignment D put
A = heckeArch · right D on Re(s)>1. ExteriorComparison takes just

    K = Q A,       M = Q B A²      on Re(s)>1.

The all-prime arithmetic identification remains an input to an actual
number-field instantiation. The exponent two encodes the two standard
summands of the regular representation. The [regular decomposition](cubic-regular.md) now proves the
finite representation statement and right-half-plane operator product.
The completed arithmetic identification remains conditional. The identity at any D transfers to
every other level by right_independent.

## What follows

First eliminate A on the right. The identity theorem extends M Q = B K²
to all complex arguments. Each symbol has finite analytic order everywhere
by its witness and connectedness. Applying the order of a product gives

    m_M(w) + m_Q(w) = m_B(w) + 2 m_K(w).

This proof uses no completed A, and works even at shared zeros. It also
gives equality of the corresponding graded traces for any entire test
function summed over any common finite set of points. On the open strip
the pole-clearing factor is nonzero. At 0 and 1 the formulas refer to
the cleared symbols only.

With a HeckeCompletion C the two exterior identities extend separately,
so m_K = m_Q + m_C and m_M = m_Q + m_B + 2 m_C. The graded trace
comparison allows any independent choice of refinement for the Hecke
action. No disjointness or simplicity hypothesis enters these proofs.

A finite trace on a common set does not establish an infinite-height
trace. Neither the all-prime reciprocity construction nor an independent
arithmetic cohomology is supplied. No RH, GRH or positivity claim follows.

## Checks

Run `python3 scripts/check_order_transfer.py` for exact polynomial
multiplication, independent synthetic division at shared and absent
roots, signed finite sums, missing-copy mutations and refusal of the
identically zero symbol. These are algebraic controls only.
Run `lake env lean -DwarningAsError=true Curvy/Cubic/OrderTransfer.lean`,
`lake build Curvy.Cubic.OrderTransfer`,
`lake env lean -DwarningAsError=true scripts/audit_order_transfer.lean`,
`lake env leanchecker -v Curvy.Cubic.OrderTransfer` and the repository
gate `CURVY_REPLAY_JOBS=4 python3 scripts/verify.py --replay`.
