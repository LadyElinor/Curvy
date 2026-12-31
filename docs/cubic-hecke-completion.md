# Completed cubic exterior complex and the independent-spectrum test

## Arithmetic source and scope

This checkpoint is stacked on the verified class-character source
`d5cd728a09f3af4aeaf4980aaefb2c6d35ef26dd` (PR #12), not on the
lattice-wave branch. The cubic splitting-field Frobenius and the ramified
inertia-fixed line of [Returns](../Curvy/Cubic/Returns.lean) are the actual
inputs. [ClassCharacter229](../Curvy/Cubic/ClassCharacter229.lean) constructs
the ideal-class character, its local comparison at 2, 3, 229, and the
all-prime conditional comparison. The all-prime Artin map is still a
separate unformalized arithmetic identification. See
[cubic-class-field.md](cubic-class-field.md) and [cubic-class-character.md](cubic-class-character.md).
No new class-number proof or class-number table is needed.

The archimedean correction is
$$ A_\infty(s)=229^{s/2}\Gamma_{\mathbb R}(s)^2,
\qquad \Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2). $$
The completed function has conductor 229 and two real factors, not
one real factor or a Dirichlet-sized completion. The classical
identification with an unramified nontrivial real-quadratic ideal-class
character gives an entire, self-reflected completion (see the classical
argument in cubic-class-field.md); this analytic existence and the
identification with the actual all-prime product are **imported**, not
proved by this module.

## Exterior restrictions before continuation

[HeckeCompletion.lean](../Curvy/Cubic/HeckeCompletion.lean) proves the dual
Euler denominator equals the original at every prime, including 229:
each permutation is conjugate to its inverse (same cycle type), and the
trivial representation at the ramified line is self-dual. In particular
the two actual products obey `left D s = right D (1-s)`; both products
are independent of level assignment D, without analytic assumptions.

The degree-zero E-module `heckePairs D` consists of entire pairs (a,b)
satisfying the following arithmetic product restrictions:
$$
 b(s)=a(s) A_\infty(s)\,\mathrm{right}_D(s)\quad(\Re s>1),\qquad
 b(s)=a(s) A_\infty(1-s)\,\mathrm{left}_D(s)\quad(\Re s<0).
$$
Here E is the ring of entire functions. The differential in
`heckeD` is projection onto b. The definition is independent of a
completed function, its zeros or a choice of refinement. The submodule
and image agree for every pair of level assignments
(`heckePairs_independent`, `heckeRange_independent`).

The structure `HeckeCompletion` is an explicit parameter (not an axiom):
an entire u, equality with the actual product times the archimedean
factor for Re(s)>1, and reflection u(1-s)=u(s). The module requires no
order-one or zero-boundary input. Nonvanishing in the two exterior
half-planes follows from the earlier products. The zero strip is the
**closed** strip 0≤Re(s)≤1; open-strip exclusion would need another input.

Given C of that type, analytic uniqueness proves
`graph`: (a,b) belongs to the exterior complex iff b=u a.
The normalized pair (1,u) exists, H^0=0 and
H^1=E/im(d)≃E/(u). `completionOfPair` proves the converse:
constructing a normalized entire pair from the two exterior restrictions
supplies the analytic bridge itself, including reflection. This is an
exact reduction, **not** a proof that such a pair exists arithmetic-geometrically.
The quotient is defined without u, but the only current method of
showing its essential properties uses C. Circularity has not been removed.

## Checked finite trace, including the two orientations

For f entire the local graded action induced by its class has trace
m_z f(z) with m_z its analytic zero order in u. This follows via
`EntireLayers`; it does not compute the zero positions. At a clear
positive height R, the boundary of the rectangle with vertical lines
-1/2 and 3/2 equals
$$ 2\pi i\sum_{u(z)=0,\,|\Im z|\le R}m_z f(z). $$
Zero sets in the closed strip have finite windows; clear heights meet
every open interval. Both statements follow from entire analyticity,
nonzero at 2, and the exterior identities. In particular no claim of an
effective zero-free gap follows from clear-height existence.

The right signal is
$$
\frac{\log229}{2}+2\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s)
 +\sum_{p,k\ge0}\mathrm{cohomologyTrace}(p,k)\,\mathrm{forwardReturn}_D(p,s,k).
$$
The left signal is
$$
-\frac{\log229}{2}-2\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(1-s)
 +\sum_{p,k\ge0}(\mathrm{main.leftReturn}+\mathrm{line.leftReturn})(D,s,(p,k)).
$$
The logarithmic derivative of A_infty is proved, including the conductor
and gamma terms; the reflected derivative uses the chain rule. Both
vertical equalities and the four-sided contour formula
`packet_trace` are proved. The horizontal sides still use continuation.
The sum descends to H^1 (`vanishes_on_boundary`); representative finite
window traces are independent of level (`window_independent`).
No infinite-height trace is asserted.

## Independent global spectrum: an obstruction and a testable target

`finite_determinant_ne_zero` is unconditional: for every finite set P
of rational primes, the product of the actual Euler denominators at
p^{-s} is nonzero for Re(s)>0. The proof is a geometric-series matrix
resolvent, not a zero calculation. It applies at every level via the local
determinant identity, including the rank-one ramified place. Inverting
these finite products does not create zeros in the positive half-plane.
This rules out reading any zero in the open strip as a zero of a
finite-prime determinant, not all limiting/infinite-rank constructions.
Pointwise products in the convergent half-plane alone do not justify
continuation, regularization, or interchange of a trace with a limit.

The existing [finite-field control](finite-field-positive-control.md)
has an independently specified curve and finite Frobenius characteristic
polynomial, with point counts as an arithmetic check; its zeta numerator
is recovered by the external point-count theorem. In the quadratic
class-field control, the class representation and its local operators
are independently specified and finite rank, but only yield the separate
local factors, not an analogous single global operator.

A concrete next comparison problem: use the independent local label
complex and refinement intertwiners, and require a global space K with
maps compatible with them and an arithmetic definition (no completed
function in the definition or in the choice of spectrum).
A comparison K → H^1 would have to intertwine the proposed global
generator with multiplication by the variable and have finite-window
multiplicity comparison maps. The proof of existence of such a map,
of trace-class test operators and of the normalized pair is **open**.
The finite determinant obstruction forces a genuinely global mechanism;
a direct union of the existing local determinants does not supply it.
Do not identify K with the zero-defined quotient and call that a
construction. No GRH/RH or positivity inference follows.

## Verification and next checkpoints

Run the pinned Lean/Mathlib v4.36.0 dependencies with
`lake env lean -DwarningAsError=true Curvy/Cubic/HeckeCompletion.lean`,
`lake build Curvy.Cubic.HeckeCompletion`,
`lake env lean scripts/audit_hecke_completion.lean`,
`lake env leanchecker -v Curvy.Cubic.HeckeCompletion`,
`python3 scripts/check_hecke_completion.py`,
and the full `python3 scripts/verify.py --replay`.
The independent Python control uses exact permutation augmentation
determinants, direct cubic root counts (304 primes through 2009),
finite complex determinant checks, real finite differences of the
archimedean and reflected signals, and rejects dropped-conductor,
single-gamma, wrong-orientation and omitted-ramified-factor variants.
These numerical tests are not constraints on actual global zeros.
Receipts and exact source head belong to the draft PR.

Next: finish all-prime reciprocity as possible; formalize the finite
regular representation decomposition and conditional analytic-order
transfer, then obtain an independently justified bound on zero counts
and safe horizontal log-derivative bounds on an explicit test class.
A clear-height existence theorem alone is inadequate. For the independent
geometry investigation, specify candidate K and comparison maps, test
them against finite-field and class-field controls, and document any
structural obstruction before moving toward infinite-height trace.
