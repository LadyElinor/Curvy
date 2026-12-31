# Why the standard factor occurs twice

This checkpoint starts from [PR #18](https://github.com/LadyElinor/Curvy/pull/18)
at `1198f31ac32eebff838fdfa3b19a1de99f20f903`. It supplies the representation
calculation behind [the order comparison](cubic-order-transfer.md).
The code is [Regular.lean](../Curvy/Cubic/Regular.lean) in
`Curvy.CubicField.Regular`.

## One basis for the whole group

Use [galoisEquiv](../Curvy/Cubic/Galois.lean) to label the splitting group by
G = S₃. Put V = ℂ² with [the standard action](../Curvy/Frobenius/RankTwo.lean)
ρ on differences of roots. The regular action sends f(h) to f(g⁻¹h).
On the six point masses define the linear map

    T δ_h = (1, det ρ(h), ρ(h)e₀, ρ(h)e₁).

Lean proves that det ρ is sign and that T intertwines every left translation
with the same four blocks 1, sign, ρ, ρ. To recover f(g), translate by g⁻¹
in the target, add the two scalar coordinates and twice the trace of the
two columns, then divide by six. This works because the functional takes
value six on T δ₁ and zero on the five other images. Injectivity and equal
dimensions give an equivalence. This proves a simultaneous decomposition
even when individual determinant pencils are singular.

## From inertia to a convergent product

Conjugating the entire pencil by T gives the determinant identity at
every good prime with the [actual permutation](../Curvy/Cubic/Returns.lean).
At 229, label the colliding roots first using
[an adapted frame](../Curvy/Cubic/Inertia.lean). The sign coordinate
vanishes on invariants and each standard column lies on the diagonal.
The map (a,b,c) ↦ T⁻¹(a,0,(b,b),(c,c)) is injective and its range equals
the full inertia-fixed space. Every arithmetic lift acts there as identity
since the decomposition group equals inertia. Thus the restricted
denominator is (1−X)³. Taking the six-dimensional determinant of a lift
before restriction would give a different answer.

For all primes, write E for the existing cubic denominator, S for the sign
denominator (one at 229), and R for the regular determinant with the
three-dimensional restriction at 229. Lean proves

    R_p(X) = (1−X) S_p(X) E_p(X)².

For Re(s)>1, regular_product proves the unordered product of the inverses
R_p(p⁻ˢ)⁻¹ converges to ζ(s) times the sign-circle product times right(D,s)²
for every level assignment D. The proof combines the zeta Euler product
with [the Frobenius product](../Curvy/Frobenius/Global.lean) and
[the two cubic circles](../Curvy/Cubic/Products.lean).
It needs no split reciprocity or continuation assumption.

Identifying this product with the Dedekind zeta function of the splitting
field still requires the prime-ideal comparison in Lean. The sign product
also needs its arithmetic and archimedean identification for the completed
formula. The [split-prime criterion](cubic-residue-bridge.md), the inputs to
ExteriorComparison, quantitative contour bounds and independent global
cohomology remain open. No location or positivity claim follows.

## Reproduction

Use the pinned Lean 4.36.0 and manifest, including mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a built checkout run

```sh
lake env lean -DwarningAsError=true Curvy/Cubic/Regular.lean
lake build Curvy.Cubic.Regular
lake env lean -DwarningAsError=true scripts/audit_regular.lean
lake env leanchecker -v Curvy.Cubic.Regular
python3 scripts/check_regular.py
```

The [exact integer control](../scripts/check_regular.py) transports
three-coordinate differences and computes determinants by permutation
expansion. In lexicographic order det T = −54. It tests all six actions and
all three inertia subgroups with both lifts, at X from −3 through 3.
Replacing left multiplication by right multiplication preserves every
tested determinant but breaks the intertwiner for all five nonidentity
elements. Dropping a standard copy and retaining a spurious ramified sign
factor also fail. These are finite regression checks. The proof for
arbitrary complex X is in Lean.
