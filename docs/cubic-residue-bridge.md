# The remaining split-prime comparison at discriminant 229

[ResidueBridge.lean](../Curvy/Cubic/ResidueBridge.lean) builds on
[PR #17](https://github.com/LadyElinor/Curvy/pull/17) at
`4764c9d34ee2ae7d6829343397d309906ff92154`.
The input representation comes from the [actual cubic places](../Curvy/Cubic/Places.lean)
and the [class character](cubic-class-character.md) on the
[verified quadratic order](class-number-229.md).

## Exact reduction

Let Q(p) say that r² = r + 57 has a solution modulo p, C(p) that
x³ − 4x + 1 has a root modulo p, and N(p) that some integers a,b satisfy
|a² + ab − 57b²| = p. The theorem `all_places_iff` proves

    (∀ p, (residuePlace p).agrees p) ↔
      (∀ p ≠ 229 with Q(p), N(p) ↔ C(p)).

Both quantifiers range over rational primes. The left side is actual
Frobenius conjugacy agreement in the precise sense of PR #12. The right
side is the remaining arithmetic proposition `NormReciprocity`. The
equivalence is unconditional. A proof of the right side for every split
prime is still needed in Lean. The theorem does not construct a full
oriented Artin map. An inverse pair of classes gives the same denominator.

## Checked arithmetic

* For p ≠ 229 the three reduced roots are distinct. The fixed field of
  p-th powering in the residue field is its prime subfield. Thus the
  cubic has a root modulo p exactly when Frobenius fixes a label.
* The Vandermonde product of root differences squares to 229. Frobenius
  fixes it for the identity and the two 3-cycles, and negates it for the
  three transpositions. At odd good primes it lies in the prime field
  exactly when Q(p) holds, by completing the square. The case p = 2
  uses direct residue arithmetic and the previously proved transposition.
* When Q(p) fails, the principal ideal (p) has norm p² and is maximal.
  A larger proper maximal ideal would have norm p, hence a quadratic
  root by evaluation. The actual transposition gives the correct inert
  denominator unconditionally. At 229 the assignment uses the separately
  checked ramified branch, without a separability argument.
* Given any integer lift r of a quadratic root, the ideal (p, ω−r) is
  exactly the evaluation kernel. Its norm is p, independent of any gcd
  condition on the chosen lift. It is prime by the prime-norm criterion.
  Principality implies N(p). Conversely the product of a+bω and
  −a−b+bω is the negative of the norm. One factor belongs to this prime
  ideal, and equality of norms proves it generates the ideal. This works
  for either choice of root. Moreover N(p) always implies Q(p).
* For Q(p) at good p the only possibilities are the identity and a
  3-cycle. Here C(p) distinguishes them. The theorem `split_agreement`
  reduces the class comparison to principality iff C(p).
  `norm_reduction` identifies that input with NormReciprocity.
  `residue_product` then gives the conditional HasProd comparison at
  every level on Re(s)>1. Analytic continuation remains separate.

## Independent bounded control

[check_residue_bridge.py](../scripts/check_residue_bridge.py) computes
Frobenius in the quotient by the cubic, using the basis 1,x,x².
A singular multiplication matrix for x^p−x detects a cubic root because
the two polynomials have nonconstant gcd exactly in that case. The
determinant of Frobenius is compared with the discriminant character at
odd good primes. Direct root enumeration through 500 cross-checks this
algorithm. At 229 Frobenius on the nonreduced quotient is singular.

The independent norm search uses the unit η = (15+√229)/2 of norm −1.
Given a witness, multiply it by a unit power so its first absolute
embedding divided by √p lies in [1/√η,√η]. The second ratio is its
reciprocal. The difference of the two embeddings has absolute value
|b|√229, at most √p(√η+1/√η). Squaring gives a factor η+2+1/η < 19.
Negating if necessary makes b nonnegative. Testing both signs of the
norm and the discriminant square (2a+b)² = 229b² ± 4p is therefore
sufficient. This balancing argument is written mathematics. The Lean
reduction quantifies over all integer witnesses.

The control finds 2,581 inert, 1,710 nonprincipal split, 841 principal
split and one ramified prime among all 5,133 primes through 50,000.
At 3 the square discriminant alone would falsely predict principal
splitting. At 7 a cubic root alone would falsely predict norm
representation. The split hypothesis and exceptional place are essential.
This computation cannot imply the universal criterion.

## Reproduction

Use the pinned toolchain and manifest. Run the following from the project root.

    lake env lean -DwarningAsError=true Curvy/Cubic/ResidueBridge.lean
    lake build Curvy.Cubic.ResidueBridge
    lake env lean -DwarningAsError=true scripts/audit_residue_bridge.lean
    lake env leanchecker -v Curvy.Cubic.ResidueBridge
    python3 scripts/check_residue_bridge.py
    node scripts/check_cubic_class_field.mjs
    CURVY_REPLAY_JOBS=4 python3 scripts/verify.py --replay

The full gate includes the new Python control and optimized-mode refusal.
No trace limit, independent global cohomology, positivity or RH/GRH claim follows.
