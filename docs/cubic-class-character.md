# The class character of discriminant 229

Checkpoint (2026-12-31), stacked on the fully gate-verified class-number
proof at `1c0880ac5a5a0056786880a28385b4862292a62d` (PR #11).
This is the first Stage C checkpoint; it does not repeat the integral basis
or class-number proof.

## Character and actual prime ideals

[ClassCharacter229](../Curvy/Cubic/ClassCharacter229.lean) uses the actual
Mathlib class group of the ring of integers of Field229. Its order-three
generator g has order equal to the cardinality of the group, so
`generator_spans` proves that its powers exhaust the group. The map
`character229 : ClassGroup O229 →* ℂˣ` sends g to
ζ = exp(2πi/3), a primitive third root of unity. The scalar character
`characterValue229` has trivial kernel (`value_eq_one_iff`), takes values
with cube one, and sends inverse classes to reciprocal values. These are
unconditional checked statements about the concrete class group.

The input ideal certificates yield actual classes
P(3,1) and P(5,4) = g; P(3,0) and P(5,2) = g⁻¹.
A new general residue-root/norm-gcd lemma proves the norms of all four
ideals, not just their possible appearance in the small-ideal list.
`split_three_ideals`, `split_five_ideals` and their distinctness lemmas
give the two prime-ideal product decompositions. The ideal (2) is maximal
with norm 4 and principal: any maximal ideal containing it has norm
dividing 4; the previous exhaustive small-ideal classification and the
new exact norms leave only (2).

At the ramified place, put γ=2ω−1. Then
γ²=229, γ(1−ω)=ω−115, and 229+2(ω−115)=γ.
Consequently P(229,115)=(γ), its norm is 229, it is prime, and its square
is (229). Any prime containing 229 contains γ, hence equals this prime
by maximality. These facts are proved in the actual maximal order
(`ramified_principal`, `ramified_norm`, `ramified_prime`,
`ramified_square`, `ramified_unique`). Its class character is one.
Thus the ramified Hecke denominator is 1−X, not 1 or 1−X².

## Induced-character calculation

For the standard rank-two representation already in Curvy, the
three-cycle and transposition matrices are A=[−1,−1;1,0] and
T=[0,1;1,0]. Put S=[ζ,1;1,ζ]. The new theorems verify

    det S = ζ²−1 ≠ 0,
    A S = S diag(ζ,ζ²),
    T S = S T.

These identities exhibit the two conjugate character lines and the
transposition interchanging them. They are checked matrix identities on
the two generators, not an assumed isomorphism of number-field Galois
groups via reciprocity. The exact independent control enumerates the
six induced matrices and confirms their multiplication and power traces.

At a split rational prime with ideal classes c,c⁻¹,
the denominator is (1−χ(c)X)(1−χ(c⁻¹)X). The theorem
`split_orientation` shows that the ordering does not matter.
`split_principal` and `split_nonprincipal` give (1−X)² and
1+X+X² respectively, without any analytic hypothesis.
At 2, 3 and 229 the class-side factors are checked equal to Curvy's
actual cubic arithmetic Euler factors by `at_two_class`,
`at_three_class` and `at_229_class`.

## Local-to-global boundary

`ClassPlace229` models split (with a class), inert, and ramified rational
prime data; its inert and ramified branches are the principal residue-degree
two and one cases. `denominator_eq` proves all four local identities.
`ClassPlace229.agrees` is an explicit **arithmetic input**: away from
229 the actual splitting-field Frobenius must have the corresponding
identity, transposition or three-cycle conjugacy type, and the ramified
label must be at 229. This is a conjugacy condition on the actual Frobenius,
not an Euler-polynomial equality assumed as a premise.
`class_place_agreement` derives the polynomial equality from it.

Given an all-prime assignment with that agreement, `class_euler_product`
transfers the convergent product (`HasProd`) in Re(s)>1 to the existing
rank-changing cubic product at **any refinement levels**. It does not
construct that assignment from prime ideals or establish Artin reciprocity
in Lean. The finite regular and cubic product identities
(`finite_cubic_factor`, `finite_regular_factor`) hold for arbitrary
finite sets and types, including zero denominators; they require no
cancellation. They are polynomial product identities, not a proof of
analytic order transfer for Dedekind zeta functions.

## Verification and next step

Run `python3 scripts/check_class_character.py` (the normal gate includes
this control and its optimized-mode refusal), `node scripts/check_cubic_class_field.mjs`,
`node scripts/check_class_group_certificates.mjs`,
`lake env lean -DwarningAsError=true Curvy/Cubic/ClassCharacter229.lean`,
`lake env lean scripts/audit_class_character_229.lean`,
`lake env leanchecker -v Curvy.Cubic.ClassCharacter229`, and the full
`python3 scripts/verify.py --replay` gate. The exact candidate receipts
are recorded in the draft PR.

Next: state the imported all-prime reciprocity identification and Hecke
analytic hypotheses separately, including the conductor 229, the two real
gamma factors and self-dual functional equation; instantiate the
exterior-pair/EntireLayers complex and finite contour trace. The present
results contain no continuation theorem, zero estimate, independent
arithmetic cohomology construction, or RH/GRH claim.
