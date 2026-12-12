# Verification record for higher cohomology and supports

This extension starts from [4e690f6](https://github.com/LadyElinor/Curvy/commit/4e690f6638bae9db435012d82a11f81aae0946c9)
on draft PR #1. Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are unchanged.

## Proof boundary

The [mathematical argument](higher-cohomology-and-support.md) specifies
the arithmetic space, support families and additional odd-power complex.
The eight Lean modules have 33 named theorems.

| Module | Count | Machine-checked result |
| --- | ---: | --- |
| [FrobeniusWitness](../Curvy/FrobeniusWitness.lean) | 5 | An injective sequence of prime divisors with exact order of 3 for every specified positive phase exponent, and the powering calculation in a monoid. |
| [OddCohomology](../Curvy/OddCohomology.lean) | 4 | Degree-one cycles modulo boundaries for commuting differences, injection of a full product into that quotient, fixed-point tests for germs and persistence of the test modulo forward transients. |
| [CohomologyTrace](../Curvy/CohomologyTrace.lean) | 3 | A product in germ cohomology assuming arithmetic realization, scalar contraction in degrees zero and one, and the signed trace of one line minus the finite detected range under a return fixing it. |
| [HeightBoundary](../Curvy/HeightBoundary.lean) | 4 | The two-height primitive including either infinite height, its other components and the single finite-height increment. |
| [DiagonalBoundary](../Curvy/DiagonalBoundary.lean) | 3 | A simultaneous scalar primitive and the arbitrary two-index array boundary as eventual identities, with explicit uniform increment and cutoff hypotheses. |
| [KoszulReduction](../Curvy/KoszulReduction.lean) | 5 | Finite-height predecessor summation, commutation, cycle reduction and boundary projection for the two-component differential, and scalar contraction in arbitrary degree. |
| [CohomologySupport](../Curvy/CohomologySupport.lean) | 5 | Removal of a closed sector under a closed projection on its support, vanishing in the fiber filter, and the exact finite-support kernel of the constant degree-one map under recurrence and height hypotheses. |
| [SectorCutoffs](../Curvy/SectorCutoffs.lean) | 4 | Sum over all phase exponents through a cutoff using actual prime order labels, infinitely many first-sector witnesses, extension to any integer target and a nested exhaustion realizing an arbitrary sequence. |

The theorem `sector_product` uses the space of all function germs and
assumes the indicated fixed points in every neighborhood. The argument
for locally constant germs uses the same test, because even unrestricted
primitives would have to pass it. The geometric realization of these
points, clopen root tests, preservation of local constancy, sheaf
cohomology, spectral sequence, higher-degree wedge argument, inverse
limits and solenoid detection are written proofs. No identification of
Deninger's suspension with the odd-power complex is an input to Lean.

The formula in `SectorCutoffs.arbitrary_exhaustion` is unconditional
arithmetic. Interpreting it as a sum of traces uses the finite scalar
image calculation in the note. Neither the full cohomology nor a
regularized trace is computed by that theorem.

## Checks and reproduction

Use the pinned dependency cache in the [README](../README.md#reproduce).
The project built and the 43 component modules and root passed separate
kernel replay. The [declaration audit](../scripts/audit_cohomology.lean)
reported only `propext`, `Classical.choice` and `Quot.sound` across all
33 theorems. No additional axiom or placeholder was found.

```sh
set -eu
lake build
for file in Curvy/*.lean; do
  name=$(basename "$file" .lean)
  lake env leanchecker "Curvy.$name"
done
printf '%s\n' 'import LeanChecker' '#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy' | lake env lean --stdin
lake env lean scripts/audit_cohomology.lean
python3 scripts/check_cohomology.py
python3 scripts/check_specialization.py
python3 scripts/check_independent_towers.py
```

The [finite tests](../scripts/check_cohomology.py) use only the Python
standard library. They check formulas and boundary cases independently
of the Lean proofs.

| Calculation | Cases |
| --- | ---: |
| Small cyclotomic prime divisors | 12 |
| Root lifts in finite cyclic groups | 11,072 |
| Principal-depth shifts and coprime actions | 46,544 |
| Components of summed pair primitives, including one infinite height | 7,791 |
| Finite-modulus recurrence tests | 225 |
| Stages of three nested exhaustions with prescribed signed sums | 36 |

The finite script also checks labels at 5, 7, 13, 19 and 73 and the
signed sums for phase orders 3 and 9. The preceding specialization and
independent-tower tests passed again.
