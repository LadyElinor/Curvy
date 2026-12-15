# Verification of arithmetic specialization and exact returns

This historical record describes the original specialization checks.
The [later counting proof](spectral-counting.md) discharges the
off-ordinate hypothesis. See the [current verification record](verification.md).

This work builds on PR #1 at `faf9d8213e5e4b0a843ecda3718ce3eb7dea90f5`.
It keeps the existing Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pins.

## What was checked

| Module | Named theorems | Scope |
| --- | ---: | --- |
| [ReturnComparison](../Curvy/ReturnComparison.lean) | 11 | Collapse, linear comparison, exact refinement and both directions of the obstruction after compression. |
| [ReversibleQuotient](../Curvy/ReversibleQuotient.lean) | 8 | Quotient by forward transients, inverse operators, universal property and survival under embedding. |
| [BranchSupport](../Curvy/BranchSupport.lean) | 10 | Row operators, uniform cutoff criterion, restriction and the trace at every signed power on finite labels. |
| [BranchObstruction](../Curvy/BranchObstruction.lean) | 6 | Bilateral shift, independence and failure of injectivity of restriction. |
| [BranchPeriodicity](../Curvy/BranchPeriodicity.lean) | 10 | Fixed classes and unique positive and inverse difference solutions on the kernel. |
| [OddDescent](../Curvy/OddDescent.lean) | 10 | Commutation, common line and surjectivity of the cubing difference on the row model. |
| [BranchWeights](../Curvy/BranchWeights.lean) | 2 | Signed cohomological trace on that line and the local product weights at every positive dyadic repetition. |
| [ArithmeticSpecialization](../Curvy/ArithmeticSpecialization.lean) | 8 | Finite-prime propagation, height and phase laws, independent invariant sector germs and survival under explicit realization hypotheses. |
| [CountingLaw](../Curvy/CountingLaw.lean) | 6 | Right-hand endpoint control, smooth term and the two asymptotic coefficients conditional on the off-ordinate estimate. |

The [mathematical note](arithmetic-specialization.md) gives the arithmetic
argument, the two different observation maps and their support conditions.
The character space, its topology, the generic occurrence of the phases,
the sheaf triangle, and the application of the analytic estimates are written
mathematics. The theorem `sectors_survive` takes the filter, the order
invariance and the occurrence hypothesis as inputs. The counting results
take `offOrdinateBound` as an input. No unrestricted spectral trace or
Riemann hypothesis is a consequence of the checks.

## Results and reproduction

All commands below completed with exit status zero in the pinned checkout.
The root project built, the 35 component modules passed individual kernel
replay and the root passed separate replay with its imports loaded. These
are separate processes. Use the [README](../README.md#reproduce) to
obtain the pinned Mathlib cache.

```sh
set -eu
lake build
for file in Curvy/*.lean; do
  name=$(basename "$file" .lean)
  lake env leanchecker "Curvy.$name"
done
printf '%s\n' 'import LeanChecker' '#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy' | lake env lean --stdin
lake env lean scripts/audit_specialization.lean
python3 scripts/check_specialization.py
python3 scripts/check_independent_towers.py
```

The new audit lists all 71 named theorem declarations. The union of
reported axioms was `propext`, `Classical.choice` and `Quot.sound`.
There was no `sorryAx`. The tests use only the Python standard library.

| Finite checks | Cases |
| --- | ---: |
| Direct cyclic-group phase lifts for heights 0 through 5 and 11 powers | 24,388 |
| Row differences checked by back substitution | 1,458 |
| Diagonal witnesses above a proposed common cutoff | 312 |
| Reductions to a kernel size coprime to a test modulus | 1,500 |
| Earlier independent-tower controls | 84 |

The finite computations check the arithmetic of the formulas and selected
edge cases. The Lean statements carry the quantifiers over arbitrary levels
and powers. The occurrence of sectors in the arithmetic space is independent
of those finite enumerations.
