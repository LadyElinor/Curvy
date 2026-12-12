# Verification of the primitive packet trace

The calculation starts at [11b91b9](https://github.com/LadyElinor/Curvy/commit/11b91b94bd0e7aa40e836987af71cda319852cf0).
The pinned project uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
All 54 component modules and the root passed kernel replay. The new audit
covers 75 public theorems. Their reported axioms belong to
`propext`, `Classical.choice` and `Quot.sound`.

| Module | Theorems | Formal result |
| --- | ---: | --- |
| [PacketTopology](../Curvy/PacketTopology.lean) | 2 | Finite congruence tests, primitive representatives and the explicit suspension relation imply indiscreteness. Any time map on its locally constant coefficients has trace one. |
| [CongruenceTime](../Curvy/CongruenceTime.lean) | 2 | At every sufficiently large dyadic denominator, positive odd numerators of every prescribed odd modulus class meet any given positive open interval. |
| [ResidualPeriods](../Curvy/ResidualPeriods.lean) | 6 | Finite odd-prime heights and Frobenius fixedness give the dyadic period group. An all-power fixed point has dense logarithmic periods. |
| [PrimitiveAverage](../Curvy/PrimitiveAverage.lean) | 11 | Normalization and translations determine the finite mean, which refines through surjective maps and has projection trace one. Only the positive odd power one preserves units at all odd levels. |
| [TimeCircleTrace](../Curvy/TimeCircleTrace.lean) | 4 | Absolute convergence, Poisson summation at arbitrary period, isolated signed repetitions and cancellation of intertwined transfers in the two time degrees. |
| [PrimitivePacketTrace](../Curvy/PrimitivePacketTrace.lean) | 4 | The mean of the scalar Fourier traces factors into the rational label mean and the time comb, is unchanged by refinement and has the stated point masses. A modulo-seven label test distinguishes two normalized measures. |
| [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean) | 7 | Prime-power reindexing and the absolutely convergent forward Laplace sum for complex Re(s)>1. Agreement on a real tail forces all complex multipliers to equal one, independently at every repetition. |
| [ResidualCompletion](../Curvy/ResidualCompletion.lean) | 13 | Simultaneous odd representatives, projection to endpoint values and signed Frobenius traces. A finite residue test distinguishes unit invariance from full power invariance. |
| [AbsorbingDescent](../Curvy/AbsorbingDescent.lean) | 11 | Continuous bar differential, square zero, explicit positive-degree contraction and endpoint projection in degree zero. |
| [CoefficientComparison](../Curvy/CoefficientComparison.lean) | 6 | Universal scalar factorization on finite observations, failure of a normalized extension to height functions, scalar classes for discrete descent and a cylinder on which the two normalizations differ. |
| [CoveredFiltration](../Curvy/CoveredFiltration.lean) | 9 | The maximal initial segment of witnessed levels grows without bound. Its detected trace is nonincreasing and tends to minus infinity for all odd primes through the numerical cutoff. |

The [arithmetic argument](primitive-packet-trace.md) identifies the residual
group and the Galois quotient, supplies the geometric hypotheses of
`packet_indiscrete`, and interprets finite label averages by Haar
probability and Fourier sampling by a fiberwise operator trace. It also
computes ordinary sheaf cohomology of both presentations. Those steps
are written proofs. The Lean forward identity and uniqueness result
apply directly to Mathlib's zeta function and von Mangoldt series.

## Reproduction

From the repository root obtain the [pinned cache](../README.md#reproduce).
The complete axiom list is in the [audit script](../scripts/audit_packet_trace.lean).

```sh
set -eu
lake build
for file in Curvy/*.lean; do
  name=$(basename "$file" .lean)
  lake env leanchecker "Curvy.$name"
done
printf '%s\n' 'import LeanChecker' '#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy' | lake env lean --stdin
lake env lean scripts/audit_packet_trace.lean
python3 scripts/check_cohomology.py
python3 scripts/check_specialization.py
python3 scripts/check_independent_towers.py
```

All three earlier finite test suites passed. Direct enumeration of the
multiplicative orders of 3 independently gave these small examples for
the filtration in section 4 of the note.

| Prime cutoff | Consecutive witnessed levels | First-level witnesses | Alternating sum |
| ---: | ---: | ---: | ---: |
| 13 | 1 | 2 | −1 |
| 100 | 2 | 7 | −7 |
| 1,000 | 5 | 41 | −56 |
| 10,000 | 6 | 314 | −463 |
