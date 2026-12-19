# Bounded arithmetic-geometry integration — synthesis and release boundary

Scope: G0–G7 of the separate prime-gas and global spectral
geometry research branch, draft [PR #3](https://github.com/LadyElinor/Curvy/pull/3),
stacked on drafts #2 and #1. This is a synthesis of finite deliverables,
not readiness to merge or a new proof of RH. See the
[checkpoint](research-integration-checkpoint.md) for exact commit,
command, audit and replay scopes; the final gate is separate from this
document. No change to the Lean/Mathlib pins was needed.

## What survived the gates

| Claim | Evidence and file | Boundary |
|---|---|---|
| G1: prime gas is a probability law for β>1; log partition coefficients are q^k/k, and multiplying by k log p recovers the prime-power coefficient. | [PrimeGasRecurrence](../Curvy/PrimeGasRecurrence.lean): `repetition_weight`, `geometric_satisfies`, `expRec_unique`, `expRec_iff`; [exact control](../scripts/check_prime_gas.py), [analytic bridge](prime-gas-dirichlet.md). | Lean is rational finite coefficient recurrence. Absolute convergence, normalization and termwise differentiation are mathematical arguments in prose in the convergent half-plane; not a checked analytic continuation of a Gibbs law. |
| G2: two nonnegative rational tables over finite restriction maps can be joined iff marginals agree; zero shared fibres need no division. | [FiniteProbabilityGluing](../Curvy/FiniteProbabilityGluing.lean): `join_left`, `join_right`, `join_normalized`, `join_preserves_left_view`, `exists_join_iff`; [control](../scripts/check_probability_gluing.py), [join-tree induction](finite-probability-gluing.md). | Pair theorem checked; running-intersection tree induction in prose and finite exact tree controls. Cyclic consistency is insufficient; neither arbitrary choice-free charges nor signed distributions follow from this nonnegative finite gluing. |
| G3: local multiplicative shells under mass log p align with explicit-formula coefficients after a signed half-density twist. | [AdelicShellAlignment](../Curvy/AdelicShellAlignment.lean): `integral_on_shell`, `raw_shell_pair`, `signed_shell_pair`, `packet_integral`; [control](../scripts/check_adelic_shells.py), [alignment](adelic-shell-alignment.md). Existing PacketPrimeTrace and explicit formula not duplicated. | Assumed shell mass, not constructed global Haar trace. Additive local sum differs from positive product of independent image fractions; mixed support exclusion is a real constraint. Unit-shell regularization, archimedean/identity terms and global trace require independent treatment. |
| G4: genus-one finite-field positive control has both a rational zeta arithmetic model and an external geometric realization. | [FiniteFieldCurve](../Curvy/FiniteFieldCurve.lean): `affine_count`, `discriminant_nonzero`, `power_sum_recurrence`, `traceRec_eq_power_sum`, `predicted_counts`, `reciprocal_numerator`, `reciprocal_denominator`, `no_pole_cancellation`; [independent counts](../scripts/check_finite_field_curve.py) F₅ through degree 5; [Deninger positive-control guide](finite-field-positive-control.md). | Algebra and base count checked, extension counts exact finite regressions. Frobenius trace/cohomological geometry from external source theorem under its hypotheses; not a lift to Spec Z. |
| G5: finite divided-difference correction can be weighted-symmetric and yield a highly accurate prime-input block spectrum. | [FiniteSpectralQuotient](../Curvy/FiniteSpectralQuotient.lean): `entry_symmetric`, `commutator_entry`, `perturb_null`, `twisted_null`, `weighted_entry`, `weighted_symmetric`; [exact determinant control](../scripts/check_spectral_triple.py), [experiment and frozen data](spectral-triple-experiment.md). | Six algebraic implications checked with explicit hypotheses; 36 exact sample matrices and 108 determinant controls. Full numerical grid resolves 9/9 at 120/180 digits, 0/9 at 30/60; not validated intervals or a proof of ground-state simplicity, convergence, exact multiplicities or RH. Unperturbed tail remains and must not be mistaken for zeros. |
| G6: external ERH proof technology supplies a narrow quantitative finite isolation lemma and exact nontransfer diagnoses. | [PrimeLogSeparation](../Curvy/PrimeLogSeparation.lean): `log_separation`, `unique_near_log`; [pinned external source comparison](erh-lemma-transfer.md). | Independently checked on Curvy's pins. External kernel/statement reports are attributed; no imported RH theorem. Different weights, domains, maps and quantifiers prevent automatically reusing tensor-price or excess theorems in Curvy. |

G0 verification refers to exact trees, never to a moving branch name. All
changed theorem modules have corresponding topic audits, use the standard
axioms only when checked, and are added to the root. The exact
candidate full gate must include every original control, the additional
spectral rational and frozen-receipt integrity controls, optimized-mode refusals, Lake build, all-module
and topic audits, each individual kernel replay and the root replay.
The optional numerical script is separately exercised; it refuses -O too.
Nothing in numeric results discharges a Lean hypothesis.

## Interpretation: four distinctions that carry forward

1. **Occupation is not spectral occurrence.** For β>1, under the zeta
   measure the valuation at prime p is geometric: P(v_p=k)=(1−p^(−β))p^(−kβ).
   P(v_p≥1)=p^(−β); E[v_p]=1/(p^β−1). The latter, not the probability,
   equals 1/3 for p=2 and 1/8 for p=3 at β=2. Coordinate independence and
   the compound-Poisson jump weights describe the real convergent Gibbs
   law; ζ(s) outside this half-plane is a different analytic object.
2. **Coherence is not positivity or global realization.** Local
   probability tables extend under a precise tree condition; cyclic
   parity gives a counterexample. Signs, half-densities and return
   distributions are additional structure. A finitely additive charge
   compatible with Lebesgue measurability in a choiceless setting
   (even if externally established) does not construct Curvy's
   compatible Haar/trace geometry. No claim about the independent
   set-theory manuscript is promoted by G2.
3. **Geometric success needs the right algebra and normalization.**
   The finite-field case has Frobenius, closed orbit counting, a
   degree-two trace recurrence and source-supplied cohomology. By
   contrast independent prime circles/towers lack the correct
   spectral count and additive prime-power support; product fractions
   can generate unwanted mixed-prime data. Twisting local measures
   gives a necessary coefficient convention, not a global flow.
   CCM finite quotients use a non-Euclidean metric with the radical
   removed; ignoring this geometry or a poorly resolved ground vector
   ruins the spectral experiment.
4. **Checked proof is a typed statement, not permission to promote a
   different claim.** The local finite log-distance lemma is useful
   in its own right. Externally reported ERH checks do not verify
   Curvy's independent stronger estimates, geometric model or proposed
   comparison maps. The same principle applies to exact finite
   counts and numerical spectra.

## Terminal boundaries of this bounded programme

The finite implementation gates have deliverables or documented
nontransfers. G7 closes only after exact candidate verification and
checkpoint read-back, not after another open-ended search. No
mathematical conjecture is classified as solved by this synthesis.
Useful **future questions requiring separate instruction**, not
repeated automation tasks:

- Rigorous interval enclosures at one fixed CCM setting (X=10,N=8):
  smallest gap, even normalization, weighted quotient and determinant;
  then control N→∞ at fixed X and a separate X limit. Mere additional
  decimal precision cannot prove either limit or the infinite ground-state
  hypotheses.
- Construct a map from local adelic shells to the candidate global test
  space preserving signed trace, the regularized identity/archimedean
  terms and spectral counting. Prove convergence and exclude mixed
  support; finite-field Frobenius does not supply it.
- For ERH reuse, define a centred tensor view embedding of Curvy
  integer blocks, tests and low signals with matching arithmetic weights
  and uniform eventual/frequent quantifiers. Two independent estimates
  of the same price would be needed; no such map was established.
- For larger local-to-global models, identify actual positive measures
  and running intersection or a different verified coherence condition,
  not arbitrary gluing by pairwise agreement.

This branch remains draft-only; its stack, main and unrelated projects
are unchanged by this programme.
