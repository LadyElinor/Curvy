# Compatible laws, exactness, and the inverse-return obstruction

Research note, 16 December 2026. This is a conditional comparison, not a proof of the Riemann hypothesis or of the new set-theoretic preprint.

## 1. What the source actually establishes (as claimed in the manuscript)

The pinned LM+Charge [manuscript](https://github.com/elliotglazer/astra-6-3-math/blob/lm-charge-v1.0.0/lm-charge/manuscript/charge-and-lebesgue-measurability.tex) (Git blob 5444640e936041147b1432dabd8a199a87b4e0df) states relative consistency results for a finitely additive atomless probability on all subsets of the integers together with universal Lebesgue measurability (with or without DC). Its new claim is that adding Charge does not increase the known consistency strengths of LM. The [release verification record](https://github.com/elliotglazer/astra-6-3-math/blob/lm-charge-v1.0.0/lm-charge/verification/RELEASE.md) describes author verification and same-family AI reviews; it is not independent peer review or kernel checking. We inspected the exactness criterion, not the entire proof.

Theorem 6.1 is conditional on the Section 4 chart-system structure and two nontrivial premises:

- (A) For every nonzero limit ordinal theta there is an eventually compatible sequence of families of unary laws on marked partitions with ordinal tags (minimum tags escape and mesh tends to zero). The eventual threshold is uniform over the input lists, arities and tests at each occurrence/distinguished edge; it is not necessarily one threshold across the whole system. The kernels obey projective deletion identities; distinguished edges require uniform control over specified compact sets.
- (B) Every exactly compatible family on types of rank at most k extends to an eventually compatible sequence on the entire system, with **every** approximant on the old types obtained from the old law by finitely many smoothings (possibly none). Smoothing preserves the specified histogram readings. It provides Hilbert norm limits when the outer law has them.

The proof uses associative projective substitution kernels, variance bounds, transfinite tower closure, a minimal left ideal and rank induction to obtain exact scalar compatibility and Hilbert norm limits with a prescribed root charge. These are specific hypotheses and constructions; neither ordinary overlap agreement nor bounded finite experiments warrants applying this criterion elsewhere. In particular, exact scalar compatibility is not equality of every full law.

## 2. Checked finite controls

[Compatibility.lean](../Curvy/Compatibility.lean) contains nine theorems: a common eventual threshold for a finite list of tests, its failure for an infinite family, literal gluing iff functions agree on overlap, invariance through any finite smoothing sequence, persistence of a preserved mismatch, uniform one-bit marginals of opposite-pair laws, nonexistence of a common three-bit joint table, dyadic growth and exclusion of positive rational masses under all dyadic bounds.

For example, all three pairs AB, AC, BC can individually have mass 1/2 at 01 and 10 and zero at 00 and 11. They agree on every shared one-bit marginal. Any joint law would require A != B, A != C and B != C almost surely; this is impossible. Directly, the AB=01 mass is positive, but AC=00 forces w010=0 and BC=11 forces w011=0. The Lean theorem uses nonnegative integer weights; clearing denominators handles rational laws and the displayed nonnegativity argument applies to real laws. A positive control takes AB and BC opposite, AC equal, with joint law supported on 010 and 101. No claim is made that this is a Lean formalization of Theorem 6.1 itself.

## 3. Application: extending independent tower Haar marginals cannot rescue the trace

In [IndependentTowerTrace.lean](../Curvy/IndependentTowerTrace.lean), the finite quotient inverse compression has trace 2^(-rm) for r independent dyadic towers and a return of depth m >= 1. Forward trace is 1 in the existing model. The inverse trace is multiplied by 2^(-m) on adjoining an independent tower. This is numerical equality with image fraction in this particular model, not a general identity of trace and image measure.

Let X be the countable product of dyadic integer groups Z_2. Assume a nonnegative finitely additive probability mu on all subsets of X agrees with every finite joint product-Haar marginal. For fixed m >= 1, let C_r be the cylinder in which the first r coordinates lie in 2^m Z_2, and C the intersection of all these cylinders (the full inverse-return image). Then mu(C_r)=2^(-rm) and C is contained in every C_r. Monotonicity gives 0 <= mu(C) <= 2^(-rm) for every r, so mu(C)=0. The argument requires only positivity, monotonicity and these finite marginals, **not countable additivity, choice, or continuity from above**. The same proof applies whenever the specified positive monotone extension measures C. The rational mass sublemma is kernel checked; the real-valued monotonicity argument is the written argument above.

Thus even a charge on the full product preserving independent finite Haar laws cannot assign a positive image weight to C. A diagonal correlated law on r bits preserves every one-coordinate uniform marginal, yet gives mass 1/2 to the all-zero word instead of 2^(-r). It is a counterexample to inferring independence from one-coordinate marginals, not evidence that arithmetic towers have diagonal correlation. A nonzero coefficient needs a different joint law, a different trace theory, or modified comparison maps, derived independently from arithmetic. In particular multiplying the inverse by 2^(rm) changes its normalization and composition and does not solve the stated normalized problem.

## 4. Limits of generalized averaging

Let L be any positive unital linear functional on bounded real sequences vanishing on finitely supported sequences, as furnished by a charge. If t_r tends ordinarily to zero, split it into a finitely supported head and a tail with sup norm at most epsilon. Positivity and unitality give |L(t)| <= epsilon, hence L(t)=0. The inverse sequence t_r=2^(-rm) therefore has zero generalized limit under every such L. A medial limit adds an integration-interchange property for suitable uniformly bounded sequences on complete probability spaces; it does not change ordinary limits, yield trace-class operators, justify unbounded rescaling or supply countable additivity. No application of the set-theory consistency result to the zeta zeros follows.

## Research gates

- Produce an independently specified arithmetic diagram with laws, restriction and transfer maps. Establish full joint marginals or derive their failure from arithmetic rather than choosing correlations to fit the answer.
- For a smoothing strategy, state precisely which observables are invariant, prove projective/associative substitution, compact-test uniformity and both extension hypotheses or supply a new theorem with sufficient hypotheses.
- Define the global trace and its domain, convergence, invariance under descent, cyclicity/additivity where appropriate, and normalization. Compare signed coefficients at log 2, log 4, log 3, log 6; require multiplicity-one and the archimedean factor, poles and spectral support in the actual arithmetic model.
- Keep the established Euler partition identity (real beta > 1) and prime occupation independent-geometric law separate from the unresolved global spectral geometry. The no-go result rejects the independent normalized image-mass route only.

## Verification receipt

Nine finite-control theorems compiled under Lean 4.36.0 with warnings as errors; axiom audit lists only propext and Quot.sound (or no axioms), no sorryAx. The exact Python control enumerated 8,517 joint tables, 30 phase grids, 1,106 positive rational exclusions and six marginal comparisons; it rejects optimized Python. The new standalone module and its import/audit were compiled locally. Full repository Mathlib build, full replay and remote CI remain distinct checks; this note does not assert their success.
