# Constructive finite local-to-global probability gluing (G2)

Date: 2026-12-18. This is finite rational mathematics, not an arithmetic diagram supplied by a conjectural global space.

## Checked pair construction

Let A and C be finite sets, B a common observation set with decidable equality, and p:A→B, r:C→B arbitrary restriction maps. Let f:A→Q and g:C→Q be nonnegative weights, with f normalized. Write

    m_f(b) = sum_{a: p(a)=b} f(a),   m_g(b) = sum_{c: r(c)=b} g(c).

Suppose the full pushforwards agree, with common value m(b). This implies g is also normalized, whether or not B itself is finite (the finite images of A and C suffice). Define a joint table on A×C:

    J(a,c) = f(a)g(c)/m(p(a))     when p(a)=r(c) and m(p(a))>0,
             0                   otherwise.

Nonnegativity implies every cell over a zero-mass fibre is zero. On a positive fibre B=b, summing J over C gives f(a) and summing over A gives g(c), by cancellation of m(b). On a zero fibre these identities hold because the corresponding f(a) or g(c) is zero. Thus J is nonnegative, supported on the fibre product, has exactly both prescribed marginals, and sums to one. Conversely, any joint table supported on the fibre product with those row and column sums forces equality of the pushforwards, by commuting the finite sums. No positivity is needed in this converse.

[FiniteProbabilityGluing.lean](../Curvy/FiniteProbabilityGluing.lean) formalizes this for arbitrary finite types and restriction maps; it uses Lean's rational division-by-zero convention, explicitly proving zero on those fibres. The core statements are:

- `cell_zero_of_marginal_zero`, `join_nonneg`, `join_zero_fibre`;
- `join_left`, `join_right`, `join_normalized`;
- `exists_join`, `marginal_eq_of_joint`, `exists_join_iff`;
- `join_preserves_left_view`: after a compatible attachment, the pushforward by any observation of the old assignment remains exactly unchanged.

The two-table criterion is an equivalence. It is not a uniqueness claim. The displayed conditional product is one extension, having conditional independence given the overlap; other joint laws may induce the same marginals.

## Extension along a running-intersection tree (written finite induction)

Fix finitely many variables, each with a finite outcome set. For a scope S let Ω(S) be its finite set of assignments. A normalized rational law λ_S on Ω(S) projects to any sub-scope by summing over the omitted coordinates. These projections compose (finite sum regrouping).

Take a nonempty finite family of scopes S₁,...,S_n with normalized nonnegative rational laws. Choose a parent-before-child ordering of a join tree, so every i>1 has j<i with

    S_i ∩ U_(i-1) ⊆ S_j,   U_(i-1) = S₁ ∪ ... ∪ S_(i-1).

Assume the laws agree on each parent-child intersection. (Pairwise agreement on all overlaps is a stronger sufficient hypothesis.) Induct on i. Start with λ_S₁. If the constructed law on Ω(U_(i-1)) has each prescribed old marginal, its marginal on B=S_i∩U_(i-1) is the projection of λ_Sⱼ to B, since B⊆Sⱼ. The new law agrees on B because B=S_i∩Sⱼ: Sⱼ⊆U_(i-1). Apply the checked two-table construction using restrictions to Ω(B). The compatible pairs of assignments correspond bijectively to assignments on U_i=U_(i-1)∪S_i by union of matching functions; the incompatible pairs carry zero weight. Transport the compatible-pair table along this bijection. Its projection to U_(i-1) is the old law, and to S_i is λ_Sᵢ. Consequently every old scope law persists by composition of projections (also expressed by the checked old-view preservation lemma), and the new one is attained. The induction terminates. The empty separator consists of the unique empty assignment with mass one, making the conditional product the ordinary independent product.

This proves a finite sufficient gluing criterion on a join tree in ordinary written mathematics. The general induction, scope-assignment bijection and projection-composition step are not a Lean theorem in this tranche; the arbitrary-map pair/old-view lemmas are kernel-checked. No inverse-limit, measurable-space, or set-theoretic extension is claimed.

## Cyclic controls and literature

The existing [Compatibility.no_joint_opposite](../Curvy/Compatibility.lean) rules out the three binary pair laws that each force opposite bits, although every singleton marginal is uniform. Clearing finitely many denominators transfers its natural-weight obstruction to nonnegative rational laws. Gluing the AB and BC opposite laws here forces AC to be equal. The third opposite law is impossible; the equal law gives a positive cycle supported on 010 and 101. The positive cycle is extendable despite not satisfying the join-tree hypothesis. Hence that hypothesis suffices for **all** compatible laws on an acyclic family; it is not necessary for an individual extendable family.

Read [Atserias–Kolaitis, arXiv:2009.09488v1](https://arxiv.org/pdf/2009.09488v1), §4, especially Thm. 4 (characterization for positive semirings, extending Vorob'ev's work on probability distributions); our normalized nonnegative rational special case uses ordinary field division and proves only the sufficient direction of that general acyclicity characterization. [Abramsky–Brandenburger, arXiv:1102.0264v7](https://arxiv.org/abs/1102.0264v7), §§2–3, express probabilistic global-section existence as a common law with the specified restrictions. Their framework emphasizes that compatible local data can still obstruct global realization; support compatibility alone need not imply probabilistic compatibility. This does not equate arithmetic prime-place covers with quantum measurement contexts.

## Exact regression

Run `python3 scripts/check_probability_gluing.py`. Exhaustively enumerate ordered pairs of two-bit tables with nonnegative integer counts of total 1–4, normalize as Fraction, compute overlap match independently, compare every returned extension marginal by direct filtering of union assignments, and reject mismatches. Include zero fibres, positive/negative cyclic comparisons, an arbitrary parity restriction, multi-coordinate separators, branching trees and empty separators. The 24 tree controls compare every specified local table directly. Use `python3 -O scripts/check_probability_gluing.py` to confirm deliberate refusal. The new script is added to the existing verify.py runner; no older controls removed.

## Arithmetic boundary

An actual arithmetic application needs a specified family of finite outcome spaces, restriction maps, nonnegative local laws, *full overlap pushforward agreement*, and an identified join-tree structure (or another independently proved extension mechanism). Agreement of one-variable marginals alone is not sufficient for larger separators. The conditional product is a constructive choice, not evidence that arithmetic towers are conditionally independent. Neither this result nor the reported LM+Charge work supplies the global signed distributional trace, its domain/regularization, an archimedean correction, or a spectral realization of zeta. The independent-tower inverse-return no-go remains intact.
