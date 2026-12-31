# Which spectral points survive arithmetic refinement?

**Verdict.** Reject the algebraic inverse limit of local determinant
quotients as a source for the cubic global spectrum. It retains exactly the
union of the local algebraic spectra. This remains true for compatible
families that have no single chosen entire representative. Adding reflected
denominators still cannot detect a point in the open critical strip.

[LocalLimit.lean](../Curvy/Cubic/LocalLimit.lean) starts from
[PR #20](https://github.com/LadyElinor/Curvy/pull/20) at
`0d6de5aa70e738e4559dac3ce3455d2e7ec0a9a7`. The source, action, maps and
tests of invertibility use neither a completion nor a zero list.

## Candidate and comparison problem

Write E for the ring of entire functions and X for its coordinate. For any
family of entire relations dᵢ, put

    d_S = ∏_{i∈S} dᵢ,      K_S = E / (d_S),      K = lim← K_S.

Each stage is the degree-one cohomology of multiplication by d_S on E.
For S ⊆ T the inclusion (d_T) ⊆ (d_S) gives reduction from T to S.
Lean constructs the algebra of all compatible families, the diagonal
E → K and the projections from K onto every stage. The reductions compose
and intertwine multiplication by X. In particular the projections really
are surjective, since any stage representative lifts diagonally. No
pairwise coprimality is assumed. Coincident factors can add multiplicity.

For the arithmetic input take d_p(s) = euler p (p⁻ˢ) from the splitting
field, using the fixed line at 229. The packet determinant formula
`packet_level` holds at every residue depth. The second construction
`paired_level` multiplies by d_p(1−s) and realizes both pencils at
independently chosen depths. Thus changes of residue level induce identity
maps on the determinant quotients. Adding primes uses the reductions above.
This construction retains the determinants, not the full packet cochains.

We seek a complex-linear comparison F from K to the exterior cohomology
HeckeH D with F(Xx) = X F(x), using the descended coordinate on the right.
A weaker test asks only for a nonzero map to a single generalized eigenblock
with coordinate zI+N, N nilpotent. These requirements let the source
be specified before a comparison target is chosen.

## The obstruction proved in Lean

1. **Finite stages.** The earlier [finite-product result](cubic-hecke-completion.md)
   proves d_S(z) ≠ 0 for Re(z)>0 for the forward cubic input. On any
   stage, the entire divided difference of d_S at z gives an inverse of
   X−z modulo d_S whenever d_S(z) ≠ 0.
2. **Infinite limit.** If every factor is nonzero at z, each inverse
   reduces to the unique inverse at every coarser stage. They define an
   inverse in K. Conversely a zero of dᵢ gives a nonzero evaluation through
   the singleton stage, compatible with every refinement containing i.
   Thus `unit_iff` identifies the algebraic spectrum exactly. No closure
   of this union or uniform norm bound is used.
3. **Jets.** If X−z is invertible on the source, any intertwiner into a
   block with Nⁿ = 0 vanishes. Write each source vector as (X−z)ⁿ times a
   vector and apply the map. This rules out even a single nonzero readout
   at that point, including higher multiplicities.
4. **Actual target.** Given a HeckeCompletion, evaluation at each zero
   descends through the exterior differential. Every comparison misses
   that evaluation when the source shift is invertible. For a nontrivial
   HeckeH D the entire symbol has at least one zero, since a nowhere-zero
   symbol would have an entire inverse. Reflection puts some zero in
   Re(z)>0, including when a zero is on the boundary. Hence no surjective
   generator intertwiner exists from the forward arithmetic or class source.
   No growth assumption is used. For the paired source the conclusion
   concerns each **open-strip** zero. The proof leaves both boundaries open.

## Controls and their limits

* **Class field.** Use the actual [residue assignment](cubic-residue-bridge.md)
  and the class character. The four denominators are (1−X)², 1−X²,
  1+X+X² and 1−X. They are nonzero for |X|<1. This proves the class-side
  obstruction independently of reciprocity. Equality of the arithmetic
  and class input families is proved given NormReciprocity. The equality
  remains conditional even though their obstruction is the same.
  At z=0 the arithmetic factor at 229 vanishes, yielding a genuine
  boundary evaluation.
* **Finite field.** For the [curve over F₅](finite-field-positive-control.md)
  use the single global numerator 1+3T+5T² with T=5⁻ˢ. Lean identifies
  the rational polynomial specialization, constructs a root from
  T=(−3+i√11)/10, and proves that a nonzero intertwining evaluation exists
  at positive real part. The arithmetic interpretation of that numerator
  uses the classical point-count theorem. Supplying the global numerator
  is strictly more information than supplying the separate orbit factors.
* **Independent exact control.** Run `python3 scripts/check_local_limit.py`.
  It uses rational polynomial division with one formal variable, not a
  substitution equating different p⁻ˢ. At 2, 3, 7, 37 and 229 it checks
  cubic root counts against a finite quadratic norm search. It tests all
  32 subsets, 1,024 nested triples and 729 inverse restrictions at three
  rational points. A repeated root has order five in the full toy product.
  Truncating an inverse or lifting a vanishing representative unchanged
  fails. The control counts nine curve points and checks the numerator is
  coprime to 1−Tᵈ for degrees 1 through 64. Inserting the numerator by
  hand forces agreement. None of these finite checks proves reciprocity.

## Decision after the bounded investigation

The finite-prime result alone did not settle passage to a limit. The new
argument settles this specific algebraic inverse system and its reflected
variant. It does not exclude spaces with global relations across primes,
an operator domain requiring uniform estimates on inverses, or other
infinite-rank constructions. Such choices need an independent arithmetic
definition. Merely inserting the desired numerator, zeros or a completed
function into the source would beg the comparison question.

Two separate directions remain for review. One is the arithmetic proof
of the split norm criterion and the continuation and growth hypotheses
in the [conditional trace](cubic-height-trace.md). The other is a new
geometric source with a specified domain or global relation. Test any
proposal first for failure of the compatible inverse argument, then for
nonzero comparison maps and matching multiplicities. Failure of an inverse
argument alone would not establish a spectrum. No RH, GRH or positivity
conclusion follows.
