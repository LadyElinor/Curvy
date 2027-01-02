# Which arithmetic prices survive a change of stage?

2 January 2027 · [Curvy #39](https://github.com/LadyElinor/Curvy/pull/39) · [Upstream Lean source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/ArithmeticIntersections) · [Receipt](epoch-receipt.json)

A proposed refinement must pass a numerical test. Take two certified
stages over the same compact group, each priced by its own family of
arithmetic wires. For any profile fitting both selected packets, compare
the two arithmetic heights after the width, rank and moment corrections
below. **One unequal value rules out a length-preserving equivariant
predicate map carrying all the slots of the first stage to the second.**
This is a necessary condition. No counterexample to an upstream map or
construction of a map from the equalities is claimed.

The [previous audit](wire-energy.md) left two interfaces as hypotheses.
This checkpoint uses both concrete constructions, retaining more of the
output than the usual energy projection does. It also compares ranks
separately, since the definition of indiscernibility only tests lengths.

## A test that uses arithmetic heights

Write $p$ for a parent packet, $w$ for its size, $r>0$ for the rank of
the bundle at its level, and $H_p(f)$ for the height of its arithmetic
slot. A profile has mass $m$ and moment $t$. In extended nonnegative
reals define

$$
C_p(f)=w\,(H_p(f)/r), \qquad
X_p(f)=C_p(f)\mathbin{\dot{-}}[(w-m)t]_+ .
$$

Here $[x]_+=\max(0,x)$ and dotted subtraction is truncated at zero.
The correction is finite, even when the price is infinite. In
[EpochPrice.lean](EpochPrice.lean), `curvyCharge_eq` first identifies
$C_p(f)$ with the common height function $h(w,f)$. The arithmetic
identity at epoch zero divides out the bundle rank. The energized
stage identity multiplies the gauge by the parent width. For $m<w$,
`curvyExcess_eq` yields $X_p(f)=E(f^\sharp)$, the energy of the
profile signal.

For a second packet of size $v$, take an earlier history $b$ of mass
$s$ supported strictly before epoch $i$. If $m<v-s$, `curvyHistory`
gives

$$
v\,\mathrm{gauge}_i(\mathrm{slot}_q(b+\delta_i f))
\mathbin{\dot{-}}[(v-s-m)t]_+ = X_p(f).
$$

Only the correction uses the residual width. This equality covers
arbitrary histories meeting the support and room conditions, including
empty history. Neither the critical boundary nor an arbitrary signal
outside the profile class is covered by this argument.

## From triangle ranks to a comparison map

In `Packet/Slots/Triangle.lean` the number $N(f,d,e)$ is the supremum
of triangle sizes over charts of widths $d,e$ on distinct wires. The
triangle uses the span of tiles from all epochs. `Packet/TailBasic.lean`
defines

$$
J(f)=\sup_{d>t,\ e>m} [N(f,d,e)-dm-t(e-m)]_+ .
$$

[EpochCertified.lean](EpochCertified.lean) retains the `Certificate`
which `Certification.energization` normally discards.

* On Jordan profiles `curvyIntercept` proves $J(f)=X_p(f)$.
  `curvyInterceptIff` compares two such values even at different fitting
  widths, with separate source and target arithmetic.
* For **every** fitting profile, the corresponding value is
  $\operatorname{relax}(J)(f)=X_p(f)$. Relaxation takes the infimum
  of limits of $J(f_n)$ along Jordan profiles converging in the weighted
  sense of `Profile.WTendsto`. The direct proof `curvyRelax` uses lower
  semicontinuity for one inequality. For finite energy it uses a bounded
  Jordan recovery sequence and a convergent subsequence of intercepts for
  the other. Infinite energy is handled by the extended order. This proof
  only needs the height law and the certificate's Jordan identity.
  Equality to the raw supremum off the Jordan class is left open.

[EpochRefinement.lean](EpochRefinement.lean) assumes a `NomEmb` and
`T.slots.map e.toHom = U.slots`. The former preserves the predicate
operations, length and symmetry action. The latter fixes the slot
indexing. No gauge preservation is assumed. In `Slots.number_map`,
continuity of the map on cuts carries the bounded span through the map
(`SlotMap.lean` and `Cut/CutMapSpan.lean`). Therefore the two number
functions agree. Their relaxed intercepts agree too. `curvyNominal`
deduces equality of energies on all profile signals, and
`curvyObstruction` gives the numerical test above. Nothing here
constructs such a map between distinct marked groups.

## How the stage is built

The source files below are relative to `ArithmeticIntersections`.
The receipt distinguishes compiled reference paths from this reading of
the surrounding proof.

1. `Epoch/Placement.lean`, lines 33–175, chooses finite-support
   placements. Every finite collection of tests depending on earlier
   coordinates is met by choosing times in order. An ultrafilter over
   finite test sets gives `orderFrame`. Gaps tend to infinity. Subtraction
   of the time at zero restricts the clock comparison to functions
   invariant under simultaneous translation.
2. `Epoch/Source/SourceIndisc.lean` evaluates a finite predicate term by
   merging profiles along each clock, then taking a limit of lengths.
   `Epoch/Translation.lean` and `Epoch/Echo.lean` justify translation
   invariance through specialization, approximation, and the exactness
   statements for fresh and active slots. `Epoch.indisc` applies
   `clock_indisc`. In `Packet/SlotBase.lean` the conclusion compares
   strictly increasing embeddings of finite ordered labels.
3. `Epoch/Assemble.lean` supplies the horizon windows. In
   `Epoch/Bands.lean`, `band_scale` uses the motion's horizon law
   to get cell area times $\max(d,0)$. In `EpochTheory.lean` the
   zero slot is diagonal, the gauge at zero recovers the source gauge,
   and `Outcome.gauge_image` gives the rank divisor. The compiled
   `epochTheory` proof reaches `Packet.outcomeAPI`, space ultraproduct
   existence, the clock comparison and these price identities.
4. `Packet/CertificationVia.lean` takes a further diagonal ultrapower
   indexed by the natural numbers. The construction uses gauge saturation
   and stabilization there. `Rows.certify_sat` combines price data,
   row bounds and payments. `Rows.Results.energized` takes the cost at
   zero and uses `Rows.CostData.unique` to identify the costs at other
   times. `Stage.ul_number` and `Stage.energized_ul` return the result
   to the original stage. The compiled paths pass through the recovery,
   interpolation and tail results.

`curvyCertified` uses `epochTheory.stage` and `certification.certify`
directly. Given an ambient arithmetic structure, a valid prime motion
satisfying the horizon law, and good wires at every designated width,
one stage works for all the prices above. These inputs remain explicit,
as do the compact group and topology conditions. The result discharges
the two stage interfaces in this statement, without producing a good
wire family for a given field.

## A separate check on mixed ranks

[EpochComparison.lean](EpochComparison.lean) computes the limit of each
specified positive primitive term by induction on its operations.
`curvyCompare` proves that two lengths agree exactly when the difference
of their real source samples tends to zero along the common placement
filter. Different source and target spaces are allowed. In particular,
with fixed source and placement frame, changing the ultraproduct
realization preserves each length. For strictly increasing time
embeddings of a finite order, `curvyReindex` gives convergence of the
sample differences using upstream indiscernibility.

This argument holds one term at a time. It provides neither uniform
convergence over terms nor the equivariant map on predicates used above.
The diagonal embedding in the saturation proof is an actual example
where an embedding is available.

## Comparison boundary

The [Family 389 texts](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026)
use related but distinct constructions. Paper I, lines 14701–14705 and
14879–14894, treats a limiting excess and the degree of an evaluation
bundle. Its discussion of finite-width loss matters. Identifying that
bundle or excess with these Lean data would require an additional
comparison. Paper III, lines 495–501, varies the marked Lie quotient,
whereas the new obstruction uses one fixed group.

The price argument provides no zero counts or harmonic multiplicities.
The guide's discussion at lines 425–474 separates the spectral trace
and earlier counting inputs. The arithmetic data are supplied upstream
of the stage, including the distribution input traced in #39. A map
preserving prices alone does not specify the missing ramified return at
229 (II, 22922–22930) or the positive log-conductor term (IV, 2522–2543).
Curvy's oriented zeta window at 4 retains center
$-(\log 2)g(\log 4)$. No window error, orientation or cutoff is
transported by the placement limit. These conclusions do not change the
[manuscript](../../papers/guinand-weil/README.md) or its originality claims.

## Verification and next dependency

Use the [isolated setup](emitter-closing.md#reproduction-and-boundary)
with Lean 4.34.1 and the pins in [epoch-receipt.json](epoch-receipt.json).
Run from the parent directory.

```sh
MATHLIB_CACHE_DIR=/tmp/mathcache bash Curvy/research/tensor-audit/verify_epoch.sh
```

The two import closures overlap. Their union contains 1,030 upstream
sources. The script checks the import plan, the dependency revisions,
warnings as errors, the exact axiom lists of 13 local theorems, six
compiled reference searches and 36 selected kernel replays against
imports (32 upstream, four local). The only reported axioms were
`propext`, `Classical.choice` and `Quot.sound`. An excluded reference
in a graph only describes that proof term. No recursive replay of all
imports, RH endpoint or Hecke RH endpoint is claimed.

[Independent controls](epoch_controls.py) compared membership and rank
over the binary field in 3,375 cases. Collapsing two inputs preserved
singleton ranks but changed 420 answers. A separate grid model fills
two strips and at most $k$ cells of the remaining rectangle. Its excess
is $\min(k,(d-t)(e-m))$ at the tested widths. Of 25 pairs agreeing on
one narrow rectangle, 20 disagreed on a wider one. The 18,144 price
checks detected all five kinds of normalization error. These are finite
models of the calculations, without a claim to satisfy the stage axioms.
Normal and optimized runs agreed. All 34 existing Curvy controls and
their optimization refusals passed. The [#36 clean gate](emitter-receipt.json)
covers the unchanged Curvy library, scripts and pins. This separate
audit adds no imports to that library.

**Next.** The header survey in the receipt counts 2,206 sources for
`First.PriceClosureEarly`. Its `earlyTheory` uses `earlyEnergyTheory`
and `modesTheory`. Check the compiled path through `aurora` and
`sunrise`, especially the transition from a paired level to the spectral
energy input. The separate offer construction and the complete
`First.FirstClosureEarly` import closure (7,303 sources) remain outside
this replay. The counts are from headers only.
