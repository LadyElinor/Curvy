# What a single paired level supplies

2 January 2027 · [Curvy base #37](https://github.com/LadyElinor/Curvy/commit/906663272f4422043432f260356c855458a6ef0e) · [Upstream Lean sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/ArithmeticIntersections)

The [field transfer audit](field-transfer.md) took a rooted system at
each integer width and tower level as input. This checkpoint separates
the normalization required there from the spectrum conclusion available
earlier in the construction.

## The normalization test

In [RootedOffer.lean](RootedOffer.lean), fix a machine, level $k$, axes
$m$ with positive density and a positive width $w$. Write $r=m.r(T.K(k))$
for the positive rate, $P$ for a score pairing with a bundle $X$, and
$q$ for its ratio. The constant score pairs the top cuts. The rank law
for paired cuts and the machine mass formula give

$$
\operatorname{rank}X=q(rw),\qquad
\operatorname{rank}X=w\;\Longleftrightarrow\;q=r^{-1}.
$$

This criterion uses no price upgrade. At zero width the equation would
read $0=0$ for every ratio. At positive width it tests an existing pair.
It does not construct one.

The upstream `First/Machine/Offer.lean` demands a scalar return at
every positive ratio, plus a separate survey clause. Each return includes
neutrality, admission of the prescribed tests, resonance across the tower,
blending and density. The two uses of the scalar clause can be separated.

* For the upgrade, `Machine.Supplied` asks for one neutral admissible
  pairing resonant at its own level for every positive choice of axes
  density and width. Requesting ratio one suffices here.
* For the roots consumed in #37, a pairing with the same properties
  and rank equal to width suffices on the standard axes at widths
  $n+1$. The upstream choice is the inverse rate. The witnesses at
  other axes and widths need no prescribed rank for this reduction.

`curvyExtract` obtains both supplies from the offer. `curvyIntegerRoots`
takes the two supplies directly with the medium and primed laws. It
uses the width upgrade to get fullness. `curvyLoadPair` first gives
a foundation at multiplier $qr$, with the original bundle, and
`curvyFromRank` specializes it to multiplier one. These are sufficient
hypotheses. We have no proof that the omitted clauses follow from them
or that any one of the retained clauses is indispensable.

## What survives projection

In `Mixed/Load.lean`, admission supplies a synchronized family by
`Reed.Admits.exists_sync`. Given a positive target width and admissible
decrement, the source and target quotient maps are epic. The two kernel
identities in `Hub.foundation_of_sync` rewrite the kernels to the
corresponding index cuts. The synchronization law `Reed.Sync.index`
pairs those cuts. This is the step that enables descent.

`Mixed/Resonate.lean` then uses the same kernel witness twice.
`ResonanceTheory.project` transports costs and local bills, while
`Reed.Sync.project_full` transports the slot laws and synchronization.
The projected score pairing has the original ratio. The local loading
proof instantiates `resonanceTheory` from `ResonanceClosure.lean`,
where the cost identity uses epic pullback and neutral bundles and the
bill identity uses the two projection formulas. The upstream loader
itself is parameterized by the resonance theory.

The width laws now apply again to the projected data. At width zero,
`Mixed/Hub/Foundation.lean` instead uses child neutrality and zero rank.
The bottom and top cuts coincide and the cut lattice is a subsingleton.
The extra away condition in a foundation is required only for positive
target widths.

### Adversarial checks

[Exact controls](offer_controls.py) test 288 rational parameter triples
and three child widths per triple. The wrong ratios evade detection at
width zero. A family with multiplier two at every index also illustrates
why existence without rank control is insufficient in the scalar model.

For coordinate spaces of dimension 1 through 6, fix the first and last
$d$ coordinates as the two kernels. For each permutation, check whether
every killed basis vector maps to zero downstairs. Among the $5,912$
permutation and dimension choices, $2,211$ descend and $3,701$ fail
despite equal kernel dimensions. An independent count gives $d!(n-d)!$
descending permutations for each $n,d$. The tests illustrate the quotient
condition. They do not realize the arithmetic pairing axioms.

## Where spectrum enters

The width interface has two outputs. In `First/WidthAPI.lean`,
`WidthTheory.upgrade` yields both `M.Full` and `M.Invoiced`.
The loader projects the first. The second already has a field giving
`IsSpectrum (ramPrimes F) (frobLaw F)` for every finite Galois field
in the model. `curvyBeforeRoots` makes that dependence explicit.
An implication obtained by projecting this interface cannot establish
how the spectrum was obtained.

[BeforeAssembly.lean](BeforeAssembly.lean) therefore takes a second
route. Assume a full machine and the base and pricing interfaces in
the file. One neutral admissible resonant pair at a single tower
level of positive width and positive axes density suffices for every
subfield of that level.

1. `Machine.Paired.relay` synchronizes the data at that level.
2. For a subfield, `Price.Relay.down` uses amplification from the
   medium laws. The ratio changes by the amplification scale.
   Its product with the subfield rate equals the old multiplier.
3. `Price.Relay.active` groups places over each place downstairs.
   `IsActive.spectrum` uses `Preprice.spectrum`, which selects the
   spectral consequence of `PricingTheory.price` at positive multiplier
   and width.

Thus if these witnesses cover the fields, their levels, widths and
axes may vary with the field. This is a reduction **after fullness**.
It gives no corresponding weakening of the hypotheses for obtaining
fullness. It also gives no map identifying spectral spaces across fields.

The conditional constructor `width_theory_of` in `WidthProof.lean`
uses `Supplied.upgrade` from `First/Aurora.lean` for the first output.
It uses the exact height at two widths to obtain the affine difference.
For the second output `Supplied.invoiced` invokes `Supplied.spectrum`.
That proof chooses standard axes at width one, obtains a relay on a
covering level and descends. The condition that the caller supply the
entire width theory is thereby separated from the pricing dependency.

The next interface matters. The constructor `Price.pricingTheory_of`
in `Price/BillingMixed.lean` obtains spectral energy from billing,
including a mixed inequality and finite ramification, then invokes
`ModesTheory.spectrum_energy`. Its parameters include rank evaluation,
epoch, packet energization, horizon Frobenius, modes, archimedean pricing
and grouping. This is a route from strong global data to a mode
statement. A list of local Euler factors alone does not discharge these
premises. See also [the earlier modes audit](modes-wave.md).

### What the prime calculation omits

`Price/PrimeRows.lean` proves a finite overlap formula for the cross
term. Two mass–moment products enter positively. The overlap sum
is subtracted, with weights from the places. Both orders of the
test pair enter `symRow`. The proof uses `primeTerm_unram` only off
the ramified set and obtains a finite set of places of ramification
index one. The mixed estimate in `Price/BillingMixed.lean` pays for
those terms using the neutral bundle height inequality after choosing a
common thin scale. Finiteness here is specific to the tests.

For the splitting field of Curvy's cubic, 229 is ramified. This
unramified sum cannot supply the degree-one denominator $1-T$ at 229.
In the standard representation, inertia fixes a line and its normalizer
is the order-two inertia subgroup, so the quotient acts trivially there.
The local factor and conductor comparison in the [Artin audit](artin-comparison.md)
remains separate. There is no transfer of the four Curvy error windows
to this part of the proof.

In [Family 389](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026),
Paper I lines 3167–72 describe the rank and width convention. Paper II
lines 22922–26 distinguish averaging over inertia at each return.
Paper III lines 495–99 concern marked Lie quotients. No identification
of these quotients with the paired levels is used here. Paper IV lines
2522–34 place the positive conductor term at the origin. The guide
lines 464–74 separately describe the earlier zero count. This checkpoint
neither reconstructs that count nor equates mode masses with analytic
zero multiplicities. The Guinand–Weil manuscript, concordance and PDF
require no change on this evidence.

## Reproduction and scope

Use the [isolated setup](emitter-closing.md#reproduction-and-boundary)
with the pinned Linux Lean 4.34.1 distribution and all Langlands
source directories at the linked revision. From the parent of Curvy,
math, lean434 and upstream-build, run

```bash
MATHLIB_CACHE_DIR=/tmp/mathcache bash Curvy/research/tensor-audit/verify_offer.sh
```

The [receipt](offer-receipt.json) records hashes, package revisions,
commands, axiom reports, named replays and shortest reference paths.
The source plan checks 632 upstream source blobs against Git. The
combined build covers the import closures of `Mixed.Load`,
`ResonanceClosure` and `WidthProof`, with warnings treated as errors.
The kernel replay is from compiled imports for the named modules only.

The scanner follows types, bodies and constructors. In particular,
`curvyIntegerRoots` reaches `IsSpectrum` via the constructor type of
`Invoiced`. It never reaches the named projection
`Invoiced.spectrum`. In contrast, `curvyBeforeRoots` directly uses that
projection. The compiled upstream `offer_foundation` reaches the scalar
request, synchronization and both child cases. Its graph misses the
named survey, blending and density projections. Absence is scoped to
the queries, with no claim of logical independence.

For the concrete width and pricing instances, a separate header walk
with the pinned compiler found 2,486 upstream modules under
`First.Width`, including 2,222 under `Price.Pricing`. These are source
counts. The present build checks conditional constructors inside that
larger graph. It does not certify that every interface is discharged.
To reproduce the counts from the same workspace, run

```bash
A=Curvy/research/tensor-audit
N=OAI.NumberTheory.Langlands.ArithmeticIntersections
lean434/bin/lean -DwarningAsError=true --run "$A/Headers.lean" math/lean "$N.First.Width" > width.tsv
PYTHONPATH="$A" python - <<'PY'
import slice as a
g = a.graph(open("width.tsv").read())
for name in ["First.Width", "Price.Pricing"]:
    print(name, len(a.closure(g, a.A + name)))
PY
```

The next comparison is the construction of the energy itself.
`Price/Billed.lean` obtains `IsEnergy` and `HasEnergyCap` from
`existsWireLaw` in `Preliminary.billing`. Check how the grouping and
horizon data enter this step before using the modes comparison. No
independent harmonic realization, RH, Hecke RH or positivity result is
asserted here.

### Checked paths and tests

The compiled `curvyCofinal` graph reaches `PricingTheory.price` through
`IsActive.spectrum` and `Preprice.spectrum`. None of the named upgrade or
invoice projections occurs on that graph. The independent query on
`width_theory_of` reaches both `Supplied.upgrade` and
`Supplied.invoiced`. The `pricingTheory_of` query reaches
`Neutral.height_pays`, `primeTerm_unram` and
`ModesTheory.spectrum_energy`. These separate queries expose the
assumptions at the interface boundaries.

Eight local theorem reports contained only `propext`, `Classical.choice`
and `Quot.sound`. All eight reference searches passed their axiom
checks. The 21 targeted replays include both local modules. The finite
controls produced identical ordinary and optimized Python output.
The 34 existing Curvy controls and their optimization refusal checks
passed. The [clean Curvy gate](emitter-receipt.json) remains the #36
receipt on the unchanged Lean 4.36.0 library, scripts and pins.
This isolated external audit adds no Curvy library imports.
