# What bounds the interval energy?

2 January 2027 · [Curvy #38](https://github.com/LadyElinor/Curvy/commit/e8ae181e3e7cca28b0819b8d389b0e8f985eb05e) · [Upstream source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands)

The [previous audit](rooted-offer.md) traced pricing to a spectral
energy statement. Two questions arise one step earlier. What controls
the cost of an interval once an energy has been assigned to the slots?
Where does the construction of that energy use the distribution of
primes? The answers have different hypotheses.

## A uniform estimate at a fixed test

In [EnergyCap.lean](EnergyCap.lean) the width $w$ and multiplier $r$
are positive. Fix a finite Galois field $F$ and a function $C$ giving
a common strip bound at each length $0<\ell\le 0.54$. Take a step profile $f$,
with mass $m$ and signal $f^\sharp$. There is a finite bound on $E(f^\sharp)$
valid across **all** ambient arithmetic structures, bundles $X$, slots
$P$ and energies $E$ satisfying the following three conditions.

* The slots satisfy the upstream `IsSlots` laws.
* Each strip satisfies `StripBound` with this same $C$.
* The energy satisfies `Price.Billed`, including the semienergy laws
  and the height identity for every profile whose mass is below $w$.

To see the order of quantifiers, choose a positive amplitude $c$ so
that $cm<w$. The upstream `Price.step_bound` supplies a real lower bound
$e$ on the degree of $P(cf)$ before the ambient data are chosen.
Consequently, with $M$ denoting the moment,

$$
r\left(\max\{0,(w-cm)M(cf)\}+c^2 E(f^\sharp)\right)
=\operatorname{height}_X(P(cf))\le \max\{0,-e\}.
$$

Here the first term uses the real-to-extended-nonnegative conversion
in `energyHeight`. Drop that term and divide by $rc^2$. The bound
$\max\{0,-e\}/(rc^2)$ is finite even though the energy initially takes
values in the extended nonnegative reals. This is an existence estimate.
There is no evaluated numerical strip constant in this argument.

For an arbitrary profile and any positive amplitude fitting at $w$,
`curvyScaleTest` also gives the exact equivalence

$$
X.\mathrm{Rational}(P(cf))\quad\Longleftrightarrow\quad E(f^\sharp)<\infty .
$$

This only needs billing, positive multiplier and the strict fit.
The degree can be minus infinity a priori. The proof uses the upstream
equivalence of rationality and finite height and cancels strictly
positive finite factors. Here rationality is a property of a cut.

For the unit slab the signal is the exponential $e^{t/2}$ on $(0,u]$,
constant in the group coordinate. The cap uses $[0,u]$. Following the
endpoint argument of `Price.Billed.energyCap`, `curvyEndpoint` uses
almost-everywhere equality under the time projection. Hence
`curvyUniformCap` gives a common finite bound for each fixed $u>0$.
It need not be uniform as $u$ increases or when $C$ varies. The upstream
`HasEnergyCap` asks for finiteness separately at each positive $u$.
Neither assertion bounds the tails in Curvy's explicit formula.

## Where prime distribution enters

The compiled references distinguish two uses of energy. The proof of
`curvyUniformCap` takes billing as an assumption and uses the step
estimate and the payment identity directly. The path from the construction
of billing to prime distribution runs through the following declarations
under `ArithmeticIntersections`. See the [recorded paths](wire-receipt.json).

1. [WireBilling.lean](WireBilling.lean) supplies the concrete
   `haveHorizonFrob`. The result `Price.curvyBilling` still assumes
   `Ambient`, `GroupingKit`, `EpochTheory`, `Packet.Energization`,
   preliminary pricing, a good palette and positive multiplier and width.
   Under these hypotheses it yields a billed energy satisfying `IsEnergy`
   and `HasEnergyCap`.
2. `Price/Billed.lean`, lines 109–121, takes a prime grouping from
   the palette and converts preliminary pricing to a good wire.
   `Palette.ArtinColors.horizon` uses `HaveHorizonFrob.law_good` on
   the unramified complement. Validity uses finite ramification.
   The subsequent proof of the energy laws reaches `Billed.bumps`,
   `Billed.finite_step` and `IsSlots.step_rational`. The upstream cap
   is obtained via `Billed.energyCap`.
3. In `Height.lean`, lines 134–183, `PrimeMotion.Valid.existsWireLaw`
   resizes a good wire to the prescribed widths. In the private
   `family_energy` proof, `EpochTheory.stage` supplies an indiscernible
   stage and a price identity. `Packet.Energization.exists_energized`
   supplies the energy. The affine formula and `Stage.Energized.slot_eq`
   identify the fitting slot prices. For a new wire the argument
   substitutes a zoomed wire at level zero. The two families agree at
   higher levels, so a sufficiently large common level permits comparison
   for each profile. This is a compatibility argument for prices. It
   gives no comparison of analytic zero cutoffs.
4. The body of `haveHorizonFrob` reaches `horizonFrob` and
   `PNT.chebotarev`. The latter reaches `ChebStep.qualitative`,
   `HeckeVP.finite_law`, `pricedReciprocity` and `heckePNT`.
   Reciprocity reaches global and local reciprocity and the local
   ramification law. The Hecke proof reaches global Tate theory,
   Hadamard factorization and, via `eulerPNT`, `weilFormula`.

Thus analytic information already enters the distribution of primes
used to construct these prices. This path alone neither identifies
the spectral multiplicities nor shows that the conclusion being studied
is assumed. The guide (lines 464–474) separately describes the use of
earlier Dedekind RH and Artin holomorphy in counting zeros. A path to an
explicit formula is insufficient evidence for that stronger dependency.
Paper I (9581–9585) discusses the Chebotarev bands. The cofinal marked
quotients in III (495–501) require their own maps, beyond the replacement
of level zero above.

## What the limit forgets

For a continuous compactly supported test, `HorizonLaw.lean` requires

$$
\sum_p \frac{\log p}{p}\int_G f(\log p-y,g)\,d\nu_p(g)
\longrightarrow \int_{\mathbb R\times G} f\,d(t\times m_G)
\quad (y\to+\infty),
$$

where $m_G$ is Haar probability and $t$ denotes Lebesgue measure.
[HorizonChange.lean](HorizonChange.lean) proves exact eventual equality
of the sums for any two measure families agreeing off a finite set.
Take a lower bound $a$ on the time projection of the support and an
upper bound $b$ on the edited log primes. Once $y>b-a$, the integrands
at those primes vanish identically. This step needs no continuity.
Passing to continuous tests gives the equivalence of the two horizon
laws. Both the test and the finite set are fixed before choosing the
threshold.

`curvyPuncture` recovers the punctured Frobenius law directly from
`HaveHorizonFrob.law` and finiteness, without calling `law_good`.
In particular one can delete 229 without changing this limit. One
cannot deduce the Euler factor at 229 from the limit alone. In the
[discriminant-229 comparison](artin-comparison.md), inertia acts by a
reflection on the standard plane. Its fixed line has trivial return,
so the Euler denominator is $1-T$ in the convention
$L_{229}=(1-T)^{-1}$. The tame conductor exponent is one. Paper II
(22922–22930) averages inertia at each repeat. Powering each lift
before averaging instead gives trace two on even repeats, in place
of one. Finite-edit invariance leaves the conductor and local trace
questions open unless they are supplied separately.

## Consequence for the formalized explicit formula

`WeilFormula/WeilAPI.lean` specifies the interface. `WeilClosure.lean`
implements it. Its conclusion for completed data $D$ is the unordered sum

$$
\sum_{z\in\mathbb C} \operatorname{ord}_z(D)\,
  \mathcal L h(z-1/2)=-\operatorname{trace}_D(h).
$$

Continuation, a functional equation and `QuotOrderOne` are explicit
hypotheses. The test is continuous with compact support, Lipschitz
relative to the origin, with transform bounded on each vertical line by
$C_\sigma/(1+t^2)$. The Laplace kernel is $\exp(zx)$. The second half
in `EulerData/Trace.lean` conjugates the first half on
$x\mapsto\overline{h(-x)}$. With the outer minus sign, the prime
terms have negative sign in both orientations and the conductor
contributes $+h(0)\log 229$ for conductor 229, as in IV (2522–2543).

For Curvy's even real zeta tests, the two orientations at 4 give
$-2(\log 2)g(\log 4)/\sqrt{4}$. Consequently Theorem 4 in the
[review draft](../../papers/guinand-weil/README.md) bounds
$|W_R(g)+(\log 2)g(\log 4)|$ by $E_g(R)$ when the positive support
lies strictly between $\log 3$ and $\log 5$ and $R\ge1$. The window
around 6 has center zero. These are checks on Curvy's convention.
There is no transferred error estimate for the upstream sum. The
revised literature review and concordance distinguish the general
formalization from Curvy's finite error estimates and joint trace
limit. No priority claim follows.

## Reproduction and verdict

Follow the [isolated build setup](emitter-closing.md#reproduction-and-boundary)
at the pinned revisions in [wire-receipt.json](wire-receipt.json).
From the parent of the checkouts run

```sh
MATHLIB_CACHE_DIR=/tmp/mathcache bash Curvy/research/tensor-audit/verify_wire.sh
```

The plan covers 848 upstream sources. Eight new theorems compiled with
warnings as errors and reported only `propext`, `Classical.choice` and
`Quot.sound`. Five dependency queries checked required and excluded
references. Kernel replay covered 19 named upstream modules and the
three local modules against their imports. It did not recursively replay
the imports or either RH endpoint. Absence from a reference graph is
a fact about that proof term, without an implication of mathematical
independence.

The exact arithmetic controls checked 3,600 thresholds. Dropping one
scale factor failed 1,146 times and omitting the rate failed 407 times.
There were 31,160 support checks and 48 inertia cases, including 24
even returns exposing the wrong average. The optimized and normal
outputs agreed. All 34 Curvy controls passed and each refused optimized
execution. The Curvy library, verification scripts and dependency pins
are unchanged from the prior clean gate. This external audit and
editorial revision do not constitute a new Curvy integration build.

**Next dependency.** Trace `EpochClosure` to the construction of the
indiscernible stage and its normalized price identity. Check which
parts of that identity survive passage through `Packet.EnergizationClosure`.
Until then the two stage interfaces remain explicit inputs here.
