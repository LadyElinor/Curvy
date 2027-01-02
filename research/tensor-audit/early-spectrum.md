# What can a single paired level measure?

2 January 2027 · [Base draft #40](https://github.com/LadyElinor/Curvy/pull/40) · [Upstream sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/ArithmeticIntersections) · [Receipt](early-receipt.json)

One normalized arithmetic height bounds two finite sums of squared Fourier
samples. The first uses supported frequencies in any chosen representations.
The second uses arbitrary ordinates weighted by critical-line zeta orders.
Both bounds use the same arithmetic realization
for every step profile and every admissible scale. The choice of frequencies
is a separate input. In particular this calculation gives a test for a
proposed list of modes, without supplying such a list.

## Recovering the energy

Fix a regular base $B$ with $B.R$ full, a medium machine, a level $n$,
positive axis parameter and width, and a pairing at that level. Put
$K=T.K(n)$. In `First/Aurora.lean`, `Machine.Paired.relay` synchronizes
a bundle $Y$, a reed with slot map $P$, and a score pair with positive
ratio. Write $r$ for the ratio times the axis rate at $K$, $w$ for the
width, and $H(g)$ for the height of $P(g)$ in $Y$. Here the ratio and axis rate
normalize the arithmetic height. In [#40](epoch-prices.md) the packet
width normalizes the epoch gauge.

`First.aurora` uses `Price.Preprice.spectrum_billing` and keeps the
energy witness. [EarlySpectral.lean](EarlySpectral.lean) retains the
billing equality too. For a step profile $f$ with signal $F(x,g)=e^{x/2} f(x,g)$, take any
$c>0$ with $\mu(cf)<w$. The reading is

$$
V=\frac{(H(cf)/r)\mathbin{\dot{-}}[(w-\mu(cf))\nu(cf)]_+}{c^2}.
$$

Here $\mu$ is mass, $\nu$ is moment, and subtraction truncates at zero.
[EarlyPrice.lean](EarlyPrice.lean) cancels a finite correction and two
finite nonzero factors in the extended nonnegative reals. The result
equals $U(F)$ by quadratic scaling even for a general profile of infinite
energy. Finiteness for step profiles uses the preliminary tape separately.
Thus two admissible scales give the same reading. The strict fit matters
because at saturation the slot can be the top element.

## A finite spectral test

Let $D$ be a finite set of irreducibles of the compact group at $K$.
For each $\rho$ choose a finite set $T_\rho$ of **distinct** frequencies
in the support of its mode measure $M_\rho$. Put $b_\rho(t)=2$ for a
real-type representation at zero and $1$ otherwise. With the upstream
matrix sample $A_\rho(F,t)$, `First.curvySamples` gives

$$
\frac12\sum_{\rho\in D}\sum_{t\in T_\rho}
 b_\rho(t)\lVert A_\rho(F,t)\rVert_{\rm HS}^2
\ \le\ V
=\frac1{4\pi}\sum_\rho d_\rho\int
 \lVert A_\rho(F,t)\rVert_{\rm HS}^2\,dM_\rho(t)<\infty .
$$

The Lean bound keeps $2\pi b$ inside the sum and $1/(4\pi)$ outside.
[EarlyBudget.lean](EarlyBudget.lean) first proves a more general restriction
inequality for any nonnegative weights bounded by $d_\rho M_\rho\{t\}$.
Restrict the integral to the finite set, expand it into singleton masses,
then bound the sum over representations by the full nonnegative sum.
The support bounds in `IsSpectrum` supply the particular weights.
An excess would refute the joint inputs. Agreement cannot certify
completeness, integer multiplicity or even membership in the support.

Paper I, lines 16528–16581, uses $d_\rho M_\rho/(2\pi)$ for the
normalized atomic measure and writes the integral as twice the energy.
Its later integrality argument (line 19483) is separate. For example
a normalized mass $3/2$ satisfies the ordinary lower bound. The sample
uses $\rho(g^{-1})$ with $e^{+itx}$. Reflection sends $(\rho,t)$ to
$(\bar\rho,-t)$, so a one-sided selection cannot simply be doubled.

## Which global information already enters?

1. `First/EarlyEnergy.lean` supplies the scout, digit tests, room,
   specialization, tilt, grouping, evaluation, epoch, packet and horizon
   theories. `Price/Relay.lean` transfers thin and distant tests.
   In `Price/BillingMixed.lean` the finite set of unramified places in
   `rawCross_overlap` allows a common small scale and then a common
   height threshold. The slot diamond and `Neutral.height_pays` pay
   the bonus. The mixed term includes the pole contribution minus the
   retained returns in both orientations. The [horizon argument](wire-energy.md)
   already uses global prime distribution through Chebotarev, Hecke PNT
   and the Weil formula.
2. `First.sunrise` applies the modes theorem. In `SpectraPair.lean`
   the atomic measure and residual are selected by classical choice
   subject to a prime-kernel representation, growth, local discreteness
   and density conditions. Mere choice cannot establish existence.
   `ModesClosure.lean` obtains a spectral model, exact energy and mass
   bounds, then uses uniqueness to identify the measures. The scalar
   support argument already uses a theta transform and completed zeta.
3. [EarlyLine.lean](EarlyLine.lean) uses `IsSpectrum.zeta_mass`.
   `First.curvyScalar` applies the result to `First.earlyTheory`. At each real $t$ the trivial mass is $2\pi k$
   with $k$ the meromorphic order at $1/2+it$. This uses explicit
   uniqueness and a residue calculation. The guide (lines 431–479)
   discusses an earlier finite Galois zero count using Dedekind RH
   and Artin holomorphy. That account alone cannot identify a dependency
   in a Lean proof term. The scalar identity only evaluates points on
   the line.

For the **same** $V$ as above and any finite set $A$ of real ordinates,
the second bound is
$$
\frac12\sum_{t\in A}\operatorname{ord}_{1/2+it}\zeta\,
 \lVert A_1(F,t)\rVert_{\rm HS}^2\le V.
$$
The scalar calculation converts meromorphic order to analytic order
away from the pole and uses $d_1=1$. Ordinates outside the zero set
contribute zero. No support certificate is needed for $A$. These are
two lower bounds for the same quantity. Adding them could count an
atom twice.

Paper III (around line 495) describes the marked compact quotient.
Paper II (around line 22922) averages each power over inertia. Deleting
ramified places in the mixed inequality does not recover that average.
For the cubic standard representation at 229 the invariant line contributes
$1-X$ to the local determinant. Paper IV (around line 2522) treats
the separate conductor term. Neither is supplied by the finite sample bound.
The guide's alternating trace has a **negative** degree-one sum, whereas
the bound concerns squared norms. The [finite windows](../../papers/guinand-weil/)
retain their signed trace, ordinate cutoff and error hypotheses. A
selection of supported samples gives no transfer of that error to a
different cutoff.

## Reproduction and scope

Use the [isolated setup](emitter-closing.md) with the nine pinned
dependencies, then from the parent directory run

```bash
MATHLIB_CACHE_DIR=/tmp/mathcache bash Curvy/research/tensor-audit/verify_early.sh > early-full.log 2>&1
```

[Independent controls](early_controls.py) compare a discrete transform
on two cyclic groups of order four with its autocorrelation. The spatial
measure is normalized, and time uses counting measure. All 10,368 subset
bounds hold, with 245 equalities. Flipping time alone changes 144 samples.
In 10,368 further scalar tests, dropping multiplicities changed 6,912 sums.
Adding the two overlapping costs exceeded the model energy in 2,880 tests.
An independent polynomial model checks 1,260 fitted readings and rejects
mutations of rate, scale, moment and subtraction order. These finite
fixtures do not model a valid arithmetic base.

The source plan covers 2,242 distinct OAI source blobs. All nine local
theorems were checked with warnings as errors and reported only
`propext`, `Classical.choice` and `Quot.sound`. Kernel replay covered
21 named upstream modules and four local modules against their imports.
The larger source count describes compilation coverage. The
[Curvy gate](emitter-receipt.json) applies to the unchanged library,
scripts and pins. This audit is isolated from that library.

The four compiled reference searches follow declaration bodies, types
and constructors, including private values. The arithmetic witness
reaches the Weil formula through the prime number theorem route.
It does not reach `thetaB_zero_iff` or `modesTheory`. The supported
sample bound reaches both, while `IsSpectrum.zeta_mass` is reached
only in the scalar comparison among the four roots. These are facts
about specific proof terms. They do not preclude other analytic
inputs, other proofs or equivalent statements under different names.

The actual field realization remains outside the replay. Source inspection
of `First/RealizationEarly.lean` identifies the next step. The theorem
`early_induction` requests a tower beginning at the chosen field,
a valid base and a machine from `OfferAPI.plan`, then uses the standard
axes, width one and the supplied pairing at level zero. Audit the
construction of this pairing and the valid base separately before
treating the preceding conditional tests as available for a chosen field.

The verifier addresses the private `profile_mixed` lemma by its full
kernel name in `Price.BillingMixed`. A first query using its source
name failed before graph traversal. The corrected query requires this
exact vertex and the paths through the bonus and height payment.
