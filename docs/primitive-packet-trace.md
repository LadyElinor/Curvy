# Which coefficient gives a trace on a prime packet?

On the primitive presentation of the packet over a prime $p$, give the
orbit labels their invariant probability measure and translate in time on
each orbit. Put $L=\log p$. The measured scalar trace on a smooth time
test of compact support is

$$
\Theta_p(\phi)=L\sum_{m\in\mathbb Z}\phi(mL).
$$

Each signed repetition receives mass $L$. Normalization and invariance
under the automorphisms of the residual multiplicative group determine
the transverse average uniquely. The forward terms, summed over primes,
have Laplace transform $-\zeta'(s)/\zeta(s)$ for $\Re s>1$.

A different result holds for ordinary sheaf cohomology on the same
packet with the subspace topology from the arithmetic suspension. At
2 this topology is indiscrete. The cohomology is a single rational line
on which **every** time acts as the identity. To recover the return
times we must retain the orbit parameter and specify the trace.

| Construction at 2 | Result |
| --- | --- |
| Ordinary constant sheaf on the suspended packet | Trace 1 at every time |
| Primitive orbit labels with invariant probability, scalar translation along each time circle | Atoms of mass $\log 2$ at times $m\log 2$ |
| Ordinary cohomology of the finer presentation, with both time degrees and averaged labels | Traces 1 in degrees zero and one, alternating trace 0 |
| Finite residual observations with the completed power monoid | A boundary evaluation line in degree zero. The added point has arbitrarily short periods. |

## 1. The packet in the suspension topology

Work over $\operatorname{Spec}\mathbb Z$ with the finite-kernel character
stage, localized at all positive integers. In characteristic 2 let
$E=\overline{\mathbb F}_2^\times$. At one place, the points of the
unsuspended fiber $C$ are characters $E\to S^1$ of finite kernel modulo
residual Galois. Frobenius squares their values. The topology on the
cover tests finitely many evaluations at a time. Reduction at one place
suffices since Galois acts transitively on places over 2.

Write $\Gamma_2$ for the image of this packet after suspension and $s$
for logarithmic time. The relation gives
$[\alpha,s]=[D_n\alpha,s-\log n]$. Doubling fixes residual Galois
classes. Consequently

$$
[\alpha,s]=[D_n\alpha,s-\log(n/2^k)]\qquad(n>0,\ k\ge0).
$$

Each point has a representative with injective character $\alpha$.
Indeed, if $\chi$ has kernel of order $d$, the kernel is precisely the
unique subgroup $E_d$ of that order. Define $\alpha(x)=\chi(x^{1/d})$.
The kernel makes this well-defined and injective, and $D_d\alpha=\chi$.
Denominators from localization can be absorbed into the time coordinate.
These are the character stage and suspension in Deninger's construction.
[Deninger, Theorems 5.2, 6.1 and 7.10](https://arxiv.org/pdf/1807.06400)

**Every nonempty open subset of $\Gamma_2$ is the entire packet.**
Fix a source $[\alpha,s]$ with $\alpha$ injective and a target
$[\beta,t]$. Pull any neighborhood of the target back under the
continuous map from the original residual stage times log time. It
contains a finite evaluation test around $\beta$ and an open time
interval around $t$. The nonzero residual inputs belong to a cyclic
subgroup $E_d$ of odd order. Since $\alpha$ embeds $E_d$ onto the
complex $d$-th roots, $\beta|_{E_d}=\alpha^r|_{E_d}$ for some residue
$r\bmod d$. Zero inputs already agree. Choose a positive interval about
$e^{s-t}$ small enough for the time test. For every sufficiently large
$k$, it contains $n/2^k$ with $n$ positive, odd and congruent to $r$
modulo $d$. The allowed numerators have spacing $2d$, while the
rescaled interval of numerators has length tending to infinity. Thus
the neighborhood contains a representative of the source point.

[CongruenceTime](../Curvy/CongruenceTime.lean) proves the simultaneous
residue and interval assertion, uniformly over residues.
[PacketTopology](../Curvy/PacketTopology.lean) deduces the indiscrete
topology and trace from the evaluation and suspension hypotheses. The
application of those hypotheses to Deninger's space is the argument above.

The actual stabilizer at an admissible dyadic point remains $2^\mathbb Z$.
In an equality between two positive powers, the finite kernel heights
at all odd primes force equality of the odd parts of the exponents.
Frobenius realizes every dyadic power after localization. The least positive
logarithmic period is $\log 2$. This concerns equality of points, which is
stronger than agreeing on every open set.
[ResidualPeriods](../Curvy/ResidualPeriods.lean)

The packet is closed. On the original stage the condition is $P(2)=0$.
This closed condition is invariant and reflected by all positive powers,
so it persists in the final topology of the localization and descends
through the suspension quotient. Write $i:\Gamma_2\hookrightarrow X$.
On a nonempty indiscrete space a sheaf of vector spaces is determined
by its sections on the whole space, since its only other open is empty.
Global sections are exact. Thus $R\Gamma(X,i_*\underline{\mathbb Q})$
is $\mathbb Q$ in degree zero, and each time acts trivially. This uses
the constant sheaf pushed forward from the closed packet. Computing
local cohomology with supports of a given ambient sheaf is a different
functor.

## 2. Keeping orbit time and measuring the labels

For a general prime $p$, let $E=\overline{\mathbb F}_p^\times$,
$U=\operatorname{Aut}(E)=\prod_{\ell\ne p}\mathbb Z_\ell^\times$ and
$H=\overline{\langle p\rangle}\subset U$. Write $P$ for the injective
residual characters modulo residual Galois. The injective characters
form a compact torsor for $U$, so $P$ is a torsor for $U/H$.
Choosing a reference identifies it with that group. Its normalized
invariant measure is independent of the reference. At finite level
$d$ prime to $p$, take the uniform mean on the units modulo $d$, or
equivalently on the Frobenius orbits of units for invariant functions.
All these orbits have the same size. Surjective reduction preserves the
mean. Conversely translation invariance and the value 1 on the unit
function force the uniform mean at each level. This determines the
integral of every locally constant label observable. The finite proof
also gives the ordinary projection trace one.
[PrimitiveAverage](../Curvy/PrimitiveAverage.lean) ·
[Haar probability on profinite groups](https://perso.uclouvain.be/francois.le_maitre/notes/haarmeastdlc.pdf)

The primitive presentation is $Y_p=P\times(\mathbb R/L\mathbb Z)$,
$L=\log p$, with time acting by translation in the second coordinate.
Deninger's map to $\Gamma_p$ is a continuous flow-equivariant bijection.
At 2 its inverse cannot be continuous, by section 1. The projection
$Y_p\to\mathbb R/L\mathbb Z$ gives transverse coefficients
$\mathrm{LC}(P,\mathbb Q)$ in degree zero and zero in all higher degrees.
Indeed every open cover of a profinite space has a finite disjoint
clopen refinement, and the projection is a product with compact fiber.
The invariant transverse line has trace one at every signed return.
In the category of smooth rational representations of the compact unit
group, taking invariants is exact. Lift an invariant vector through a
surjection and average its lift over a finite quotient by an open normal subgroup fixing the lift. [Deninger, Theorem 7.10](https://arxiv.org/pdf/1807.06400#page=46)

The whole time circle also has a degree-one orientation class. In the
ordinary cohomology of $Y_p$ the two groups are both $\mathrm{LC}(P,\mathbb Q)$.
For example, express $P\times S^1$ as the inverse limit of finite disjoint
unions of circles and use continuity of Čech cohomology on compact
Hausdorff spaces. The time form identifies the two degrees equivariantly.
After invariant averaging each is $\mathbb Q$ and their alternating trace
is zero. Pushing this finer presentation to the indiscrete dyadic packet
and taking derived sections gives these same two degrees.
[TimeCircleTrace](../Curvy/TimeCircleTrace.lean) ·
[Čech and sheaf cohomology on compact Hausdorff spaces](https://stacks.math.columbia.edu/tag/09V0)

### The measured scalar translation trace

Use the scalar time space $L^2(\mathbb R/L\mathbb Z)$ on each orbit.
For a Schwartz test $\phi$ integrate translations against $\phi(t)\,dt$,
with the Fourier convention $e^{-2\pi i t\xi}$. Choosing translation
$f(x)\mapsto f(x-t)$ gives eigenvalues $\widehat\phi(k/L)$. Their
absolute sum is finite. Poisson summation gives the trace on each circle.
For a locally constant rational label observable $a$, integrate the
fiber traces using the invariant probability $\mu$ to obtain

$$
\operatorname{Tr}_\mu(a\,U(\phi))
=\left(\int_P a\,d\mu\right)\sum_{k\in\mathbb Z}\widehat\phi(k/L)
=\left(\int_P a\,d\mu\right)L\sum_{m\in\mathbb Z}\phi(mL).
$$

This definition extends directly to an integral of trace-class fiber
operators with integrable trace norms. Using the ordinary Hilbert-space
trace on all transverse degrees of freedom would count their multiplicity.
[TimeCircleTrace](../Curvy/TimeCircleTrace.lean) proves rescaled Poisson
summation and absolute summability. [PrimitivePacketTrace](../Curvy/PrimitivePacketTrace.lean)
proves the combined formula at finite resolution, refinement invariance
and the mass at any isolated signed return. In particular, on tests of
value one isolating $+\log 2,-\log 2,+2\log 2,-2\log 2$, the four masses
are all $\log 2$. For a nonnegative smooth test supported strictly
between $0$ and $\log 2$ and having integral one, the orbitwise trace
is zero. Integrating the ordinary trace from section 1 against the same
test gives one.

### The forward arithmetic distribution

Take $a=1$ and normalize the transverse measure of **each** packet to
one. For tests of compact support in $(0,\infty)$ only finitely many
prime powers occur. The sum of the packet distributions is the measure

$$
D_+=\sum_p\sum_{m\ge1}(\log p)\,\delta_{m\log p}.
$$

Its atom at $\log n$ has weight $\Lambda(n)$. For every complex $s$ with
$\Re s>1$, Lean proves absolute convergence and the exact identity

$$
\int_0^\infty e^{-st}\,dD_+(t)
=\sum_{p,m\ge1}(\log p)e^{-sm\log p}
=-\frac{\zeta'(s)}{\zeta(s)}.
$$

There is also a converse. Give **each** pair $(p,m)$ an independent
complex multiplier $w_{p,m}$. Suppose that for every sufficiently large
real $s$ the unordered weighted sum converges to $-\zeta'(s)/\zeta(s)$.
Then $w_{p,m}=1$ for every pair. Indeed the associated Dirichlet
coefficients at $p^m$ are $w_{p,m}\log p$ and vanish away from prime
powers. Uniqueness of an absolutely convergent Dirichlet series on a
real tail identifies each with $\Lambda(p^m)=\log p$. Thus even
independent corrections at distinct repetitions cannot compensate for
one another in the forward transform. Time tests alone see only the total
mass of the orbit labels at a given prime. For instance, at dyadic
residue level 7 the primitive Frobenius orbits are $\{1,2,4\}$ and
$\{3,5,6\}$. Haar probability gives the first orbit weight $1/2$.
Concentrating probability on that orbit gives it weight 1 and gives the
same trace on label-independent time tests. Invariance under all
residual multiplicative automorphisms is the extra condition that
selects Haar. The finite-level values and Frobenius invariance are
checked in `level_seven_label_test`.

The proof of the forward formula reindexes the sum by the injective map $(p,m)\mapsto p^m$
and uses Mathlib's von Mangoldt Dirichlet series. The positive-time
measure excludes the zero-time term of every packet. This is a sum of
measured packet traces. A global trace-class operator would require
additional control. The symmetric scalar time-circle trace gives the
same primitive mass in both orientations. The inverse factors $p^{-m}$
in the earlier completed-field calculation would require a transverse
operator with further weights. [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean)

The [Frobenius extension](frobenius-circles.md) keeps this normalization and weights each repetition by a character. The two-label complex gives the same weight by cancellation. Agreement with the scalar zeta sum on a real tail still forces every weight to be one.

## 3. Two tests of uniqueness

**Can the normalization extend to all admissible coefficients?** At 2
the full $\mathrm{LC}(C,\mathbb Q)$ contains $h_3$, the 3-adic valuation
of the kernel order. It is locally constant because its value is
determined at each point by two finite tests. Cubing satisfies
$F_3 h_3-h_3=1$. Every cubing-invariant linear functional on these
coefficients therefore sends 1 to 0. Primitive Haar averaging does
extend to all these functions by restriction to compact $P$, but this
extension respects residual automorphisms only. Already at the prime 3,
cubing carries every primitive character out of $P$. Thus any universal
comparison must state the required symmetry. [CoefficientComparison](../Curvy/CoefficientComparison.lean)

**What if all finite observations of the fiber are completed?** At 2
complete the admissible characters in the uniformity of finite
evaluations. Before Galois quotient this gives
$\bar C=\operatorname{Hom}(E,S^1)$, a compact profinite space. Odd
integer powers are dense in the compact monoid
$M=\operatorname{End}(E)=\prod_{\ell\ne2}\mathbb Z_\ell$. At each
odd level a positive odd representative exists for every residue. A
common multiple of finitely many levels handles simultaneous tests.
The powers of one injective character similarly give density in
$\bar C$. Galois commutes with the action. After quotient the finite
observation algebra consists of locally constant functions extending
to the compact quotient. The height $h_3$ has infinite range and
so lies outside this algebra. [ResidualCompletion](../Curvy/ResidualCompletion.lean)

The zero endomorphism sends every character to the trivial character
$o$. On functions factoring through level $d$, the genuine positive odd
power $d$ already sends $f$ to $f(o)\mathbf1$. This gives uniqueness
of the normalized odd-invariant functional on finite observations, as
well as the universal quotient making those powers injective. On the
finite test “trivial on the subgroup of order 3”, endpoint evaluation
gives **1** and the primitive mean gives **0**.

For continuous bar cochains take locally constant rational functions on
$(\bar C/\mathrm{Gal})\times M^n$. The signed operation of appending
zero satisfies $dh+hd=1$ in every positive degree, and equals identity
minus endpoint projection in degree zero. Thus only the scalar line
survives. For the discrete odd-power Koszul complex on those same
coefficients, endpoint evaluation splits off the trivial module and a
full product of scalar degree-one classes survives. The two descent
operations have distinct domains of cochains. The point $o$ itself has
infinite kernel, and localization gives it stabilizer
$\mathbb Q_{>0}$, with logarithmic periods dense in $\mathbb R$. This
completion supplies an invariant coefficient at the cost of changing
the orbit. [AbsorbingDescent](../Curvy/AbsorbingDescent.lean) ·
[ResidualPeriods](../Curvy/ResidualPeriods.lean)

## 4. An arithmetic cutoff for the earlier scalar complex

Include every odd prime through $N$. Define $A(N)$ as the greatest
depth such that **every** phase level $1,\ldots,A(N)$ is witnessed.
Each included level contributes at most zero to the alternating sum.
Level one alone contributes one minus its number of witnesses, and that
number grows without bound. All levels are eventually witnessed.
Consequently the trace for this nested, numerically ordered filtration
decreases to $-\infty$. This uses the elementary witness construction.
It requires no prime-density estimate. The arbitrary-exhaustion result
allowed a phase level to enter before any of its witnesses.
[CoveredFiltration](../Curvy/CoveredFiltration.lean) ·
[Earlier scalar calculation](higher-cohomology-and-support.md)

## Scope

The Haar-normalized measured trace gives a cutoff-independent answer on
the primitive presentation and recovers the forward finite-prime side.
The computation of the coarse topology and the height obstruction explain
why transporting the result to the full original coefficient system is
a separate geometric problem. The archimedean term, the global
coefficient functor and a spectral realization of the zeta zeros remain
open in Curvy. [Verification record](packet-trace-verification.md)
