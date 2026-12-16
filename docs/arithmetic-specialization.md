# Which arithmetic observations select a single coefficient?

The answer depends on the map used to take the direct image. The following
degree-zero comparison uses Deninger's original finite-kernel stage over
$\operatorname{Spec}\mathbb Z$, modulo Galois. The results concern ordinary
locally constant rational coefficients. Invariance under odd powers is an
explicit extra condition.

| Observations in the base | Result for degree-zero germs |
| --- | --- |
| The dyadic radius alone | The subspace invariant under every positive odd power is exactly the constant line. Doubling and its inverse act by one there. |
| Dyadic radius and the value at 3, using the square-root shell functions below | After quotienting by forward transients, cubing has one invariant line and its difference with the identity is surjective. |
| Dyadic radius and the value at 3, using the full ordinary direct image | The kernel of restriction to the dyadic fiber contains infinitely many independent germs fixed by **every** positive integer power. They survive removal of all forward transients. |

In the third row the additional germs come from **cube roots of 3**. Each is
zero on an open neighborhood of each point of the central fiber. None is
zero on the inverse image of any sufficiently small *base* neighborhood.
This distinction explains how the last two answers can coexist.

The arithmetic constructions and sheaf arguments here are written proofs.
The Lean modules verify the algebra indicated in [the verification
record](specialization-verification.md). In particular, Lean does not
assume a formal construction of Deninger's space. These results do not
give a trace on the full suspension or an identification of zeta zeros.

## 1. Two specialization maps and the exact support condition

Let $X$ be the Galois quotient of the original character stage in the class
$\mathcal E_f$ with all positive integers allowed. A point on the cover
evaluates algebraic integers multiplicatively. We write $P$ for the
character, including reduction at its underlying prime. Let $D_n P=P^n$.
Restriction to the $\ell$-primary roots of unity gives an exponent
$r_\ell(P)\in\mathbb Z_\ell$ after a choice of compatible roots. Galois
changes this exponent by a unit. At characteristic $\ell$ the exponent
is zero. Elsewhere it is nonzero since the kernel is finite. The radii
are continuous and $r_\ell(D_nP)=nr_\ell(P)$ on the cover.

Use the following two maps with their indicated base points.

$$
\pi_0(P)=|r_2(P)|_2,\quad y_0=0,\qquad
\pi_3(P)=(|r_2(P)|_2,P(3)),\quad y_3=(0,1).
$$

Both fibers are the same closed set $C$ of points over 2, since 3 reduces
to 1 there. Write $M_i=(\pi_{i*}\underline{\mathbb Q}_X)_{y_i}$. A germ is
a locally constant function on $\pi_i^{-1}V$ for a neighborhood $V$ of
$y_i$, up to shrinking $V$. Restriction gives a specialization
$\mathrm{sp}_i:M_i\to\mathrm{LC}(C,\mathbb Q)$.
For $j:X\setminus C\hookrightarrow X$ and $i_C:C\hookrightarrow X$ we have

$$
0\longrightarrow j_!\underline{\mathbb Q}_{X\setminus C}
\longrightarrow \underline{\mathbb Q}_X
\longrightarrow (i_C)_*\underline{\mathbb Q}_C\longrightarrow 0 .
$$

This is exact on stalks, by checking points on and off $C$. Apply the
derived direct image and take the stalk at $y_i$. The resulting triangle
begins in degree zero with

$$
0\to(\pi_{i*}j_!\underline{\mathbb Q})_{y_i}\to M_i
\xrightarrow{\mathrm{sp}_i}\mathrm{LC}(C,\mathbb Q)
\to (R^1\pi_{i*}j_!\underline{\mathbb Q})_{y_i}.
$$

Thus the kernel consists exactly of sections vanishing locally along
$C$. The extension by zero uses closed support relative to the ambient
open set. No compactness or proper base change is being assumed. The
comparison $M_0\to M_3$ restricts representatives to the smaller
neighborhoods and commutes with specialization and positive power maps.

Put $F_n f=f\circ D_n$. These are well defined on both stalks, because
the base maps fix the indicated points. On $M_0$, $F_2$ is invertible.
On a sufficiently small collar the character kills $\mu_2$, so a unique
predecessor is obtained by evaluating on square roots. The predecessor
doubles the dyadic radius. Continuity follows from the clopen original
stage and the localized homeomorphism in [Deninger, Proposition 7.4](https://arxiv.org/pdf/1807.06400#page=43).

On $M_3$, write $z=P(3)$ and take a logarithm disk about 1. For $A=2^m$,
shrink the radius so the character kills $\mu_A$. The predecessor is
in the same logarithm chart precisely on the sector
$P(3^{1/A})=\exp(\operatorname{Log}z/A)$. Pull back by that predecessor
there and extend by zero elsewhere. This defines $J_m$ on germs. For any
fixed $m$ one can shrink the disk to exclude the other $A-1$ roots from
the selected branch. The sector is clopen on the shrunken domain. Hence

$$
F_{2^m}J_m=1,\qquad J_mF_{2^m}=\mathbf1_{\text{selected sector}}.
$$

These formulas hold before averaging. Both maps preserve the kernel of
specialization. On $C$, raising to the second power is residual Frobenius
and fixes Galois classes. The positive return restricts to the identity
there, as does the supported predecessor.

## 2. Dyadic radius alone

**Claim.** The simultaneous fixed subspace of the $F_n$ for odd positive
$n$ in $M_0$ is $\mathbb Q\mathbf1$.

**Generic reduction.** Take a representative on a dyadic collar. Generic
characters form a dense subset by [Deninger, Theorem 9.2 and its proof](https://arxiv.org/pdf/1807.06400#page=54).
On generic finite-kernel characters the restriction to all roots of unity
has almost path-connected fibers, as in [the proof of Theorem 9.6, equations
(90)–(93)](https://arxiv.org/pdf/1807.06400#page=60). A locally constant
function is constant on each such fiber. The whole fiber is in the collar
when one of its points is. The Galois action on roots of unity over
$\mathbb Q$ is the full cyclotomic unit action. Equivalently, two torsion
characters of equal kernel size differ by a profinite unit, since their
prime-by-prime exponents differ by units. Thus the generic values are a
function $f(j,d)$ of the kernel order $2^j d$ with $d$ odd and positive.
All pairs occur. A generic finite-kernel character with torsion character
of this size exists by the same restriction result. An odd prime $\ell$
takes $(j,d)$ to $(j,\ell d)$.

**Uniformity from one injective residual character.** Fix a place over 2,
$v(2)=1$, and an injective residual character $\psi$ of
$\overline{\mathbb F}_2^\times$. Let $c$ be the value at this point.
On the cover, a neighborhood given by finitely many evaluations has value
$c$. There are $N$ and an odd integer $B>0$ such that

$$
j\ge N,\quad (d,B)=1 \quad\Longrightarrow\quad f(j,d)=c.
$$

Here is the construction showing the uniformity in $d$. Choose compatible
powers $2^q$ and put $R(x)=\mathrm{red}(x2^{-v(x)})$ for $x\ne0$. Choose
a retraction $\alpha$ from $\overline{\mathbb Q}^{\times}$ onto its
dyadic roots of unity, possible by divisibility of that subgroup, and
identify those roots with complex roots via $\iota$. Take $B$ divisible
by the odd orders of the reductions of the tested units. If $(d,B)=1$,
there is an endomorphism $e_d$ of the odd roots of unity of kernel size
$d$ fixing $\mu_B$. In the odd profinite components multiply by $d$
times a unit chosen to invert $d$ modulo $B$. For large $j$ the dyadic
factor in the following formula is 1 on the finitely many nonzero tests.

$$
\chi(x)=e_d(\psi(R(x)))\,\iota(\alpha(x))^{2^j}
          \exp(-b v(x))\exp(i t\lambda(x)),\qquad b>0 .
$$

Here $\lambda$ is an additive injection of
$\overline{\mathbb Q}^{\times}/\mu_\infty$ into $\mathbb R$, composed
with projection. Such an injection exists by choosing a basis of this
countable rational vector space. Take $b$ large for the positive-valuation
inputs, then $t$ small for the units. Each nontorsion $x$ forbids at most
countably many $t$ for which $\chi(x)=1$. Avoid their countable union.
This leaves a finite-kernel generic character in the specified neighborhood.
On odd torsion reduction is an isomorphism, and the dyadic factor has kernel
size $2^j$. Thus the full kernel has exactly the desired size. The finite
test and the choice of $N$ do not depend on $d$.

**Propagation.** For each prime $\ell\mid B$, the germ equality $F_\ell f=f$
gives a cutoff $N_\ell$ valid for every $d$. Take the maximum of these
finitely many cutoffs and $N$. Removing the prime divisors of $B$ from $d$
one at a time proves $f(j,d)=c$ on this common tail. Density now proves
the same equality everywhere on the smaller collar. Conversely constants
are fixed. Lean checks this finite-prime step in
[`propagate_odd`](../Curvy/ArithmeticSpecialization.lean).

Restriction $M_0\to M_3$ is injective. Indeed at each fixed $(j,d)$ one
can move an arbitrary generic character's value at 3 into any prescribed
open disk around 1 while keeping its torsion. Multiply by
$\exp(t v_3(x))$ with complex $t$ and $v_3(3)=1$. Each input with nonzero
valuation forbids only countably many $t$ that would enlarge the kernel.
The condition on the value at 3 leaves a nonempty open set. Generic
reduction and density therefore detect any nonzero coarse germ after
restriction. The constant line found above embeds in the finer space.

## 3. Keeping the value at 3 gives a counterexample

Use $M_3$ and shrink so $z=P(3)$ is near 1. This excludes characteristic
3. Let $h=h(P)$ be the integer for which the kernel on 3-primary roots
of unity has order $3^h$. It is finite and locally constant. Checking
triviality at level $h$ and nontriviality at level $h+1$ is a finite
clopen test. Choose compatible $\alpha_k=3^{1/3^k}$ and define

$$
w_k(P)=P(\alpha_k)\exp(-\operatorname{Log}z/3^k),\qquad
\eta(P)=w_{h(P)}(P).
$$

On a lift, $w_0=1$ and $w_{k+1}^3=w_k$. The index in $\eta$ is essential.
Since $P$ kills $\mu_{3^h}$, every conjugate choice of $\alpha_h$
has the same evaluation. Hence $\eta$ descends to $X$. On each clopen
height stratum it is continuous with values in a finite group. It is
therefore locally constant on the whole domain.

**Power law.** Fix $n=3^a u$ with $3\nmid u$. On a sufficiently small
disk $\operatorname{Log}(z^n)=n\operatorname{Log}z$. The kernel height
rises from $h$ to $h+a$, giving

$$
\eta(D_nP)=w_{h+a}(P)^{3^a u}=\eta(P)^u,\qquad
\operatorname{ord}\eta(D_nP)=\operatorname{ord}\eta(P).
$$

The last equality uses the fact that the order divides $3^h$. In
particular cubing moves to the next root level. Cubing a fixed phase
without moving the level would erroneously destroy an order-three test.
The neighborhood can depend on $n$, as is appropriate for simultaneous
fixed germs.

**Central restriction.** At a point of $C$, $\alpha_h$ reduces to a
$3^h$-th root of unity because 3 reduces to 1. Reduction identifies the
$3^h$-th roots of unity with those in the residue field. The character
kills them, so $\eta=1$. For $i\ge0$ put

$$
E_i(P)=\mathbf1_{\{\operatorname{ord}\eta(P)=3^{i+1}\}} .
$$

Every $E_i$ belongs to $\ker(\mathrm{sp}_3)$ and is fixed by every $F_n$.

**Realization in every base neighborhood.** Fix $h=i+1$. There is a
central residual character with 3-primary kernel of order $3^h$, obtained
by raising an injective residual character to $3^h$. In the preimage of
any given base neighborhood choose a generic finite-kernel character
with the same $h$ by density and openness of the height condition.
For $v_3(3)=1$ and integer $k$ twist this character by

$$
x\longmapsto\exp(2\pi i k v_3(x)).
$$

This twist fixes all rational inputs and all roots of unity, hence fixes
$\pi_3$ and $h$. It preserves the finite kernel. If a twisted value is 1,
the old value is torsion, so a power of the input lies in the old finite
kernel. The input itself is torsion, where the twist is trivial.
The twist multiplies $\eta$ by $\exp(2\pi i k/3^h)$. One can therefore
make $\eta$ primitive of order $3^h$. In that same base neighborhood
$E_i=1$ and all other tests vanish. This proves independence of the germs.

Put $T=\bigcup_{m\ge0}\ker(F_2^m)$. Since all finite combinations of the
$E_i$ are fixed by $F_2$, their span meets $T$ only in zero. They remain
independent in $M_3/T$ and the supported inverse fixes their classes.
The same argument applies if one kills vectors annihilated by any single
positive power map $F_n$. Thus requiring every positive odd return to fix
a class and making the dyadic return invertible still leaves infinitely
many central-zero classes in this finer direct image.

The [Lean calculation](../Curvy/ArithmeticSpecialization.lean) proves
the height and order laws, central vanishing, independence in filter germs
and persistence modulo transients. Its occurrence hypothesis is discharged
by the preceding *written* construction. The filter is the one generated
by preimages of base neighborhoods. Representatives can be extended
arbitrarily outside a sufficiently small collar.

## 4. What happens to the square-root branches?

Here is an intermediate system where the kernel and the trace can both
be computed. Continue to use $h$ from section 3, but retain the **dyadic**
root branches of 3. For a nonnegative $j$, define $e_j$ by two tests.

1. Require that $P$ kills $\mu_{2^{j+1}}$.
2. Require that
   $P(3^{1/2^{j+1}})\exp(-\operatorname{Log}z/2^{j+1})=-1$.

Set $e_j=0$ if the first test fails. This convention makes every test
defined on one common neighborhood regardless of $j$. The tests are
disjoint by squaring. They vanish on $C$. At each fixed $h$ every $e_j$
is realized in every base neighborhood. Start near a central character
of height $h$, impose the first clopen test, then use the same valuation
twist as in section 3 with denominator $2^{j+1}$ in the resulting phase.
This does not change $h$. See also the [successive-level calculations](root-tower-coefficients.md).

Take $a:\mathbb N\to\mathbb Q$ and rows $s(h,j)$ of rational numbers,
each eventually zero in $j$. They give the arithmetic germ

$$
(a,s)\longmapsto a(h(P))+\sum_{j\ge0}s(h(P),j)e_j(P).
$$

The sum is locally finite since $h$ is locally constant. Restricting to
$C$ detects each $a(h)$, and the realization above then detects each
$s(h,j)$. Thus this is an injection into $M_3$. There is no common
bound on row length in this construction.

Write $F=F_2$, $J=J_1$ and $G=F_3$. The following formulas are exact
on this subspace. They follow from squaring the branch values, selecting
the principal predecessor, and multiplying dyadic phases by the unit 3.

| Map | Central value at h | Deviation at shell 0 | Deviation at shell j+1 |
| --- | --- | --- | --- |
| $F$ | $a(h)$ | $s(h,1)$ | $s(h,j+2)$ |
| $J$ | $a(h)$ | $-a(h)$ | $s(h,j)$ |
| $G$ | $a(h+1)$ | $s(h+1,0)$ | $s(h+1,j+1)$ |

The sector whose inverse is excluded has full value zero, which explains
the negative central value in the table. These formulas hold uniformly
in the labels. For example $e_{j+1}(D_2P)=e_j(P)$, including when the
torsion test fails, and $e_0(D_2P)=0$. On a small common collar
$J1=1-e_0$ and $Je_j=e_{j+1}$.

**Universal quotient.** Whenever $FJ=1$, the space $T$ of forward
transients is stable under both maps. The difference $x-JFx$ lies in
$\ker F$, so the induced maps are inverse on the quotient. Any linear
map intertwining $F$ with an injective return kills $T$ and factors
uniquely through this quotient. An injective equivariant embedding
remains injective after the quotient. These are the
[general Lean results](../Curvy/ReversibleQuotient.lean).

Here the transient condition is exactly $a=0$ and a **uniform** cutoff
$N$ with $s(h,j)=0$ for every $h$ and $j\ge N$. With a finite set of
labels this gives one surviving line per label. For unrestricted rows,
the classes of $s_z(h,j)=\mathbf1_{\{j=h+z\}}$, $z\in\mathbb Z$, with
$a=0$ form a bilateral shift. Forward return sends $z$ to $z-1$ and
reverse return sends it to $z+1$. No nonzero finite combination has a
uniform cutoff, since a sufficiently large row detects each coefficient
above any proposed cutoff. These classes survive in the larger quotient
of arithmetic germs as well.

**Periodic classes.** Denote the induced dyadic action by $A$. On the
reversible row quotient every $A^m$-fixed vector for $m>0$ is central.
Indeed a periodic tail in a finite row must vanish. Further, on the
kernel of central restriction $1-A^m$ is bijective. To solve
$y-A^my=x$ sum $x(h,j+km)$ over $k\ge0$ in each row. Each sum terminates.
A uniformly bounded input gives a uniformly bounded solution. The
negative-time equation follows from $1-A^{-m}=-A^{-m}(1-A^m)$.
This computes fixed classes and coinvariants. It does not by itself
assign a trace to the infinite shift.

**Cubing.** Consider the two-term complex $[V\xrightarrow{G-1}V]$
in degrees zero and one on this reversible row quotient $V$. A fixed
class has $a(h+1)=a(h)$ and all adjacent row differences vanish above
one common cutoff. Above that cutoff every row equals row zero, which
itself terminates. Thus the fixed class is a single scalar. Conversely
every scalar is fixed. The difference $G-1$ is surjective by the finite
prefix sums $\sum_{k<h}x(k,\cdot)$, including on the central values.
This primitive has finite rows, and uniform cutoffs stay uniform.
Consequently $H^0=\mathbb Q$, $H^1=0$ and each signed return has
cohomological trace one. The proof uses unrestricted rows. For instance,
a primitive of the constant label value one grows linearly in $h$.

This calculation explains why the square-root test passes while the
additional cube-root tests change the answer. For the full $M_3/T$, the
same cubing complex already has the independent $E_i$ in degree zero.
There is no finite-dimensional trace calculation for that full complex here.

## 5. Compression, ramification and the signed weights

At a fixed finite depth let $g$ be the doubling map at a positive
repetition on a nontrivial equivariant quotient of the digits. Some
iterate of $g$ is constant at the central class $o$. Hence a comparison
$q$ satisfying $q(f\circ g)=Uq(f)$ with $U$ injective obeys
$q(f)=q(\mathbf1 f(o))$. A linear comparison therefore has at most one
generating vector. Refinement and the exact level-raising inverse both
preserve evaluation at the origin.

After same-depth averaging, the reverse matrix $B$ has a nonzero entry
$B(o,u)$ for some $u\ne o$ with $g(u)=o$. A function supported at $u$
can give any desired value at $o$ after applying $B$. Thus also imposing
$qB=Vq$ makes $q$ constant, and zero if linear. A nonzero rescaling of
$B$ leaves the argument intact. In the opposite direction, if both
source returns are surjective, forward intertwining forces constant
outputs and backward intertwining forces a zero value at a missed state.
[ReturnComparison](../Curvy/ReturnComparison.lean) integrates the earlier
standalone finite comparison proof. These statements concern maps of
ordinary coefficient spaces. Derived correspondences have further data.

At the first integral step $t^2=3$, the reduced point over 2 gives
$1=t$. The divided trace of $a+bt$ is $a$, so its values on $1,t$ are
$1,0$. The nilpotent $t-1$ on the full special fiber retains precisely
the discrepancy. [RamifiedRoot](../Curvy/RamifiedRoot.lean) checks this
calculation. No identification of the divided trace with restriction of
locally constant character functions is valid from these data.

**Conditional product test.** For the common line of section 4 the
relative trace is one. Multiply by the primitive length $L=\log 2$ and
the local factor $\sqrt{|u|_2}/|1-u|_2$ for $u=2^{\pm m}$.
[BranchWeights](../Curvy/BranchWeights.lean) verifies both weights and
their signed sum for every $m>0$. The local-field normalization is the one
used in [Connes, §V, Theorem 3](https://arxiv.org/pdf/math/9811068#page=22).

| Return | Relative trace | Raw weight | Centered weight |
| --- | ---: | ---: | ---: |
| $+L$ | 1 | $L$ | $L/\sqrt 2$ |
| $+2L$ | 1 | $L$ | $L/2$ |
| $-L$ | 1 | $L/2$ | $L/\sqrt 2$ |
| $-2L$ | 1 | $L/4$ | $L/2$ |

The even zero-side coefficient is $-2L/\sqrt{2^m}$ at $mL$. The
[compact-window tests](../Curvy/CompactPrimeTests.lean) give zero below
$\log 2$, isolate 2 and 4, and give zero at 6. The local product model
matches the dyadic weights. Establishing that the arithmetic trace
multiplies in this way, and that all other contributions vanish in the
empty windows, still requires a comparison theorem.

## 6. Real place and the counting law

For the usual completed zeta factor $\pi^{-s/2}\Gamma(s/2)$ use a
continuous argument starting at height zero. The gamma phase is

$$
\theta(T)=\operatorname{Im}\log\Gamma(1/4+iT/2)-(T/2)\log\pi .
$$

For $w=1/4+iT/2$ the imaginary part of the leading terms in
[Stirling's expansion, DLMF 5.11.1](https://dlmf.nist.gov/5.11.E1) is
$(T/2)\log|w|-\arg(w)/4-T/2$. Since
$\log|w|=\log(T/2)+O(T^{-2})$ and $\arg(w)=\pi/2+O(T^{-1})$, this gives

$$
\theta(T)=\frac T2\left(\log\frac T{2\pi}-1\right)-\frac\pi8+O(1/T).
$$

At heights away from zeros the classical argument principle gives
$N(T)=1+\theta(T)/\pi+S(T)$. Here $S(T)$ is the continuous-variation
argument of zeta divided by $\pi$ along the usual path from 2. The
classical estimate is $S(T)=O(\log T)$.
[Brent, Platt and Trudgian, §2, equations (5)–(8)](https://maths-people.anu.edu.au/~brent/pd/rpb276-MC-preprint.pdf#page=4)
give the conventions and bounds. They use midpoint values at zero
ordinates, whereas Curvy includes the full endpoint multiplicity.

[CountingLaw](../Curvy/CountingLaw.lean) checks the main-phase algebra
including $1-1/8=7/8$. It proves unconditionally that the inclusive
multiplicity count is constant immediately to the right of any fixed
height and that this interval contains no zero ordinates. This follows
from local finiteness, without a simplicity hypothesis.
[`Counting.estimate`](../Curvy/RiemannVonMangoldt.lean) supplies the bound
away from the ordinates. Lean extends it with the same constant to every
$T\ge4$ and deduces both limits

$$
\frac{N(T)}{T\log T}\longrightarrow \frac1{2\pi},\qquad
\frac{N(T)-T\log T/(2\pi)}{T}\longrightarrow
-\frac{1+\log(2\pi)}{2\pi}.
$$

The [Lean proof](spectral-counting.md) uses a digamma estimate,
a finite rectangle and Jensen's inequality. Its $O(\log T)$ precision
does not require the sharper Stirling remainder displayed above.
The [algebraic count](../Curvy/SpectralCounting.lean) on exterior cohomology
agrees exactly. A separate argument would be needed for an operator on
the proposed arithmetic character space.

## Higher cohomology and the next comparison

A trace construction must specify its base map and supports before using
the unit coefficient. The radius-only ordinary direct image passes the
degree-zero odd-invariance test. The enriched direct image fails the
same test even under all positive power maps. In the specialization
triangle the extra fixed classes occur in the extension-by-zero term.
The [higher cohomology calculation](higher-cohomology-and-support.md)
computes the image of these scalars under odd-power descent and compares
support conditions. The finite cancellations depend on the chosen prime
sets. Justifying a particular descent under suspension and comparing it
with the local-field trace remain open.
