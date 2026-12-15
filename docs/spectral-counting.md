# Counting the exterior spectrum and choosing the real factor

The original prime circles fail in both directions. Keeping all primes
gives infinitely many distinct frequencies below every positive height.
Keeping any fixed finite set gives too few modes at large heights. The
second comparison now uses the **actual zeros**, including multiplicity.

## What is counted

Write $N(T)$ for the sum of analytic orders over the zeros of $\zeta$
with $0<\Re s<1$ and $0<\Im s\le T$. Two points at the same height
contribute separately. For the [exterior complex](exterior-complex.md)
at any choice of residue levels $D$, form a second count directly on
$H^1$. Take the points $z$ in that height interval where $X-z$ is a
nonunit and sum the least $k$ with $(X-z)^{k+1}\mid(X-z)^k$.
This length measures stabilization of the local filtration.

| Lean statement | Result |
| --- | --- |
| [`Descent.spectralCount_eq` and `Descent.spectralCount_low`](../Curvy/SpectralCounting.lean) | The algebraic count equals $N(T)$ at every real $T$. Both vanish through height 6. |
| [`Counting.inclusive_estimate`](../Curvy/RiemannVonMangoldt.lean) | For every $T\ge4$, the error from `smoothCount` is bounded by `Counting.rate` times $\log T$, including at a zero. |
| [`riemann_von_mangoldt` and `zero_count_limits`](../Curvy/RiemannVonMangoldt.lean) | The error is $O(\log T)$. The leading coefficient is $1/(2\pi)$ and the coefficient of $T$ is $-(1+\log(2\pi))/(2\pi)$. |
| [`Geometry.window_mass_eq`](../Curvy/RiemannVonMangoldt.lean) | The two-sided mass at each natural cutoff $n$ is exactly $2N(n)$. |
| [`finite_circles_below_count` and `finite_circles_below_spectrum`](../Curvy.lean) | For each fixed finite set of primes and fixed $c\ge0$, eventually $c$ times its mode count is strictly below both counts. |

In particular, with $u=T/(2\pi)$,

$$
N(T)=u(\log u-1)+\frac78+O(\log T).
$$

The error absorbs every fixed constant. The choice $7/8$ follows the
existing smooth benchmark. This estimate by itself cannot determine
that constant or a sharp remainder for the gamma phase.

## The rectangle and its three error terms

[`Contour.entire_formula`](../Curvy/FiniteContour.lean) allows an
arbitrary entire test in the finite residue calculation. Taking the
test to be $1$ counts zeros. Suppose $T>0$ misses every positive
ordinate. The rectangle has vertical sides $-1/2$ and $3/2$ and
horizontal sides at heights $\pm T$. Reflection $z\mapsto1-z$ pairs
opposite heights and preserves orders. The [height bound](../Curvy/ThetaHeight.lean)
excludes real zeros in the strip. Both poles of the completed function
have residue $-1$ in its logarithmic derivative. The boundary integral
is therefore $2\pi i(2N(T)-2)$.

Put $L=\zeta'/\zeta$ and define

$$
\begin{aligned}
A(T)&=\int_0^T\bigl(\Re\psi(1/4+it/2)-\log\pi\bigr)\,dt,\\
V(T)&=\int_{-T}^T L(3/2+it)\,dt,\\
H(y)&=\int_{1/2}^{3/2} L(x+iy)\,dx .
\end{aligned}
$$

Here $\psi=\Gamma'/\Gamma$. Splitting the completed logarithmic
derivative and shifting the gamma integral to the middle line gives
[`Counting.count_identity`](../Curvy/CountingRectangle.lean),

$$
2\pi(N(T)-1)=A(T)+\Re V(T)+\Im H(-T)-\Im H(T).
$$

### Real place

A [beta-integral comparison](../Curvy/DigammaAsymptotic.lean) bounds
$|\psi(n+1)-\psi(s+n)|$ by $|s-1|/(n+1)$ for $\Re s\ge2$.
The harmonic number limit then fixes the limiting error along horizontal
translates. For $\Re s>0$ and $|\Im s|\ge1$, put $v=\Re s+|\Im s|$.
The recurrence for $\psi$ and a derivative bound on the segment from
$s$ to $s+1$ bound each change in $\Re\psi(s)-\log|s|$ by
$4/v^2\le8/v-8/(v+1)$. Summing gives

$$
\left|\Re\psi(s)-\log|s|\right|\le \frac{8}{|\Im s|}.
$$

[`Counting.density_estimate`](../Curvy/CountingGamma.lean) bounds the
difference between the integrand of $A$ and $\log(t/(2\pi))$ by $17/t$
for $t\ge2$. With $M(T)=T(\log(T/(2\pi))-1)$ the result is
$|A(T)-M(T)|\le |A(2)-M(2)|+17\log T$.

### Right edge

On $\Re s=3/2$ the [Euler logarithm](../Curvy/CountingEuler.lean)
has an absolutely convergent series with coefficients
$\Lambda(n)/\log n$ for $n\ge2$. Let $B$ be its sum of absolute terms
at $3/2$. Its derivative is $L$. Evaluating at the endpoints gives
$|\Re V(T)|\le2B$. The same series gives
$|\zeta(3/2+iy)^{-1}|\le e^B$.

### Horizontal edges

A small value of $\zeta$ close to the edge can make its logarithmic
derivative large. The proof bounds the net change in argument. For
$|y|=T$ set

$$
r_y(z)=\frac{\zeta(z+iy)}{\zeta(3/2+iy)},\qquad
F_y(z)=\frac{r_y(z)+r_{-y}(z)}{2}.
$$

On the real segment $F_y(x)=\Re r_y(x)$. Integrating $L$ from $3/2+iy$
to $x+iy$ gives a [continuous logarithm](../Curvy/CountingTurns.lean)
of $r_y(x)$ starting at zero. Each level $k\pi+\pi/2$ crossed by the
absolute angle forces a zero of $F_y$ at a distinct point. Thus the
closed disk of radius $1$ about $3/2$ contains at least
$\lfloor|\Im H(y)|/\pi\rfloor$ zeros. This argument works without
monotonicity of the angle or a uniform distance from the nearest zero.

[`Counting.zeta_growth`](../Curvy/ZetaHalfPlane.lean) uses summation by
parts and continuation of the fractional-part integral

$$
\zeta(s)=\frac{1}{s-1}+1-s\int_1^\infty \{x\} x^{-s-1}\,dx
\qquad(\Re s>0,\ s\ne1).
$$

It gives $|\zeta(s)|\le2+4|s|$ for $\Re s\ge1/4$, $|\Im s|\ge1$.
For $T\ge4$ this bounds $|F_y|$ on the larger disk of radius $5/4$
by $8Te^B$. Since $F_y(3/2)=1$, [Jensen's bound](../Curvy/CountingJensen.lean)
yields

$$
|\Im H(y)|\le\pi\left(1+\frac{\log 8+B+\log T}{\log(5/4)}\right).
$$

Combining the estimates proves `Counting.off_bound`. Local finiteness
gives a short interval immediately to the right of each height on which
the count is unchanged. [`inclusive_at`](../Curvy/CountingLaw.lean)
passes to the limit from that interval with the same constant. This
includes the full order at the endpoint without integrating through a pole.

## Why the real scale is fixed

The [symmetric twist](../Curvy/ExteriorControl.lean) preserves the
finite factors, both endpoint normalizations and the central phase, yet
adds a spectral point at $2$. A stronger local input is needed.

Choose a differentiable real profile $f$ with $f(0)=1$ and require
$f(x)f(y)$ to be invariant under every rotation of the plane. This is
an **additional local symmetry**. Differentiation at angle zero gives

$$
y f(y) f'(x)=x f(x) f'(y).
$$

Choose $y\ne0$ close enough to zero that $f(y)\ne0$. Solving the
resulting first-order equation with an integrating factor gives
$f(x)=e^{-w x^2}$ for some real $w$. [`RealStationary.shape`](../Curvy/RealStationary.lean)
does not assume positivity, decay or an equation for $f$ in advance.

Use the Mellin factor $G_f(s)=\mathcal M(x\mapsto f(\sqrt x))(s/2)$
on the right and $G_f(1-s)$ on the left. Require **one pair of entire
functions** $a,b$, with $b$ not identically zero, satisfying both
[exterior equations](../Curvy/RealStationary.lean). This is `Glues D f`.

1. Some $s$ with $\Re s>2$ has $b(s)\ne0$. At that point the Mellin
   integral must be integrable. For $w\le0$ the integrand has norm at
   least one on $(1,\infty)$, a contradiction.
2. Write $w=\pi c$ with $c>0$. The change of variable in the Mellin
   integral multiplies the standard factor by $u(s)=c^{-s/2}$.
   The right equation alone admits a nonzero output at **every** such
   scale by [`right_only`](../Curvy/RealGluing.lean).
3. Apply the [existing continuation theorem](../Curvy/ExteriorContinuation.lean)
   for the standard factor to the inputs $ua$ and $u(1-s)a$. Their
   common output forces equal inputs by cancellation in the entire
   section graph. Since $a$ is nonzero, $u(s)=u(1-s)$ identically.
   At $s=0$ this gives $1=c^{-1/2}$ and hence $c=1$.

[`RealStationary.glues_iff`](../Curvy/RealGluing.lean) proves the converse
as well. Under the stated local hypotheses, a nonzero common output exists
exactly for $f(x)=e^{-\pi x^2}$. Fourier self-duality follows. The Mellin
factor is $\Gamma_{\mathbb R}(s)$ for $\Re s>0$ and differs from the
twisted factor at $2$. Independently, [`unique`](../Curvy/RealStationary.lean)
selects the same scale if Fourier self-duality is imposed locally instead.

The comparison uses the standard completed zeta functional equation
through exterior continuation. It does not derive rotation invariance
from the prime matrices. The algebraic count leaves three questions open here. A Hilbert space
completion still requires a construction, RH requires a location argument
and the companion gap requires an independent upper bound.

## Verification

[The counting report](../scripts/audit_counting.lean) lists the key
declarations. The [verification record](verification.md) covers the full
build, axiom audit and kernel replays. [Stage 4](../ROADMAP.md#4-test-one-global-construction)
asks whether a single coefficient construction supplies the real action
and the finite arithmetic marks.
