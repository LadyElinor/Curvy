# Signed returns and the real place

[Roadmap](spectral-roadmap.md) · [Axiom audit](../scripts/audit_spectral_tests.lean)

Stage 1 passes the four arithmetic tests. Lean proves real-place convergence unconditionally. The zero-sum theorem now includes a proof of the counting bound. The [contour comparison](contour-comparison.md) proves the identity for real even smooth compact tests.

## What fixes the inverse mass?

Write $L=\log p$, $n=p^m$ and $t=\log n$ for $m\ge1$. With forward mass $L$ and backward mass $b$, multiplying by $e^{-t/2}$ at each signed time gives

$$
L e^{-t/2}=b e^{t/2}\quad\Longleftrightarrow\quad b=L/n.
$$

In [SpectralTests](../Curvy/SpectralTests.lean), **inverse_iff** proves uniqueness under this symmetry requirement. **local_centered_pair** obtains both masses from the inverse norms of $1-p^m$ and $1-p^{-m}$ in the local field, multiplied by $L$. At $p=2,m=2$, the two raw masses are $\log 2$ and $(\log 2)/4$. Both become $(\log 2)/2$. A scalar circle with equal raw masses would give a backward term four times too large. A global trace must still explain why the local denominator occurs.

**reindex** identifies the packet sum with the sum of

$$
-\frac{\Lambda(n)}{\sqrt n}\big(g(\log n)+g(-\log n)\big)
$$

over positive integers starting at 2. The Lean sum also includes 0 and 1 with zero weight. **finite_cutoff** works without evenness for support in $[-R,R]$ once the cutoff reaches $\lfloor e^R\rfloor$. For even tests the four isolated windows give $0$, $-\sqrt2\log 2\,g(\log 2)$, $-\log 2\,g(\log 4)$ and $0$ respectively, below the first return and around the times for 2, 4 and 6.

## Normalizations and poles

[SpectralTransform](../Curvy/SpectralTransform.lean) proves $h(u)=\mathcal Fg(-u/(2\pi))$ for $h(z)=\int e^{izt}g(t)\,dt$ and preserves the Schwartz class on the real axis. For compactly supported smooth tests the pole moments at $i/2,-i/2$ have weights $e^{-t/2},e^{t/2}$. Evenness gives $2h(i/2)$ for their sum. Lean uses total integrals. The algebraic transform identities alone do not establish convergence for arbitrary complex arguments.

For the meromorphic completion $M=\Gamma_{\mathbb R}\zeta$, **completed_reflection** proves the change of sign of its logarithmic derivative under $s\mapsto1-s$ away from the two poles. **log_residue_zero** and **log_residue_one** prove the punctured limits of $(s-a)M'(s)/M(s)$ are both $-1$. Thus a residue sum counts zeros positively and subtracts the two pole tests. Solving for the zero sum adds the pole tests.

## Real-place convergence

[ArchimedeanFactor](../Curvy/ArchimedeanFactor.lean) differentiates the gamma factor and connects the result to the packet Laplace series for $\Re s>1$. On the central line it proves continuity and the identity

$$
D(u)=2\Re\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(1/2+iu)
=\Re\psi(1/4+iu/2)-\log\pi.
$$

The vertical measure $ds/(2\pi i)$ becomes $du/(2\pi)$. The definition **archTerm** uses this normalization. **archTerm_eq** checks the equivalent integral with coefficient $1/\pi$ and the real logarithmic derivative. The theorem **gamma_integral** in [GammaVertical](../Curvy/GammaVertical.lean) derives this term by shifting the contour.

**Lean proof.** [DigammaGrowth](../Curvy/DigammaGrowth.lean) compares two beta integrals. For $\Re s\ge2$ and $0<x\le1$, the derivative of $x^{s-1}$ has norm at most $|s-1|$. Thus $|x^{s-1}-1|\le |s-1|(1-x)$. After multiplying by $(1-x)^{t-1}$ and integrating for real $t>0$ we obtain

$$
\left|B(s,t)-\frac1t\right|\le |s-1|.
$$

The difference inside the norm is the difference quotient at zero of $F(t)=\Gamma(s)\Gamma(1+t)/\Gamma(s+t)$, with $F(0)=1$. Taking $t\downarrow0$ gives $|\psi(1)-\psi(s)|\le |s-1|$. Applying the recurrence twice yields

$$
|\psi(z)|\le|\psi(1)|+|z|+9\qquad(\Re z\ge1/4).
$$

Consequently **density_growth** proves **DensityGrowth**. The theorems **integrable_density** and **angular_integrable** now use only the Schwartz test as input. The sharper logarithmic asymptotic from the [DLMF expansion](https://dlmf.nist.gov/5.11#E2) remains outside this Lean proof.

## How much of the zero sum can be omitted?

[StripDecay](../Curvy/StripDecay.lean) uses integration by parts for smooth compactly supported $g$. Throughout $|\Im w|\le1$ it proves

$$
|w|^k|h(w)|\le C_k(g),\qquad
C_k(g)=\int_{\mathbb R}e^{|t|}|g^{(k)}(t)|\,dt.
$$

[ZeroTail](../Curvy/ZeroTail.lean) indexes actual zeros $\rho$ in the open critical strip. It uses the analytic order $m_\rho$ and the full argument $w_\rho=(\rho-1/2)/i$. Zeros with equal heights remain distinct. The cutoff includes both signs and any height-zero point once, weighted by its order.

### Counting zeros with their analytic orders

[ZetaGrowth](../Curvy/ZetaGrowth.lean) uses Mathlib's modified theta kernel for the entire function $M_0(s)=M(s)+1/s+1/(1-s)$. Above 1 the kernel is a sum of nonnegative exponential terms. Below 1 the functional equation transfers that sign from the reciprocal argument. Comparing the Mellin integrand separately on these two intervals gives

$$
|M_0(s)|\le 2|M_0(b)|\qquad(1-b\le\Re s\le b).
$$

Take $T\ge1$, $n=\lceil 2T\rceil$ and $b=2(n+1)$. The strip contains the circle $|s|=4T$. At the real endpoint the gamma factor contains $n!$, bounded by $n^n$, and the Dirichlet series is bounded by $S=\sum_{m\ge1}m^{-2}$. Put $G=40(S+2)+2$. For the entire function $F(s)=s(s-1)M_0(s)+1$ the theorem **outer_bound** proves

$$
|F(s)|\le \exp\big((G+3\log(3T))T\big)\qquad(|s|\le4T).
$$

[JensenCount](../Curvy/JensenCount.lean) uses $F(0)=1$ and Jensen's inequality with radii $2T$ and $4T$. Each strip zero through absolute height $T$ lies in the smaller disk. In the strip the factors relating $F$ to zeta are analytic and nonzero, so **same_order** preserves the analytic order. Extra disk zeros can only increase the upper bound. The result **log_count** is

$$
N_{\pm}(T)=\sum_{|\Im\rho|\le T}m_\rho
\le \frac{(G+3\log(3T))T}{\log 2}.
$$

This upper bound counts both signs and suffices for the truncation estimate below. The [separate rectangle argument](spectral-counting.md) proves both leading coefficients with $O(\log T)$ error for positive heights, including the upper endpoint.

### Unconditional truncation error

**quadratic_count** supplies the earlier interface with $A=(G+9)/\log 2$. The theorem **zero_sum_unconditional** proves absolute convergence and convergence of the inclusive height cutoffs for every smooth compactly supported test. It gives error at most $8AC_3(g)/R$.

**log_tail** improves that bound. At a fixed cutoff $R\ge1$, **count_above** bounds $N_{\pm}(T)$ for $T\ge R$ by $A_R T^2$, where

$$
A_R=\frac{G+3\log(3R)+3}{R\log 2}.
$$

For $R<|\Im\rho|\le2R$ the total multiplicity is at most $4A_RR^2$ and each transform value has norm at most $C_3(g)/R^3$. Holding $A_R$ fixed, doubling the shell radius halves this bound. Summing the geometric majorant gives

$$
\left|Z(g)-\sum_{|\Im\rho|\le R}m_\rho h(w_\rho)\right|
\le\frac{8(G+3\log(3R)+3)C_3(g)}{R^2\log 2}.
$$

No assumptions about zero locations within the strip or simplicity of zeros enter the proof. Convergence permits the height limit on the zero side. The [contour proof](contour-comparison.md) uses this limit to establish $Z=P+A+B$.
