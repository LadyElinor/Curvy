# Signed returns and the real place

[Roadmap](spectral-roadmap.md) · [Axiom audit](../scripts/audit_spectral_tests.lean)

Stage 1 passes the four arithmetic tests. Lean proves real-place convergence unconditionally. The zero-sum theorem requires a quadratic counting bound. The global contour comparison remains open in Lean.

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

The vertical measure $ds/(2\pi i)$ becomes $du/(2\pi)$. The definition **archTerm** uses this normalization. **archTerm_eq** checks the equivalent integral with coefficient $1/\pi$ and the real logarithmic derivative. The derivation from a shifted contour is pending.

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

**Outstanding Lean input.** For some $A\ge0$, prove **QuadraticCount**,

$$
\sum_{|\Im\rho|\le T}m_\rho\le AT^2\qquad(T\ge1).
$$

Given this bound, **zero_sum** proves absolute convergence, convergence of the height cutoffs and the following estimate for every $R\ge1$.

$$
\left|Z(g)-\sum_{|\Im\rho|\le R}m_\rho h(w_\rho)\right|
\le\frac{8A C_3(g)}R.
$$

In $R<|\Im\rho|\le2R$ the total multiplicity is at most $4AR^2$ and every transform value has norm at most $C_3(g)/R^3$. Doubling the radius halves the resulting bound. Lean first bounds arbitrary finite subsets of the tail, then passes to the limit. No symmetry or simplicity of zeros is assumed.

The next proof target is the counting bound. One route is Jensen's inequality for the entire regularized completion, with a separate growth estimate on the outer circle and a proof that the analytic orders agree in the strip. The contour identity and independent geometric realization remain open.
