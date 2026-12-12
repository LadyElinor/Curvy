# Signed returns and the real place

[Roadmap](spectral-roadmap.md) · [Axiom audit](../scripts/audit_spectral_tests.lean)

Stage 1 passes the four arithmetic tests. Stage 2 has a formal local calculation and a conditional convergence theorem. The growth argument below is written mathematics. The global contour comparison remains open in Lean.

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

**Written growth proof.** Put $z=1/4+iu/2$. Since $|\arg z|\le\pi/2$, the [DLMF digamma expansion and remainder bound](https://dlmf.nist.gov/5.11#E2) give $\psi(z)=\log z-1/(2z)+O(|z|^{-2})$ uniformly as $|u|\to\infty$. Here $\Re(1/z)=1/(4|z|^2)$ and $\log|z|=\log(|u|/2)+\tfrac12\log(1+1/(4u^2))$. Hence

$$
D(u)=\log(|u|/(2\pi))+O(|u|^{-2}).
$$

Continuity on the remaining compact interval gives a global bound $|D(u)|\le C(1+|u|)$. This last bound is the explicit **DensityGrowth** hypothesis. Given it, **angular_integrable** proves absolute integrability for Schwartz time tests using the zeroth and first absolute moments of the transformed test.

Next formalize the growth bound, establish strip decay for the complex transform and bound the multiplicity-weighted zero tail. No spectral identification or hypothesis on zero locations enters these calculations.
