# The contour comparison

[GuinandWeil.lean](../Curvy/GuinandWeil.lean) proves the [roadmap identity](spectral-roadmap.md#the-target-identity) for every real, even, smooth compactly supported function $g$. The proof uses the classical completed zeta function. It gives a benchmark for any proposed geometric construction.

## The public theorem

After importing Curvy, inspect the statement and its dependencies with

~~~lean
import Curvy
#check Curvy.Contour.guinand_weil
#print axioms Curvy.Contour.guinand_weil
~~~

Write $h(w)=\int_{\mathbb R} e^{iwt}g(t)\,dt$ and $H(s)=h((s-1/2)/i)$. With $m_\rho$ the analytic order of zeta at $\rho$, Lean proves

$$
\begin{aligned}
\sum_{\substack{\zeta(\rho)=0\\0<\Re\rho<1}}m_\rho H(\rho)
={}&-2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt{n}}g(\log n)\\
&+\frac{1}{2\pi}\int_{\mathbb R}h(u)
\left(\Re\psi\left(\frac14+\frac{iu}2\right)-\log\pi\right)\,du\\
&+2h(i/2).
\end{aligned}
$$

The conclusion includes summability of the integer terms, integrability of the real-place integrand and a HasSum assertion for the zero family. The integer index in Lean starts at zero. The terms for 0 and 1 vanish. The zero index is the subtype of actual complex zeros in the open strip. It includes both signs of the height. No projection onto the critical line occurs.

## How the proof fits together

Let $M(s)=\Gamma_{\mathbb R}(s)\zeta(s)$ and orient the rectangle with vertical lines at $-1/2$ and $3/2$ counterclockwise. The integrand is $H(s)M'(s)/M(s)$.

1. **Vertical transforms.** [ContourTest](../Curvy/ContourTest.lean) differentiates under the integral on compact support. At $s=a+iu$ the transform is the angular Fourier transform of $e^{(a-1/2)t}g(t)$. Fourier inversion supplies the factor $2\pi$.
2. **Prime term.** [PrimeVertical](../Curvy/PrimeVertical.lean) integrates the absolutely convergent series for $-\zeta'/\zeta$ against the transformed test. Domination uses the absolute packet series at $a>1$ times a Schwartz function in $u$. The factor $e^{-at}$ and the preceding tilt leave $e^{-t/2}$. Each repetition keeps the primitive length $\log p$.
3. **Real place.** [GammaVertical](../Curvy/GammaVertical.lean) shifts the gamma logarithmic derivative from $3/2$ to $1/2$. Pairing opposite ordinates uses conjugation and evenness. [VerticalComparison](../Curvy/VerticalComparison.lean) uses the functional equation to combine both oriented vertical sides. Their infinite integrals sum to $2\pi i(P+A)$.
4. **Finite rectangles.** [RectangleKernel](../Curvy/RectangleKernel.lean) integrates $1/(s-p)$ on four edges. The logarithm on the left side uses the opposite argument, yielding the jump $2\pi i$. [RectangleResidues](../Curvy/RectangleResidues.lean) subtracts the principal parts one at a time and applies Cauchy–Goursat to the regular remainder.
5. **Which residues occur.** [FiniteContour](../Curvy/FiniteContour.lean) proves that every zero of the regularized completion lies in the open strip by reflection and nonvanishing on $\Re s\ge1$. Local factorization gives residue $m_\rho H(\rho)$, including multiple zeros. The two poles of $M$ give $-H(0)$ and $-H(1)$. For every positive height $R$ avoiding zeros the boundary integral is $2\pi i(Z_R-B)$.
6. **Horizontal bounds.** [DiskEstimate](../Curvy/DiskEstimate.lean) removes all zeros with $|\Im\rho|\le4T$ from the regularized completion, dividing by normalized factors $(1-s/\rho)^{m_\rho}$. They have modulus at least one on the circle of radius $12T$. The remaining entire function equals one at zero and has no zeros in the disk of radius $4T$. The maximum principle, a primitive of its logarithmic derivative, Borel–Carathéodory and a derivative bound control the remainder. Restoring the factors adds at most $\sum m_\rho/|s-\rho|$ to the estimate.
7. **Passing to the limit.** [EdgeEstimate](../Curvy/EdgeEstimate.lean) places more grid points in $[n+2,n+3]$ than there are nearby zeros. One point stays at least a constant times $T^{-2}$ away from their absolute heights. The quadratic count then gives an $O(T^4)$ bound on both horizontal sides. [ContourBoundary](../Curvy/ContourBoundary.lean) combines this with fifth-order decay to make both integrals vanish. The previously proved [absolute zero sum](spectral-tests.md#unconditional-truncation-error) converges along these heights. Equating the limits gives $Z=P+A+B$.

The intermediate lemma **comparison_of_rectangles** takes the finite identity and the horizontal estimate as inputs. **explicit_formula** supplies both from theorems. **guinand_weil** reindexes by integers and exposes the real-place integral and pole term.

## Reusable tests for geometry

**spectral_windows** evaluates $Z-A-B$ in four windows. For a test equal to one at the indicated positive sample, the results are

| Positive time support | $Z-A-B$ |
| --- | ---: |
| Below $\log 2$ | $0$ |
| Between $0$ and $\log 3$ | $-\sqrt 2\log 2$ |
| Between $\log 3$ and $\log 5$ | $-\log 2$ |
| Between $\log 5$ and $\log 7$ | $0$ |

In the last window the apparent return at $\log 6$ must disappear. The first and last windows allow the full zero sum to be nonzero because the real place and poles still contribute.

**finite_error** compares the sum through absolute height $R\ge1$ with the exact real-place and pole terms plus the finite prime sum through any integer cutoff at least $\lfloor e^B\rfloor$ when the support is bounded above by $B$. Its error is $O_g(\log R/R^2)$ with the explicit constant from JensenCount. Numerical use also needs certified integration and complete zero data.

The next test is to construct a trace from the geometry alone and apply these windows before comparing it on all even tests. Even tests can only determine the symmetrized trace. Agreement on this class alone does not establish an operator, positivity, or RH.
