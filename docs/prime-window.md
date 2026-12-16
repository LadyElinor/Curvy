# From prime windows to zeta zeros

**What is proved.** For the Riemann zeta function, Curvy gives a sufficient one-sided arithmetic condition for RH. It also gives an equivalent test of that condition using factorials and least common multiples. Each proposed window requires finitely many comparisons of real numbers. **What remains open here** is producing passing windows arbitrarily far out for every positive exponent allowance.

The arithmetic normalization comes from [Levent Alpöge’s announcement, page 3](https://alpo.ge/remark.pdf). Curvy proves the implication in its pinned Mathlib environment. It imports no external RH result. The integral lifts below are elementary affine maps. The development makes no claim about theta lifts between unitary groups, Galois cohomology or Dirichlet characters. The [separate external comparison](rh-bridge.md) has its own version and verification record.

[The integer-block extension](layer-blocks.md) reduces the same premise to prime-only samples. It proves a uniform sublinear estimate for signed LCM layers and computes the leading cost of discarding repeated powers.

## The exact statement

Write $\gamma$ for the Euler–Mascheroni constant and $\Lambda$ for the von Mangoldt function. Set

$$
W(y)=\sum_{2\le n\le y}\Lambda(n)(y/n-1),\qquad
B(y)=y\log y-(1+\gamma)y,\qquad G(y)=W(y)-B(y).
$$

The hypothesis [`Upper`](../Curvy/PrimeWindow/Criterion.lean) is

$$
\forall\varepsilon>0\ \forall Y_0\ge1\ \exists Y\ge Y_0\
\forall y\in[Y,Y^{3/2}],\quad G(y)\le y^{1/2+\varepsilon}.
$$

One window must work for **every real argument** in the interval. The window can depend on both $\varepsilon$ and $Y_0$. There is no lower estimate on $G$ and no hypothesis in the gaps between windows. [`violations`](../Curvy/PrimeWindow/Criterion.lean) proves a more local statement. If $\zeta(\rho)=0$ and $0<\theta<\Re\rho$, every sufficiently late window contains a $y$ with $G(y)>y^\theta$. Reflection then gives `rh_of_upper`.

| Lean result | Direction proved |
| --- | --- |
| [`window_iff`](../Curvy/PrimeWindow/Test.lean) | `Upper` iff the corresponding lower bound for the signed marked trace, for any supplied diagram, marks and caps |
| [`upper_iff_layers` and `upper_iff_certificate`](../Curvy/PrimeWindow/Determinant.lean) | `Upper` iff the factorial and LCM bound on windows, also iff an integer matrix certificate on windows |
| [`upper_iff_grid`](../Curvy/PrimeWindow/Grid.lean) | `Upper` iff a finite list of LCM comparisons passes on arbitrarily late windows for each allowance |
| [`upper_iff_primes`](../Curvy/PrimeWindow/PrimeBlocks.lean) | `Upper` iff the prime-only test passes on arbitrarily late integer blocks for every positive allowance |
| [`rh_of_grid`](../Curvy/PrimeWindow/Grid.lean) | Passing the quantified grid criterion implies Mathlib’s `RiemannHypothesis` |
| [`energy_of_marked`](../Curvy/PrimeWindow/Criterion.lean) | The marked inequality on the arithmetic windows implies the one-step energy upper bound at every spectral height cutoff |

The equivalences concern arithmetic conditions. This development only uses the implication **toward** RH. The height cutoff in [`windowEnergy`](../Curvy/WindowEnergy.lean) and the arithmetic scale $y$ play different roles.

## Why one side suffices

1. **Read off the prime sum.** The compact even kernel is $g_y(t)=\sinh(\max(\log y-|t|,0)/2)$. For $n\le y$, multiplying the signed weight $-2\Lambda(n)/\sqrt n$ by $-\sqrt y\,g_y(\log n)$ gives $\Lambda(n)(y/n-1)$. The value at $n=y$ is zero. Thus `marked_identity` gives $G(y)=-\sqrt y\,\Re S_y-B(y)$ for the signed sum $S_y$. This explains the lower bound $\Re S_y\ge\sqrt y(1+\gamma-\log y)-y^\varepsilon$. The direct prime-side calculation avoids applying a smooth-test trace theorem at the corners of this kernel.

2. **Continue the transform.** Put $f(t)=G(e^t)$. [Growth](../Curvy/PrimeWindow/Growth.lean) proves measurability and $|f(t)|\le6e^{3t}$ for $t\ge0$. [Laplace](../Curvy/PrimeWindow/Laplace.lean) integrates the individual pulses on $t>\log n$ and justifies summation under the integral. For $\Re s>5$ it obtains

$$
F(s)=\int_0^\infty f(t)e^{-st}\,dt
=-\frac{\zeta'(s)}{s(s-1)\zeta(s)}-\frac{1}{(s-1)^2}+\frac{1+\gamma}{s-1}.
$$

[Poles](../Curvy/PrimeWindow/Poles.lean) rewrites this via a divided difference of the logarithmic derivative of $(s-1)\zeta(s)$. Its value before differencing at 1 is $\gamma$. Both singular terms at 1 cancel. At a zero $p$ of multiplicity $r$ in the strip, the residue of $F$ is $-r/(p(p-1))\ne0$.

3. **Isolate one zero.** Choose $\theta<\beta<\Re\rho$. From a sufficiently large real starting point choose a nearest zeta zero $p$, using finiteness on compact sets. Move halfway to $p$, obtaining $w$ with $a=\Re w\ge1000$. [Disks](../Curvy/PrimeWindow/Disks.lean) proves that the closed disk of radius $d=|w-p|<a-\beta$ about $w$ meets the zero set only at $p$. The same radius about $a$ misses the zero set. The strict inequality uses the [height bound](../Curvy/ThetaHeight.lean), which excludes a real strip zero.

4. **Compare moments.** Set $U=\log Y$ and $k=\lceil6aU/5\rceil$. Denote the Taylor coefficient of $F(w-z)$ at order $k$ by $A_k(w)$. Its integral uses the positive weight $t^k e^{-at}/k!$ times a phase. By the triangle inequality, $|A_k(w)|+\Re A_k(a)$ is at most the integral of that weight times $|f|+f$. Negative values of $f$ drop out. On $[U,3U/2]$ the one-sided hypothesis controls the positive part. Off the interval, [two exponential tilts](../Curvy/PrimeWindow/Tails.lean) control both tails. [`window_coeff`](../Curvy/PrimeWindow/Moments.lean) bounds the sum by a constant times $(a-\beta)^{-k}$.

5. **Compare radii.** The isolated pole contributes a coefficient of modulus $|r/(p(p-1))|d^{-k-1}$. The regular remainder and the real comparison have analytic disks of radii strictly greater than $d$. Cauchy bounds make their coefficients smaller than the pole term for all sufficiently large $k$. Since $a-\beta>d$, [`eventually_violation`](../Curvy/PrimeWindow/Landau.lean) follows. There is no selection of a favorable phase and no simplicity assumption.

## A finite arithmetic test

For positive integers $m$ and real $y\ge1$, put $N=\lfloor my\rfloor$. Write $L(n)=\operatorname{lcm}(1,\ldots,n)$ with $L(0)=1$. The jump $J(n)=L(n)/L(n-1)$ equals $p$ at a prime power $n=p^r$ and 1 elsewhere. Define

$$
D_m(N)=\prod_{n=1}^{N}J(n)^{\max(\lfloor N/n\rfloor-m,0)},\qquad
P_m(N)=\prod_{j=1}^{m} L(\lfloor N/j\rfloor).
$$

[`factorial_split`](../Curvy/PrimeWindow/Factorial.lean) proves the integer identity $D_m(N)P_m(N)=N!$. Each copy of $\log J(n)$ in $\log N!$ occurs $\lfloor N/n\rfloor$ times. The first $m$ layers take $\min(m,\lfloor N/n\rfloor)$ copies, leaving the exponent in $D_m$.

For example $y=9$, $m=3$ gives $N=27$. The first three layers are $L(27)=80\,313\,433\,200$, $L(13)=360\,360$ and $L(9)=2520$. Dividing $27!$ by their product gives $149\,299\,200$. The rows at $2,3,4,5,7$ contribute $2^{10},3^6,2^3,5^2,7^0$, respectively. Every later row has exponent zero.

[`rounding` and `scaled_comparison`](../Curvy/PrimeWindow/Rounding.lean) prove

$$
0\le W(y)-\frac{\log D_m(N)}m
\le\frac{\psi(y)}m\le(\log4+4)\sqrt y\quad(m\ge\sqrt y).
$$

The first error bound holds for **every** positive $m$. Each prime power loses less than one iteration. The last bound uses Mathlib’s elementary Chebyshev estimate. The constant is absorbed by taking a later window at half the requested $\varepsilon$.

### Checking one window

For $Y\ge e^2$, let $Z=Y^{3/2}$ and choose the **single** integer $m=\lceil\sqrt Z\rceil$. For each integer $N$ from $\lfloor mY\rfloor$ through $\lfloor mZ\rfloor$ inclusive, put $x_N=\max(Y,N/m)$. Check

$$
\log P_m(N)\ \ge\ \log(N!)-m\left(B(x_N)+x_N^{1/2+\varepsilon}\right).
$$

[`grid_iff`](../Curvy/PrimeWindow/Grid.lean) proves this is exact for the rounded function on the entire window. Within each cell $N$ is fixed and the budget increases. The maximum with $Y$ clips the first cell. The last cell can consist of a single endpoint. These are finitely many **real** comparisons. The theorem supplies no algorithm for deciding equality of transcendental quantities.

The grid and the pointwise choice $m=\lceil\sqrt y\rceil$ can use different denominators. Their window criteria agree after quantifying over allowances and thresholds. A pass at one fixed allowance and window does not establish `Upper`.

## What the determinant forces

The integral map $x\mapsto p(x+u)$ reduces to the [simultaneous marked return](../Curvy/ReturnClasses/PrimeBlock.lean). After $k$ steps, two inputs differ by $p^k$ times their initial difference. [Iteration](../Curvy/PrimeWindow/Iteration.lean) proves the matrix-entry formula and exact Vandermonde scaling. Reduction can lose this difference once the depth is exhausted.

[`experiment`](../Curvy/PrimeWindow/Factorial.lean) uses the difference of walks starting at 1 and 0 as a diagonal entry. The auxiliary experiment uses the exponents above. Its determinant is $D_m(N)$ for **every** choice of marks. This construction prescribes a separate count for each prime power. It gives no derivation of those counts from a global action.

For any integer matrix $A$ with nonzero determinant divisible by $D_m(N)$, [`squeeze`](../Curvy/PrimeWindow/Determinant.lean) gives

$$
D_m(N)\le|\det A|\le\prod_j\sum_i |A_{ij}|.
$$

The diagonal experiment attains both inequalities. Columnwise divisibility suffices for the first one. Mixing the rows while retaining the determinant divisibility and nonvanishing cannot lower this minimum. The open estimate must bound the cost independently of substituting the desired bound on $G$.

### Companion test

For a primitive sum with $n=abc$, use one step at every divisor of $n$. Their jumps multiply to $n$. Removing the prime rows leaves the determinant $M=n/\operatorname{rad}(n)$. [`detects`](../Curvy/PrimeWindow/Companion.lean) identifies divisibility by this determinant with the three reuse conditions for an oriented candidate.

For $A=\left(\begin{smallmatrix}a&x\\ b&y\end{smallmatrix}\right)$, `powered_minimum` gives $\min|\det(A^k)|=M^k$ over primitive transversals. For each $k>0$, $C\ge0$ and $R=\operatorname{rad}(abc)$, `powered_iff` proves that a primitive transversal with $|\det(A^k)|\le(CR^\varepsilon ab)^k$ exists exactly when $c\le CR^{1+\varepsilon}$. Repetition has preserved even the constant. This is a limitation of this particular operation.

### What survives at finite depth

[Shifts](../Curvy/ReturnClasses/Shifts.lean) tests the mixed determinant after shifting the second mark. For depths $d_i$ the result is $\prod_i p^{d_i}$ at the unique shift $s_i=u_i-v_i\bmod p^{d_i}$, and zero at every other residue vector. At depth zero the only residue is 0 and its factor is 1. Refinement by independent increments $k_i$ averages over the lifts $s_i+j_i p^{d_i}$ with denominator $\prod_i p^{k_i}$. The proof specializes to the actual four cap depths and distinguishes the [fixed-endpoint pair](four-faces.md) with middle values 44 and 9.

The signed unshifted spectral trace is independent of the supplied marks. Additional information is available in the joint polynomial before taking the two axes. An intrinsic source of the marks and an independent estimate on the layer product remain separate research questions.

## Reproduce

~~~sh
lake build Curvy.PrimeWindow.Grid Curvy.PrimeWindow.Companion
lake env lean scripts/audit_prime_window.lean
python3 scripts/check_prime_window.py
~~~

The [Python controls](../scripts/check_prime_window.py) use exact integer and rational arithmetic for finite samples. They check the residue profiles, both integer factors, the floor errors on clipped cells and powered companion determinants. The analytic inequalities and quantifiers are checked in Lean. See the [project-wide verification record](verification.md).
