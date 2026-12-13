# Return growth and Möbius cancellation

There is one finite real sum $A_m$ for each order $m$. Its definition requires no zeros of zeta. The same row entries give $B_m$ when each term is replaced by its absolute value. Lean proves the following three statements.

| Sequence | Result |
| --- | --- |
| Signed sum | $\displaystyle \limsup_{m\to\infty}\lvert A_m\rvert^{1/m}\le \sqrt{107/100}\approx 1.034408$ |
| Absolute sum | $\displaystyle \limsup_{m\to\infty} B_m^{1/m}=2$ |
| Remaining estimate | $\displaystyle \mathrm{RH}\ \Longleftrightarrow\ \limsup_{m\to\infty}\lvert A_m\rvert^{1/m}\le 1$ |

The first two bounds are unconditional. The gap between them shows why bounding the individual magnitudes loses too much. The third statement leaves a signed cancellation estimate to prove.

## The real sums

For $n\ge 1$ put $x_n=3\log n$ and use the Möbius function $\mu$. Define

$$
\begin{aligned}
D_0(n)&=\mu(n)/n^2,\\
D_1(n)&=-x_nD_0(n),\\
D_{k+2}(n)&=(2(k+1)-x_n)D_{k+1}(n)-k(k+1)D_k(n),\\
A_m&=\frac{1}{m!}\sum_{1\le n<64^m}D_m(n),\qquad
B_m=\frac{1}{m!}\sum_{1\le n<64^m}|D_m(n)|.
\end{aligned}
$$

The upper endpoint is excluded. Order zero gives empty sums. Lean uses a range starting at zero, where the extra row vanishes. The cutoff grows exponentially, so direct computation becomes expensive quickly.

| $m$ | Upper endpoint | $A_m$ | $B_m$ |
| --- | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 |
| 1 | 64 | 1.03633740 | 1.86835307 |
| 2 | 4,096 | −0.49175465 | 3.78289800 |
| 3 | 262,144 | −0.31829247 | 7.86769908 |

These rounded examples check the recurrence and normalization. The estimates above concern arbitrarily large orders.

## Why these rows detect zeros

The map $s(z)=(2+z)/(1-z)$ takes the open unit disk onto $\operatorname{Re}s>1/2$ and takes zero to two. Near zero the absolutely convergent Möbius series gives

$$
F(z)=\sum_{n\ge1}\frac{\mu(n)}{n^{s(z)}}=\frac1{\zeta(s(z))}.
$$

Each summand $f_n(z)$ equals $\mu(n)n^{-2}\exp(-x_nz/(1-z))$. Differentiating $(1-z)^2 f_n'(z)=-x_n f_n(z)$ at zero gives the recurrence for $D_m(n)=f_n^{(m)}(0)$. See [MoebiusRecurrence](../Curvy/MoebiusRecurrence.lean).

**Truncation costs a bounded error.** On the circle of radius $1/4$, $\operatorname{Re}s(z)\ge 7/5$. For $n\ge64^m$ the individual magnitude is at most $4^{-m}n^{-16/15}$. The coefficient estimate on this circle costs $4^m$, so [FiniteMoebius](../Curvy/FiniteMoebius.lean) gives

$$
\big|[z^m]F-A_m\big|\le\sum_{n\ge1}n^{-16/15}.
$$

This also explains the choice of cutoff. No optimality is claimed.

**An extension detects every interior zero.** Write $Z(s)=(s-1)\zeta(s)$ with $Z(1)=1$ by the residue formula. For $q\ge1$, a root limsup at most $q$ is equivalent to analytic continuation of the germ throughout $|z|<1/q$. Any such extension $G$ satisfies $Z(s(z))G(z)=s(z)-1$ by the identity theorem. A zero of $Z$ there would force $s=1$, where $Z$ is nonzero. Conversely, in the absence of zeros the quotient $(s(z)-1)/Z(s(z))$ supplies the extension. The proof only evaluates the defining series in its half-plane of absolute convergence.

The inverse coordinate is $(s-2)/(s+1)$. Consequently [DiskContinuation](../Curvy/DiskContinuation.lean) and [MoebiusDisk](../Curvy/MoebiusDisk.lean) give the exact comparison

$$
\limsup |A_m|^{1/m}\le q
\quad\Longleftrightarrow\quad
|\rho+1|\le q|\rho-2|\quad\text{for every open-strip zero }\rho .
$$

At $q=1$ the distance condition says $\operatorname{Re}\rho\le1/2$. Reflection gives equality. If even one zero violates the condition at a given $q\ge1$, then $|A_m|>Cq^m$ infinitely often for every fixed $C$.

## Why the unconditional bound stops above one

For $\rho=\beta+i\gamma$ the squared distances differ by $6(\beta-1/2)$. Because $0<\beta<1$, the distance condition holds automatically when $(q^2-1)(1+\gamma^2)\ge3$. Thus any fixed $q>1$ requires checking only the zeros through a finite height $N$ with $(q^2-1)(1+N^2)\ge3$. As $q$ tends to one, this sufficient cutoff diverges.

[ZetaGrowth](../Curvy/ZetaGrowth.lean) pairs the positive theta kernel's Mellin integrands at $s$ and $1-s$. Bounding the two powers together by their real endpoint values removes a factor of two. For the entire part $\Lambda_0(s)=\Lambda(s)+1/s+1/(1-s)$ of the completed zeta function, this gives

$$
\|\Lambda_0(s)\|\le\|\Lambda_0(R)\|\quad
(1-R\le\operatorname{Re}s\le R).
$$

At $R=2$ the endpoint is $\pi/6-1/2<59/2500$. At every strip zero,
$1=|\rho||\rho-1||\Lambda_0(\rho)|$ and
$|\rho||\rho-1|\le\gamma^2+1/2$.
[ThetaHeight](../Curvy/ThetaHeight.lean) deduces $\gamma^2>293/7$. Taking $q^2=107/100$ now gives $(q^2-1)(1+\gamma^2)>3$. This proof uses no table of computed zeros.

## Why termwise estimates fail

[AbsoluteMoebius](../Curvy/AbsoluteMoebius.lean) uses the same cutoff and the same rows for $B_m$. Every circle of radius $t<1/2$ stays in $\operatorname{Re}s>1$, where the individual estimates sum absolutely. For $0<t<1/2$, Cauchy's bound gives $B_m\le C_t t^{-m}$, so the root limsup is at most two.

For the reverse inequality suppose $\sum_m B_m 2^{-m}$ converged. The termwise tail bound above adds only a constant to each $B_m$ when we restore the missing rows. We could then interchange both nonnegative sums and evaluate each row's Taylor series at $z=-1/2$. Since $s(-1/2)=1$, this would imply

$$
\sum_{n\ge1}\frac{|\mu(n)|}{n}
\le\sum_{m\ge0} 2^{-m}\sum_{n\ge1}\frac{|D_m(n)|}{m!}<\infty,
$$

contradicting the absolute divergence of the Möbius series at one. In particular every exponential base below two fails for $B_m$.

## Transfer to the original windows

Let $m_\rho$ be the analytic multiplicity. Sum over all open-strip zeros with $|\operatorname{Im}\rho|\le N$, including both signs. Write

$$
W_N(m)=\sum_{\rho}m_\rho e^{m(\rho-1/2)},\qquad M_N=\sum_{\rho}m_\rho .
$$

The theorem `window_bound_of_arithmetic` converts a signed root limsup at most $q\ge1$ into

$$
|W_N(m)|\le M_N\exp\left(\frac{m(q^2-1)(N^2+9/4)}6\right).
$$

Indeed, for $\beta>1/2$ in this window, $|\rho-2|^2\le N^2+9/4$. Apply the distance inequality, then sum the individual spectral contributions. At $q=1$ this gives the desired constant $C_N=M_N$. At the unconditional base the exponent still grows with time, and the estimate can be weaker than the elementary open-strip bound. The arithmetic sequence and the traces are linked by their growth conditions. No equality between their individual terms is assumed.

## How much sampling suffices

[ReturnGrowth](../Curvy/ReturnGrowth.lean) and [WindowGrowth](../Curvy/WindowGrowth.lean) also give a test directly on the returns. For every nonempty window,

$$
\limsup_{m\to\infty}|W_N(m)|^{1/m}
=\exp\left(\max_\rho\operatorname{Re}\rho-\tfrac12\right).
$$

Let $d_N$ count distinct bases $e^{\rho-1/2}$ in the window. Different zeros may yield identical bases at integer times. Their positive multiplicities add. The [finite separation estimate](return-rigidity.md) forces at least one value above $r^m$ in every sufficiently late block of $d_N$ consecutive returns whenever a surviving base has modulus greater than $r>0$.

Thus `rh_iff_sparse_blocks` says RH is equivalent to finding, for every fixed $N$ and every $r>1$, arbitrarily late blocks of $d_N$ consecutive times on which $|W_N(m)|\le r^m$ throughout. The gaps between blocks may be arbitrarily long. Empty windows impose no constraint.

A simple example shows the danger of isolated samples. Take the four bases $a,-a,a^{-1},-a^{-1}$ with unit weights and $a=3/2$. They are closed under reciprocation and have product one. All odd moments vanish, while every even moment is at least $2a^m$. Even a short formula for checking each return and a conserved determinant leave exponential growth possible. This example concerns finite moments. It makes no assertion about which configurations occur among actual zeta zeros.

## Reproduce

Run `python3 scripts/verify.py` for the build, finite checks and axiom audits, or add `--replay` to replay each module and the root. The [growth audit](../scripts/audit_growth.lean) identifies the relevant theorems by name. The [numerical check](../scripts/check_moebius.py) uses the divisor sums of $\mu$ to verify the sieve. It compares the two-step recurrence to the independent expansion

$$
[z^m]\exp(-xz/(1-z))=
\sum_{j=1}^m\binom{m-1}{j-1}\frac{(-x)^j}{j!}
\qquad(m\ge1).
$$

The polynomial checks use exact rationals. The four sample sums use floating point. The Lean proofs are independent of both checks.
