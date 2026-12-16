# Integer blocks and the cost of repeated prime powers

Curvy’s [one-sided zeta criterion](prime-window.md) can now be tested using only integer indices and primes. Put

$$
H_n=\sum_{j=1}^n\frac1j,\qquad
\theta(x)=\sum_{p\le x}\log p,\qquad
A(n)=n^3H_n-\sum_{j=1}^n\theta(n^3/j).
$$

In Lean, $A(n)$ is `-primeCube n`. The sign matters because the target is an **upper bound on the deficit**. Equivalently, it is a lower bound on the sum over primes. Define `PrimeWindows` by

$$
\forall\varepsilon>0\ \forall R_0\in\mathbb N_{\ge1}\
\exists R\in\mathbb N,\ R\ge R_0\quad
\forall n\in\mathbb N,\quad
R\le n,\ n^2\le R^3\ \Longrightarrow\ A(n)\le n^{2+\varepsilon}.
$$

[`upper_iff_primes`](../Curvy/PrimeWindow/PrimeBlocks.lean) proves this condition equivalent to the original arithmetic premise `Upper`. [`rh_of_primes`](../Curvy/PrimeWindow/PrimeBlocks.lean) proves the implication to Mathlib’s `RiemannHypothesis`. The hypothesis of this implication remains open here. [`prime_sublinear`](../Curvy/PrimeWindow/PrimeBlocks.lean) gives the unconditional result $|A(n)|=o(n^3)$. This leaves a gap of nearly one power of $n$ at small $\varepsilon$.

## Which primes enter?

Let $L(t)$ be the LCM of the positive integers through $\lfloor t\rfloor$, with $L(0)=1$. For integer $N,m\ge0$ set

$$
P_m(N)=\prod_{j=1}^m L(N/j),\qquad
Q_m(N)=\prod_{j=1}^m\operatorname{rad}(L(N/j)).
$$

Taking the radical **inside each layer** gives a primorial. One prime may occur in several layers. For example $n=2$ gives $N=8$, so $P_2(8)=840\cdot12=10080$, $Q_2(8)=210\cdot6=1260$ and the quotient is 8. The prime 3 survives in both layers. A radical taken after multiplication would lose one of those copies.

[`primeBlock_iff`](../Curvy/PrimeWindow/PrimeBlocks.lean) provides the equivalent integer-product target

$$
\log Q_n(n^3)\ \ge\ n^3 H_n-n^{2+\varepsilon}.
$$

## From LCM updates to a uniform bound

Write $J(d)=L(d)/L(d-1)$ for $d\ge1$. At a prime power $p^a$ this jump is $p$, and otherwise it is 1. [Adjacent](../Curvy/PrimeWindow/Adjacent.lean) proves

$$
\frac{P_m(N+1)}{P_m(N)}=
\prod_{\substack{j\mid N+1\\ j\le m}}J((N+1)/j).
$$

The complementary product over $j>m$ multiplies the [determinant](prime-window.md#a-finite-arithmetic-test) by the remaining factor. The two increments multiply to $N+1$. For $m=0$ the first increment is 1. For $m>N$ it is $N+1$. At $N+1=p^k$ and $m>0$ it is $p^{\min(k,1+\lfloor\log_p m\rfloor)}$.

Write $\psi(x)=\sum_{p^a\le x,\ a\ge1}\log p$. [Centering](../Curvy/PrimeWindow/Centering.lean) identifies the exact signed error

$$
E_m(N)=\log P_m(N)-NH_m
       =\sum_{j=1}^{m}\left(\psi(N/j)-N/j\right).
$$

For $y\ge1$, $m\ge1$ and $N=\lfloor my\rfloor$, let $G(y)=W(y)-B(y)$ be the [smoothed prime remainder](prime-window.md#the-exact-statement). The following [four corrections](../Curvy/PrimeWindow/LayerComparison.lean) enter the comparison. Here $D_m(N)=N!/P_m(N)$.

| Term | Exact expression | Bounds |
| --- | --- | --- |
| Weight rounding $\rho$ | $mW(y)-\log D_m(N)$ | $0\le\rho\le\psi(y)$ |
| Factorial $s$ | $\log N!-N\log N+N$ | $1\le s\le1+\log N$ |
| Harmonic $h$ | $N(H_m-\log m-\gamma)$ | $0\le h\le y$ |
| Endpoint $b$ | $m(B(y)-B(N/m))$ | $-2\le b\le\log y$ |

[`balance` and `layer_comparison`](../Curvy/PrimeWindow/LayerComparison.lean) give

$$
mG(y)+E_m(N)=\rho+s-h-b,\qquad
|mG(y)+E_m(N)|\le12y+\log m.
$$

This includes $y=\max(Y,N/m)$ in a clipped first cell. The constants are deliberately loose.

### Why a fixed cap helps

Assume $|\psi(t)-t|\le\delta t$ throughout $[y-1,my]$. Summing the errors in absolute value yields $|E_m(N)|\le\delta NH_m$ by [`finite_band`](../Curvy/PrimeWindow/Uniform.lean). The growing harmonic factor prevents that estimate alone from being uniform in $m$.

[Uniform](../Curvy/PrimeWindow/Uniform.lean) changes the cap twice.

1. Fix a large integer $K$. Mathlib’s prime number theorem gives $E_K(\lfloor Ky\rfloor)=o(y)$ for this fixed $K$. Dividing the comparison by $Ky$ leaves a limiting relative error at most $12/K$. Taking $K$ sufficiently large for each tolerance proves $G(y)=o(y)$.
2. Apply the comparison back at arbitrary large $m$. The relative cost is at most $12/m+\log(m)/(my)$, uniformly small once $m$ and $y$ are large. The finitely many smaller caps use the prime number theorem directly.

In particular [`uniform_region`](../Curvy/PrimeWindow/Uniform.lean) gives one threshold for every cap. For any $\delta>0$ there is a $T$ such that $|E_m(N)|\le\delta N$ whenever $m\ge1$ and $N\ge Tm$. This argument supplies no power rate.

## Passing from all real arguments to integer samples

Choose $m=n$ on $n^2\le y\le(n+1)^2$. The left endpoint has $N=n^3$. Each update of $E_n$ is the log of an integer between 1 and the new cell index, minus $H_n$. Summing over the intervening cells gives the [two-sided estimate](../Curvy/PrimeWindow/Cubes.lean)

$$
|nG(y)+E_n(n^3)|\le64n^2(1+\log n).
$$

The logarithmic factor fits inside any positive power allowance on a sufficiently late block. In the forward direction, start with a real window at $Y$ and use $R=\lfloor\sqrt Y\rfloor$. For each index use $y=\max(Y,n^2)$. In the reverse direction, a passing block starting at $R$ controls every $y$ in $[R^2,R^3]$ via $n=\lfloor\sqrt y\rfloor$. [CubeWindows](../Curvy/PrimeWindow/CubeWindows.lean) checks both endpoints. The two directions can change the exponent allowance and threshold. They do not assert equality of finite pass lists at fixed parameters.

## Where the higher powers go

Let $C(n)=E_n(n^3)$, written `cube n` in Lean. Then

$$
C(n)+A(n)
=\log\frac{P_n(n^3)}{Q_n(n^3)}
=\sum_{j=1}^n(\psi-\theta)(n^3/j).
$$

[RootWeights](../Curvy/PrimeWindow/RootWeights.lean) sandwiches $\sum_{j=1}^n\sqrt{n^3/j}$ between $2n^2-2n\sqrt n$ and $2n^2$. The smallest argument $n^3/j$ is $n^2$, so any pointwise square-root asymptotic on a tail transfers to the full sum.

[Repetitions](../Curvy/PrimeWindow/Repetitions.lean) combines Mathlib’s prime number theorem with bounds for $\psi-\theta$ to prove

$$
\frac{C(n)+A(n)}{n^2}\longrightarrow2,\qquad
\frac{1}{n^2}\sum_{j=1}^n\theta\!\left(\sqrt{n^3/j}\right)\longrightarrow2.
$$

The difference, from powers of exponent at least three, tends to zero after division by $n^2$. The square contribution matters at the exact quadratic scale. For every positive allowance, [`discard_powers`](../Curvy/PrimeWindow/PrimeBlocks.lean) absorbs it on a later block. This accounts for multiplicity in this family of LCM layers. The [single-triple companion question](prime-window.md#companion-test) has different input data and remains open.

## Reproduce the finite checks

~~~sh
lake build Curvy.PrimeWindow.PrimeBlocks
lake env lean scripts/audit_layers.lean
python3 scripts/check_layers.py
python3 scripts/check_layers.py --start 16 --epsilon 1/3
python3 scripts/check_layers.py --start 36 --epsilon 1/4
~~~

[The checker](../scripts/check_layers.py) tests $A(n)/n^2\le n^\varepsilon$. A deliberately failing example is `python3 scripts/check_layers.py --start 16 --epsilon 1/4`. The block command exits with 0 if all comparisons pass, 1 on a proved violation and 2 for an unresolved comparison without a violation.

| Integer indices | Allowance | Pass | Violation | Unresolved |
| --- | ---: | ---: | ---: | ---: |
| 16–64 | $1/3$ | 49 | 0 | 0 |
| 16–64 | $1/4$ | 40 | 9 | 0 |
| 36–216 | $1/4$ | 181 | 0 | 0 |

At $1/4$ the failing indices in the first block are 16 through 23 and 25. The normalized deficit at 25 is in $[2.236946,2.236947]$, just above $25^{1/4}=\sqrt5$. Both 24 and 26 pass. The last block demonstrates a later success at the same allowance. These results do not address arbitrarily late blocks.

The checker sieves up to $\lfloor R^{3/2}\rfloor^3$. It bounds logarithms using range reduction and 22 positive terms of the series for $\log((1+t)/(1-t))$ at $0\le t\le1/3$. It rounds outward at scale $2^{72}$ and bounds the tail by $2t^{45}/(45(1-t^2))$. For rational $\varepsilon=p/q$ the final comparison raises nonnegative rational endpoints to the integer power $q$. Display rounding plays no role in the decision. These finite calculations are Python checks, separate from the Lean proofs of the reductions. See the [verification record](verification.md).
