# Exact prime orders and the cost of repeated factors

How much can we learn about a primitive sum $a+b=c$ by retaining only the primes that occur exactly three times? For $N=abc$, put

$$
P(n)=\prod_{\substack{p\ge5\\v_p(n)=3}}p,\qquad
\sigma(n)=3\log P(n),\qquad
E(n)=\sum_{p\ge5}\max(v_p(n)-4,0)\log p.
$$

The first statistic selects primes. The second measures their full log contribution. The last counts every occurrence **after the fourth**, away from 2 and 3.

| Question | Lean result |
| --- | --- |
| Can a finite return detect $P$? | Yes. [The shared-input quotient](../Curvy/PrimeOrders/SharedInput.lean) at resolution four recovers it. |
| Does $P(N)$ alone control $c$? | [No on all primitive sums](../Curvy/PrimeOrders/Obstruction.lean). Both $c$ and the companion multiplicity can grow without bound at $P(N)=1$. |
| Is there a positive case? | [Yes](../Curvy/PrimeOrders/Height.lean). If $N\le P(N)^8$, then $c\le P(N)^4$. |
| What if all three terms are 3-full? | [The three height bounds](../Curvy/PrimeOrders/Total.lean) follow under explicit measurement estimates. Deriving those estimates is open in Curvy. |
| Can a further penalty survive? | [Yes, conditionally](../Curvy/PrimeOrders/Total.lean). An extra saving at $c$ contributes a quarter of its size to the final inequality. |

The [local proof on X](local-x.md) now derives the order-four to order-five
increase by evaluating the integral at the maximizing weights. The older
comparison below uses the original rounded rates. Both versions require a
global upper bound.

## Source and scope

The reference is OpenAI’s [Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf) in the December 14, 2026 edition. The [source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) gives the cover equations in §3, the frequency profiles in §4, rates in §§5–6 and the final inequalities in §7. The proofs here develop a comparison with Curvy’s existing [three sites](companions.md) and [finite support](resolution.md).

The [external Lean guide](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) describes a different proof of Beal from the manuscript argument. That project pins [Lean 4.34.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lean-toolchain). Curvy uses [Lean 4.36.0](../lean-toolchain), imports no external Beal result and makes no assertion that the external proof has been replayed here. All names below live under `Curvy.PrimeOrders`. The [audit](../scripts/audit_prime_orders.lean) prints key theorem types as well as their axiom dependencies. A proposition in the argument list must still be supplied even when the axiom list is standard.

## From two readings to an exact order

At prime $p$, read a column $(x,y)$ over $\mathbb Z/p^k$ with the two rows $(1,u)$ and $(1,pu)$. Each row in isolation attains every output. On a common column the two outputs differ by $(p-1)uy$. As $p-1$ is a unit, the attainable differences form the ideal $(u)$. Conversely, any permitted difference gives such a column. [`common`](../Curvy/PrimeOrders/SharedInput.lean) identifies the quotient with the one used in arithmetic support.

Take $u=n>0$. The base-$p$ logarithm of the quotient size is $\min(k,v_p(n))$. Thus the test at $k=j+1$ identifies order $j$ exactly. Every smaller cap confuses $p^j$ and $p^{j+1}$. At cap four, the values for $p^2,p^3,p^4,p^5$ are $2,3,4,4$. The last two have different costs even though they agree at this cap.

[`partition`](../Curvy/PrimeOrders/Orders.lean) reassembles the radical from all exact positive orders. The selected product is multiplicative on coprime inputs. This hypothesis matters since $P(5)P(25)=1$ but $P(125)=5$. For a primitive triple, $P(N)=P(a)P(b)P(c)$. With $D=\operatorname{rad}(N)$ and companion multiplicity $M=N/D$, the [rate calculation](../Curvy/PrimeOrders/Rates.lean) gives

$$
P(N)^2\mid M,\qquad 0\le E(c)\le E(N)\le\log M.
$$

## Why the domain matters

The [elementary estimate](../Curvy/PrimeOrders/Height.lean) uses $ab\ge a+b-1=c-1$. If $c>P(N)^4$, integrality gives $ab\ge P(N)^4$, contradicting $abc\le P(N)^8$. This leaves only $P(N)^8<N$ for the total comparison. It gives no corresponding reduction for the individual pairs.

A term is **3-full** when every prime dividing it has exponent at least three. The condition allows 1. An integer can be 3-full without being a perfect power. For instance $9\cdot438^3=2^3 3^5 73^3$ has exponents with gcd one.

The [obstruction](../Curvy/PrimeOrders/Obstruction.lean) proves that for every integer $k\ge4$ there is a primitive sum $1+b=c$ with

$$
5^k\le c\le 5^{3k},\quad v_5(c)\ge k,\quad
P(bc)=1,\quad E(c)\ge(k-4)\log 5.
$$

Here is how to choose the multiplier. Set $Q=5^k$ and try $c=Qt$ with $1\le t\le Q^2$. At each prime $p\ne5$, avoid $Qt\equiv0,1\bmod p^3$. Each residue removes at most $\lfloor Q^2/p^3\rfloor+1$ choices. Primes above $Q$ cannot divide either number to the third power. The [integer sieve](../Curvy/PrimeOrders/Sieve.lean) sums the bound using

$$
3\left\lfloor B/p^3\right\rfloor
\le\left\lfloor B/(p-1)\right\rfloor-\left\lfloor B/p\right\rfloor
\qquad(p\ge2).
$$

For $B=Q^2$ the two forbidden sets together have size at most $2B/3+2Q<B$ for $Q\ge7$. In a surviving sum, $b>1$ is cube-free, so the 3-full premise fails. This rules out replacing that premise by exact addition and coprimality alone. It leaves the abc question about $c/D$ untouched.

## Two complex covers

For the positive triple, $b_0=-a/b$ and $1-b_0=c/b$. The [fibre construction](../Curvy/PrimeOrders/Covers.lean) treats this as a point away from zero, one and infinity. It takes $r^m=b_0$ and then

$$
U^3=\alpha\frac{1+r}{1-r},\qquad
(m,\alpha)=(2,1)\ \text{on D},\quad (4,i)\ \text{on X}.
$$

The inverse recovers $r$ from $U$, so distinct first roots give disjoint triples of cube roots. Lean proves the counts six and twelve over $\mathbb C$ and the equivalent equation $(U^3-\alpha)^m=b_0(U^3+\alpha)^m$.

The [hexagon](../Curvy/PrimeOrders/Flags.lean) is $U^6=1$. On D its two triangles lie over zero and infinity. On X both lie over one. The cleared equation there factors as $-8i U^3(U^6-1)$, exposing the additional affine root at zero. For $\zeta^2+\zeta+1=0$, the row $(1-U,\zeta-\zeta^2U)$ sends the vertices to the six distinct rational lines represented by $(0,1),(1,-1),(1,0),(2,-1),(1,1),(1,-2)$. The [local calculations](local-x.md#the-four-branches) treat contact separately over the algebraic closure of the p-adic field.

## Shared frequency estimates

The [frequency calculation](../Curvy/PrimeOrders/Frequencies.lean) uses two readings on $[1,2)$ and one on $[2,5)$ for D, and two on $[1,4)$ for X. Frequencies $u$ and $pu$ can overlap at 2 and 3. For $u\ge1$ they cannot overlap at $p\ge5$. These are slots in the height calculation, with no asserted identification with zeta ordinates.

Given nonnegative lower valuations $v,w$ obeying $x+w=\delta+v$, let $L=\min(x,\delta)$. The two lower bounds are $x-L$ for $v$ and $\delta-L$ for $w$. [`from_kernel`](../Curvy/PrimeOrders/Frequencies.lean) takes the transport rule $v'\ge\min(1,qv)$ and its analogue for $w$, plus the upper-reading inequality. It then derives the four-term minimum for the pair at $u,qu$. For three frequencies the two pair totals count the same lower input twice, so `three_slots` subtracts $L$ once.

At zero weight and contact, with derivative bound $-1/2$, the isolated dyadic estimates are $-1/2$ on D and $-3/4$ on X. Both paired expressions evaluate to zero. The finite row model explains how a shared input can change the answer. The [isolated integrals](local-x.md#optimizing-the-integral) are evaluated on X for good primes. The [Witt construction](period-lifts.md#what-changes-when-the-inputs-are-shared) now proves the transport inequality and both paired bounds, including the second upper reading at zero weight. The chart bounds and common-kernel conditions appear explicitly. It remains to supply these chart data at the bad primes, integrate the shared estimates and compare the resulting costs with height.

## What the height proof uses

Order $a\le b$ and put $H=\log c$. The fields of [`Measurements`](../Curvy/PrimeOrders/Height.lean) specify the remaining inequalities, including the archimedean and small-prime allowances. `Comparison` requests them on every ordered primitive 3-full triple. The numerical coefficients below are exact rationals.

- D measures the larger pair in both orders when $a/c\le0.455$. The rates are $0.12199$ and $0.05112$, with reductions $0.02210$ and $0.00910$ on the exact third orders. Their base rates sum to more than $1/6$.
- X measures one term $T$ at a time at rate $0.10729$, dropping to $0.10009$ on its selected primes. The latter still exceeds $1/12$. The other terms can cost $(\sigma(N)-\sigma(T))/24$.
- [`LogBounds`](../Curvy/PrimeOrders/LogBounds.lean) certifies the logarithmic rounding used at both switches. For the total estimate the switch is at $a/c=1/6$. In the balanced case, exactly one site is even and any positive $\sigma$ is at least $3\log5$.

Given the measurements, [`pairs`, `sharp` and `two_sites`](../Curvy/PrimeOrders/Pairs.lean) and [`total`](../Curvy/PrimeOrders/Total.lean) establish the following consequences.

| Range | Conclusion |
| --- | --- |
| Any two different sites $U,V$ | $c<2^{65}P(UV)^{37500/5027}$ |
| All three sites | $c<2^{42}P(N)^{17550000/4362877}$ |
| Two sites 4-full away from 3 | $c<2^{57}$ |
| $c\ge2^{65}$ | At least two sites contain a prime $\ge5$ of order exactly three |

### Keeping the increase past order four

The [price function](../Curvy/PrimeOrders/Rates.lean) assigns each occurrence beyond the fourth at $p\ge5$ the §5 incremental rate $(0.30977+0.15530)/4=0.1162675$. Its excess over the base rate is $0.0089775$. Summing the function gives the identity

$$
\operatorname{bill}(c)=0.10729H-0.00720\sigma(c)+0.0089775E(c).
$$

The identity is unconditional. The [`Rated` hypothesis](../Curvy/PrimeOrders/Total.lean) asks that this bill minus $H/12$ be below $(\sigma(a)+\sigma(b))/24+0.6785$ with an additional deduction of $0.0945$ when $c$ is even. This strengthens the ordinary X reading at $c$.

Curvy’s [`total_credit`](../Curvy/PrimeOrders/Total.lean) retains one quarter of any additional saving on this reading. Keeping the saving through the balanced case requires using the inequality at $c$ again to obtain $\sigma(N)<4.823<3\log5$ in the contradiction argument. Under `Rated` and `OtherReadings`, `refined` gives

$$
H+0.002244375 E(c)
<42\log 2+\frac{17550000}{4362877}\log P(N).
$$

[`gap_refined`](../Curvy/PrimeOrders/Total.lean) rewrites $H$ as $\log(c/D)+\log D$, so the new term appears next to the minimum companion gap. No claim of optimality is made for the fraction $1/4$. The [stronger conditional calculation](local-x.md#what-enters-the-height-bound) keeps this fraction while improving the local input.

## Power exclusions and reproducibility

[`beal_of_comparison`](../Curvy/PrimeOrders/Reduction.lean) requires three proofs. `Comparison` provides the estimates on 3-full triples. `Bounded` excludes a primitive sum or difference below $2^{57}$ involving two powers with exponents at least four and a third power with exponent at least three. `TwoCubes` excludes primitive triples with two cubes and another power of exponent at least three. The reduction to Fermat uses Beal as a hypothesis and Mathlib’s primitive reduction.

~~~sh
lake build Curvy
lake env lean scripts/audit_prime_orders.lean
python3 scripts/check_prime_orders.py
python3 scripts/check_prime_orders.py --bounded
~~~

The last command needs C++17 and runs outside the default suite. See the [verification record](verification.md) for results. The [Python control](../scripts/check_prime_orders.py) also computes $5Q$ on $Y^2=X^3-34992$ from $Q=(73,595)$ in §7. It produces a primitive 3-full example with $v_{29}(c)=6$, so the additional term is genuinely positive there. This checks that the term can occur. It does not establish the global estimate on the bill.
