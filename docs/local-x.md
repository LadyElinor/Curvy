# What a fifth occurrence of a prime costs on X

Take a primitive sum $a+b=c$ and a prime $p\ge5$ dividing $c$. Write $m=v_p(c)$, with $m\ge3$. The [fourth-resolution test](prime-orders.md#from-two-readings-to-an-exact-order) gives the same answer at $m=4$ and $m=5$. The degree-twelve cover distinguishes them through the depth of contact with a flag.

For the isolated integral at contact $m$ and derivative floor $m-1$, let $F(m)$ be the optimized mean over the twelve points, in units of $\log p$. The [Lean theorem](../Curvy/PrimeOrders/LocalArithmetic.lean) compares any two primitive sums with the specified orders at a common prime. It gives

$$
0.123634815 < F(5)-F(4) < 0.123634817.
$$

| Statement | What it uses |
| --- | --- |
| The number and depths of contacts | Arithmetic of the fibre over $\overline{\mathbb Q}_p$ |
| The optimal integral and its sharp uniform increment | The explicit two-layer minimum with the prescribed contact and derivative floor |
| First-order bounds in the flag chart | The [Witt construction](period-lifts.md), normalized at $p$, and a controlled unit denominator |
| Sharp product of two isolated readings | The completed image and a kernel equation, with independent input choices for the two pivots |
| The strengthened height inequality | A global upper estimate on the isolated tests and the other cover readings |

The definitions follow §§3–5 of the [December 14 manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex). The [original comparison](prime-orders.md) keeps its rounded rates. The calculation here optimizes the isolated integral directly and studies what happens when $p$ divides $m$. No external proof is imported.

## The four branches

Take $b_0=-a/b$, so $b_0-1=-c/b$. Coprimality gives $|b_0-1|_p=p^{-m}$. Fix $i^2=-1$ and use the equations

$$
 t^4=b_0,\qquad U^3=i\frac{1+t}{1-t}.
$$

[LocalRoots](../Curvy/PrimeOrders/LocalRoots.lean) evaluates the split polynomial at 1 to find a root $r$ close to 1. Squaring preserves the distance there, so $|r-1|_p=p^{-m}$. The [branch calculation](../Curvy/PrimeOrders/Branches.lean) shows that the four cube-root sets are disjoint, each with three points.

| Fourth root | Quantity with norm $p^{-m}$ | Test |
| --- | --- | --- |
| $r$ | $1/U^3$ | Zero weight |
| $-r$ | $U^3$ | Zero weight |
| $ir$ | $U^3+1$ | Long flag |
| $-ir$ | $U^3-1$ | Short flag |

At either unit branch there is a unique nearby cube root $\omega$ of the indicated sign. Cubing preserves the distance to $\omega$. For $\zeta^2+\zeta+1=0$ the two flag rows have determinant equal, up to sign, to $(\zeta-\zeta^2)(U-\omega)$. Both rows are primitive and the first factor is a unit. [Contacts](../Curvy/PrimeOrders/Contacts.lean) therefore gives determinant norm $p^{-m}$. [FibreMean](../Curvy/PrimeOrders/FibreMean.lean) counts three contacts of each type and reads their order back from the norm of the cube displacement.

At a prime of $a$ or $b$, the [unmeasured test](../Curvy/PrimeOrders/SideBranches.lean) uses the smaller of $|t|_p$ and $|1/t|_p$. Its order is $m/4$ for $m$ the order of that term. At weight zero the isolated integral gives $\min(0,m/4-1)/2$. This is $-1/8$ at order three and zero for all later orders.

## Optimizing the integral

Use a single weight $w$ for all frequencies at a mark. For contact $C$, derivative floor $d$ and flag height $S$ the normalized test is

$$
 G_S(C,d,w)=\frac{2}{3}\left(
 \int_1^4 \min(wz,d,2C-wz)\,\frac{dz}{z^2}-Sw
 \right).
$$

Set $S_0=\frac12\log 2-\frac14\log3$ and $S_1=\frac12\log 2+\frac14\log3$. Put $\lambda_j=e^{-S_j/2}$ and $K=\lambda_0+\lambda_1$. The equalities $\lambda_0^8=3/4$ and $\lambda_1^8=1/12$ let Lean certify decimal intervals by rational arithmetic.

[Isolated](../Curvy/PrimeOrders/Isolated.lean) fixes two breakpoints $1\le x\le y\le4$ with $\log x+\log y-\log4=S$. On the three intervals bound the minimum by its first, second and third entries respectively. The coefficient of $w$ cancels after subtracting the charge. This proves for every real $w$ that

$$
G_S(C,d,w)\le\frac{2}{3}\left(\frac d x+\frac{2C-d}{y}-\frac C2\right).
$$

Equality holds when $wx=d$ and $wy=2C-d$ with $w\ge0$. At $C=m,d=m-1$, the [maximizing weight](../Curvy/PrimeOrders/Optimum.lean) is $w_j=\lambda_j\sqrt{m^2-1}/2$. The proof verifies the breakpoints lie inside the interval for every real $m\ge3$. Averaging the two groups of three among twelve gives

$$
 F(m)=\frac{K\sqrt{m^2-1}-m}{6},\qquad
 \tau=\frac{K-1}{6}.
$$

| Order | Lower bound for $F$ | Upper bound for $F$ |
| --- | ---: | ---: |
| 3 | 0.30029208 | 0.30029209 |
| 4 | 0.429178400 | 0.429178401 |
| 5 | 0.552813216 | 0.552813217 |

The [increment proof](../Curvy/PrimeOrders/Increments.lean) uses $\sqrt{n^2-1}-\sqrt{m^2-1}>n-m$ for $n>m\ge3$. Thus every unit increment exceeds $\tau$, and the integer increments converge to $\tau$. This makes $\tau$ the sharp uniform bound for this test. Lean proves $0.1162793130<\tau<0.1162793131$. A lower bound on a test at each order does not imply the same difference bound for any quantity that dominates the test.

## The two error laws

[Coefficients](../Curvy/PrimeOrders/Coefficients.lean) takes a logarithmic coefficient $\ell$ on algebraic arguments with values in $\mathbb C_p$. Put $D(x)=x\ell(x)$, normalized by $D(p)=1$. The hypotheses require

$$
 |\ell(xy)-\ell(x)-\ell(y)|_p\le1\quad (xy\ne0),\qquad
 |D(x+y)-D(x)-D(y)|_p\le1\quad (|x|_p,|y|_p\le1).
$$

These laws are hypotheses of the abstract calculation. The [period-ring proof](period-lifts.md#where-the-lifts-come-from) constructs a coefficient satisfying them on $\mathbb C_p$ and restricts it to the algebraic closure. In particular the normalization excludes the zero map. Lean derives $|\ell(n)|_p\le p$ for every positive integer $n$. When $p\mid v_p(n)$ the bound improves to one. Indeed the prime-to-$p$ part contributes an integral logarithmic coefficient, and the remaining term is $v_p(n)\ell(p)$ up to an integral error.

[TameRoots](../Curvy/PrimeOrders/TameRoots.lean) and [FlagBounds](../Curvy/PrimeOrders/FlagBounds.lean) factor the displacement at each stage. For example, $r-1=(b_0-1)/((r+1)(r^2+1))$. The denominator is a unit with integral coefficient. Transferring the logarithmic bound through the fractional linear map, the cube difference and the determinant yields the following bound for a chart coordinate $s$, given a unit denominator with integral coefficient.

$$
 |s|_p=p^{-m},\qquad
 |D(s)|_p\le p^{-e},\qquad
 e=\begin{cases}m & p\mid m,\\m-1 & p\nmid m.\end{cases}
$$

[ZeroWeights](../Curvy/PrimeOrders/ZeroWeights.lean) treats the outer points in the coordinates $U$ or $1/U$. On the unmeasured branches it gives $|D(U)|_p\le\max(1,p\min(|t|_p,|1/t|_p))$. No general theorem on differentials of tame extensions is used.

## From columns to the integrand

[Readings](../Curvy/PrimeOrders/Readings.lean) sets $R=p^{-z/2}$, where $z$ here denotes frequency times weight. A first output $u+s v$ has $|u|_p\le R$ and $|v|_p\le1/R$. For a second column take algebraic $x,y$ with the same coordinate bounds and $x+sy=0$. Its first coefficients $a',b'$ must satisfy

$$
 |a'+D(x)|_p\le R,\qquad |b'+D(y)|_p\le1/R.
$$

Write $M=\max(R,|s|_p/R)$. The first output has norm at most $M$. The kernel equation gives $M|y|_p\le1$. The error laws bound $|a'+sb'-yD(s)|_p$ by $M$. Hence

$$
 |u+sv|_p\, |a'+sb'|_p\le\max(M^2,|D(s)|_p)
 \le p^{-\min(z,e,2m-z)}.
$$

Taking negative logarithms in base $p$ for nonzero outputs gives the three affine terms of the integrated minimum. The columns may differ, so the estimate holds for independent first and second pivot choices. The [completed calculation](period-lifts.md#from-the-image-to-a-sharp-product) now proves both directions of the error test for actual Witt inputs at a fixed bracket scale. At the measured marks the predicted upper bound on the product is sharp for the order-dependent $e$. For a general real radius this is a supremum. The calculation does not transfer independent maximizers to slots sharing one input.

## When the prime divides its order

[FullDepth](../Curvy/PrimeOrders/FullDepth.lean) evaluates the stronger test with $d=C=m$. Its two breakpoints coincide, giving the mean $m\tau$. Use this option only when $p\mid m$. The resulting mean exceeds $F(m)$ by $K(m-\sqrt{m^2-1})/6$ at those orders. The effect changes at the next order.

| Change at $p=5$ | Increase using the stronger test when available, in units of $\log 5$ |
| --- | --- |
| $4\to5$ | Between 0.152218164 and 0.152218166 |
| $5\to6$ | Between 0.09253 and 0.09254 |

For example, the primitive sums $1+624=625$, $1+3124=3125$ and $1+15624=15625$ isolate orders four, five and six at 5. The table compares the local test at that prime alone. The other primes change, and the three sums are outside the 3-full domain of the global comparison.

The following example applies the ordinary test at 5 to the first two of these triples. It uses the weaker floor $d=m-1$ throughout and therefore recovers the original interval. Run it with `lake env lean --stdin` after the build.

~~~lean
import Curvy.PrimeOrders.LocalArithmetic
open Curvy.ThreeSites Curvy.PrimeOrders.LocalX
def low : Triple := ⟨1,624,625,by decide,by decide,by decide,by decide⟩
def high : Triple := ⟨1,3124,3125,by decide,by decide,by decide,by decide⟩
theorem example_fifth :
    0.123634815 * L 5 < (mainTerm high 5 - mainTerm low 5)*L 5 ∧
    (mainTerm high 5 - mainTerm low 5)*L 5 < 0.123634817 * L 5 :=
  step_four_five low high (by decide) (by decide)
    (by change ((5:ℕ)^4).factorization 5 = 4; exact Nat.factorization_pow_self (by decide))
    (by change ((5:ℕ)^5).factorization 5 = 5; exact Nat.factorization_pow_self (by decide))
#print axioms example_fifth
~~~

The second step of the stronger test falls below $\tau$. The ordinary comparison keeps $d=m-1$ consistently, including when full depth is available.

## What enters the height bound

Let $W_k(c)=\sum_{p\ge5,\ v_p(c)\ge k}\log p$ and $E(c)=\sum_{p\ge5}(v_p(c)-4)_+\log p$. For $P$ and $\sigma$ use the [exact-order definitions](prime-orders.md). [Integrated](../Curvy/PrimeOrders/Integrated.lean) sums the measured tests and both side losses. At two and three it includes the reference rate $0.10729$ on $c$, leaving the corrections to the open upper estimate.

For a primitive 3-full sum, the combined test $J$ satisfies

$$
 J\ge0.10729\log c-0.00720\sigma(c)-\frac{\sigma(a)+\sigma(b)}{24}
   +(\tau-0.10729)E(c)+0.0000184W_3(c)+0.0073555W_5(c).
$$

This lower bound is proved for the defined integrals. The constant on $W_3$ retains a common margin at orders three and four. The constant on $W_5$ comes from the first increase above the limiting slope. Each prime contributes to $W_5$ only once.

The missing upper estimate `Upper` asks for $J<(\log c)/12+0.6785-0.0945\,\mathbf 1_{2\mid c}$. It implies the earlier `Rated` premise on this domain. Given `Upper` and the [other readings](../Curvy/PrimeOrders/Height.lean), for $a\le b$ the [quarter-credit argument](../Curvy/PrimeOrders/Total.lean) now gives

$$
 \log c+0.00224732825 E(c)+0.0000046 W_3(c)+0.001838875 W_5(c)
 <42\log 2+\frac{17550000}{4362877}\log P(abc).
$$

Neither this conditional implication nor the local calculation supplies the global spectral height comparison. The [roadmap](../ROADMAP.md#remaining-estimates-in-dependency-order) lists the remaining dependencies.

## Reproduction

~~~sh
lake build Curvy
lake env lean scripts/audit_local_x.lean
python3 scripts/check_local_x.py
~~~

The [report](../scripts/audit_local_x.lean) prints theorem types and axiom lists. The [independent control](../scripts/check_local_x.py) lifts visible flags modulo prime powers, tests rational columns with $D(x)=x v_p(x)/p$ for nonzero $x$, and integrates the minimum numerically without supplying the breakpoints. The [separate lift check](../scripts/check_lifts.py) tests polynomial Witt inputs at two or more slots. See the [verification record](verification.md) for the complete run.
