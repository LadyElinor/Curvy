# Two lifts and one common column

At a measured point of X, let $m=v_p(c)\ge3$ and $p\ge5$. Fix the chart coordinate $s$ given by the determinant against the nearby flag, divided by a unit with integral first coefficient. Normalize $|p|=p^{-1}$. For frequency times weight $z$, take the product of the norm of a first reading and the norm of a second reading on the kernel of the first. The two readings can use different columns.

The [exact isolated profile](../Curvy/PrimeOrders/MeasuredPeak.lean) is

$$
 \sup |F_0|\,|F_1|=p^{-\min(z,e,2m-z)},\qquad
 e=\begin{cases}m & p\mid m,\\ m-1 & p\nmid m.\end{cases}
$$

For a nonnegative rational base weight times frequency, [measured_slots](../Curvy/PrimeOrders/FrobeniusSlots.lean) realizes the maximum with Witt inputs. At an arbitrary real weight, [real_peak](../Curvy/PrimeOrders/RealReadings.lean) computes the least upper bound for the completed coordinate ranges. A maximum in the value group and a supremum at a general radius are different assertions.

For example, at $z=5$ and $p=5$, order five gives exponent 5. Keeping the ordinary floor $m-1$ would give 4. The [integrated comparison](local-x.md#when-the-prime-divides-its-order) deliberately keeps both calculations available. At a prime dividing the order, its ordinary integral is a lower test.

## Where the lifts come from

The construction follows the definitions of [§4 of the reference manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1399-L1600). The proofs use the pinned Mathlib and Curvy. The local declarations are under `Curvy.PrimeOrders.LocalX.Periods` unless otherwise indicated.

1. Write $O$ for the valuation ring of $\mathbb C_p$, $O^\flat$ for the perfection of $O/p$, and $W=W(O^\flat)$ for its Witt vectors. [IntegralTilt](../Curvy/PrimeOrders/IntegralTilt.lean) proves completeness for the powers of $p$. It lifts each integral $x$ to compatible roots, normalized at 1. Teichmüller representatives give brackets $\langle x\rangle\in W$. Divisibility of root systems follows from the norm inequality at the initial coordinate.
2. Write $\theta$ for [Mathlib’s Fontaine map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Perfectoid/FontaineTheta.lean) followed by inclusion in $\mathbb C_p$. Set $\xi=p-\langle p\rangle$. [ThetaKernel](../Curvy/PrimeOrders/ThetaKernel.lean) proves $\ker\theta=(\xi)$ integrally. The zeroth Witt coefficient first gives division modulo $p$. The remainder after extracting $p$ stays in the kernel. Completeness sums the successive quotients.
3. Invert $p$. Now $\theta$ is onto $\mathbb C_p$. [FirstJet](../Curvy/PrimeOrders/FirstJet.lean) splits a surjection with regular principal kernel modulo its square when the target is formally smooth over the base. [PeriodLift](../Curvy/PrimeOrders/PeriodLift.lean) checks the scalar embedding from $\mathbb Z_p$ and proves formal smoothness by passing through $\mathbb Q_p$ and a transcendence basis. This is a noncanonical algebraic choice on the completion.
4. [DualLift](../Curvy/PrimeOrders/DualLift.lean) identifies $W[1/p]/(\xi^2)$ with $\mathbb C_p[\epsilon]/(\epsilon^2)$. Write the image of $w$ as $\theta w+\epsilon\,\delta w$. Then $\delta\xi=1$, $\delta$ kills the chosen $p$-adic integer scalars, and the product rule holds exactly. The two lifts of integral $x$ have coordinates $(x,0)$ and $(x,-D(x))$. Their difference is $\epsilon D(x)$.

A change of compatible roots at nonzero $x$ changes the logarithmic coefficient by an integral element. Indeed the ratio of the two brackets lies in $1+\xi W$. [BracketLaws](../Curvy/PrimeOrders/BracketLaws.lean) treats general coordinates by taking quotients of integral brackets. It proves the [two error laws](local-x.md#the-two-error-laws) and $D(p)=1$ on the completed field. The restriction to algebraic coordinates supplies `coeffs p`. No continuity of $D$ is required.

## From the image to a sharp product

The image of $W$ consists exactly of the pairs $(x,a)$ with $|x|\le1$ and $|a+D(x)|\le1$. For the reverse inclusion add $\xi\langle a+D(x)\rangle$ to $\langle x\rangle$. The kernel calculation explains why every preimage satisfies the bound.

Take a bracket $T$ with $r=|\theta T|>0$. Multiplication by its dual image and by the inverse image give the [two column ranges](../Curvy/PrimeOrders/ColumnImage.lean)

$$
 |x|,\,|a+D(x)|\le r,\qquad
 |y|,\,|b+D(y)|\le r^{-1}.
$$

Here $(x,a)$ is the image of the scaled first input and $(y,b)$ that of the inversely scaled second input. Both pairs can be prescribed independently at a single slot. The readings of the row $(1,s)$ are $x+sy$ and $a+sb$. Put $M=\max(r,|s|/r)$. On the kernel $x+sy=0$, [CompletedReadings](../Curvy/PrimeOrders/CompletedReadings.lean) proves

$$
 M|y|\le1,\qquad |a+sb-yD(s)|\le M.
$$

Consequently the product is bounded by $U=\max(M^2,|D(s)|)$. [SharpReadings](../Curvy/PrimeOrders/SharpReadings.lean) constructs witnesses. The larger axis attains $M$ for the first reading. A pure first-order column on that axis supplies the second when $M^2$ dominates. Otherwise choose $y$ inverse to the maximizing first output and $x=-sy$. The residual bound forces the second norm to be $|D(s)|/M$. Density of the value group gives the real-radius version by applying these bounds on the two axes and on the kernel separately.

At a [measured flag](../Curvy/PrimeOrders/ExactFlag.lean) with $p\nmid m$, the leading logarithmic term has norm $p$ because $m/p$ has norm $p$. All the intervening unit factors preserve it. Thus $|D(s)|=p^{1-m}$. For $p\mid m$ the earlier bound gives $|D(s)|\le |s|$, and $M^2\ge|s|$ already. This proves the formula at the start of the guide.

## What changes when the inputs are shared

For $q=p^k$, slot $k$ reads the same input after Frobenius transport. The bracket of $s$ evaluates to $s^q$, while the constant lift evaluates to $s$. Pulling the kernel back by Frobenius gives its generator at each slot. In particular [transport](../Curvy/PrimeOrders/FrobeniusSlots.lean) proves

$$
 |\theta_k w|\le\max(p^{-1},|\theta w|^q).
$$

The following results give bounds on outputs. They do not assert simultaneous attainment of the isolated maxima.

| Result | Common input conditions | Conclusion |
| --- | --- | --- |
| [shared_pair](../Curvy/PrimeOrders/SharedReadings.lean) | Kill both base readings. Use $x\le c$, $|s|\le p^{-c}$, $|D(s)|\le p^{-d}$ and a scale of norm $p^{-x/2}$. | $U^q |F_{k,0}|\le p^{-qJ_q(x,c,d)}$. |
| [shared_double](../Curvy/PrimeOrders/DoubleReading.lean) | Take $T=1$, $d\le0$ and $|D(s)|\le p^{-d}$. Both inputs kill the base readings. The second also kills the first upper reading. | $U^p |F_{1,0}|\,|F_{1,1}|\le p^{-\min(0,2+(p+1)d)}$. |

In this table $c$ is the contact bound. The [four-term minimum](../Curvy/PrimeOrders/Frequencies.lean) is

$$
 J_q(x,c,d)=\min\left(\frac x2+\frac cq,\ \frac x2+d+\frac1q,\
 \frac{3x}2+\frac2q,\ d-\frac x2+\frac{c+1}q\right).
$$

To see where the improvement comes from, write the common input as $(w_1,w_2)$. The [lower kernel](../Curvy/PrimeOrders/JointKernel.lean) supplies a single $y\in W$ with

$$
 T^2w_1+\langle s\rangle w_2=T^2\xi y,\qquad
 (\theta T)^2\theta y+D(s)\theta w_2=0.
$$

The first upper reading, multiplied by $(\theta T)^q$, therefore equals
$(s-s^q)\theta_k w_2+(\theta T)^{2q}\theta_k(\xi)\theta_k y$.
The balance equation bounds each transported input after multiplication by $U^q$. [PairCost](../Curvy/PrimeOrders/PairCost.lean) converts the result to the four terms without dividing by $D(s)$.

For the [second upper reading](../Curvy/PrimeOrders/ZeroSlot.lean), split $w_2=\langle\theta w_2\rangle+\xi z$ before applying Frobenius. When $p^{-1}U^p\ge1$, the bracket term after transport is divisible by $\langle p\rangle$. A factor of $\langle p\rangle$ survives in part of the output after division by $\xi$. This is the extra estimate needed on the upper kernel. For $p=2$ and $d=-1/2$ the resulting weighted product is at most one, giving the dyadic gain predicted by the earlier scalar calculation.

## A dyadic example

Choose $s^2=8$. Its valuation is $3/2$. The leading logarithmic term of 8 has norm 2. The product law applied to $s^2$ gives $|\ell(s)|=4$, hence $|D(s)|=\sqrt2$. This realizes the derivative hypothesis of the dyadic example. It leaves the identification of arithmetic marks on the cover as a separate question.

<details>
<summary>Run with lake env lean --stdin after building Curvy</summary>

~~~lean
import Curvy.PrimeOrders.DoubleReading
open Curvy.PrimeOrders.LocalX
open Curvy.PrimeOrders.LocalX.Periods
open Coefficients (size)

theorem half_depth_example :
    ∃ s : O 2, inc 2 s ^ 2 = 8 ∧ ‖D (inc 2 s)‖ = size 2 (-1/2) ∧
      ∀ w v : Input 2, lowerZero s 1 w → lowerZero s 1 v → (next s v).fst = 0 →
        peak (inc 2 s) 1 ^ 2 * ‖(next s w).fst‖ * ‖(next s v).snd‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (8 : ℂ_[2]) (by decide : 0 < 2)
  have hx' : x ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
  have h₂ : ‖(2 : ℂ_[2])‖ = 1/2 := by simpa using norm_p 2
  have hr : ‖x‖^2 = 1/8 := by
    rw [← norm_pow,hx,show (8:ℂ_[2]) = 2^3 by norm_num,norm_pow,h₂]
    norm_num
  have hu : ‖x‖ ≤ 1 := le_of_pow_le_pow_left₀ (n:=2) (by decide) zero_le_one
    (by rw [hr];norm_num)
  have hl : ‖ℓ (8 : ℂ_[2])‖ = 2 := by
    have h := ((coeffs 2).leading_integer (n:=2^3) (by decide)
      (by rw [Nat.factorization_pow_self (by decide)]; decide)).2
    change ‖ℓ ((↑(2^3:ℕ) : PadicAlgCl 2) : ℂ_[2])‖ = (↑(2:ℕ) : ℝ) at h
    rw [PadicComplex.coe_natCast] at h
    norm_num at h
    exact h
  have e := log_product hx' hx'
  rw [← sq,hx,← two_mul,norm_sub_rev] at e
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (e.trans_lt (show 1 < ‖ℓ (8:ℂ_[2])‖ by rw [hl]; norm_num)).ne
  rw [sub_add_cancel,hl,max_eq_right (e.trans (by norm_num)),norm_mul,h₂] at h
  have hd : ‖D x‖ = size 2 (-1/2) := by
    apply (pow_left_inj₀ (norm_nonneg _) (show 0 ≤ size 2 (-1/2) from
      (Real.exp_pos _).le) (by decide : 2 ≠ 0)).mp
    rw [D,norm_mul,mul_pow,hr,show ‖ℓ x‖ = 4 by linarith,half_sq,size,Curvy.ThreeSites.L]
    norm_num [Real.exp_log]
  exact ⟨⟨x,(mem_iff _).mpr hu⟩,hx,hd,fun _ _ => dyadic_double hd.le⟩

#print axioms half_depth_example

~~~

</details>

## Matching integers at the balanced radius

At $s=n$ and $t^2=n$, [the integer reading calculation](integer-jets.md) fixes the second entry's first coordinate to $1/t$ on the kernel. An output $h/t$ is possible exactly when $\lvert h-D_p(n)\rvert_p\le\lvert n\rvert_p$. Requiring one integer $h$ at every prime gives an explicit congruence modulo $n$. This extra condition concerns one slot. The shared-input estimates above constrain several slots at a fixed prime.

## Checks and remaining work

~~~sh
lake build Curvy
lake env lean scripts/audit_lifts.lean
python3 scripts/check_lifts.py
~~~

The [report](../scripts/audit_lifts.lean) prints the types and dependencies of central results. The [control](../scripts/check_lifts.py) evaluates polynomial inputs at $\pi^2=p$ over rational coefficients. It differentiates the monomials directly, with $X\mapsto\pi^q$ and fixed lifted $s$. This checks a concrete family independently of the inequalities. The proofs cover all allowed Witt inputs.

The construction uses coordinates in an already chosen flag basis. The [roadmap](../ROADMAP.md#remaining-estimates-in-dependency-order) still needs the arithmetic mark and chart comparisons on the other cover and at bad primes, passage from shared bounds to the complete integrated measurement, and the global inequality. The local calculations do not by themselves prove a height bound or a power exclusion.
