# What survives the arithmetic relations?

[Christopher Deninger’s survey](https://arxiv.org/abs/2301.11643) raises distinct questions about additive relations in §4, triple linking in §2, and conformal dynamics in §3. The calculations here test each question in a specified model and then ask what a positive invariant form would have to do on Curvy’s graded spectrum.

| Test | Result | Scope |
| --- | --- | --- |
| The symbol of 3 and 5 | Order four, also in the dyadic completion | Rational Milnor $K_2$ |
| The third prime | 61 and 241 agree on six quadratic tests and differ on the last square root | Residue fields and a written application of the Rédei construction |
| The transverse measure | Mass scales by $p^{-mr}$. Only rank one gives the single-coordinate half-density at positive time. | Haar probability on $\mathbb Z_p^r$ |
| Spectral positivity | One vector at time one on every whole height window suffices for RH | A criterion. The required upper bound is open. |

## 1. The Steinberg relations for 3 and 5

[Steinberg.lean](../Curvy/Steinberg.lean) presents $K=K_2^M(\mathbb Q)$ as the free abelian group on pairs of nonzero rationals modulo bilinearity and $\{x,1-x\}=0$ whenever both entries are nonzero. We write symbols additively. The quotient uses **all** these relations. The convenience function on pairs with a zero entry returns zero outside the generators.

Put $s=\{3,5\}$. Expanding $\{1/5,4/5\}=0$ gives $\{5,5\}=2\{5,2\}$. Expanding $\{3/5,2/5\}=0$ and substituting gives

$$
s=\{3,2\}+\{5,2\}.
$$

The pairs $(3,-2)$ and $(5,-4)$ sum to one. Squaring the second entries gives $2\{3,2\}=0$ and $4\{5,2\}=0$, hence $4s=0$.

For the lower bound, [TameFive.lean](../Curvy/TameFive.lean) writes $x=5^a u$ and $y=5^b v$ for 5-adic units $u,v$. With the convention of [Weibel, III, Lemma 6.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.III.pdf#page=51), the residue is

$$
\partial_5(x,y)=(-1)^{ab}\bar v^a\bar u^{-b}\in\mathbb F_5^\times .
$$

Lean proves multiplicativity and the Steinberg law for arbitrary nonzero 5-adic inputs. Restriction to the rationals descends to the quotient. Now $\partial_5(s)=3^{-1}=2\bmod 5$ and $2^2\equiv-1\bmod 5$, so $2s\ne0$. Together the two arguments prove `exact_order`.

### Projection and return have different effects

[SymbolQuotients.lean](../Curvy/SymbolQuotients.lean) forms $K/2^nK$ with its usual reduction maps. Order four by itself would leave open the possibility that $s$ is divisible by two. Here the tame residue rules out divisibility, since no square in $\mathbb F_5$ equals 2. Likewise no fourth power equals $2^2\bmod 5$, so $2s$ survives modulo four.

| Target | Order of the image of $s$ |
| --- | ---: |
| $K/2K$ | 2 |
| $K/2^nK$ for $n\ge2$ | 4 |
| $\varprojlim_n K/2^nK$ | 4 |

The last row follows by evaluating a compatible family at depth two and using the upper bound in $K$. In contrast, every additive map from $K$ into a rational vector space annihilates $s$. In particular an additive rational readout of this class cannot supply $\mu(15)=1$. This obstruction concerns that proposed readout only.

[SymbolPhases.lean](../Curvy/SymbolPhases.lean) tests the assignment $(a,b)\mapsto\{3^a,5^b\}=ab\,s$ on the [two phase digits](independent-radical-towers.md). For natural representatives modulo $2^n$ it is well defined in $K$ exactly when $n\ge2$. Reducing the target to $K/2^nK$ makes it well defined at every depth.

The forward return sends $(a,b)$ at depth $n$ to $(2^ma,2^mb)$ at depth $n+m$. This is injective, yet its symbol is $4^mab\,s=0$ for every $m>0$. Already $(1,1)$ at depth two reads $s$ and returns to $(2,2)$ at depth three, which reads zero. The computation concerns a specific assignment of digits to rational exponents. It gives no identification of $K$ with the cohomology of the cyclotomic tower.

## 2. A third root distinguishes 61 and 241

[Deninger, §2](https://arxiv.org/pdf/2301.11643#page=5) discusses $5,41,61$ as an arithmetic analogue of the Borromean rings. Hold 5 and 41 fixed and use 241 as a control. [Redei.lean](../Curvy/Redei.lean) checks primality, congruences modulo four and all six directed pairwise quadratic residue tests. Every test gives $+1$ in both triples.

The normalized solution $(-11,4,1)$ satisfies $(-11)^2-5\cdot4^2=41$, with $-11-4\equiv1\bmod 4$. Set $\alpha(r)=-11+4r$. When $r^2=5$, the identity $\alpha(r)\alpha(-r)=41$ ensures that the two choices of $r$ give the same square class when 41 is a nonzero square.

| $q$ | Roots of 5 modulo $q$ | Corresponding $\alpha(r)$ | $\alpha(r)^{(q-1)/2}$ | Solutions of $z^2=\alpha(r)$ in $\mathbb F_q$ |
| ---: | --- | --- | ---: | --- |
| 61 | 26, 35 | 32, 7 | $-1$ | None |
| 241 | 103, 138 | 160, 59 | $+1$ | Two for either root |

For $s^2=41$ and $z^2=\alpha(r)$ define the two changes of roots

$$
A(r,s,z)=(-r,s,s/z),\qquad B(r,s,z)=(r,-s,z).
$$

Both are involutions, and $ABAB$ fixes $r,s$ while negating $z$. The theorem `commutator_at_61` constructs a tuple in the algebraic closure of $\mathbb F_{61}$ where Frobenius acts by this commutator, with exact period two on $z$. At 241 the tuple $(103,102,94)$ already lies in the ground field. The theorem `no_pair_rule` excludes any function of the six quadratic signs alone that correctly predicts this splitting test for both examples.

**Written number-field step.** [Amano, `1.1–1.2](https://www.jstage.jst.go.jp/article/tmj/66/4/66_501/_pdf/-char/en#page=2) identifies the extension
$\mathbb Q(\sqrt5,\sqrt{41},\sqrt{-11+4\sqrt5})$
as the Rédei extension, dihedral of order eight and unramified at 61 and 241. Both primes split completely in the first two quadratic coordinates. At each prime above $q$, the last radicand is a unit since its norm is 41. At odd residue characteristic the two roots are distinct in the residue algebraic closure. A residue root lifts by Hensel’s lemma, and a nonsquare gives residue degree two. Thus the last column yields $[5,41,61]=-1$ and $[5,41,241]=+1$ with Amano’s convention. [Vogel, Example 3.13](https://www.mathi.uni-heidelberg.de/~vogel/2ext.pdf#page=21) gives the 61 example independently. The global extension theorem and this local-to-global interpretation are external to the Lean proof. No Massey product on Curvy’s space has been constructed.

## 3. What Haar measure forces

Take $G=\mathbb Z_p^r$ with translation-invariant probability $\nu$ and $T_m x=p^m x$. The measure assumption is explicit. [TransverseHaar.lean](../Curvy/TransverseHaar.lean) constructs such a probability and proves the result for any such choice. The image is the kernel of reduction modulo $p^m$ on all $r$ coordinates, so its index is $p^{mr}$. Pulling the measure back by the continuous injection $T_m$ gives a translation-invariant measure on $G$. Its total mass fixes the constant of proportionality by uniqueness of Haar measure. For every measurable $S$,

$$
\nu(T_m S)=p^{-mr}\nu(S).
$$

The Lean equality even holds for the associated outer measures on arbitrary sets. In log-prime time $t=m\log p$ the reciprocal mass factor is $e^{rt}$.

[TransverseEnergy.lean](../Curvy/TransverseEnergy.lean) pushes a complex observable forward, assigning value $c f(x)$ at $T_m x$ and zero outside the image. For real $c$ and square-integrable $f$ it proves square integrability and

$$
\int_G |U_c f|^2\,d\nu = c^2 p^{-mr}\int_G |f|^2\,d\nu .
$$

Testing $f=1$ forces the unique nonnegative energy-preserving value $c=p^{mr/2}$. The single-coordinate choice $p^{m/2}$ works at positive time exactly for $r=1$. For example, at $p=2$, $m=1$, the factor $\sqrt2$ preserves energy in rank one and halves it in rank two. The latter requires $c=2$.

[TransverseAdjoint.lean](../Curvy/TransverseAdjoint.lean) proves the integral pairing identity for this normalization. Writing $U=U_c$ and $Vg(x)=c^{-1}g(T_m x)$, it gives

$$
\langle Uf,g\rangle=\langle f,Vg\rangle,\qquad
VU=I,\qquad UVg=\mathbf 1_{T_mG}g.
$$

For $r,m>0$ the constant one lies outside the image of $U$ even up to null sets. Thus an energy-preserving forward step need not be reversible. Lean works with representatives and their integrals. It also proves square integrability is preserved in both directions.

In rank one, for any real function $g$ on $\mathbb Z/p^d\mathbb Z$ with reduction map $\pi_d$, `retreat_cylinder` proves for every $m>0$

$$
V(g\circ\pi_d)=(\mathrm{transfer}_{p,d}^{\,m}g)\circ\pi_d.
$$

Here the right side uses the [existing finite matrix](../Curvy/ResidueTransfer.lean). Its trace is $p^{-m/2}$. Multiplying by $\log p$ gives $\log 2/\sqrt2$ and $\log 2/2$ at the first two returns of 2. These are finite matrix traces. No trace-class property for $V$ on the infinite space follows.

[Deninger, §3, equation (9)](https://arxiv.org/pdf/2301.11643#page=8) uses a conformal action on a **leafwise metric** and harmonic forms. Here $e^{rt}$ is the reciprocal of a **transverse mass ratio**. The rank-one exponent agrees numerically with the desired exponent. The model supplies neither a reason to select one coordinate among many nor a leafwise conformal flow.

## 4. One step on whole spectral windows

For each natural cutoff $N$ take the whole multiset of nontrivial zeros with $|\Im\rho|\le N$. Use one point per distinct zero, with positive multiplicity $d_\rho$. Put $b_\rho=e^{\rho-1/2}$ and define

$$
M_N=\sum_\rho d_\rho,\qquad
E_N=\sum_\rho d_\rho |b_\rho|^2,\qquad
W_N(m)=\sum_\rho d_\rho b_\rho^m .
$$

Here $M_N=W_N(0)$, including for an empty window. The quantity $E_N$ is the energy of the evolved unit. It is generally different from $|W_N(1)|^2$, where phases can cancel.

### The unconditional direction

[WindowEnergy.lean](../Curvy/WindowEnergy.lean) uses reflection $\rho\mapsto1-\rho$ inside the same window. It preserves multiplicity and takes the modulus to its reciprocal. Pairing the two sums gives

$$
2(E_N-M_N)=\sum_\rho d_\rho
\left(|b_\rho|-|b_{1-\rho}|\right)^2.
$$

Every summand is nonnegative and vanishes exactly at $\Re\rho=1/2$. Hence $E_N-M_N$ is nonnegative and nondecreasing in $N$. A single off-line point would force a strictly positive lower bound for every subsequent cutoff.

### The open direction

RH is equivalent to $E_N\le M_N$ for every $N$. More generally it is equivalent to the following absolute error test, formalized as `rh_iff_small_excess`,

$$
\forall \varepsilon>0\;\forall L\in\mathbb N\;\exists N\ge L,\qquad
E_N-M_N<\varepsilon .
$$

A relative error tending to zero would allow a fixed positive contribution to be diluted by a growing window. The argument needs absolute control.

[LayerEnergy.lean](../Curvy/LayerEnergy.lean) gives a coordinate to each surviving graded layer. It proves positivity on a window and identifies the kernel as vectors vanishing there. The flow uses the actual graded matrices. At a fixed $N$, testing nonincrease on the all-ones vector at time one is equivalent to isometry for **every** vector and every real time in that window. The same initial and evolved energies agree with those of the unit in [degree-one cohomology](rh-bridge.md) for every residue-depth choice. There is no simplicity assumption. Nonzero nilpotent classes in the ungraded quotient may still escape evaluation.

### An equivalent test from traces alone

[TracePositivity.lean](../Curvy/TracePositivity.lean) forms the Hermitian Toeplitz kernel $K_N(i,j)=W_N(j-i)$ for $i\le j$, extending it to $i>j$ by conjugate symmetry. For each fixed $N$ these conditions are equivalent.

1. $E_N\le M_N$.
2. Every finite matrix of this kernel on nonnegative integer times is positive semidefinite.
3. $|W_N(m)|\le M_N$ for every positive integer $m$.

Under the first condition every base is a unit in modulus. The quadratic form on finite times $F$ then equals $\sum_\rho d_\rho|\sum_{j\in F}a_j b_\rho^j|^2$. For the second implication, take just $0,m$ with coefficients $W_N(m),-|W_N(m)|$. The form is exactly

$$
2|W_N(m)|^2\big(M_N-|W_N(m)|\big).
$$

The last implication uses the [bounded-window theorem](return-rigidity.md) and reflection. In particular, **any** finite bound $C_N$ valid over all positive times forces the sharp bound $M_N$ for that window. The sharp constant is attained at time zero. The two-time test still ranges over every positive lag. It does not replace the one-vector test with a single trace sample.

None of the local symbol, triple or Haar calculations establishes this upper inequality. There is no improvement here to the [unconditional Möbius estimate](return-growth.md).

## Checks

Run `python3 scripts/verify.py` from the repository root. The [topic audit](../scripts/audit_arithmetic_geometry.lean) lists the 109 new public theorems. The [independent finite controls](../scripts/check_arithmetic_geometry.py) check rational tame symbols, dyadic reductions, both triples, finite grid adjoints and synthetic reciprocal spectra. For instance the four bases $a,a^{-1},-a,-a^{-1}$ with $a>1$ cancel at every odd time and violate the mass bound at every positive even time. These tests use exact arithmetic and make no inference from numerical zeta zeros. See the [replay instructions](../README.md#reproduce) for kernel checks.
