# Prime circles with Frobenius representations

A zero first return does not tell us whether a prime is present. Take
a two-dimensional representation in which one turn exchanges the two
basis vectors. Its trace is zero, yet two turns give the identity, of
trace two. At the prime 2 the weight at $\log 2$ vanishes and the
weight at $\log 4$ is $2\log 2$. Deleting the prime would erase both.

## What a circle carries

In [Packet.lean](../Curvy/Frobenius/Packet.lean), a
`Curvy.Frobenius.Circle G ι` consists of a matrix representation
$\rho:G\to\operatorname{Mat}_{\iota}(\mathbb C)$ and one optional group
element $g_p$ for each prime. The group law makes every $\rho(g)$
invertible. For the analytic bounds assume $G$ finite. A change of
representative by conjugation at each prime preserves the trace, Euler
polynomial, signed coefficients and space of entire pairs.

For an included prime put $A_p=\rho(g_p)$. For an omitted prime put
$A_p=0$ so that every positive return vanishes and the local denominator
is one. This is a convention for a removed factor. A ramified Artin
factor generally requires the action on the inertia invariants.

The Lean index $k$ starts at zero. With $m=k+1$ write

$$
t_{p,m}=m\log p,\qquad c_{p,m}=\operatorname{tr}(A_p^m),\qquad
b_{p,m}(s)=(\log p)c_{p,m}p^{-ms}.
$$

The period multiplies every repetition once. The variable $m$ changes
the return time and the matrix power. For the dual use
$A_p^\vee=\rho(g_p^{-1})^{\mathsf T}$, with the same omission rule.

## Three ways to recover the coefficient

1. **Measure a primitive circle.** The isolated-return formula in
   [PrimitivePacketTrace](../Curvy/PrimitivePacketTrace.lean) gives the
   mass $\log p$ with Haar probability on the labels. Taking the fibre
   trace multiplies this by $c_{p,m}$. The theorem
   `Circle.isolated_mass` keeps the test value at $m\log p$ explicit.
2. **Take the alternating trace.** In [Labels.lean](../Curvy/Frobenius/Labels.lean)
   the [two-label differential](../Curvy/TwoLabelComplex.lean) becomes
   $(0,2)\otimes I$. The degree-zero action is
   $\operatorname{diag}(a,b)\otimes A_p$ and degree one acts by
   $bA_p$. They commute with the differential. In degree zero the
   difference mode contributes $b^m c_{p,m}$, which degree one cancels.
   The result $a^m c_{p,m}$ at $a=1$ equals the trace obtained from
   tensoring the [finite average](../Curvy/PacketAveraging.lean) on any
   nonempty finite label set with $A_p$.
3. **Iterate the exterior transfer.** Let $T$ be Curvy's complexified
   [half-density matrix](../Curvy/ResidueTransfer.lean) at depth $d$.
   [Exterior.lean](../Curvy/Frobenius/Exterior.lean) uses $T\otimes A_p$
   on the right and $T^{\mathsf T}\otimes A_p^\vee$ on the left.
   The trace of a tensor power factors. The residual term is exactly
   the earlier scalar return. `Circle.labels_to_exterior` connects
   the two computations in both directions, for every repetition.

## Why the determinant loses the depth

On cells $\mathbb Z/p^d\mathbb Z$, the map $f(i)=pi$ reaches zero
in at most $d$ steps. Its pullback matrix $U_f$ has one selected entry
in each row. For **any** finite map whose $d$-th iterate is constant,
[Contraction.lean](../Curvy/Frobenius/Contraction.lean) proves

$$
\det(I-U_f\otimes B)=\det(I-B).
$$

Factor $f$ through its image. The rectangular identity
$\det(I-XY)=\det(I-YX)$ moves the problem to that image, where
one fewer iterate suffices. At depth zero only one cell remains.
The argument works over a commutative ring and requires neither
eigenvalues nor a choice of diagonalizing basis.

In the right pencil, $p^{1/2-s}T=p^{-s}U_f$. Thus the full determinant
equals $P_p(p^{-s})$ for $P_p(X)=\det(I-XA_p)$. The opposite pencil
gives $P_p^\vee(p^{-(1-s)})$. Both refinement squares commute, using
pullback on the right and its transpose on the left.

## Convergence and signs

For $M=p^{-s}A_p$ with $\Re s>0$, the finite group bounds all powers
of $A_p$. The matrix series $\sum_{m\geq0}M^m$ converges and inverts
$I-M$. Factoring out this invertible matrix reduces differentiation
to the first derivative of $\det(I+tB)$ at $t=0$, namely
$\operatorname{tr} B$. [LocalSeries.lean](../Curvy/Frobenius/LocalSeries.lean)
proves the local identities directly from the determinants.

| Quantity | Term at $(p,m)$ | One prime | All primes |
| --- | --- | --- | --- |
| Forward packet | $b_{p,m}(s)$ | $\Re s>0$ | $\Re s>1$ |
| Logarithmic derivative of the right reciprocal determinant | $-b_{p,m}(s)$ | $\Re s>0$ | $\Re s>1$ |
| Logarithmic derivative of the left reciprocal determinant | $b^\vee_{p,m}(1-s)$ | $\Re s<1$ | $\Re s<0$ |

The two reciprocal determinant products converge to nonzero values in
their respective exterior regions. [Trace.lean](../Curvy/Frobenius/Trace.lean)
regroups the absolutely summable packet series by prime.
[Global.lean](../Curvy/Frobenius/Global.lean) identifies these sums
with the logarithmic derivatives of the **full products**.
For each $\sigma>1$, the possible reciprocal determinants form a finite
family of functions of $X$. Each is differentiable at zero with value
one. Consequently $|P_p(p^{-s})^{-1}-1|\leq C p^{-\sigma}$ uniformly
for $\Re s>\sigma$ outside finitely many primes. Local uniform convergence
justifies differentiating the product. Reflection supplies the sign on
the left. No continuation into the critical strip is used.

At the centre the signed coefficient tested against $g$ is

$$
-(\log p)p^{-m/2}\bigl(c_{p,m}g(t_{p,m})
   +c^\vee_{p,m}g(-t_{p,m})\bigr).
$$

For support in $[-R,R]$, `Circle.signed_cutoff` proves exact truncation
at $p^m\leq\lfloor e^R\rfloor$. This uses only individual coefficients
at the centre. It makes no convergence claim there for a global Euler product.

## The exterior complex and its scope

[Sections.lean](../Curvy/Frobenius/Sections.lean) uses entire pairs
$(a,b)$ as degree-zero cochains, with two supplied archimedean factors
$U,V$. Write $L_S$ for the right reciprocal determinant product.
The restrictions are

$$
\begin{aligned}
 b(s)&=a(s)U(s)L_S(s) &&(\Re s>1),\\
 b(s)&=a(s)V(1-s)L_{S^\vee}(1-s) &&(\Re s<0).
\end{aligned}
$$

Degree one is the ring of entire functions and the differential sends
$(a,b)$ to $b$. Reflection $s\mapsto 1-s$ exchanges the two systems
and the two factors, and commutes with that differential.
The space of cochains is independent of the depth function.

- **Trivial line.** With all primes included and the original Gaussian
  on both sides, `scalar_pairs`, `scalar_differential` and
  `scalar_determinant_trace` recover the old [complex and trace](exterior-complex.md)
  including its phase and boundary. Agreement of the forward sum with
  $-\zeta'/\zeta$ on a real tail forces all normalized weights to be one.
- **Dirichlet character.** [Dirichlet.lean](../Curvy/Frobenius/Dirichlet.lean)
  uses the residue class of $p$ in $(\mathbb Z/N\mathbb Z)^\times$ when
  it exists. The coefficient is $\chi(p^m)\log p$ even for an imprimitive
  character, with nonunits contributing zero. Mathlib identifies the
  forward sum with $-L'(s,\chi)/L(s,\chi)$ for $\Re s>1$.
  `cyclotomic_pairs` identifies both restrictions with the L-series of
  $\chi$ and $\chi^{-1}$. For a nonprincipal primitive character the
  [twisted complex](cubic-twisted-trace.md) supplies the completed
  factors, an entire section and a finite cohomological trace.
- **Rank two.** [RankTwo.lean](../Curvy/Frobenius/RankTwo.lean)
  recovers $P_p(X)=1-c_{p,1}X+(c_{p,1}^2-c_{p,2})X^2/2$.
  It constructs the standard representation of $S_3$ on the sum-zero
  plane and proves the following return laws for the indicated classes.

| Class or omission | Repeating normalized traces | $P_p(X)$ |
| --- | --- | --- |
| Transposition | $0,2$ | $1-X^2$ |
| Three-cycle | $-1,-1,2$ | $1+X+X^2$ |
| Inertia-fixed line at 229 in the cubic example | $1$ | $1-X$ |
| Omitted factor | $0$ | $1$ |

The [exact Python control](../scripts/check_frobenius.py) counts roots of
$x^3-4x+1$ modulo 2 and 3. Its discriminant is 229. At these two
unramified primes, the respective splitting degrees are $(1,2)$ and
$(3)$. The [arithmetic construction](../Curvy/Cubic/Returns.lean) now
derives both classes from the splitting field. The additional
[polynomial check](../scripts/check_cubic_twist.py) counts fixed
roots through twelve returns at each prime below 1000.

## Reproduce

From the repository root with its pinned Lean and Mathlib, run

~~~sh
lake exe cache get
lake build Curvy.Frobenius.Global Curvy.Frobenius.Sections Curvy.Frobenius.Labels Curvy.Frobenius.RankTwo
lake env lean scripts/audit_frobenius.lean
python3 scripts/check_frobenius.py
~~~

The Python checks compare all six permutations with fixed-point counts
through 60 powers, test 360 full matrix determinants by integer elimination,
and use a quartic character modulo 5 to distinguish the two orientations.
The [repository runner](../scripts/verify.py) also checks rejection under
Python optimization and offers a full per-module kernel replay.
