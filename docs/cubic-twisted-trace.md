# The cubic field and a quartic trace

Two computations use the [same prime circles](frobenius-circles.md).
The first determines which operator belongs at a prime, including a
ramified one. The second computes a cohomological trace for an arithmetic
system whose continuation is available in Mathlib. The two systems have
different ranks and different L-functions.

## From the splitting field to a return

Work in the splitting field $L$ of $x^3-4x+1$ over $\mathbb Q$.
[Roots](../Curvy/Cubic/Roots.lean) constructs three integral roots and a
faithful permutation action. In the ring of integers they satisfy

$$
((r_0-r_1)(r_0-r_2)(r_1-r_2))^2=229.
$$

For each rational prime, [Places](../Curvy/Cubic/Places.lean) chooses
a maximal ideal $Q$ above it and uses Mathlib's arithmetic Frobenius.
The reduction of $\sigma r_i$ is $\bar r_i^p$. Away from 229 the
three reductions stay distinct. Inertia is trivial, the lift is unique
at a given $Q$, and changing $Q$ conjugates the permutation.
These are mathematical choices in Lean. They give no fast algorithm
for factoring arbitrary cubics.

At 2 the reduction has exactly one fixed root, 1. At 3 a fixed root
would satisfy both $x^3=x$ and $x^3-4x+1=0$, forcing $1=0$.
[Classes](../Curvy/Cubic/Classes.lean) derives the two conjugacy
classes from these congruences. Their orders force the faithful image
to have size six, giving [the Galois equivalence](../Curvy/Cubic/Galois.lean).

### Why 229 contributes a line

The product of differences lies in $Q$, so $229\in Q^2$.
[Inertia](../Curvy/Cubic/Inertia.lean) converts this to nontrivial
inertia by the ramification index. The discriminant forces a collision
and the integral factorization excludes a triple collision. Every
element of the decomposition group preserves the unique colliding pair.
Faithfulness now leaves precisely two elements, both in inertia.

Number the colliding roots first. In the basis $e_0-e_2,e_1-e_2$ of
the standard representation the nonidentity inertia element swaps
coordinates. [FixedLine](../Curvy/Cubic/FixedLine.lean) proves that the
fixed subspace is the image of the injection $u\mapsto(u,u)$.
Every arithmetic lift restricts to the identity there.

| Prime | Operator on the invariant fibre | Traces for $m=1,2,\ldots$ | $\det(1-XF_p)$ |
| --- | --- | --- | --- |
| 2 | Transposition | $0,2$ repeating | $1-X^2$ |
| 3 | Three-cycle | $-1,-1,2$ repeating | $1+X+X^2$ |
| 229 | Identity in rank one | $1$ always | $1-X$ |

[Returns](../Curvy/Cubic/Returns.lean) uses two circles with disjoint
support so the rank can drop. The rank-two circle omits 229 and the line
is supported only there. Traces add, determinants multiply, and the
packet index is $k=m-1$. The right pencil identity holds at every residue
depth. [Products](../Curvy/Cubic/Products.lean) proves convergence of
the corrected Euler product and the two logarithmic-derivative identities
in their exterior half-planes. Outgoing and reflected signs follow the
existing `rightReturn` and `leftReturn` conventions.

[LabelCohomology](../Curvy/Frobenius/LabelCohomology.lean) proves
that the two-label differential is onto. Its kernel consists precisely
of the common mode with its Frobenius coefficient space. Every power of
the even operator restricts to the corresponding power of the local
matrix. [Cohomology](../Curvy/Cubic/Cohomology.lean) takes the linear
trace on that kernel, choosing the invariant rank at each prime.
The weighted sum of these actual cohomological traces equals the
logarithmic derivative of the cubic product for $\Re s>1$.

## A twisted trace from the two exterior products

[Character](../Curvy/Twisted/Character.lean) chooses an odd character
modulo 5. It is primitive and $\chi(2)^2=-1$. Either choice of orientation
works. The inverse character takes the opposite value at 2.

More generally let $\chi$ be nonprincipal and primitive of conductor $N$.
In Mathlib's normalization write $\Lambda_\chi=\gamma_\chi L_\chi$
on the right. The left restriction uses

$$
\Lambda_\chi(1-s)
= N^{s-1/2}W_\chi\,\gamma_{\chi^{-1}}(s)L_{\chi^{-1}}(s),
\qquad \Re s>1.
$$

The functional equation, entireness and exterior nonvanishing come from
Mathlib. Curvy identifies the two Euler products with the corresponding
Dirichlet series and solves the [complex of entire pairs](../Curvy/Twisted/Complex.lean).
With $E$ the ring of entire functions, the differential sends $(a,b)$ to
$b$. Analytic continuation forces $b=\Lambda_\chi a$, and the functional
equation proves the converse. The normalized section is $(1,\Lambda_\chi)$.
Thus the kernel is zero and $H^1\simeq E/(\Lambda_\chi)$.

[EntireLayers](../Curvy/EntireLayers.lean) also underlies the original
[theta quotient](../Curvy/ThetaLayers.lean). At $w$, the powers of $z-w$
have exactly $\operatorname{ord}_w\Lambda_\chi$ surviving layers.
Multiplication by $[f]$ acts by $f(w)$ on each. The graded trace is
independent of the representative of the cohomology class.

### What the finite trace includes

Take $R>0$ with no completed zero on either horizontal side. Such
heights occur in every positive open interval. Put
$G(z)=(\Lambda_\chi'/\Lambda_\chi)(z)f(z)$ and
$A(y)=\int_{-1/2}^{3/2}G(x+iy)\,dx$. On the two vertical lines
[Phase](../Curvy/Twisted/Phase.lean) gives

$$
\begin{aligned}
B_+(s)&=(\gamma_\chi'/\gamma_\chi)(s)+\sum_r\mathrm{rightReturn}_r(s),\\
B_-(s)&=-\log N-(\gamma_{\chi^{-1}}'/\gamma_{\chi^{-1}})(1-s)
                   +\sum_r\mathrm{leftReturn}_r(s).
\end{aligned}
$$

The root number is a nonzero constant. It disappears upon logarithmic
differentiation. The factor $N^{s-1/2}$ leaves the conductor term
with the negative sign from reflection. Write
$V(B,x)=\int_{-R}^R B(x+it) f(x+it)\,dt$.
[Contour](../Curvy/Twisted/Contour.lean) and
[Trace](../Curvy/Twisted/Trace.lean) prove

$$
A(-R)-A(R)+iV(B_+,3/2)-iV(B_-,-1/2)
=2\pi i\!\!\sum_{\substack{\Lambda_\chi(w)=0\\ |\Im w|\le R}}
\operatorname{tr}\bigl(\operatorname{gr}_w[f]\bigr).
$$

The sum runs over distinct points, with multiplicities already inside
the trace. The complete left side vanishes on coboundaries. Both
horizontal terms remain. Passing to infinite height requires new estimates.

### A nonzero check and its limit

[Witness](../Curvy/Twisted/Witness.lean) postcomposes the boundary with
multiplication by $1/\Gamma_{\mathbb R}(s+1)$ for the odd quartic
character. The resulting cokernel is $E/(L_\chi)$. The gamma recurrence
shows that the ordinary L-function has a simple zero at $-1$.
On that layer the first packet at 2 acts by $\chi(2)$, hence its
trace squares to $-1$. Inverting the character reverses the sign.
The completed function is nonzero at $-1$, so this layer contributes
nothing to the completed trace. This check does not locate a nontrivial
zero of the completed function.

The [roadmap](../ROADMAP.md#8-frobenius-on-prime-circles) separates
the missing cubic continuation, the infinite-height limit and the
comparison of representations. No critical-line assertion is used.

## Reproduce

With the pinned toolchain and Mathlib cache, run

~~~sh
lake build Curvy.Cubic.Galois Curvy.Cubic.Cohomology Curvy.Twisted.Trace Curvy.Twisted.Witness
lake env lean scripts/audit_cubic_twist.lean
python3 scripts/check_cubic_twist.py
~~~

The independent control computes $\deg\gcd(x^3-4x+1,x^{p^m}-x)-1$
over $\mathbb F_p$ for all 168 primes below 1000 and $1\le m\le12$.
It checks the reciprocal-character orientation separately. It supplies
no arithmetic premises to Lean.
