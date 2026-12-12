# Coefficients and signed returns on the square-root tower of 3

Let $L=\log 2$ and $R_n=\mathbb Z/2^n\mathbb Z$, starting with the one-element set $R_0$. The question is whether the observed branches of $3^{1/2^n}$ contribute a relative factor of one when all root depths are retained. For the normalized transfer of branch functions the answer is **one forward and $2^{-m}$ backward at every positive repetition $m$**. The calculation below constructs the maps before taking any trace. Two arithmetic tests explain why it is still necessary to identify the coefficient complex of the full packet.

## The maps between successive roots

On the characteristic-zero branch target let $z_n^{2^n}=z_0$, where $z_0$ represents the value of the character at 3. The bonding map is $z_{n+1}\mapsto z_{n+1}^2=z_n$. Near $z_0=1$, choose $s=\operatorname{Log}z_0$. Sheet $k\in R_n$ then has $z_n=\exp((s+2\pi i k)/2^n)$. In these coordinates the bonding map fixes $s$ and reduces $k$ modulo $2^n$. The finite coefficient complex is a copy of the ordinary de Rham complex of the $s$-disk on each sheet. Using a common base coordinate makes its differential act sheet by sheet. This construction concerns nonzero complex evaluations near the dyadic packet. [Deninger, §§7 and 11](https://arxiv.org/html/1807.06400v4#S11)

For a function or a form in this complex define refinement $I_n$ and normalized transfer $P_n$ by
$$
(I_n f)(s,k)=f(s,k\bmod 2^n),\qquad
(P_n g)(s,j)=\tfrac12\bigl(g(s,j)+g(s,j+2^n)\bigr).
$$
Intrinsically the second formula averages pullbacks under the two local inverse branches. It is independent of how they are ordered. Both maps commute with the differential, and $P_nI_n=1$. Every fine coefficient splits uniquely as $I_nP_ng+(g-I_nP_ng)$, where the second summand has mean zero on each pair. This is the deck-symmetric splitting into a common value and a difference. A shift of the digit origin permutes the two lifts and preserves the construction. For rational or real coefficients the normalization is forced by symmetry and the left-inverse condition. The usual finite étale trace is the sum of the sheets and has trace-after-pullback equal to the degree. [Stacks Project, finite étale trace](https://stacks.math.columbia.edu/tag/03SH)

## Which operator represents negative time?

Put $A=2^m$. On the limiting digit space $\mathbb Z_2$ write
$$
(F_m f)(k)=f(Ak),\qquad
(J_m f)(k)=
\begin{cases}
f(k/A),& k\in A\mathbb Z_2,\\
0,& k\notin A\mathbb Z_2 .
\end{cases}
$$
These are local return operators in the integral chart. In the inverse direction the source must have returned to this chart. This support condition and $F_mJ_m=1$ determine $J_m$ uniquely. In the other order $J_mF_m$ is multiplication by the indicator of $A\mathbb Z_2$. On the full localized field the inverse dilation itself exists everywhere.

A function of $n$ digits needs at most $n+m$ digits after application of $J_m$. It can therefore be evaluated exactly on the union of finite-level coefficient spaces. Refinement intertwines the forward maps. The inverse raises depth compatibly when one represents the same input at a finer level. A same-depth approximation to the inverse is obtained by averaging its exact finer output over the $A$ lifts of each coarse class. This gives the finite matrices
$$
(F_{n,m}f)(i)=f(Ai),\qquad
(B_{n,m}f)(i)=\frac1A\sum_{\substack{j\in R_n\\Aj=i}}f(j).
$$
Indeed a coarse input class $j$ contributes its value on the single fine class $Aj$ in $R_{n+m}$. Thus $B_{n,m}=A^{-1}F_{n,m}^{\mathsf T}$. This derives the factor from the map and its fibers. It holds even for $n<m$. Same-depth compression need not commute with refinement. For $m=1$ the compressed inverse of the constant one is $1/2$ at level zero and vanishes on the odd class at level one.

The displacement equation $Ai=i$ in $R_n$ has exactly one solution since $A-1$ is odd. The traces are consequently $1$ and $1/A$ at **every** $n$. The de Rham fixed-point factor of the common complex coordinate is $+1$ in either direction, as its alternating fiber trace and real displacement determinant both equal $(1-A^{\pm1})^2$. All factors in the table are relative, before primitive length or critical-line centering.

| Finite-level construction and limiting interpretation | $+L$ | $+2L$ | $-L$ | $-2L$ |
| --- | ---: | ---: | ---: | ---: |
| Forward pullback and normalized compression of the inverse on its image | 1 | 1 | 1/2 | 1/4 |
| Forward pullback and unnormalized transpose counting inverse preimages | 1 | 1 | 1 | 1 |
| One marked complex germ with its de Rham complex and the inverse branch through 1 | 1 | 1 | 1 | 1 |

The counting transpose approaches $A J_m$ on cylinder functions. Composing that choice with the forward return yields $A$ times the identity. The tests in rows two and three produce the same numbers using different operators. The first row is the limit of finite-dimensional traces and a localized fixed-point density. On infinite-dimensional $L^2(\mathbb Z_2)$, $J_m$ is $A^{-1/2}$ times an isometry and $F_m$ is proportional to its adjoint. Neither has an ordinary trace-class trace.

**Effect of Galois descent on the measured target.** At finite depth apply the previous argument on the pair of cyclotomic and radical digits $(b,k)$ with the integral unit and shear action described in the [preceding calculation](relative-trace-at-two.md). Forward multiplication by $A$ commutes with the action and sends every finite orbit to the zero orbit after enough iterates. Hence only the zero orbit is fixed by one return. The inverse compression on the invariant functions is $A^{-2}$ times the adjoint of forward pullback in the inner product weighted by orbit sizes. Passing to that weighted adjoint preserves diagonal trace. The joint signed factors are $1,A^{-2}$, and the base cyclotomic factors are $1,A^{-1}$. Dividing yields $1,A^{-1}$ for the relative digit after descent, at every depth. This uses the Haar measure pushed from the digit target. For example, at $m=2$ the joint inverse trace is $1/16$ and the base inverse trace is $1/4$, leaving $1/4$ from the radical digit.

## Shrinking the test and increasing the depth

There are two distinct ways to observe a small ball $C_j=2^j\mathbb Z_2$ at digit depth $n$. The **conditional average** records the fraction of each cell in $C_j$. It has the same integral as the indicator of $C_j$ against every depth-$n$ test. Thus the measured backward tube ratio for $C_{N+m}$ versus $C_N$ is $2^{-m}$ for all observation depths $n$ and localization depths $N$. The four limits in the first row have no order-of-limits ambiguity.

A **set-valued observation** instead marks every cell that merely meets the tube. The visible ball becomes $C_{\min(n,j)}$ and its inverse ratio is
$$
R(n,N,m)=2^{\min(n,N)-\min(n,N+m)} .
$$
At fixed $n$, sending $N$ to infinity gives one. At fixed $N$, sending $n$ to infinity gives $2^{-m}$. Along $n=N+d$ the value is $2^{-\min(d,m)}$. For the second return, the offsets $d=0,1,2$ give $1,1/2,1/4$. This test has no unrestricted joint limit for any $m>0$. Simply counting every intersected cell in full discards the fraction needed by the normalized transfer.

## Which coefficients are visible in the arithmetic space?

There is an arithmetic realization of the finite digit functions before any Haar choice. Work on the original finite-kernel character stage modulo Galois, restricted to nonzero evaluation at 3. Map it by
$$
\pi(P)=(|r_2(P)|_2, P(3)),\qquad y=(0,1).
$$
Use the whole original stage for the following direct image. A section of the constant rational sheaf on an open set is a locally constant rational function. A germ of $\pi_*\underline{\mathbb Q}$ at $y$ is represented by such a section on the preimage of a neighborhood of $y$.

For $d=2^h$ let $A_d(P)$ be the Galois-invariant average of $P(\alpha)$ over $\alpha^d=3$. Shrink the base so that $r_2(P)\in2^h\mathbb Z_2$ and $z=P(3)$ is near 1. The character then kills all $d$-th roots of unity, so its values on these roots of 3 coincide and $A_d(P)^d=z$. Dividing $A_d(P)$ by the principal $d$-th root of $z$ gives a locally constant root of unity. Its exponent $k_h\in R_h$ satisfies $k_{h+1}\bmod 2^h=k_h$ as germs. This realizes $I_h$ as an actual pullback of arithmetic observables.

The induced map from all finite-digit rational functions into $(\pi_*\underline{\mathbb Q})_y$ is injective. To check this, take a finite-kernel generic sequence converging to a dyadic point as given by Deninger’s density theorem and the countable affine pointwise topology. At any fixed $h$, eventually the sequence kills all $d$-th roots of unity and the branch is the principal one. The valuation twists from the [proof for the roots of 3](relative-trace-at-two.md) fix all rational and torsion evaluations but shift $k_h$ by any prescribed digit. Their base images still approach $y$. Thus each residue is seen over every sufficiently small base neighborhood. At the central arithmetic fiber all roots of 3 reduce to 1, so restriction of a cylinder function there is evaluation at $k=0$. In particular the restriction map has an infinite-dimensional kernel containing the independent indicators $e_j=\mathbf1_{\{v_2(k)=j\}}$, $j\ge0$. Shrinking only in the observation base and restricting directly to the arithmetic fiber give different degree-zero information. [Deninger, §§7 and 9, Theorem 9.2](https://arxiv.org/html/1807.06400v4#S9)

Positive return kills $e_0$ and sends $e_{j+1}$ to $e_j$. In fact a cylinder function of depth $h$ vanishing at zero is killed by $h$ forward doublings. Modulo this locally nilpotent subspace, the forward coefficient on the observed cylinder algebra is one constant line. Its dimension does not determine a backward localized trace.

One can also see the inverse support condition on arithmetic points. On a deep enough base neighborhood the character kills $\mu_A$. Its inverse Frobenius in the original stage is obtained by evaluating the character on an $A$-th root of each residue-field input; the result is independent of that root. Its value at 3 approaches 1 precisely in the sector $k_m=0$. On this sector the lower digits of the predecessor are obtained by division by $A$, and extension by zero on the other sectors gives $J_m$ on the embedded cylinder functions. This realizes the branch rule. No measure on the rest of the arithmetic stalk is determined by it. [Deninger, Proposition 7.4](https://arxiv.org/html/1807.06400v4#S7)

## What degree two means at the arithmetic prime

The **algebraic inputs** satisfy $t_n^{2^n}=3$; their character evaluations satisfy $P(t_n)^{2^n}=P(3)$. For the integral input tower set $S_n=\mathbb Z[t_n]/(t_n^{2^n}-3)$. At a single step $S_{n+1}=S_n\oplus S_n t$ with $t^2=t_n$. Multiplication by $a+bt$ has matrix
$$
\begin{pmatrix}a&t_n b\\ b&a\end{pmatrix}.
$$
Its regular trace is $2a$. The map $a+bt\mapsto a$ is its integral divided trace. It is the unique unital $S_n$-linear retraction fixed by $t\mapsto-t$, since there is no additive 2-torsion in $S_n$.

In characteristic two the first special fiber is $\mathbb F_2[t]/((t-1)^2)$. It has length two and one reduced point. The sections $1$ and $t$ have the same value at that point, while their divided traces have residues 1 and 0. Thus the divided trace **cannot factor through evaluation on the reduced point**, already at the first step. It does extend to the full nonreduced fiber as the constant-component projection. The ordinary trace becomes zero there. At depth $n$ the special fiber has length $2^n$ and still only one reduced point. The covering degree, scheme length and orbit multiplicity are three separate quantities.

There is a second arithmetic control on the abstract algebraic root labels. Local dyadic inertia acts transitively on the roots at every depth: $(1+X)^{2^n}-3$ is Eisenstein over each finite unramified extension of $\mathbb Q_2$. The polynomial stays irreducible over their union. Thus inertia-invariant functions on the labels form just the constants, and refinement and normalized transfer are inverse identities on this line at all depths. Taking these identities as the two signed maps gives four unit coefficients on this system. The joint observations $(b,k)$ carry the different sheet and support information computed above.

## Proof status

Lean verifies the digit maps, fiber sizes, splits and counterexamples to intertwining, the signed finite matrices and their trace limits, the two-cutoff tests, the shell identities, the finite orbit-quotient trace algebra, and the free quadratic trace obstruction. The arithmetic identification of the branch germs, the sheaf argument, the inertia calculation and the differential-form interpretation are written arguments. The full packet has no established equality of its relative complex with the normalized cylinder system or with the inertia-invariant constant line. If the ambient trace factors through this normalized tower, a complementary factor restoring a unit contribution would have to give $1,1,2,4$ at the four signed times. A finite-dimensional graded unitary return alone cannot do this, since its inverse supertrace is the complex conjugate of its forward supertrace. Proving a different coefficient or support comparison is a local obligation in its own right. Only after that local comparison can these coefficients enter a global trace identity identifying the zero spectrum with multiplicity.
