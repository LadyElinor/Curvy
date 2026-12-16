# What the joint determinant remembers

**Lean result.** One integer polynomial contains both ordinary local determinants and the [mixed return trace](return-classes.md). The axes lose the marks. A single coefficient detects whether they agree in the degree-one quotient. Multiplying the factors after simultaneous substitution gives zero in the open strip at residual depth zero. Extracting the coefficient locally gives a stable [finite-support product](resolution.md#two-limits-for-a-fixed-triple).

## Keep both returns in one matrix

At prime $p$ and residual depth $d\ge 0$, use the raw labels $\mathbb Z/p^{d+1}\mathbb Z$. Remove the half-density weight from the [marked transfer](../Curvy/ReturnClasses/Pairing.lean) and write

$$
R_u(i,j)=\mathbf 1_{\{p(i+u)=j\}},\qquad T_u=p^{-1/2}R_u,\qquad
F_{u,v}(X,Y)=\det(I-XR_u-YR_v^{\mathsf T}).
$$

The Lean polynomial has integer coefficients with inner variable $X$ and outer variable $Y$. In [MixedCoefficient.lean](../Curvy/ReturnClasses/MixedCoefficient.lean), `relabel` proves invariance under any simultaneous permutation. The [return specialization](../Curvy/ReturnClasses/JointDeterminant.lean) proves $F_{u+k,v+k}=F_{u,v}$ by translation by the unique fixed point of the return marked $k$. Independent changes of the two bases need not preserve the answer.

| Statement | Declaration under `Curvy.ReturnClasses.Joint` |
| --- | --- |
| $T_u=p^{-1/2}R_u$ and both unweighted traces are one | `normalized`, `raw_trace` |
| $F(X,0)=1-X$ and $F(0,Y)=1-Y$ | `x_axis`, `y_axis` |
| At $X=p^{-s}$ and $Y=p^{s-1}$ on their respective axes the values are the [forward and reflected determinants](../Curvy/ReturnClasses/Pencils.lean) | `specialize` |
| $1-[XY]F=p^{d+1}$ if $u\equiv v\bmod p^d$, and zero otherwise | `coefficient` |
| $(1-[XY]F)/p=\operatorname{tr}(T_uT_v^{\mathsf T})$ and this agrees with the marked pairing for every complex $s$ | `recover`, `mixed_value` |
| The product of local extractions equals the tensor trace, giving the triple score and the four-relation test | `product`, `determinant`, `gluing` |

## Why the coefficient is exact

For any square matrices $A,B$ of equal finite size over a commutative ring, `xy_polynomial` gives

$$
[XY]\det(I-XA-YB)=\operatorname{tr}(A)\operatorname{tr}(B)-\operatorname{tr}(AB).
$$

Apply the map $P\mapsto P_0+\varepsilon P_1$ twice, once per variable. The resulting ring has $X^2=Y^2=0$ and still retains $XY$. In this ring

$$
 I-XA-YB=(I-XA)\bigl(I-Y(B+XAB)\bigr).
$$

Each determinant now uses only the constant and linear terms in one variable. Multiplication gives the displayed coefficient without dividing by two. The two full axes are proved separately using the fixed point and [permutation argument](../Curvy/ResiduePencil.lean).

**Control for loss of information.** The product $(1-X)(1-Y)$ has the correct axes for every mark. Its mixed coefficient is always one. Hence its extracted value is zero even at coincident marks, where the true value is $p^d$ (`separate_fails`). Adding $cXY$ to a polynomial also preserves the axes. A common label space is essential to this construction.

## Exact small cases

For $p=2,d=2$ the matrices have eight rows. The two ordinary determinants agree in every row of the table.

| $(u,v)$ | $[XY]F$ | Recovered pairing | $[X^2Y^2]F$ |
| --- | ---: | ---: | ---: |
| $(0,0)$ | −7 | 4 | 12 |
| $(0,1)$ | 1 | 0 | 4 |
| $(0,2)$ | 1 | 0 | −4 |
| $(0,3)$ | 1 | 0 | 4 |

The [exact integer control](../scripts/check_joint_determinant.py) expands the determinant over occupied columns. It checks all 199 ordered pairs across six rings, including this table, simultaneous translation and exchange of the variables under transposition. Run `python3 scripts/check_joint_determinant.py` from the repository root. The distinction at $[X^2Y^2]$ is a computational example. A classification of higher coefficients remains open here.

## A limit on globalizing the experiment

At $d=0$ every row of $R_u$ points to zero. Write $R_u=\mathbf 1 e_0^{\mathsf T}$. Factoring the perturbation through two columns and using $\det(I-AB)=\det(I-BA)$ gives

$$
F(X,Y)=\det\begin{pmatrix}1-X&-Y\\-pX&1-Y\end{pmatrix}
      =1-X-Y+(1-p)XY.
$$

[JointDepthZero.lean](../Curvy/ReturnClasses/JointDepthZero.lean) proves this polynomial identity and the simultaneous evaluation

$$
F(p^{-s},p^{s-1})=p^{-1}-p^{-s}-p^{s-1}.
$$

For fixed $0<\Re s<1$ each term tends to zero. The theorem `factor_zero` permits arbitrary prime-dependent marks. The stronger `product_zero` proves that the unordered finite partial products converge to zero. Once every factor with norm at least one is included, a single additional factor can make the norm arbitrarily small. Subsequent factors can only decrease it. Curvy's [exterior products](exterior-complex.md) use separate half-planes and are unaffected.

The arithmetic product extracts $(1-[XY]F)/p$ **before** multiplication. Taking a single mixed coefficient of a product with common variables introduces cross terms between incidences. The [resolution and support theorems](resolution.md) explain when the extracted product stabilizes for fixed arithmetic data.

See the [theorem report](../scripts/audit_joint_determinant.lean) and [completion roadmap](../ROADMAP.md).
