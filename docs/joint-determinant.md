# First experiment for the joint determinant

**Status — proposed Lean work, with an exact finite check.** This is the first research task in the [completion roadmap](../ROADMAP.md). The existing [mixed trace theorems](return-classes.md) supply the quantities to recover. The determinant identities below are working calculations outside the current Lean proof.

## Keep both returns in one matrix

At prime $p$ and residual depth $d\ge 0$, use the existing raw labels $\mathbb Z/p^{d+1}\mathbb Z$. Remove the half-density weight from the [marked transfer](../Curvy/ReturnClasses/Pairing.lean) and write

$$
R_u(i,j)=\mathbf 1_{\{p(i+u)=j\}},\qquad T_u=p^{-1/2}R_u.
$$

With two independent formal variables define the integer polynomial

$$
F_{u,v}(X,Y)=\det(I-XR_u-YR_v^{\mathsf T}).
$$

A common relabeling conjugates the whole matrix. Independently relabeling the directions can change the pairing. This is the extra structure a geometric model would have to justify.

| Proposed assertion | Test against existing Lean |
| --- | --- |
| $F(X,0)=1-X$ and $F(0,Y)=1-Y$ | At $X=p^{-s}$ and $Y=p^{s-1}$ on the respective axes, use [forward_det and reverse_det](../Curvy/ReturnClasses/Pencils.lean). |
| $(1-[XY]F)/p=\operatorname{tr}(T_uT_v^{\mathsf T})$ | Use [pairing_eq](../Curvy/ReturnClasses/Pairing.lean) at every depth, including $d=0$. |
| Multiplying the extracted local values recovers the tensor trace | Compare [Family.factor](../Curvy/ReturnClasses/Family.lean), [scored_determinant](../Curvy/ReturnClasses/Arithmetic.lean) and [mixed_gluing](../Curvy/ReturnClasses/Pencils.lean). |

Here $[XY]F$ denotes the coefficient of $X^1Y^1$. A proof route starts with the two-row terms of the determinant. For $I-XA-YB$ these contribute

$$
\sum_{i<j}(A_{ii}B_{jj}+B_{ii}A_{jj}-A_{ij}B_{ji}-B_{ij}A_{ji})
=\operatorname{tr}(A)\operatorname{tr}(B)-\operatorname{tr}(AB).
$$

Each affine return has one fixed point. Thus both single traces are one and the cross term is $p$ times the existing pairing. This only needs total degree two. A Lean proof can first work modulo $X^2,Y^2$, then handle the two full axes separately. No choice of a complex logarithm is involved.

**Control for loss of information.** The product $(1-X)(1-Y)$ has the correct axes for every mark. It always has mixed coefficient one and therefore gives zero even at coincident marks. A term $cXY$ can also be added without changing either axis. Deriving the common matrix from a shared label space is essential.

## Exact small cases

For $p=2,d=2$ the matrices have eight rows. The two ordinary determinants agree in every row of the table.

| $(u,v)$ | $[XY]F$ | Recovered pairing | $[X^2Y^2]F$ |
| --- | ---: | ---: | ---: |
| $(0,0)$ | −7 | 4 | 12 |
| $(0,1)$ | 1 | 0 | 4 |
| $(0,2)$ | 1 | 0 | −4 |
| $(0,3)$ | 1 | 0 | 4 |

The higher coefficient distinguishes two failures of the reuse test. A later question is which features of the difference class determine the full polynomial. The table alone gives no classification.

The following optional experiment uses SymPy for exact polynomial arithmetic and the repository's [row enumerator](../scripts/check_return_classes.py). Run from the repository root. It checks 199 ordered pairs on six rings. SymPy is only needed for this snippet.

~~~sh
PYTHONPATH=scripts python3 - <<'PY'
from itertools import product
from sympy import Matrix, Poly, ZZ, eye, symbols
from check_return_classes import local_readout, rows

X, Y = symbols("X Y")
count = 0
for p, d in [(2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (5, 0)]:
    n = p ** (d + 1)
    def R(u):
        image = rows(p, n, u)
        return Matrix(n, n, lambda i, j: int(j == image[i]))
    for u, v in product(range(n), repeat=2):
        matrix = eye(n) - X * R(u) - Y * R(v).T
        f = Poly(matrix.det(method="berkowitz"), X, Y, domain=ZZ)
        c = f.coeff_monomial(X * Y)
        if (f.eval(Y, 0).as_expr() != 1 - X or
                f.eval(X, 0).as_expr() != 1 - Y or
                1 - c != p * local_readout(p, n, u, v)):
            raise ValueError((p, d, u, v, f))
        if (p, d, u) == (2, 2, 0) and v < 4:
            print((u, v), c, (1 - c) / p, f.coeff_monomial(X**2 * Y**2))
        count += 1
print("Pairs checked", count)
PY
~~~

## A limit on globalizing the experiment

At $d=0$ every row of $R_u$ points to zero. Write $R_u=\mathbf 1 e_0^{\mathsf T}$. On the span of $\mathbf 1$ and $e_0$ the determinant reduces to

$$
F(X,Y)=\det\begin{pmatrix}1-X&-X\\-pY&1-Y\end{pmatrix}
      =1-X-Y+(1-p)XY.
$$

The quotient by that span contributes the identity. Substituting both weights at once gives

$$
F(p^{-s},p^{s-1})=p^{-1}-p^{-s}-p^{s-1}.
$$

For fixed $0<\Re s<1$ its absolute value is at most $p^{-1}+p^{-\Re s}+p^{\Re s-1}$, which tends to zero. An unmodified Euler product of these joint factors at depth zero cannot converge to a nonzero value there. This calculation concerns simultaneous substitution. Curvy's [exterior products](exterior-complex.md) use separate half-planes.

Start instead with **finitely many marked incidences** and extract the mixed coefficient at each before multiplying. One mixed coefficient of a product in the same two variables introduces cross terms between incidences. Use separate variables or the existing tensor trace. Any passage to infinite support needs its own limiting theorem.
