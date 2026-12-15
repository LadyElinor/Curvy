# What survives when four sums share one return per prime?

Fix the diagram $1+8=9$, $8+19=27$, $9+19=28$, $1+27=28$.
Hold the outer coordinates at $x=1$ and $z=109$. Both $y=9$ and $y=44$
give positive determinants and primitive pairs on all four faces.
Only $44$ respects the residual prime powers. The two assignments have
**identical polynomial axes, exterior sections and signed return coefficients**.

[Lean checks this pair](../Curvy/ReturnClasses/FourExamples.lean) in
`fixed_endpoints`. The [general theorem](../Curvy/ReturnClasses/SpectralLoss.lean)
identifies precisely when the unmarked data suffice. At any precision
that resolves the diagram, they decide the arithmetic test on all positive
primitive candidates if and only if **all six labels are squarefree**.
In that case every candidate passes. Whenever one label has a repeated
prime factor, `collision` supplies opposite outcomes with equal observations.

## One local determinant

For a [chain](../Curvy/Companions/Chain.lean) $q=(a,b,d)$ write
$c=a+b$, $e=b+d$, $f=a+b+d$. The inputs of each of the four sums
are positive and coprime. On each row the two marks are the two
terms in its oriented determinant, which is $v-u$.

| Face | Product $N$ | First mark $u$ | Second mark $v$ | Modulus $N/\operatorname{rad}(N)$ |
| --- | --- | --- | --- | --- |
| $a+b=c$ | $abc$ | $bx$ | $ay$ | $U=ABC$ |
| $b+d=e$ | $bde$ | $dy$ | $bz$ | $V=BDE$ |
| $c+d=f$ | $cdf$ | $d(x+y)$ | $cz$ | $W=CDF$ |
| $a+e=f$ | $aef$ | $ex$ | $a(y+z)$ | $T=AEF$ |

Here each capital letter $A,\ldots,F$ denotes the corresponding
label divided by its radical, for example $C=c/\operatorname{rad}(c)$.

Multiplying a separate local determinant for each of four rows would
give $(1-X)^4$ on the first axis. Instead let a single return advance
all coordinates at once. For a prime $p$ and independent face caps
$K_j$, the [quotient sizes](resolution.md) give the residual depths

$$
d_j=\max(0,\min(K_j,v_p(N_j))-1).
$$

Use the product of the four rings $\mathbb Z/p^{d_j+1}\mathbb Z$.
The matrix $R_u$ has a single 1 in row $r$, at the column with
coordinates $p(r_j+u_j)$. Define

$$
P_p(X,Y)=\det(I-XR_u-YR_v^{\mathsf T}).
$$

The [block proof](../Curvy/ReturnClasses/PrimeBlock.lean) works for any
finite incidence set $I$. Each positive iterate has a single fixed point.
The two axes are $1-X$ and $1-Y$. The overlap of the rows gives

$$
\frac{1-[XY]P_p}{p^{|I|}}
=\frac{\operatorname{tr}(R_u R_v^{\mathsf T})}{p^{|I|}}
=\prod_{j\in I}p^{d_j}\,\mathbf 1_{u_j\equiv v_j\bmod p^{d_j}}.
$$

The denominator counts the changes of residue killed by multiplication
by $p$. Each depth-zero coordinate has a unit normalized contribution.
The [four-face construction](../Curvy/ReturnClasses/MarkedDiagram.lean)
keeps four coordinates even when a prime is absent from every product.
This convention supplies one spectral factor at every prime. Only
finitely many primes can change the arithmetic result.

## Eliminate the middle coordinate

Let $L=\operatorname{lcm}(U,V,W,T)$. In the
[finite complex](../Curvy/ReturnClasses/FourFaces.lean) the differential
from $\mathbb Z/L$ to the four residue groups is

$$
\delta(y)=(ay,dy,dy,ay),\qquad h(x,z)=(bx,bz,cz-dx,ex-az).
$$

The endpoint obstruction is the class of $h$ in $\operatorname{coker}\delta$.
At sufficient precision the product of the normalized coefficients is
$UVWT$ when $\delta(y)=h(x,z)$ and zero otherwise. The
[elimination proof](../Curvy/ReturnClasses/Endpoints.lean) splits the four
row congruences into six divisibilities

$$
 A\mid x,\quad D\mid z,\quad B\mid y,\quad F\mid x+y+z,\quad
 C\mid x+y,\quad E\mid y+z.
$$

The first two involve only the endpoints. Pair the conditions on $B,F$
and on $C,E$. The lcms of the two pairs are coprime by the face hypotheses.
Applying the Chinese remainder theorem gives the **complete endpoint test**

$$
 A\mid x,\qquad D\mid z,\qquad
 \gcd(B,F)\mid x+z,\qquad x\equiv z\pmod{\gcd(C,E)}.
$$

No invertibility assumption on the endpoint coefficients is needed.
When the test passes, all solutions form one class modulo
$H=\operatorname{lcm}(B,F)\operatorname{lcm}(C,E)$.
The kernel has size $L/H$ and the cokernel has size $UVWT/H$.
Summing the diagonal entries over one period gives trace
$(L/H)UVWT$ on success and zero on failure. This trace counts residue lifts.

## Which lifts qualify?

The [primitive trace](../Curvy/ReturnClasses/PrimitiveTrace.lean)
tests actual integers. Keep $x,y,z>0$, $bx<ay$, $dy<bz$ and
coprimality for $(x,y),(y,z),(x+y,z),(x,y+z)$. The two inside inequalities
imply both outside ones. Since $d\ge 1$, it suffices to sum over $0\le y<bz$.
All retained weights are nonnegative.

For $(1,8,19)$ one has $(A,B,C,D,E,F)=(1,4,3,1,9,2)$,
$(U,V,W,T)=(12,36,6,18)$ and $H=L=36$.
The endpoint test reduces to $x\equiv z\bmod 6$.
The cokernel has 1,296 elements and every nonzero residue trace is 46,656.

| Endpoints | Residue of $y$ modulo 36 | Positive oriented lifts | Primitive lifts |
| --- | --- | --- | --- |
| $(1,112)$ | None, even though the first two faces pass | None | None |
| $(1,25)$ | 20 | None | None |
| $(1,115)$ | 20 | 20 | None, since $\gcd(20,115)=5$ |
| $(1,109)$ | 8 | 44 | 44 |

Checking the least residue alone would discard the last solution.
`profile_iff` recovers balance, divisibility and common determinant
parity for existence at fixed positive profile, allowing the endpoints to vary.
`spans_eq` identifies the entire set of accepted $z/d-x/a$ with the
[companion gap set](../Curvy/Companions/MinimumGap.lean). `bounded`
identifies its minimum using the finite search over the two inner levels.
The [repeated-label](../Curvy/ReturnClasses/Repeated.lean) and
[six-distinct-label](six-label-gap.md) lower bounds both survive.

## Why the unmarked data lose the test

For a fixed diagram and caps, `Four.observe` includes both axes at every
prime, the exterior section space and the signed coefficients for every
test and repetition. These data are constant in the marks. A primitive
minimizer supplies one passing candidate, so any correct predicate of those
observations alone would have to accept every legal candidate.

To test this implication, take $x=1$, $y=b+1$ and then $y=b+2$, and use

$$
 z=1+d\,y(1+y)DEF.
$$

Both assignments are oriented and primitive. If both pass, $A=D=1$.
For both consecutive choices of $y$ the remaining divisibilities require
$B\mid y$, $C\mid 1+y$, $E\mid y+1$ and $F\mid 1+y+1$. Thus every
layer equals one. Conversely, squarefree labels make every divisibility
automatic. This proof rules out recovery from the specified observations
even with the diagram fixed. It leaves open constructions retaining
relative marks, individual matrices or mixed coefficients.

## Spectral comparison and limits

[BlockExterior](../Curvy/ReturnClasses/BlockExterior.lean) evaluates the
reciprocal axes at $p^{-s}$ and $p^{t-1}$. The products converge to
$\zeta(s)$ for $\Re s>1$ and $\zeta(1-t)$ for $\Re t<0$.
`simultaneous` allows the finite prime sets and all four caps to
vary along the same net. The sets must eventually contain each finite
set, and each cap must tend to infinity. The mixed product then stabilizes
exactly for all assignments of the fixed diagram. There is no uniform
cutoff over diagrams.

With the standard real profile the section space agrees with the
[exterior complex](exterior-complex.md), its kernel vanishes and its
degree-one quotient is the theta quotient. The [real selection theorem](spectral-counting.md)
still assumes differentiability, normalization and two-copy rotation symmetry.
The signed trace uses powers of the two marked matrices and permits asymmetric
real smooth compact tests. It retains the original spectral multiplicities,
real term and boundary trace. The finite part vanishes if the positive
support of the symmetrized test lies strictly between $\log 5$ and $\log 7$.

This comparison uses two operations on the same local polynomial.
It never multiplies the full polynomials after simultaneous substitution.
The [depth-zero obstruction](joint-determinant.md#a-limit-on-globalizing-the-experiment)
for the earlier single-coordinate model remains in force. An intrinsic
construction must still produce the marks, the support rule and the real
symmetry. These results give no independent upper bound toward abc or RH.

## Recovering the relative marks

[`PrimeBlock.reconstruct`](../Curvy/ReturnClasses/Shifts.lean) shifts the second marking before taking the mixed coefficient. Over a complete set of shifts the only nonzero value occurs at the relative residue vector. On a face of depth zero there is one shift and its factor is 1. `PrimeBlock.identifiable` says that equality of the profiles is exactly equality of the relative residues.

When the four residual depths increase by $k_i$, `Marked.refinement` gives the original observation by averaging the refined one over the $\prod_i p^{k_i}$ possible lifts. This also covers a cap increase that introduces no new digit. `Marked.distinguish` proves that for the fixed endpoints $1,109$ and sufficient precision, at least one prime has distinct shift profiles at middle values 44 and 9.

The [arithmetic window calculation](prime-window.md) uses the signed trace obtained from the same marked blocks. The individual trace retains its independence from the marks. Reconstructing relative residues requires the mixed data.

## Reproduce

Run `python3 scripts/check_four_faces.py` for [the finite checks](../scripts/check_four_faces.py)
or `python3 scripts/verify.py --replay` for the [whole suite](verification.md).
The control compares 375 pairs of product transitions and expands 38
full determinants. It checks all 203 allowed triples in $[1,10]^3$ and
the example above, with 20,404 endpoint pairs in total.
The [theorem report](../scripts/audit_four_faces.lean) lists the Lean declarations.
