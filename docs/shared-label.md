# One middle coordinate for two sums

For $1+8=9$ and $8+19=27$, fix the outer companion coordinates at
$x=1$ and $z=113$. The first face works with $y=20$ and the second
with $y=40$. **No single $y$ works for both.** Changing $z$ to 109
allows $y=44$. The obstruction can be read from a finite cohomology
group and from a matrix trace using the same middle coordinate.

## Construction

Take the first two faces of a [chain](../Curvy/Companions/Chain.lean),
$a+b=c$ and $b+d=e$. Define

$$
m=\frac{abc}{\operatorname{rad}(abc)},\qquad
n=\frac{bde}{\operatorname{rad}(bde)},\qquad
L=\operatorname{lcm}(m,n).
$$

Write $A_r=\mathbb Z/r\mathbb Z$. Form the [two-term complex](../Curvy/ReturnClasses/Shared.lean)

$$
 C^0=A_L \xrightarrow{\ \delta\ } C^1=A_m\times A_n,\qquad
 \delta(y)=(ay\bmod m,dy\bmod n).
$$

The arrows use the two canonical reductions from $A_L$ followed by
multiplication by the opposite endpoint coefficient. The fixed data are
$w=(bx,bz)$ in $C^1$. The difference $\delta(y)-w$ gives the first
oriented determinant and the negative of the second. Use the opposite
difference $w-\delta(y)$ to represent the endpoint class. Changing
$y$ by $t$ subtracts exactly $\delta(t)$ from the pair of differences.
Every choice therefore defines the same class $[w]$ in
$H^1=C^1/\operatorname{im}\delta$. It vanishes exactly when a common
middle coordinate exists.

## Trace on the common basis

At each face use the [support quotient](resolution.md) and extract the
mixed coefficient of each [joint determinant](joint-determinant.md)
before multiplying over primes. Write the resulting scores at precisions
$k,l$ as $S_1^k,S_2^l$. On functions on $A_L$ take the diagonal matrices

$$
 P_{yy}=S_1^k(bx,ay),\qquad Q_{yy}=S_2^l(dy,bz).
$$

Use the least nonnegative representative for each $y$. Each precision
must be at least the largest valuation of its own face product. There
is no requirement that the two precisions agree. Then `score_residue`
gives the first score as $m$ or zero according as $ay=bx$ in $A_m$ or
not. Likewise the second score is $n$ or zero. [`matrix_trace` and
`trace_eq`](../Curvy/ReturnClasses/Shared.lean) give

$$
 \operatorname{tr}(PQ)=
 \begin{cases}
 mn\,|\ker\delta| & [w]=0,\\
 0 & [w]\ne0 .
 \end{cases}
$$

Indeed, any lift translates the kernel onto the set of all lifts.
`common_label` identifies nonvanishing with a successful $0\le y<L$.
`stable_trace` proves equality at any two sufficient pairs of precisions.
`eventually_trace` gives one threshold pair valid for every $x,z$ on a
fixed chain. The trace is an ordinary finite matrix trace on a common
residue basis. It counts residues per chosen period, without imposing
positive orientation or primitivity on their integer lifts.

## Computing the obstruction

Suppose $\gcd(a,m)=\gcd(d,n)=1$ and put $g=\gcd(m,n)$. Then $\delta$
is injective. The map $(u,v)\mapsto du-av\bmod g$ is onto, and its
kernel is exactly the image of $\delta$. The reverse inclusion uses
the Chinese remainder theorem with possibly overlapping moduli after
solving both unit equations. Thus [`quotient` and `trace_crt`](../Curvy/ReturnClasses/SharedCRT.lean)
give

$$
 H^1\simeq A_g,\qquad
 \operatorname{tr}(PQ)=mn\,\mathbf 1_{dbx\equiv abz\pmod g}.
$$

The group size and the number of different classes attained by varying
the endpoints can differ. In the first example $g=12$ but multiplication
by 8 reaches only three classes.

## Two exact controls

[SharedExamples](../Curvy/ReturnClasses/SharedExamples.lean) proves both
formulas for all natural $x,z$ and all $k,l\ge3$.

| $(a,b,d)$ | $(m,n)$ | Period | Nonzero condition | Trace on success |
| --- | --- | ---: | --- | ---: |
| $(1,8,19)$ | $(12,36)$ | 36 | $x\equiv z\pmod 3$ | 432 |
| $(8,1,8)$ | $(12,12)$ | 12 | $4\mid x$ and $x\equiv z\pmod {12}$ | 576 |

The first diagram has six distinct labels $1,8,19,9,27,28$. Its two
residual primes are 2 and 3. The extra prime 19 occurs once and has unit
mixed score. At $(1,113)$ the separate positive determinants are
$20-8=12$ and $8\cdot113-19\cdot40=144$. A common lift would require
$1\equiv113\bmod3$, which is false. At $(1,109)$ both determinants
at $y=44$ equal 36. The shared residue is $8\bmod36$.

The second diagram uses only primes 2 and 3. Both coefficients of $y$
are 8 modulo 12. The kernel consists of $0,3,6,9$, so counting a single
lift would give 144 in place of 576. This example tests the nonunit case
where the simplified Chinese remainder criterion is unavailable.

### Independent finite check

For each pair of endpoint residues, count matching columns in each row
of the two raw return matrices, then sum over the common middle residue.
Allowing separate middle coordinates accepts all 1,296 endpoint pairs
in the first case. Requiring a common one accepts 432. In the second
case the counts are 9 and 3 out of 144. These counts refer to endpoint
pairs, distinct from the trace weights above.

<details>
<summary>Reproduce in Python without Lean or the optimizer</summary>

~~~python
from itertools import product
from math import prod

def score(cells, u, v):
    def paired(p, modulus):
        # Each row has a single 1. Count matching columns of the two raw matrices.
        matches = sum((p*(i+u)) % modulus == (p*(i+v)) % modulus
                      for i in range(modulus))
        if matches % p:
            raise ArithmeticError((p, modulus, u, v))
        return matches // p
    return prod(paired(p, r) for p, r in cells)

base = [(2, 8), (3, 9)]
for a, b, d, period, right in [(1, 8, 19, 36, [(2, 8), (3, 27), (19, 19)]),
                               (8, 1, 8, 12, base)]:
    I = range(period)
    A = [[score(base, b*x, a*y) for y in I] for x in I]
    B = [[score(right, d*y, b*z) for y in I] for z in I]
    accepted = independent = 0
    for x, z in product(I, repeat=2):
        total = sum(u*v for u, v in zip(A[x], B[z]))
        if a == 1:
            expect = 432 if (x-z) % 3 == 0 else 0
        else:
            expect = 576 if x % 4 == 0 and x == z else 0
        if total != expect:
            raise ArithmeticError((x, z, total, expect))
        accepted += total > 0
        independent += bool(sum(A[x])*sum(B[z]))
    print((a, b, d), period**2, independent, accepted)
~~~

</details>

## Scope

The [Lean report](../scripts/audit_shared.lean) covers these results.
The two endpoint coefficients, arithmetic products and marking rule come
from a supplied chain and its oriented minors. The construction glues
two finite tests. It does not supply the chain from a global theory,
impose the other two faces, or bound a minimal positive lift. A global
comparison must still explain why ignoring the marks gives one spectral
factor per **prime**, even when that prime is incident to several faces.
See [stage 4](../ROADMAP.md#4-test-one-global-construction).
