# Six distinct labels can force a large minimum gap

The [subpower estimate in the roadmap](../ROADMAP.md#3a-resolve-the-unrestricted-six-label-question) fails even when the levels vary independently. Write $g$ for the least end-to-end gap of a positive primitive assignment and $\Delta$ for the product of the distinct primes dividing any of the six labels. Then **$g/\Delta^{1/4}$ is unbounded**.

In the family below, large powers of two divide the two inner determinants. The total is an odd square. Divisibility at that square forces a positive linear combination of the two remaining multipliers to be large. This restriction survives minimization.

## What is minimized

Use the [four sums](companion-gluing.md#model-and-existence-criterion) with inputs $(a,b,d)$, intermediate sums $c=a+b$ and $e=b+d$, and total $f=a+b+d$. All inputs are positive. The pairs $(a,b),(b,d),(c,d),(a,e)$ must each be coprime. We also require $a,b,d,c,e,f$ to be pairwise different. The endpoints $a,d$ may share a prime.

For a positive integer assignment $(x,y,z)$, primitivity requires coprimality of each of $(x,y),(y,z),(x+y,z),(x,y+z)$. The oriented determinants must be positive and satisfy the four reuse conditions. With $L_m=m/\operatorname{rad}(m)$ these are

$$
\begin{aligned}
U=L_aL_bL_c &\mid u=ay-bx, & V=L_bL_dL_e &\mid v=bz-dy,\\
W=L_cL_dL_f &\mid w=cz-d(x+y), & T=L_aL_eL_f &\mid \tau=a(y+z)-ex.
\end{aligned}
$$

Set $u=kU$ and $v=\ell V$. We impose no bound on the ratio of the positive levels $k,\ell$. Balance determines the other two determinants by $bw=du+cv$ and $b\tau=eu+av$. The [completion theorem](../Curvy/Companions/Completion.lean) reduces feasibility to a congruence and common parity of all four determinants.

[MinimumGap.lean](../Curvy/Companions/MinimumGap.lean) proves that these tests capture exactly the set of possible gaps (`mem_gaps_iff`). The finite optimization produces an **attained** least element (`gap_isLeast`),

$$
g(q)=\min\left(\frac zd-\frac xa\right)
=\frac{1}{abd}\min_{k,\ell\ \mathrm{feasible}}(dkU+a\ell V).
$$

The search box from [bounded_optimum](../Curvy/Companions/Search.lean) contains at least one optimum. The proof bounds the minimum over all assignments, including those outside this box.

## The square total

Let $t=2^{n+2}$ for any integer $n\ge0$, and take

$$
(a,b,d)=(t^2,1,2t),\qquad (c,e,f)=(t^2+1,2t+1,(t+1)^2).
$$

All four required coprimalities hold because $b=1$, the endpoints are powers of two and the intermediate sums are odd. The ordering $1<2t<2t+1<t^2<t^2+1<(t+1)^2$ makes the labels distinct.

The endpoint layers are $L_a=t^2/2$ and $L_d=t$. The final layer is $L_f=(t+1)L_{t+1}$. Hence there are positive integers $h,j$ such that

$$
2u=t^2h,\qquad v=tj,\qquad t+1\mid w.
$$

Since $b=1$, balance gives $w=2tu+(t^2+1)v=t(t^2h+(t^2+1)j)$. Cancel $t$ modulo $t+1$ and use $t^2\equiv1$. It follows that

$$
t+1\mid h+2j,\qquad 2(h+j)=(h+2j)+h\ge t+2.
$$

Thus every such assignment, even before requiring primitivity, satisfies

$$
\frac zd-\frac xa=\frac{h+j}{2}\ge\frac{t+2}{4}.
$$

Only three faces were needed. [Distinct.lean](../Curvy/Companions/Distinct.lean) proves the divisibilities in `restrictions`, the bound for every assignment in `bound` and the bound for the minimum in `minimum_bound`.

### When equality holds

[SharpGap.lean](../Curvy/Companions/SharpGap.lean) proves `equality_iff`. Equality holds precisely when **both $t^2+1$ and $2t+1$ are squarefree**.

Equality forces $h=1$ and $j=t/2$. The two inner divisibilities then give $L_c\mid 1$ and $L_e\mid t/2$. Since $e$ is odd and $t$ is a power of two, both layers are one. Conversely, if both layers are one, put $A=t^2/2$. The profile $(A,A,fA,fA)$ is balanced and all four entries are even. It satisfies the divisibilities because $t\mid A$ and $L_f\mid f$. The primitive spectrum theorem supplies a positive primitive assignment with this profile.

At $t=8$ the intermediate labels are 65 and 17, the total is 81 and the minimum is $5/2$. No squarefreeness condition on $t+1$ is needed. The unboundedness proof below works whether or not equality occurs.

## Why the fourth-root bound fails

The product of all labels has exactly the prime support of

$$
H=2(t^2+1)(2t+1)(t+1)\le24t^4,\qquad
\Delta=\operatorname{rad}(H).
$$

This bound alone excludes exponents below $1/4$. For the endpoint, use $3^{k+1}\mid 2^{3^k}+1$. The base case is $2+1=3$. At each step $X^3+1=(X+1)(X^2-X+1)$ and the second factor is divisible by three when $X\equiv-1\bmod 3$.

Now take $t=2^{3^{k+1}}$ for $k\ge0$. At least $k+1$ factors of three occur in $t+1$, and the radical retains just one. Consequently

$$
3^k\Delta\le H\le 24t^4,\qquad
\frac{g(q)^4}{\Delta}\ge\frac{3^k}{4^4\cdot24}=\frac{3^k}{6144}.
$$

In [Distinct.lean](../Curvy/Companions/Distinct.lean), `cubic` and `support_saving` give the repeated factor and radical bound. Theorems `fourth_root`, `no_uniform` and `not_subpower` show that for every $C>0$ and every $\varepsilon\le1/4$ there is a six-distinct-label chain with $g(q)>C\Delta^\varepsilon$. The argument leaves open whether any larger exponent gives a uniform bound.

## What the determinant detects

[DetectedGaps.lean](../Curvy/ReturnClasses/DetectedGaps.lean) uses the [joint determinant](joint-determinant.md) once for each prime on each face where it occurs. For each positive oriented primitive assignment, extract the normalized mixed coefficient locally and multiply the results. Accept the assignment if this product is nonzero.

Once the common precision reaches all the prime valuations of the four face products, `gaps_eq` identifies the entire accepted gap set with the arithmetic set. The threshold depends on the diagram and works for every assignment at once. Theorems `eventually_minimum` and `Detected.no_uniform` transfer the minimum and obstruction to this test. For the counterexamples the accepted set is nonempty at every sufficiently high precision.

This comparison uses the [supplied arithmetic marks and depths](resolution.md). It leaves open how a global construction would produce them. The cost comes from requiring a common assignment across four sums. Both abc for a single sum and RH remain outside this argument.

## Finite checks

[GapExamples.lean](../Curvy/Companions/GapExamples.lean) proves the five exact minima below. The repeated case serves as a control.

| Inputs $(a,b,d)$ | Minimum | Lean theorem |
| --- | ---: | --- |
| $(1,31,3)$ | $2/3$ | `gap_31` |
| $(1,31,1)$ | $16$ | `gap_repeated` |
| $(1,63,17)$ | $120/17$ | `gap_63` |
| $(64,1,16)$ | $5/2$ | `gap_81` |
| $(7,121,41)$ | $4874/287$ | `gap_169` |

The [finite search](../scripts/gap_records.py) gives the following cumulative counts and largest minima. It considers both orders of the endpoints. The counts are Python computations. The infinite family and the five individual optima above have separate Lean proofs.

| Maximum total $f$ | Six distinct labels | First maximizing inputs | Largest minimum |
| ---: | ---: | --- | ---: |
| 16 | 80 | $(2,1,8)$ | $5/2$ |
| 32 | 896 | $(2,9,16)$ | $9/2$ |
| 64 | 7,340 | $(2,9,16)$ | $9/2$ |
| 81 | 15,122 | $(1,63,17)$ | $120/17$ |
| 100 | 28,074 | $(1,63,17)$ | $120/17$ |
| 128 | 60,760 | $(3,98,27)$ | $8$ |
| 192 | 205,076 | $(7,121,41)$ | $4874/287$ |
| 256 | 488,518 | $(7,121,41)$ | $4874/287$ |

### Why parity matters at total 169

For $(7,121,41)$ the other labels are $(128,162,169)$, $\Delta=246246$ and $(U,V,W,T)=(704,297,832,351)$. The congruence is $143\mid41k+54\ell$. Since $54\cdot14=41+5\cdot143$ and $54$ is a unit modulo $143$, this says $143\mid14k+\ell$. Parity requires $704k$ and $297\ell$ to agree modulo two. Thus $\ell$ is even and $286\mid14k+\ell$. The smaller choice $(10,3)$ satisfies the congruence and fails parity.

For $k\le20$, the score is $28864k+2079\ell=2079(14k+\ell)-242k\ge589754$. For $k>20$, its first term already exceeds this bound. The levels $(20,6,8,54)$ and witness $(79,3377,1159)$ attain it. Division by $7\cdot121\cdot41$ gives $4874/287$.

### Reproduce the search

~~~sh
python3 scripts/gap_records.py | diff -u docs/gap-records.json -
python3 scripts/check_gluing.py
~~~

The [ten records](gap-records.json) retain every strict improvement of $g$ or $g/\Delta^{1/8}$, comparing the latter by the exact rational $g^8/\Delta$. Ties keep the first input in order of $(f,a,b)$. The checkpoint fields `max_gap` and `max_ratio` are zero-based indices into `records`. Use `--through 100` for the earlier cutoff.

The [control](../scripts/check_gluing.py) checks all four original reuse conditions on every returned witness, compares the entire search with the saved records and independently exhausts all positive level pairs at or below each record score using balance and parity. It also tests the full search box for all 1,085 diagrams through total 32 including repeated labels. For the six-label candidate at `102b204`, the [additional exhaustive check](verification.md#additional-exhaustive-check) applied the score comparison to every diagram with six distinct labels through total 256. It tested 532,282,218 level pairs. See also the [Lean theorem report](../scripts/audit_distinct.lean).
