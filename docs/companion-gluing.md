# When can four sums share one companion?

[One sum](companions.md) always has a primitive companion attaining its least positive gap. Now consider both ways of adding three positive integers. Can all four sums attain their individual minima with the **same** assignment to the three inputs?

In 29,691 ordered diagrams with total at most 100, exactly 388 can. The general criterion consists of two equations and a parity test. When the minima fail, allowing different multipliers on the two inner sums can sharply reduce the cost of compatibility.

## An example with six distinct labels

Consider the sums $1+31=32$, $31+3=34$, $32+3=35$ and $1+34=35$. The four minimum determinants in this order are $(16,1,16,1)$. They cannot occur simultaneously. A **level** is the positive integer multiplier of an individual determinant minimum.

| Choice | Inner levels | Outer levels | Companion inputs $(x,y,z)$ | First gap | End-to-end gap |
| --- | --- | --- | --- | --- | --- |
| Least common inner level | $(62,62)$ | $(10,1090)$ | $(1,1023,101)$ | $32$ | $98/3$ |
| Minimum end-to-end gap | $(1,14)$ | $(1,18)$ | $(1,47,5)$ | $16/31$ | $2/3$ |

The second assignment gives $1+47=48$, $47+5=52$, $48+5=53$ and $1+52=53$. All four pairs are coprime. The shared-level restriction multiplies the smallest end-to-end gap by 49. Lean's [control_31](../Curvy/Companions/Flexible.lean) checks the shared divisibility rule and the smaller witness. The lower bound on the span follows from the restrictions below.

Run the [exact search](../scripts/companion_search.py) with three ordered inputs.

~~~sh
python3 scripts/companion_search.py 1 31 3
~~~

It returns both choices, the four determinants and a primitive witness for each. It uses integer arithmetic and rational output. Trial division and a search linear in the modulus make this suitable for modest inputs. The Python implementation is tested separately from the Lean proofs.

## Model and existence criterion

Write $c=a+b$, $e=b+d$ and $f=a+b+d$. Require coprimality on each of the four input pairs below. The entries $a,b,d$ label positions, so equal numerical values in different positions may receive different coordinates. Every shared position and every partial sum must receive the same coordinate in both parenthesizations.

| Input pair | Companion pair | Positive determinant |
| --- | --- | --- |
| $(a,b)$ | $(x,y)$ | $u=ay-bx$ |
| $(b,d)$ | $(y,z)$ | $v=bz-dy$ |
| $(c,d)$ | $(x+y,z)$ | $w=cz-d(x+y)$ |
| $(a,e)$ | $(x,y+z)$ | $t=a(y+z)-ex$ |

Put $R_n=\operatorname{rad}(n)$ and $L_n=n/R_n$. Use $A,B,C,D,E,F$ for $L_a,L_b,L_c,L_d,L_e,L_f$ respectively. Here $D$ means the residual factor of $d$. Each companion pair must satisfy the [three reuse divisibilities](companions.md#the-determinant-measures-the-gap) of its own sum. Equivalently its determinant must be a positive multiple of the corresponding entry of

$$
(U,V,W,T)=(ABC,BDE,CDF,AEF).
$$

For a prescribed positive profile $(u,v,w,t)$ satisfying these divisibilities, the following are necessary and sufficient for a primitive assignment.

1. **Balance.** The two outer equations agree with the inner ones.

   $$
   bw=du+cv,\qquad bt=eu+av.
   $$

2. **Parity.** The four determinants are all even or all odd.

[Chain.lean](../Curvy/Companions/Chain.lean) proves that balance alone gives a positive assignment before imposing coprimality. Take the representative of $ay=bx+u$ with $1\le x\le a$. Balance and $\gcd(a,b)=1$ ensure that $z=(dy+v)/b$ is integral. The outer equations then follow. In particular $u+w=v+t$.

[Local.lean](../Curvy/Companions/Local.lean) proves necessity of parity. Coprimality on all four pairs forces $a\equiv d$ and $x\equiv z$ modulo two. For sufficiency, translate the entire assignment by $j(a,b,d)$. Each prime dividing a determinant forbids one residue for that pair. A prime dividing three determinants divides all four by the displayed identity. In that case killing the first pair modulo the prime kills the third coordinate as well, so all four exclusions coincide. Thus every odd prime excludes at most two residues. At two the parity condition leaves at least one choice.

[ShiftSieve.lean](../Curvy/Companions/ShiftSieve.lean) and [Gluing.lean](../Curvy/Companions/Gluing.lean) give a quantitative common shift. With $s=\omega(uvwt)$, some $1\le j\le 9^s$ works. Each prime leaves density at least $1/3$, and the sieve counts with absolute error strictly less than $3^s$. The search length is bounded by $C_\varepsilon\operatorname{rad}(uvwt)^\varepsilon$ for each positive exponent. This controls translation at fixed determinants. It puts no bound on the levels needed to reach a compatible profile.

If the four individual minima fail balance, multiplying all four by one common integer never repairs them. If only parity fails, exactly the even common multipliers work.

## One congruence for independent inner levels

Set $u=kU$ and $v=\ell V$. Allow both outer levels to adjust. Define

$$
P=R_b F,\quad
\alpha=A R_d,\quad \beta=R_c E,\quad
\gamma=C R_e,\quad \delta=R_a D.
$$

[Reduction.lean](../Curvy/Companions/Reduction.lean) gives the forced outer levels

$$
\frac{w}{W}=\frac{\alpha k+\beta\ell}{P},\qquad
\frac{t}{T}=\frac{\gamma k+\delta\ell}{P}.
$$

All four coefficients are units modulo $P$ and $\beta\gamma-\alpha\delta=bf$, a multiple of $P$. Therefore **one congruence suffices** for both outer levels to be integral.

$$
\alpha k+\beta\ell\equiv0\pmod P.
$$

Apply the parity test to the resulting determinants, including their minimum factors. [Completion.lean](../Curvy/Companions/Completion.lean) proves this test is exact. At equal inner levels the first candidate is $K=P/\gcd(P,\alpha+\beta)$. The least feasible common level is $K$ if the four determinants have common parity and $2K$ otherwise. All positive multiples of that least level work.

The end-to-end relative gap satisfies

$$
\frac zd-\frac xa=\frac{du+av}{abd}.
$$

[Search.lean](../Curvy/Companions/Search.lean) proves that adding $2P$ to either level preserves feasibility in both directions. Reducing a positive level to its representative in $[1,2P]$ never increases the numerator. Thus a global minimum occurs in the finite box $1\le k,\ell\le2P$. For each $k$, invertibility of $\beta$ leaves only two candidate values of $\ell$ in that box. The script breaks ties by the smaller $k$, then the smaller $\ell$.

## How expensive can coupled levels be?

[Cost.lean](../Curvy/Companions/Cost.lean) treats the infinite family

$$
Q=4^n,\qquad (a,b,d)=(1,2Q-1,3),\qquad n\ge1.
$$

The six labels are distinct. The minima are $(BQ,BE,QF,EF)$. For every feasible pair of levels with $\ell\le Hk$ and fixed integer $H\ge1$, the first relative gap $g_1=kU/b$ satisfies

$$
b\le720(Hg_1)^2.
$$

To see the source of the bound, set $r=kB$, $s=\ell B$ and $S=R_{b+3}$. The first balance equation forces $b$ to divide both $3r+2sE$ and $3rS+6s$. Both are positive. Bounding each from below by $b$ and using $SE=b+3$ gives $b\le180\max(r,s)^2$. Since $Q>b/2$, the claimed gap bound follows.

Even the full support $\Delta=\operatorname{rad}(abcdef)$ is at most $120b^3$ here. The theorem `no_subpower` shows that for every $C_0>0$ and fixed $H\ge1$ some member forces $g_1>C_0\Delta^{1/12}$ for **every** feasible pair with $\ell\le Hk$. Equal levels always exist, so this obstruction is nonvacuous. It rules out a uniform subpower estimate for this added coupling rule. The abc inequality concerns one original sum and imposes no such rule.

### What changes when the levels can vary freely?

[Flexible.lean](../Curvy/Companions/Flexible.lean) reduces feasibility in this family to

$$
R_b F\mid 3k+2E\ell,\qquad 2\mid\ell.
$$

Write $r=z-3x$, so the end-to-end gap is $r/3$. Every attainable span admits a positive integer $h$ with

$$
h<r,\quad 3h<2r,\quad B\mid h,\quad E\mid r-h,\quad F\mid 2r-3h.
$$

One can always attain $r=2BEF$ by taking $k=EF$ and $\ell=F(Q-2)$. Thus the least possible span is at least two, and it equals two **if and only if** $b,b+3,b+4$ are all squarefree. In that case the least shared level is $2b$. This is a criterion for each $n$. No claim about infinitely many squarefree cases is needed.

## Repeated labels at independent levels

The [mixed return calculation](return-classes.md) gives a single tensor trace that tests all four reuse conditions. For $(1,2^n-1,1)$, the two middle sums are $2^n$. Their shared return forces $2^{n-1}\mid z-x$. Positive orientation then gives $z-x>\sqrt{\Delta/8}$ for every compatible choice of levels. The endpoint coordinates belong to distinct positions.

For unequal endpoints, the shared congruences alone allow a positive normalized gap below one. The other compatibility conditions still have to hold. This leaves the question for six distinct labels and arbitrary independent levels open.

## A six-label benchmark for the roadmap

**Finite experiment and written proof.** Among the 29,691 ordered diagrams through total 100, 28,074 have six distinct labels. Each of these has a primitive witness with gap at most $120/17$. The diagram $(1,63,17)$ attains this bound even when the levels vary freely. This gives the [unrestricted search](../ROADMAP.md#3a-resolve-the-unrestricted-six-label-question) a specific case to formalize.

Here $c=64,e=80,f=81$. The determinant minima are $(96,24,864,216)$. Set $u=96k$ and $v=24\ell$ for positive integers $k,\ell$. The outer condition $216\mid t$ and the score identity give

$$
t=\frac{24(320k+\ell)}{63},\qquad
567\mid 320k+\ell,\qquad
\frac{z}{17}-x=\frac{24(68k+\ell)}{63\cdot17}.
$$

A smaller gap would require $68k+\ell<315$, hence $k\le4$. At $k=1,2,3,4$ the least positive residues of $-320k$ modulo 567 are $247,494,174,421$. None gives a score below the threshold. The witness $(x,y,z)=(1,159,137)$ has levels $(1,247,7,1)$ and gap $120/17$. This proves optimality for that input without needing an assumption on the ratio of the multipliers.

For the finite upper bound, the following check uses the [optimizer](../scripts/companion_search.py) only to supply witnesses. It checks the four original reuse conditions directly, so it needs no optimality claim for the other diagrams. Run from the repository root.

~~~sh
PYTHONPATH=scripts python3 - <<'PY'
from companion_search import primitive, radical, solve
from check_gluing import edges

count = 0
for f in range(3, 101):
    for a in range(1, f-1):
        for b in range(1, f-a):
            d = f-a-b
            if len({a,b,d,a+b,b+d,f}) < 6 or not primitive(a,b,d):
                continue
            x,y,z = solve(a,b,d)["minimum_gap"]["witness"]
            if min(x,y,z) < 1 or not primitive(x,y,z) or 17*(a*z-d*x) > 120*a*d:
                raise ValueError((a,b,d))
            for (i,j),(r,s) in zip(edges(a,b,d), edges(x,y,z)):
                D = radical(i*j*(i+j))
                if i*s <= j*r or D*r % i or D*s % j or D*(r+s) % (i+j):
                    raise ValueError((a,b,d,x,y,z))
            count += 1
print("Six distinct labels", count)
PY
~~~

The cutoff is $f\le100$. The computation gives no uniform estimate as $f$ grows.

## Verification and scope

Run `python3 scripts/verify.py` after the [standard setup](../README.md#reproduce). See the [theorem report](../scripts/audit_gluing.lean) and [integer checks](../scripts/check_gluing.py). The enumeration includes both orders of the two end positions and allows repeated values.

| Check through total 100 | Count |
| --- | ---: |
| Ordered diagrams satisfying all four input coprimality tests | 29,691 |
| All four minima balance | 723 |
| All four minima admit primitive assignments | 388 |
| Primitive successes requiring a shift from the first representative | 207 |
| Least common inner level required a parity doubling | 14,122 |
| Independent levels strictly improved the end-to-end gap | 22,629 |

The optimized search also agrees with full-box enumeration on all 1,085 diagrams through total 32. The tests include the separated family for $1\le n\le14$. These finite checks corroborate the implementation. The Lean statements apply to all inputs satisfying their hypotheses.

The shared assignment is an extra constraint selected for this model. The results do not derive abc, establish a spectral realization, or require a relation between different choices of the base diagram.
