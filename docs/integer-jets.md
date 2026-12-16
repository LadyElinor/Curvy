# One integer for the first-order readings

Fix a primitive positive sum $a+b=c$. We ask for **one integer per site**. At every prime the integer must be the normalized second reading of a balanced column in the kernel of the first reading. We also require the three integers to add exactly. This is an additional model choice in Curvy.

**Answer.** All three sites can attain their local maxima at the primes of their respective supports, using a common shift that preserves the determinant. The resulting gap can be as large as a constant times $c$ even if either sign is allowed. The [mixed return determinant](#what-the-trace-detects) detects the extra restriction with one more digit per prime.

## The example $1+5=6$

The arithmetic derivative is $A(n)=\sum_{p\mid n}v_p(n)n/p$. Here $A(1)=0$, $A(5)=1$ and $A(6)=5$. The three outputs $x,y,x+y$ must satisfy

$$
 y\equiv1\pmod 5,\qquad x+y\equiv5\pmod 6.
$$

The site at 1 imposes no condition. Thus $m=y-5x$ is 1 modulo 5 and 5 modulo 6. Equivalently, $m\equiv11\pmod{30}$. The pair $(1,16)$ works and gives $m=11$. The next determinant in the negative direction is $-19$, attained at $(4,1)$. The smallest absolute gap is $11/5$. The earlier [reuse test](companions.md) allows every positive determinant on this squarefree triple and its minimum gap is $1/5$.

## From the local column to a residue

Write $D_p$ for the completed [first-order coefficient](period-lifts.md) with $|p|_p=1/p$. At a prime with $m=v_p(n)>0$ the coefficient laws imply

$$
 \ell_p(n)=D_p(n)/n\equiv m/p\pmod{\mathcal O_{\mathbb C_p}}.
$$

Every other term of $A(n)/n$ is integral at $p$. At primes away from $n$ both logarithmic coefficients are integral. Hence $|h-D_p(n)|_p\le |n|_p$ at every prime if and only if $h\equiv A(n)\pmod n$.

This ball is exactly what the balanced column realizes. Take $t^2=n$ in $\mathbb C_p$ and use the bracket of $t$ for the scale. Fix the first component of the second entry to $1/t$. Require the first output to vanish and the second output to equal $h/t$. The kernel residual bounds its distance from $D_p(n)/t$ by $|t|_p$. Conversely the first entry can absorb any error in that ball, and the integral image theorem supplies a Witt input. The normalized integer $h$ is common to all primes. The roots and the Witt witnesses are local, at one balanced slot. No universal Witt vector or independent choices across successive Frobenius slots are assumed.

For each positive $n$ the joint content is therefore

$$
 G(n)=\prod_{p\mid n}\max\bigl(|n|_p,|D_p(n)|_p\bigr)^{-1}
     =\gcd(n,h)=\frac{n}{\operatorname{rad}(n)}
        \prod_{\substack{p\mid n\\p\mid v_p(n)}}p.
$$

The gcd identity holds for every common representative. At $N=abc$ write $D=\operatorname{rad}(N)$, $M=N/D$ and call the last product $C$. For each integer $k>0$, $C^k\mid(k!)^kM$. Indeed, every contributing prime above $k$ occurs with at least $k$ repeated layers. This bounds $G(N)$ between $M$ and $k! M^{1+1/k}$. The estimate still depends on $M$.

## Exact addition and simultaneous peaks

Once $x,y,x+y$ represent the coefficients of $a,b,c$, the determinant $m=ay-bx$ satisfies

$$
 m\equiv -bA(a)\pmod a,\qquad m\equiv aA(b)\pmod b,\qquad
 m\equiv aA(c)\pmod c.
$$

The third congruence uses $a(x+y)=cx+m$. Pairwise coprimality gives one residue $r$ modulo $N$. Every positive $m$ in this class occurs. Every such determinant has $\gcd(m,N)=G(N)$, so the coarse divisibility $M\mid m$ survives.

For a representative $h$ of a site $n$ put $g=\gcd(n,h)$. At $p\mid n$ the output reaches the peak precisely when $p\nmid h/g$. A shift $h\mapsto h+nj$ can forbid at most one residue of $j$ modulo $p$, since $h/g$ and $n/g$ are coprime. Only one of the three sites can involve $p$. Curvy's [shift sieve](../Curvy/Companions/ShiftSieve.lean) therefore supplies a single $1\le j\le 9^{\omega(N)}$ for all sites. The shift sends $(x,y)$ to $(x+aj,y+bj)$ and preserves both $ay-bx$ and exact addition. The bound uses the existing two-residue sieve and makes no optimality claim.

## Why the gap can be linear

Take $a=1,b=n,c=n+1$. Write $f(n)=A(n)/n$ and $g=y/n-x$. Every compatible pair satisfies

$$
 \frac{g}{n+1}=\frac{y}{n}-\frac{x+y}{n+1}
  \equiv f(n)-f(n+1)\pmod 1.
$$

For **every** integer $L\ge1$, more than $L$ positive integers $n<9216L$ satisfy

$$
 |g|>\frac{n+1}{1000}
 \quad\text{for every compatible pair.}
$$

At each such $n$ a positive companion attaining all required peaks exists with gap at most $n+1$. The lower bound even allows the peak requirements to be dropped. Since $D\le n(n+1)$, no constant times $D^{1/4}$ can control these gaps uniformly. This rules out a subpower bound in this model. The earlier minimum $c/D$ concerns a larger set of companions.

### Proof of the count

1. Complete additivity of $f$ gives $F(K)=\sum_{n=1}^K f(n)=f(K!)$. The factorial bound $v_p(K!)\le K/(p-1)$ gives $F(K)\le49K/60$. The primes 2, 3 and 5 contribute at most $1/2+1/6+1/20$ to the average. For $p\ge7$, sum the majorant $1/(2(p-2))-1/(2p)$ over odd integers to get at most $1/10$.
2. Let $J(K)$ count jumps of distance greater than $1/1000$ modulo one with left endpoint below $K$. The artificial endpoint 0 has $f(0)=f(1)=0$. For $u=2i+1$, compare $f(u)$ with the three odd values centered at $3u$ and the nine centered at $9u$. In the absence of jumps in the two blocks, these values lie within $1/125$ modulo one of $f(u)+1/3$ and $f(u)+2/3$. The sum of $f(u)$ and any one value from each block is at least $39/40$, including wraparound.
3. Let $S(K)$ sum $f$ over the first $K$ odd numbers. Counting each failed block against a jump gives
   $$9S(K)+3S(3K)+S(9K)+9[J(6K)+J(18K)]\ge351K/40.$$
   The blocks in each of the two scales are disjoint. A jump can be charged at both scales.
4. Put $T(K)=9F(K)+3F(3K)+F(9K)$. From $S(K)=F(2K)-F(K)-K/2$ we obtain
   $$T(2K)-T(K)\ge891K/40-18J(18K).$$
   Apply this at $K=L,2L,\ldots,512L$ and use $0\le T(K)\le441K/20$. The result is $180J(9216L)\ge(891\cdot1023/40-441\cdot1024/20)L>180L$. The constants were chosen for a short rational proof.

## What the trace detects

Use Curvy's [joint determinant](joint-determinant.md) with quotient depth $v_p(N)$ instead of $v_p(N)-1$ at each $p\mid N$. The first cohomology has order $N$. The ordinary power traces are unchanged. Write $R(u,v)$ for the product of the local mixed coefficient extractions. It equals $N$ for $u\equiv v\bmod N$ and zero otherwise.

For an oriented pair with $ay=bx+m$, the test $R(ay,bx+r)$ detects exact compatibility. For positive $m$, $R(m,r)\ne0$ also detects whether **some** representative attains all required local peaks. It does not certify peak attainment for a specified pair. The old trace is the average

$$
  \frac1D\sum_{j=0}^{D-1}R(m,Mj)
   =\begin{cases}M & M\mid m,\\0 & M\nmid m.\end{cases}
$$

Thus the assigned arithmetic mark matters. Whether another global construction can control multiplicities without imposing this linear obstruction remains open.

## Lean map and reproduction

All names below are under `Curvy.JetContent`.

| Module | Key declarations |
| --- | --- |
| [Content](../Curvy/Jet/Content.lean) | `coherent_power`, `unit_defect`, `content_eq`, `companion_product`, `correction_dvd` |
| [Integer](../Curvy/Jet/Integer.lean) | `log_residue`, `matches_iff`, `total_gcd` |
| [Balanced](../Curvy/Jet/Balanced.lean) | `column_ball`, `witt_ball`, `shared_iff` |
| [Spectrum](../Curvy/Jet/Spectrum.lean) | `determinant`, `one_class`, `least_residue`, `determinant_gcd` |
| [Sharp](../Curvy/Jet/Sharp.lean) | `common_shift`, `attained_peak`, `sharp_spectrum` |
| [Mean](../Curvy/Jet/Mean.lean) | `mean_bound`, `odd_split`, `scale_difference` |
| [Oscillation](../Curvy/Jet/Oscillation.lean) | `three_phases`, `many_jumps`, `jump` |
| [Gap](../Curvy/Jet/Gap.lean) | `upper`, `gap_mod_one`, `many_linear_gaps`, `linear_gap`, `no_quarter_power` |
| [Trace](../Curvy/Jet/Trace.lean) | `ordinary_trace`, `full_vanish`, `read_compatible`, `detects_sharp`, `average_reuse` |

```sh
lake build Curvy.Jet.Trace
lake env lean scripts/audit_jet.lean
python3 scripts/check_jet.py
```

The [independent control](../scripts/check_jet.py) compares local congruences and peak valuations separately. It constructs representatives by two Chinese remainder calculations, counts raw return coincidences, checks the averaging law and measures jumps using rational arithmetic. The [report](../scripts/audit_jet.lean) exposes the principal types and prints the axiom dependencies of all 73 public theorems.
