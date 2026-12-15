# Exact sums and primitive companions

A prime circle contributes $\log p$ once to the support of a positive integer. Counting repeated traversals contributes $v_p(n)\log p$. For coprime positive $a+b=c$, let

$$
D=\operatorname{rad}(abc),\qquad M=abc/D.
$$

Then $\log M$ measures the difference between these costs. How much freedom remains if a second additive triple must preserve all prime powers beyond the first copy of each prime?

The [exact-order calculation](prime-orders.md) separates two parts of $M$.
If $P$ selects primes $p\ge5$ with $v_p(abc)=3$, then $P^2\mid M$.
Every occurrence beyond the fourth also contributes to the logarithm of
$M$. A [sieve](../Curvy/PrimeOrders/Obstruction.lean) produces primitive sums
with $P=1$ and arbitrarily large $\log M$. This explains the role of the
3-full hypothesis in the proposed comparison.

The [isolated test on X](local-x.md) now prices the orders at $c$
directly from the local fibre. In the conditional height comparison,
the fifth occurrence has an extra contribution alongside the cost for
every occurrence beyond four. The identity $\log c=\log(c/D)+\log D$
places both terms beside the minimum companion gap. The required upper
bound for the sum of local tests remains open.

## Exact addition and height

[ThreeSites.lean](../Curvy/Companions/ThreeSites.lean) puts the three sites at $x=\log a,y=\log b,z=\log c$ at infinity. For $z\ge\max(x,y)$ the condition $e^{-|x-z|}+e^{-|y-z|}=1$ is exactly addition. At $p$ the sites are $v_p(n)\log p$ for $n=a,b,c$. Coprimality leaves at most one nonzero site.

Summing half the perimeter at every place gives $T=2\log c+\log\max(a,b)$. Thus

$$
\log c-\frac{\log 2}{3}\le T/3\le\log c.
$$

The theorem `wire_iff_power` equates a uniform linear bound on $T/3$ in terms of $\log D$ with the corresponding power bound on $c$. Two controls illustrate why the hypotheses matter.

- `near_failure` uses $(1,n^m,(n+1)^m)$ to violate every fixed linear logarithmic budget at arbitrarily small positive relative defect.
- `unit_of_balance` gives $c\le D$ when $abc\le D^2$. This includes every triple in which all prime multiplicities are at most two.

## The determinant measures the gap

Now use $x,y$ for positive integer coordinates of a second sum. [Reuse.lean](../Curvy/Companions/Reuse.lean) requires

$$
a\mid Dx,\quad b\mid Dy,\quad c\mid D(x+y),\quad m=ay-bx>0.
$$

The divisibilities impose minimum valuations. Extra factors are allowed. By `determinant_iff` these conditions on the prime powers amount to $M\mid m$. Every positive multiple occurs, with a unique representative in $1\le x\le a$. Consequently

$$
\min\left(\frac yb-\frac xa\right)=\frac{M}{ab}=\frac cD.
$$

[Normalization.lean](../Curvy/Companions/Normalization.lean) shows why the denominator matters. For $a=2^n,b=3^n,c=a+b$ with $n\ge1$, one has $D\le6c$ and $c\le2b$. Therefore $M/D=abc/D^2\ge2^n/72$. This unbounded ratio is compatible with the abc formulation, which asks for $M/(ab)\le C_\varepsilon D^\varepsilon$.

## Primitive representatives and distinct directions

For $4+5=9$ we have $D=30,M=6$. The first four representatives at determinant six are $(2,4),(6,9),(10,14),(14,19)$. Only the fourth is primitive. All four give the same gap $3/10$.

[Primitive.lean](../Curvy/Companions/Primitive.lean) uses an integer basis of determinant one to write
$\gcd(x+ja,y+jb)=\gcd(s+j,m)$ for a positive integer $s$. With $k=\omega(m)$ distinct primes, [Sieve.lean](../Curvy/Companions/Sieve.lean) counts coprime integers in a block of length $4^k$. Inclusion-exclusion over the $2^k$ squarefree divisors has error strictly below $2^k$ and main term at least $2^k$. So each block supplies a primitive representative, even when $m=1$.

At $m=M$ put $L=4^{\omega(M)}$. [Directions.lean](../Curvy/Companions/Directions.lean) finds a primitive minimizer in every block

$$
iaL<X_i\le(i+1)aL,\qquad aY_i-bX_i=M,\qquad i=0,1,2,\ldots
$$

For $i<j$, $a(X_jY_i-X_iY_j)=M(X_j-X_i)>0$. The vectors are pairwise nonparallel. All lie on one affine line. This result imposes no compatibility between different base triples. The [four-sum study](companion-gluing.md) adds a shared assignment across both parenthesizations of a three-term sum.

For each $\varepsilon>0$, splitting small and large primes gives $L\le K_\varepsilon D^\varepsilon$ uniformly. Thus $X_i/a$ is bounded by $(i+1)K_\varepsilon D^\varepsilon$. Since $Y_i/b=X_i/a+c/D$, the theorem `family_iff` proves the equivalence

$$
c\le C_\varepsilon D^{1+\varepsilon}
\quad\Longleftrightarrow\quad
\text{a family exists with }Y_i/b\le(i+1)B_\varepsilon D^\varepsilon\text{ for all }i.
$$

Each side quantifies over all triples with a uniform constant at the same fixed exponent. The reverse implication uses just $i=0$. The missing estimate is an independent upper bound on $c/D$.

## What the Steinberg symbol detects

[Symbols.lean](../Curvy/Companions/Symbols.lean) connects the construction to the [rational Steinberg relations](arithmetic-relations.md). The normalized original sum and every minimizing determinant give

$$
\{a/c,b/c\}=0,\qquad \{bx/(ay),M/(ay)\}=0
\quad\text{in }K_2^M(\mathbb Q).
$$

Both pairs sum to one. This particular symbol vanishes for all minimizing directions, regardless of the size of their gap. The statement concerns these two evaluations only. No spectral or cohomological realization of the companion lattice is assumed.

## Verification

Run `python3 scripts/verify.py` from the repository root after the [usual setup](../README.md#reproduce). The [topic audit](../scripts/audit_companions.lean) lists the main theorems. The [integer controls](../scripts/check_companions.py) check all 152,096 primitive triples with $a\le b$ and $c\le1000$. They test three successive blocks at $M$, representatives at $2M,3M$, and rejection at $M-1$ when positive. Of the original strip representatives at $M$, 50,656 required a shift. The largest first successful shift was eight. These counts are regression tests independent of the proofs.
