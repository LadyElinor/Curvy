# Which residue traces detect additive compatibility?

For an exact coprime sum $a+b=c$, write $N=abc$, $D=\operatorname{rad}(N)$ and $M=N/D$.
At each prime dividing $N$, use the valuation $v_p(N)$ for the residue depth. Take the tensor product of the finite return matrices. This gives three different measurements.

| Measurement | Value |
| --- | --- |
| Squared trace of the tensor return raised to power $m\ge1$ | $D^{-m}$ |
| Trace of the return times its transpose | $M$ |
| Trace pairing of the returns marked by $bx$ and $ay$, with $ay\ge bx$ | $M$ if $M\mid ay-bx$, zero otherwise |

The last test is exactly [companion reuse](companions.md). The distinction is **when we pair the two directions**. Taking the determinants separately loses the relative positions of the marks. When $M>1$, even the values of both determinant functions at every complex parameter cannot reconstruct the third row for arbitrary marks.

The original model specifies the full valuations of $N$ as input depths. The [quotient construction](resolution.md) now recovers those depths from the supplied $N$, with a stopping test using successive quotient sizes. It supplies no bound on $M/(ab)=c/D$.

## A local complex from a return

Let $p$ be prime and $d\ge0$. Write $A=\mathbb Z/p^{d+1}\mathbb Z$ and let $K$ be the kernel of $i\mapsto pi$ on $A$. The two-term [additive complex](../Curvy/ReturnClasses/Complex.lean) in degrees zero and one is

$$
 A\times K \xrightarrow{\ \delta\ } A\times A,\qquad
 \delta(t,k)=(t,t+k).
$$

The differential records common translation and a change killed by one forward return. Multiplication by $p$ is a cochain map. The differential is injective, and reduction of $v-u$ modulo $p^d$ identifies its cokernel with $\mathbb Z/p^d\mathbb Z$. Thus $H^0=0$ and $|H^1|=p^d$. Two marks give the zero class precisely when their images under one return coincide.

Every additive homomorphism $H^1\to\mathbb C$ vanishes. Instead we take functions on the points of $H^1$. Let $T$ be the [existing normalized transfer](../Curvy/ResidueTransfer.lean) at depth $d+1$. Mark its input by $u$ to get

$$
 T_u(i,j)=p^{-1/2}\,\mathbf 1_{\{p(i+u)=j\}},\qquad T=T_0.
$$

Each affine map $i\mapsto p(i+u)$ has a unique fixed point. Translation by that point conjugates $T_u$ to $T$. Consequently every positive power has trace $p^{-m/2}$, independent of $u$ and $d$. The [mixed trace](../Curvy/ReturnClasses/Pairing.lean) compares the matrices in a common basis.

$$
 \operatorname{tr}(T_u T_v^{\mathsf T})=
 \begin{cases}
 p^d & u\equiv v\pmod{p^d},\\
 0 & \text{otherwise}.
 \end{cases}
$$

For each of the $p^{d+1}$ input rows there is one nonzero entry. The two entries land in the same column for every row or for none. A matching row contributes $1/p$. At $d=0$ all marks agree and the pairing is always one.

The [projection calculation](../Curvy/ReturnClasses/Projection.lean) identifies $G=TT^{\mathsf T}$ with averaging over each fiber of $A\to H^1$ in the difference coordinate. Each fiber has $p$ points. The functions fixed by this symmetric idempotent are exactly the lifts of functions on $H^1$. Forward return on them agrees with the original transfer one level down. However,

$$
 GT=T,\qquad TG\ne T.
$$

Thus one cannot simply use $G$ as an operator commuting with forward return. The inclusion of observables and the dual map have different directions.

## A finite family and an exact sum

[Family.lean](../Curvy/ReturnClasses/Family.lean) takes the product of the additive complexes and the tensor product of the matrices on functions. Its degree-one quotient splits as the product of the local quotients. One mixed trace on the tensor space equals the product of local pairings. It returns the order of the quotient exactly when the joint class vanishes, and zero in every other case.

[Arithmetic.lean](../Curvy/ReturnClasses/Arithmetic.lean) uses one coordinate for each prime dividing $N$, with raw depth $d_p+1=v_p(N)$. The order of the quotient is

$$
 \prod_{p\mid N}p^{d_p}=M.
$$

For $ay=bx+m$, the marks $bx,ay$ give a zero class precisely when $M\mid m$. The earlier determinant theorem uses exact addition and coprimality to turn that divisibility into all three conditions

$$
 a\mid Dx,\qquad b\mid Dy,\qquad c\mid D(x+y).
$$

The logarithm of the self-pairing is the difference between full and primitive support cost. Dividing the self-pairing by $ab$ gives the minimum oriented companion gap. Whenever $M>1$, the theorem **blind** constructs two positive pairs in $0<x\le a$ with determinants $M$ and $1$. They have identical separate trace sequences at all positive powers. Only the first passes the mixed test.

For example, $1+8=9$ gives $D=6$ and $M=12$. The pairs $(1,20)$ and $(1,9)$ give marks $(8,20)$ and $(8,9)$. The first pair agrees modulo both four and three. Its trace is twelve. The second gives zero.

## Four relations on three inputs

Use the [four-sum diagram](companion-gluing.md) with inputs $(a,b,d)$, intermediate sums $c=a+b$ and $e=b+d$, and final sum $f=a+b+d$. Give each incidence of a prime with a relation its own coordinate. The four mark pairs use the **same** $x,y,z$.

| Relation | Marks |
| --- | --- |
| $a+b=c$ | $bx,ay$ |
| $b+d=e$ | $dy,bz$ |
| $c+d=f$ | $d(x+y),cz$ |
| $a+e=f$ | $ex,a(y+z)$ |

[Diagram.lean](../Curvy/ReturnClasses/Diagram.lean) proves that for a realized determinant profile one tensor trace is nonzero exactly when all four reuse tests pass. The nonzero value is the product of the four determinant minima. This product counts incidences. The diagram radical $\Delta$ counts each distinct prime just once. Positive primitive witnesses exist for every admissible input diagram.

Suppose $p^{k+1}$ divides both $c$ and $e$. Removing the first prime layer leaves $p^k\mid x+y$ and $p^k\mid y+z$. Cancelling $y$ in the common class gives $x\equiv z\pmod{p^k}$. No bound on the ratio of the inner multipliers enters the argument.

### When the endpoint labels coincide

[Repeated.lean](../Curvy/ReturnClasses/Repeated.lean) uses $(a,b,d)=(1,p^{k+1}-1,1)$. Equal numerical labels in different positions may receive different coordinates. Positive orientation gives $bx<y<bz$, so $z>x$. Writing $P=p^{k+1}$ gives

$$
 p^k\mid z-x,\qquad z-x\ge p^k,\qquad
 \Delta=\operatorname{rad}((P-1)P^2(P+1))
 \le p(P-1)(P+1)<p^3(z-x)^2.
$$

At $p=2$ this is $z-x>\sqrt{\Delta/8}$. For **each** fixed prime, every $0\le\varepsilon<1/2$ and every $C>0$, some member of the family admits primitive assignments but forces $z-x>C\Delta^\varepsilon$ for every positively oriented assignment with reuse. This is a lower bound on the cost of compatibility across four sums.

For $(1,31,1)$ the witness $(1,47,17)$ has levels $(1,30,31,2)$ and gap $16$, attaining the lower bound. Requiring $x=z$ for the two occurrences of $1$ would instead preclude positive orientation.

### When the endpoint labels differ

The theorem **endpoint_limit** isolates a limit of the argument. When $a\ne d$, every common modulus dividing both intermediate sums can be satisfied at once with $0<z/d-x/a<1$. If $a>d$, take $x=z=1$. If $a<d$, take $x=2a-1$ and $z=2d-1$. Every such modulus divides $a-d$.

This test omits the middle coordinate and the other reuse constraints. It gives no lifting guarantee. For [six distinct labels](six-label-gap.md), the outer sum can force a large gap even though the shared intermediate congruences permit a small one.

[DetectedGaps.lean](../Curvy/ReturnClasses/DetectedGaps.lean) tests all four faces with the product of the extracted mixed coefficients. With the supplied marks, once the quotient sizes stabilize, `gaps_eq` gives equality of the entire accepted gap set with the arithmetic one. A single precision threshold works for every assignment of a fixed diagram. By `Detected.no_uniform`, for any $C>0$ some diagram with distinct labels has a nonempty accepted set consisting entirely of gaps above $C\Delta^{1/4}$ at all sufficiently high precisions.

## Where the exterior construction loses the marks

[Pencils.lean](../Curvy/ReturnClasses/Pencils.lean) inserts the marks into the two [exterior differentials](exterior-complex.md) before forming their determinants.

$$
 P_u(s)=I-p^{1/2-s}T_u,\qquad
 Q_v(s)=I-p^{s-1/2}T_v^{\mathsf T}.
$$

Both separate determinants agree with the original ones. The theorem **exterior** verifies that arbitrary independent marks at all primes leave the section equations unchanged at positive depths. Yet for every complex $s$ the two weights cancel in

$$
 \operatorname{tr}\big((I-P_u(s))(I-Q_v(s))\big)=
 \operatorname{tr}(T_uT_v^{\mathsf T}).
$$

The theorem **mixed_gluing** uses the product of these pairings to test the four relations. For $p^d>1$, **no_recovery** rules out any function of the two separate determinant functions that recovers this pairing for every marking. The pairs $(0,0)$ and $(0,1)$ already distinguish them.

The finite complex therefore detects a compatibility cost using the matrices that supply Curvy's local spectral factors. The existing global trace still uses the separate determinants. A further construction would have to retain the relative marking through the passage to global coefficients and explain why the arithmetic depths and marks are required. The calculations give neither such a coefficient theory nor a new estimate toward abc or RH.

The [joint determinant](joint-determinant.md) retains the relative marking in one coefficient. Its two axes specialize to the separate determinants. [Averaging over lifts](resolution.md#refining-a-mark) recovers the pairing at any coarser level. For a fixed triple the locally extracted product stabilizes under joint refinement of precision and prime support. At depth zero, simultaneously evaluating and multiplying the full factors gives zero in the open strip.

## Sharing a coordinate

The [two-face calculation](shared-label.md) sums a product of mixed scores over a common middle residue. Changing that residue changes both congruences by the same differential. The trace vanishes if the endpoint class in the cokernel is nonzero. Otherwise it counts every lift in one period, including the factor from the kernel. This distinction already matters with only the primes 2 and 3.

The [four-face extension](four-faces.md) groups all incidences at the same prime. It eliminates the middle variable without unit assumptions and distinguishes residue lifts from positive primitive lifts. For every resolved diagram with a repeated prime power in a label, the two axes, exterior sections and all signed coefficients together still lose the distinction between some passing and failing primitive candidates.

## Reproduce

Run the [usual verification suite](../README.md#reproduce). The [topic audit](../scripts/audit_return_classes.lean) lists the main results. The [integer checks](../scripts/check_return_classes.py) compare 1,639 local pairs, 17,604 triple assignments and 14,375 diagram assignments. They also enumerate the full tensor basis for two markings of $(1,3,1)$ and test twenty optimized repeated-label diagrams. These finite checks exercise the implementation independently of the Lean proofs.
