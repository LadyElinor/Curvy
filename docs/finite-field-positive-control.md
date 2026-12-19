# Finite-field positive control: an ordinary elliptic curve over F₅

This is a G4 positive control, not a construction of arithmetic geometry over
`Spec ℤ`. It uses a single curve whose arithmetic is small enough to count
independently of the spectral identities.

## Exact arithmetic and an external identification

Take $E:y^2=x^3+x+1$ over $\mathbb F_5$. Its discriminant is
$-16(4+27)\not\equiv0\pmod 5$; the homogenized cubic has the unique point at
infinity $[0:1:0]$, which is nonsingular. The eight affine pairs give
$N_1=9$, hence Frobenius trace $a=5+1-9=-3$. It is ordinary because
$5\nmid a$, using the ordinary-elliptic-curve criterion (see Silverman,
*The Arithmetic of Elliptic Curves*, Chapter V, Theorem 3.1 and subsequent
corollaries). The criterion and interpretation of the count as Frobenius trace
are external mathematics, not inferred from a finite regression.

For an elliptic curve over $\mathbb F_q$ the Frobenius characteristic polynomial is
$x^2-a x+q$; by the classical point-count theorem
$N_n=q^n+1-(\alpha^n+\beta^n)$, where $\alpha,\beta$ are its roots.
Here the roots are $(-3\pm i\sqrt{11})/2$; they are distinct conjugates
with product 5 and modulus $\sqrt 5$. Thus the two arithmetic numerator
roots in the variable $T=5^{-s}$ are reciprocals of these roots. This
implies simple zeta zeros repeated with imaginary period $2\pi/\log 5$
in the $s$-plane, on $\Re s=1/2$; this is a finite-field example, not RH
for the rational-prime zeta function.

Put $A_n=\alpha^n+\beta^n$. Then $A_0=2,A_1=-3$ and
$A_{n+2}=-3A_{n+1}-5A_n$.

| n | q^n | N_n (direct enumeration) | A_n (recurrence) | B_n (closed points of degree n) |
|---|---:|---:|---:|---:|
| 1 | 5 | 9 | -3 | 9 |
| 2 | 25 | 27 | -1 | 9 |
| 3 | 125 | 108 | 18 | 33 |
| 4 | 625 | 675 | -49 | 162 |
| 5 | 3125 | 3069 | 57 | 612 |

The independent count uses polynomial residue fields of degree $1,\ldots,5$.
Irreducibility of each monic modulus is checked against all monic divisors of
degree at most half its degree. The count enumerates every x and every square
fibre, adds one point at infinity, and independently checks the count by
direct x,y pair enumeration for degrees 1–3 (the two counting algorithms
share field arithmetic). It does not use the trace recurrence as an input.

The rational zeta function, from the external point-count theorem, is
$$
Z_E(T)=\exp\left(\sum_{n\ge1}N_n T^n/n\right)
      ={1+3T+5T^2\over(1-T)(1-5T)}.
$$
The numerator takes values 9 and 9/5 at the distinct denominator roots 1
and 1/5. Thus there are two simple poles, or two vertical periodic lattices
of simple poles in $s$. Numerator and denominator each obey the reciprocal
identity $5T^2 Q(1/(5T))=Q(T)$. Their ratio obeys $Z_E(T)=Z_E(1/(5T))$
away from the poles and zero, the genus-one functional symmetry.
The independently computed coefficients of the exponential through degree 5
are 1, 9, 54, 279, 1404, 7029; multiplication by the denominator recovers the
numerator through the checked truncation. This is a finite coefficient
regression of the exact identity, not a proof of the external point-count theorem.

## Geometric positive control and sign convention

Primary source:
[Deninger, *On the nature of the “explicit formulas” in analytic number theory — a simple example*, arXiv:math/0204194v1](https://arxiv.org/abs/math/0204194v1).
Read §1, formula (2), §3, Theorem 3.1, Corollary 3.2, Proposition 3.3 and
Corollary 3.4. The ordinary elliptic curve has a laminated space with a flow
and leafwise harmonic forms. Smearing the flow by a smooth compactly supported
time test gives trace-class operators in each of degrees 0, 1, 2. The
alternating trace puts the poles in the two even degrees and zeros in the odd
degree. Closed orbits correspond to valuations (closed points) with periods
$\ell=d\log 5$, where d is the residue degree. Corollary 3.4 identifies
the distributional index with the closed-return sum. The Euler characteristic
term at zero is absent for genus one.

The raw positive-time atom at $+k\ell$, k positive, has mass $\ell$;
the negative-time atom at $-k\ell$ has mass $\ell e^{-k\ell}$, both
positive. The backward damping is part of the source's geometric trace.
Grouping all primitive orbits by degree and repetitions gives
$N_n=\sum_{d\mid n}d B_d$, so the raw index masses at times
$\pm n\log 5$ are $N_n\log 5$ and $5^{-n}N_n\log 5$.
Multiplying the test by $e^{-t/2}$ centers both to
$5^{-n/2}N_n\log 5$. Moving the index's orbit terms to the zero side
adds the overall minus sign of Curvy's G3 convention; a negative signed
coefficient is not a negative orbit measure. Tests check the counts, degree
divisibility and both positive and negative-time weights exactly (divide out
log 5; compare signs and rational squares for the centered weights).

## Checked scope and implications for Curvy

`Curvy/FiniteFieldCurve.lean` checks:

- affine count, discriminant arithmetic, base count and trace arithmetic
  (baseCount adds 1 by definition);
- the general two-root power-sum recurrence and its equality with traceRec
  under the stated sum/product hypotheses; predicted counts through degree 5;
- reciprocal numerator/denominator identities over the rationals and
  noncancellation at the pole locations.

`scripts/check_finite_field_curve.py` independently checks the counts,
closed-point inversion and return coefficients, as well as truncated
exponential coefficients and reciprocal symmetry at four rational samples.
The script must refuse optimized Python. Lean does not formalize point counts
over all extensions, the Tate-module point-count theorem, Deninger's flow,
harmonic trace-class assertion, or geometric index theorem here. The source
theorems are established in the finite-field setting. The novel Curvy control
is a concrete arithmetic comparison, not an extension of those theorems.

**Geometric lesson.** A successful model has more than periods or independent
local probabilities: a specific global cohomological space, compatible flow,
trace-class smeared operators in each degree, and a signed index with an
arithmetic orbit identification. The elliptic example has a common Frobenius
and commensurable orbit lengths; rational primes have mutually incommensurable
logarithms. The finite-field construction therefore does not provide a
transfer to Spec ℤ. A Deninger-style number-field model would need independently justified
cohomology, and any spectral candidate needs a justified global trace or
regularization and correct signed weights without assuming the zero set. G5's prime-only finite matrix experiment is a
different, numerical test of one such avenue.

Secondary reference for the ordinary criterion and Frobenius arithmetic:
[Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Chapter V](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).
