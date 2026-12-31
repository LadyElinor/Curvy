# Infinite-height cubic trace under a growth hypothesis

[HeightTrace.lean](../Curvy/Cubic/HeightTrace.lean) builds on
[PR #19](https://github.com/LadyElinor/Curvy/pull/19) at
`03f37b2b54f1594e5da4602056fdccf417f110c9`. It uses the
[completion and finite trace of PR #16](cubic-hecke-completion.md).
All statements below about the cubic trace are **conditional**.

## Inputs and conclusion

Supply a HeckeCompletion C. Its entire function u agrees on Re(s)>1
with the Frobenius product times 229^(s/2) Γℝ(s)² and satisfies
u(1−s)=u(s). Also supply a real R such that

    |u(z)| ≤ exp(|z|²) whenever |z| ≥ R.

This is a global size condition in all directions, including the critical
strip. Classical order one would suffice by the definition of order. Lean
does not construct C or establish this size bound for the arithmetic
function. No zero count, derivative estimate, safe sequence or convergence
of a weighted sum is requested as a further hypothesis.

For any complex smooth compactly supported time test g, put

    f(s) = ∫ exp((s−1/2)t) g(t) dt.

No evenness or reality condition is needed. Write S₊, S₋ for
[heckeRightSignal and heckeLeftSignal](../Curvy/Cubic/HeckeCompletion.lean)
at any level assignment D. They include the conductor, both gamma terms,
the actual ramified line and the reflected sign on the left.
The theorem `infinite_trace_of_exterior_size` proves

    i ∫ S₊(3/2+iy) f(3/2+iy) dy − i ∫ S₋(−1/2+iy) f(−1/2+iy) dy
      = 2πi ∑_ρ m(ρ) f(ρ).

Both integrals range over the real line. The proof establishes absolute
integrability and absolute summability separately. Lean indexes the sum
over ℂ with analytic multiplicity zero off the divisor. The sum includes
any zeros on the two boundaries of the closed strip. It is the limit of
the finite graded traces on the exterior quotient at **all** heights tending
to infinity. Only the contour argument needs selected heights. The same
limit works for every D. The theorem does not interchange the prime series
with integration or assert a trace-class operator on an independent space.

## Estimates proved in Lean

Normalize F(w)=u(w+2)/u(2). The base value is nonzero by the exterior
product. Translation and scalar multiplication preserve the relevant
orders and logarithmic derivatives. Compactness inside the exceptional
disk and the size bound outside give a positive A with
|F(w)| ≤ exp(A T²) on |w|=12T for T≥2. This last envelope is the
structure `Growth`. The constants below depend on A and are not evaluated
numerically for the cubic field.

* Put a=A/log 2. The strip places all translated zeros of height at most
  4T within radius 5T. Jensen at radii 6T and 12T gives N(4T) ≤ a T²,
  counting analytic orders. This upper bound is deliberately coarse.
* Write b=3(4a+1). In each [B,B+1] for B≥3 the finite grid argument
  yields T with distance at least 1/(b T²) from every absolute zero
  ordinate up to 4T. Using absolute ordinates protects both edges.
* Removing the zeros in the translated disk bounds the log derivative
  by 6 A T² plus the sum of multiplicities divided by distances. Thus on
  either horizontal edge it is bounded by e T⁴ with e=6A+ab. Each weighted
  horizontal integral has norm at most 2e C₅(g)/T. On either vertical
  line the distance to every zero is at least 1/2, giving an integrable
  product with the Schwartz test.
* The dyadic shell (T,2T] contributes at most a C₃(g)/T in absolute
  value. Summing the shells bounds the graded trace truncation error by
  2a C₃(g)/T for all T≥2. The constants Cₖ are
  [StripDecay.constant](../Curvy/StripDecay.lean).
* The [disk proof](../Curvy/DiskEstimate.lean) now accepts injective
  locations and prescribed analytic multiplicities. The
  [grid lemma](../Curvy/EdgeEstimate.lean) accepts a general height map.
  Their original zeta statements remain as specializations. The limit
  uses [Contour.boundary_limit](../Curvy/ContourBoundary.lean) and
  Mathlib's AnalyticOnNhd.sum_divisor_le at pinned revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Adversarial control and remaining work

Run `python3 scripts/check_height_trace.py`. The [control](../scripts/check_height_trace.py)
checks 65 exact rational grids, including signed ordinates and examples
where every candidate except the last is occupied. For a separate model
cosh(s−1/2)² it compares vertical quadrature with 128 double zeros and
the Poisson value 4(g(0)−g(−2)−g(2)). Indeed the ordinates π(k+1/2)
give the alternating comb of spacing two, then multiplicity doubles it.
The smooth asymmetric complex bump is supported on [−3,3]. At two
resolutions the maximum discrepancies were about 1.36e−7 and 4.56e−11.
Wrong orientation, lost multiplicity and unjustified even symmetry
fail. A clear height 1e−8 from a zero shows why mere avoidance is weak.
These are floating-point checks on a model, with no cubic zero data.

The [split-prime equivalence](cubic-residue-bridge.md), arithmetic
completion and growth input remain separate. The finite-prime obstruction
from PR #16 leaves infinite-rank constructions open. The next comparison
should test a space specified without u or its zeros, including its
refinement maps and both control geometries. No positivity or RH/GRH
conclusion follows.
