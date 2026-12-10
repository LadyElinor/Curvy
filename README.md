# Curvy

Curvy is a Lean exercise about a simple model of the Riemann zeta Euler product.
Give each prime $p$ a circle of length $\log p$. Its first frequency
$2\pi/\log p$ tends to zero as $p$ grows. There are infinitely many such
frequencies below every positive cutoff, while the set of zeta-zero ordinates
in the same bounded interval is finite. The mismatch follows by removing a
finite set from an infinite one.

The harmonics $2\pi k/\log p$ are the imaginary parts of the poles of the
individual factor $(1-p^{-s})^{-1}$. The classical explicit formula gives
zero ordinates a different role. For $\rho=\beta+i\gamma$ and $u=\log x$,
the zero term in the Chebyshev function contains
$x^\rho=e^{\beta u}e^{i\gamma u}$, so $\gamma$ is an angular frequency in $u$.
[Von Mangoldt’s explicit formula](https://mathworld.wolfram.com/MangoldtSummatoryFunction.html)

The [original exercise](https://github.com/LadyElinor/Curvy/blob/213a7406d61bbf7e7caa22ab3bf8928842b76cf2/Curvy.lean)
covers the Euler product, distinct zero heights and the finite-circle count.
The additional modules test the algebraic consequences of specific trace models.

## Lean theorems

Import [Curvy](Curvy.lean) for all declarations below. Each theorem is in the `Curvy` namespace.

| Declaration | What Lean checks |
| --- | --- |
| `orbit_euler_product` | For `Re(s) > 1`, the product of the factors `(1 − exp(−s log p))⁻¹`, one per prime, converges to mathlib’s `riemannZeta s`. |
| `firstFrequenciesBelow_infinite` | The set of distinct real numbers `2π / log p` in `(0,T)` is infinite for every `T > 0`. |
| `zetaHeightsUpTo_finite` | Actual zeros in the open critical strip have finitely many distinct imaginary parts in `(0,T]`. The proof uses compactness of the enclosing rectangle. |
| `independent_circles_mismatch` | Infinitely many first frequencies in `(0,T)` remain after removing all those zeta-zero heights. |
| `harmonic_le_iff`, `finiteModeCount_le` | On a fixed finite set of circles, counting positive integer harmonics through height `T ≥ 0` gives at most `(T / (2π)) · Σ log p` modes, counted per circle. |
| `finite_circles_below_smooth` | Every fixed nonnegative multiple of this finite mode count is eventually smaller than the smooth Riemann–von Mangoldt term `u(log u − 1) + 7/8`, where `u = T/(2π)`. |
| `exists_harmonic_in_window`, `harmonicFrequencies_infinite_in_window`, `harmonic_window_mismatch` | Every open interval (a,b) with 0 ≤ a < b contains infinitely many distinct positive harmonics absent from the set of zeta heights. |
| `prime_period_multiples_ne` | Distinct prime periods have no common positive integer multiple. |
| [ArithmeticWindows](Curvy/ArithmeticWindows.lean) · `log_lcmUpto_ratio`, `centeredPrimeWeight_two`, `centeredPrimeWeight_four`, `centeredPrimeWeight_six` | Each log increment of lcm(1,…,n) is the von Mangoldt weight at that step. The centered coefficients at 2, 4 and 6 are −√2 log 2, −log 2 and 0. |
| `centeredPrimeWeight_prime_pow`, `centeredPrimeWeight_prime`, `centeredPrimeWeight_prime_sq` | At every positive prime power the centered weight is −2 log p / √(pᵐ). The first two values are −2 log p / √p and −2 log p / p. |
| [LocalDilation](Curvy/LocalDilation.lean) · `shell_factors`, `prime_power_returns`, `prime_weight_eq_dilation` | On the entire p-adic valuation shells represented by pᵐ and p⁻ᵐ the reciprocal fixed-point denominators are 1 and p⁻ᵐ. The centered dilation factor equals 1/√(pᵐ) in both directions. Multiplying by −2 log p recovers the arithmetic coefficient. |
| [PacketAveraging](Curvy/PacketAveraging.lean) · `average_idempotent`, `trace_average`, `trace_complement`, `mean_refines` | The projection onto the common mode of N labels has trace 1. Its complement has trace N−1. Refinement into equal-size fibers preserves the average of every observable from the coarser quotient. |
| [TwoLabelComplex](Curvy/TwoLabelComplex.lean) · `differential_on_modes`, `return_commutes_iff`, `supertrace_pow`, `untwisted_returns`, `reverse_mismatch` | In the two-term complex imposing equality on two labels, the difference line maps isomorphically onto degree one. The supertrace of the m-th return is the common multiplier to power m. The untwisted value is 1. A scalar twist matching the first centered forward weight fails the first backward test. |
| [Scattering](Curvy/Scattering.lean) · `scattering_atom_obstruction` | For a complex return amplitude a with squared norm ≤ 1, 2 Re(a) = −√2 implies 2 Re(a²) ≠ −1. |

The model takes `2πk / log p` as the frequency of harmonic `k` on a unit-speed
circle. The proofs concern this explicit formula. The zeta-height comparison
uses distinct ordinates and allows zeros anywhere in the open critical strip.
The finite-circle comparison uses the smooth expression as a benchmark. The
asymptotic for actual zeta zeros counted with multiplicity, the spectrum of a
differential operator, and the genus of a proposed arithmetic curve lie outside
the formalization.

## A coupled-loop test

Take two directed loops of lengths L = log 2 and M = log 3 with a fixed unitary vertex matrix U.
Write a = U₁₁, b = U₁₂ and c = U₂₁. In the ordinary trace paired against even real tests,
the orbit coefficients at L, 2L and L+M are 2L Re(a), 2L Re(a²) and 2(L+M) Re(bc).
They follow from the linear and quadratic terms of −log det(I − U diag(x,y)).
The determinant expansion is the analytic input. Lean checks the resulting algebraic contradiction. Matching both weights requires |a|² = 3/2, while unitarity gives |a|² ≤ 1.
The prime-side arithmetic identities are independent of the choice of graph.

## A prime orbit and its first repetition

In the adelic local trace, multiplicative Haar measure gives each valuation shell
mass log p. The unitary normalization of dilation and its fixed-point denominator
give the factor √|u|ₚ / |1−u|ₚ. The resulting centered geometric mass is log p / √p
at each of ±log p and log p / p at each of ±2 log p. An even test combines the two
orientations, and the prime terms enter with a minus sign when solving for the zero sum.
The Lean results above verify the calculation on the complete p-adic field and the arithmetic
equality. Connes supplies the analytic trace and its Haar normalization.
[Connes, §V, Theorem 3](https://arxiv.org/pdf/math/9811068#page=22)

Deninger identifies a packet of circles of period log p, and Morishita maps admissible
members onto the adelic prime circle with time reversed. Using Haar probability
on the profinite orbit labels, the measured packet pushes forward to one
circle with its original arclength. At p = 2, reduction modulo 7 gives two
label classes. The ordinary label trace counts both, while averaging retains
one common mode. The intrinsic arithmetic trace still requires a normal
return calculation and control of the other label modes.
[Deninger, Theorem 6.1](https://arxiv.org/pdf/1807.06400#page=39) · [Morishita, Theorem 3.6](https://arxiv.org/html/2508.15971v5#S3)

### The two-label coefficient complex at 2

On the quotient circle, take degree-zero sections (x,y) on the two labels and
degree-one sections on the sign line. The differential is x−y. The label swap
changes the sign of that line, while return at log 2 fixes both labels.
With unit coefficients the common mode contributes log 2 on each of the first
two returns. The difference mode cancels between degrees at each return.
Put L = log 2. Applying the external shift exp(−t/2) gives L/√2 and L/2
at +L and +2L. The same shift gives √2 L and 2L at −L and −2L.
To obtain the symmetric centered weights, the raw backward masses would
have to be L/2 and L/4. The open problem is to derive these masses from
the normal return in a neighborhood of Deninger’s prime packet. The Lean
matrix calculation verifies cancellation in the chosen two-label complex.

## Reproduce

Use [elan](https://lean-lang.org/install/) with the checked-in toolchain and
Lake manifest. From the repository root, fetch the precompiled dependencies
and build the proofs.

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.NumberTheory.EulerProduct.DirichletLSeries Mathlib.NumberTheory.LSeries.ZetaZeros Mathlib.NumberTheory.Chebyshev Mathlib.Data.Nat.Prime.Int Mathlib.NumberTheory.Padics.PadicNumbers Mathlib.LinearAlgebra.Matrix.Trace
lake build
```

With Lean 4.36.0 the prefix command `lake env leanchecker Curvy` exited with
signal 11 on the expanded project. The individual module checks use
separate processes. Run the following from the repository root.

```sh
lake env leanchecker Curvy.ArithmeticWindows
lake env leanchecker Curvy.LocalDilation
lake env leanchecker Curvy.PacketAveraging
lake env leanchecker Curvy.Scattering
lake env leanchecker Curvy.TwoLabelComplex
printf '%s\n' 'import LeanChecker' '#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy' | lake env lean --stdin
```

The [Euler product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
and [compact finiteness of zeta zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/ZetaZeros.lean)
come from the pinned version of mathlib.
