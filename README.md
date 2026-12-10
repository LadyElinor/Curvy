# Curvy

A prime circle of length `log p` gives the right factor in the Euler product for
the Riemann zeta function. Counting the angular frequencies of independent prime
circles gives a different result. For every positive height `T`, infinitely
many distinct first frequencies below `T` are absent from the actual zeta-zero
heights in the critical strip.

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
This is the spectral calculation outside Lean; the last table row verifies the resulting coefficient obstruction.
The single loop at 2 cannot give the target weights at both L and 2L.
The prime-side arithmetic identities are independent of the choice of graph.

## Reproduce

Use [elan](https://lean-lang.org/install/) with the checked-in toolchain and
Lake manifest. From the repository root, fetch the precompiled dependencies
and build the proofs.

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.NumberTheory.EulerProduct.DirichletLSeries Mathlib.NumberTheory.LSeries.ZetaZeros Mathlib.NumberTheory.Chebyshev Mathlib.Data.Nat.Prime.Int
lake build
```

With Lean 4.36.0 the prefix command `lake env leanchecker Curvy` exited with
signal 11 on the expanded project. All three compiled modules replayed
successfully in separate processes. To repeat the same checks, run:

```sh
lake env leanchecker Curvy.ArithmeticWindows
lake env leanchecker Curvy.Scattering
printf '%s\n' 'import LeanChecker' '#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy' | lake env lean --stdin
```

The [Euler product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
and [compact finiteness of zeta zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/ZetaZeros.lean)
come from the pinned version of mathlib.
