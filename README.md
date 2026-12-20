# Curvy

A prime circle of length `log p` gives the right factor in the Euler product for
the Riemann zeta function. Counting the angular frequencies of independent prime
circles gives a different result. For every positive height `T`, infinitely
many distinct first frequencies below `T` are absent from the actual zeta-zero
heights in the critical strip.

## Lean theorems

All declarations are in the `Curvy` namespace in [Curvy.lean](Curvy.lean).

| Declaration | What Lean checks |
| --- | --- |
| `orbit_euler_product` | For `Re(s) > 1`, the product of the factors `(1 − exp(−s log p))⁻¹`, one per prime, converges to mathlib’s `riemannZeta s`. |
| `firstFrequenciesBelow_infinite` | The set of distinct real numbers `2π / log p` in `(0,T)` is infinite for every `T > 0`. |
| `zetaHeightsUpTo_finite` | Actual zeros in the open critical strip have finitely many distinct imaginary parts in `(0,T]`. The proof uses compactness of the enclosing rectangle. |
| `independent_circles_mismatch` | Infinitely many first frequencies in `(0,T)` remain after removing all those zeta-zero heights. |
| `harmonic_le_iff`, `finiteModeCount_le` | On a fixed finite set of circles, counting positive integer harmonics through height `T ≥ 0` gives at most `(T / (2π)) · Σ log p` modes, counted per circle. |
| `finite_circles_below_smooth` | Every fixed nonnegative multiple of this finite mode count is eventually smaller than the smooth Riemann–von Mangoldt term `u(log u − 1) + 7/8`, where `u = T/(2π)`. |

The model takes `2πk / log p` as the frequency of harmonic `k` on a unit-speed
circle. The proofs concern this explicit formula. The zeta-height comparison
uses distinct ordinates and allows zeros anywhere in the open critical strip.
The finite-circle comparison uses the smooth expression as a benchmark. The
asymptotic for actual zeta zeros counted with multiplicity, the spectrum of a
differential operator, and the genus of a proposed arithmetic curve lie outside
the formalization.

## Reproduce

Use [elan](https://lean-lang.org/install/) with the checked-in toolchain and
Lake manifest. From the repository root, fetch the precompiled dependencies
and build the proofs.

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.NumberTheory.EulerProduct.DirichletLSeries Mathlib.NumberTheory.LSeries.ZetaZeros
lake build
```

The [Euler product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
and [compact finiteness of zeta zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/ZetaZeros.lean)
come from the pinned version of mathlib.

## Separate arithmetic tensor geometry research

See [research checkpoint](research/bsd/AUDIT.md) for the pinned December 2026
BSD and tensor geometry source audit. The independent finite controls are in
`research/bsd/controls.py` and the standalone Lean module
`Curvy/ArithmeticTensorControls.lean`; they assume neither BSD nor RH. This
branch preserves the independent prime-circle obstruction and does not promote
the upstream BSD result before proof replay.

```sh
python -m unittest discover -s tests -v
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake build Curvy.ArithmeticTensorControls Curvy
```
