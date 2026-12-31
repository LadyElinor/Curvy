# Direct Boolean slit ensembles, December 31, 2026

The extended collision produces a detectable driven screen response at h=0.5.
At h=1 the screen fails the signal-to-noise criterion. The smaller grid spacing
also gives a positive exploratory central excess. A fixed-wall phase experiment
is needed to distinguish coherent enhancement from changes to the boundary.

## Protocol

This follows [PR #13's pilot](boolean-slit-pilot.md) at bf54942a97c60c3f0bea46e5b44b108a5e0f8d3e.
The original pilot's output was byte-identical before and after extracting
its shared kernel (Node 24.24.0). Keep the pilot geometry, source, bath,
paired opposite-sign drive and eleven detector bins. Use the extended
six-channel Boolean table only. Evolve 12 nominal periods and demodulate
the last six. The step counts round up at both endpoints. Use separate
seed ranges for free, double, upper, lower and closed configurations.
Each sign pair shares all random draws. Use 64 pairs per configuration
except eight closed checks per grid, giving 528 pairs or 1,056 evolutions.
The records contain the paired complex half-differences and seeds, with
scalar coefficients from the same blocked-link geometry in separate units.

The numerical thresholds in the JS design were set before the runs.
Fit an unwrapped phase line through x=12,13,14,15,16 in **free space**,
averaging over |y|≤4. Require a positive slope in every bootstrap fit,
a 95% percentile interval wholly within 8 ±10%, and minimum station SNR ≥5.
These are local apparent wavelengths. Systematic errors from reflection,
finite station width and drive coupling are outside bootstrap uncertainty.

For each aperture configuration require screen SNR ≥3 and sign-flip p ≤.01.
SNR is the norm of the complex mean divided by the norm of the binwise
complex standard errors. Randomize each pair's whole screen by phase 0 or π
and compare the norm of the resampled mean with the observed norm, using
the plus-one correction. The null assumes independent sign-symmetric pair
vectors. This is a detector-level randomization check. It does not scramble
the physical relative phase of the two apertures. All resampling uses
2,000 draws, NumPy 2.3.5. The tests are descriptive and unadjusted.
Only interpret the exploratory screen comparison if all four checks pass.

| h | apparent wavelength (95% interval) | scalar wavelength | minimum station SNR | double SNR | upper SNR | lower SNR |
|---|---|---|---|---|---|---|
| 1 | 8.113 (7.944–8.284) | 7.911 | 21.50 | 1.48 | 1.63 | 1.66 |
| 0.5 | 8.112 (8.053–8.175) | 8.037 | 53.07 | 5.70 | 3.99 | 4.30 |

Both grids satisfy the engineering wavelength tolerance. The finer interval
excludes exactly 8. Both scalar and paired Boolean closed checks gave zero
downstream response, a check of isolation under common random draws.
All three fine-grid phase-null p values equal the Monte Carlo floor 1/2001.
The coarse values are 6/2001, 2/2001 and 1/2001 respectively. The coarse
SNR failures preclude a two-resolution convergence claim.

## Exploratory central contrast

After inspecting detector SNR, we compared the central bin (x=32, |y|≤1)
of the two-aperture screen with the sum of the separate one-aperture powers.
Power is squared complex ensemble mean minus estimated mean variance.
The fine-grid difference is +0.002983 density-squared units (95% bootstrap
interval +0.001086 to +0.004690, resampling seed pairs independently by
geometry). The scalar difference is also positive in its own units.
The coarse interval spans zero. This exploratory comparison changes the
wall operator, so it cannot establish a pure interference cross term.
The next control should hold both openings fixed and switch the relative
source phase, with a physical randomized-phase run. A larger independent
confirmation should measure finer grids and longer windows. No Lean proofs,
continuum-limit claims or quantum measurement interpretation are added.

## Reproduce

From the repository root, run the following commands. The compressed
[coarse](slit-coarse.json.gz) and [fine](slit-fine.json.gz) measurements
can also be passed directly to the analyzer. See [results](slit-ensemble-results.json).

```sh
node scripts/check_boolean_slit_ensemble.js 1 > /tmp/coarse.json
node scripts/check_boolean_slit_ensemble.js 0.5 > /tmp/fine.json
python3 scripts/analyze_boolean_slit_ensemble.py /tmp/coarse.json /tmp/fine.json
python3 scripts/test_boolean_slit_ensemble.py docs/slit-fine.json.gz
```

The unit controls exercise wrapped phase recovery, reverse phase rejection,
closed-wall leakage rejection and cancellation of balanced signs.
