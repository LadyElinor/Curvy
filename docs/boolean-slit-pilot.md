# Direct Boolean slit calibration pilot (2026-12-31)

Parent PR #7 exact head `e20d2b12068a0388ae86f38409a9a9b189a18a95`. Both Boolean tables explicitly checked for mass/momentum and inverse permutations; every geometry checks reflected streaming is a bijection of active slots, and the closed wall checks every link stays on its side. External source/bath refresh is deliberately nonconservative; no global conservation assertion applies to the driven experiment.

Nominal wavelength 8; paired opposite signs use identical random draws and half-differenced harmonic density. Eight seed pairs per model/grid in free and open geometries, two closed pairs per model/grid. The scalar reference uses separate leapfrog derivative forcing with the same geometric mask and blocked links; the forcing, damping and absolute amplitude scales differ. Free calibration uses two upstream positions. Screen SNR is descriptive, not a significance test; cross-power subtracts estimated complex mean variance and may be negative. Raw paired contrasts and scalar coefficients retained. Normalized shape error is exploratory and noise-biased.

| h | model | screen SNR | calibration SNR (min) | apparent wavelength | shape error | positive cross-power bins /11 |
|---|---|---:|---:|---:|---:|---:|
| 1 | original | 1.207 | 2.189 | 9.168 | 1.003 | 8 |
| 1 | extended | 1.283 | 6.320 | 6.764 | 0.558 | 6 |
| 0.5 | original | 1.183 | 6.291 | 8.581 | 1.003 | 6 |
| 0.5 | extended | 1.465 | 11.888 | 7.669 | 0.470 | 5 |

All closed-wall paired downstream coefficients are exactly zero, as are scalar closed-screen coefficients. This is a structural/common-random-number check, not a bound on unpaired detector noise. No validated microscopic matched-wavelength diffraction result: two-station phase estimates, finite seed count, source relaxation, transient and noisy profile normalization limit inference. Next: more independent seeds, preregister calibration tolerance and coherent SNR, more upstream stations and time windows, then single-slit and phase-randomized controls. No Lean claims, clean full build or kernel replay in this run. Reproduce `node scripts/check_boolean_slit_pilot.js > /tmp/boolean-slit-pilot.json`; raw paired data in `docs/boolean-slit-pilot-results.json`.
