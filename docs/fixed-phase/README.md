# Phase control with both apertures open

The extended Boolean gas shows a phase-dependent center minimum with an unchanged wall. The center difference between 0° and 180° is 0.005884 squared density units, with a descriptive 95% interval of 0.004174–0.007858. The scalar reference shares the central minimum. Its side peaks are weaker. This is a classical driven-response experiment at one resolution.

![Center response and two screen profiles](response.png)

## Experimental design

This follows [the paired slit ensembles](../slit-ensemble.md) at commit 09898f8df11a7527d2c577386c7e792514674379. We selected h=0.5 because the previous coarse detector failed its signal criterion. Both apertures at x=16, y=±5 remain open. Every condition uses the identical streaming map, bath and eleven screen bins at x=32. The drive now uses localized upstream strips centered at (12,±5), with profile exp(−(dx/1.1)²−(dy/2.5)⁴) truncated at |dx|<3 and |dy|<4. No source touches the wall. The pilot's nominal wavelength 8 fixes the frequency via c=1/√2. The earlier free-space wavelength measurement used another source and is not a new calibration of these strips.

The upper source follows cos(ωt) and the lower cos(ωt+φ). Keep both refresh probabilities fixed even when only one source is modulated. Measure paired opposite drive signs with common random draws, half-difference the harmonic density, and retain complex coefficients over the last six of twelve nominal periods. Use 64 seed blocks, shared across conditions, and the extended Boolean collision at half filling. The scalar leapfrog control uses the same mask and source envelopes with derivative forcing, its own damping implementation and time step h/2. Its amplitude units differ.

Two additional source controls draw a uniform lower phase per seed, or change its sign randomly once per period at cosine zeros starting a quarter period into the trial. The latter drive is continuous and its derivative is piecewise defined. It introduces additional frequencies. Each schedule is repeated with a second particle seed and identical scalar forcing. Total 896 opposite-sign pairs (1,792 Boolean evolutions). The 13 complex channels per record include two upstream stations at x=14. Their measured phases mix both fields. For example at commanded 90° the gas stations differ by about 64° and the scalar stations by 33°. The horizontal axis reports commanded phase.

## Results

Normalize each model by its own coherent center power at 0°. Coherent power uses the real cross product of complex responses averaged over distinct seed pairs, equivalent to squared mean minus estimated variance of the mean. The small negative estimate at 180° reflects finite noise correction. Its unnormalized interval spans zero (−0.000134 to +0.000210).

| Lower offset | Boolean center | Scalar center |
|---:|---:|---:|
| 0° | 1.000 | 1.000 |
| 45° | .802 | .855 |
| 90° | .472 | .496 |
| 135° | .109 | .143 |
| 180° | −.002 | .000 |
| 225° | .162 | .141 |
| 270° | .411 | .486 |
| 315° | .686 | .843 |

Across eight settings, normalized root mean square differences are .066 at the center and .145 across all 88 screen values. For the complex mean field, the relative residual against the upper-only response plus exp(−iφ) times the lower-only response is .291 in the gas and .0117 in the scalar control. Finite sampling, transients, differing dynamics and source coupling limit this comparison. The residual alone cannot establish nonlinearity. The scalar 0° sum and 180° difference hold to numerical precision. Screen SNR across fixed phases ranges from 5.49 to 6.13 for the gas. A screen can have strong side peaks and a central null.

| Random lower drive | Coherent gas | Coherent scalar | Schedule-conditioned gas | Schedule-conditioned scalar |
|---|---:|---:|---:|---:|
| Uniform phase per run | .148 | .220 | .413 | .460 |
| Random sign by period | .221 | .254 | .293 | .284 |

Coherent power averages across schedules before squaring. Both random-control gas contrasts against the upper-only coherent baseline (.215 normalized) have intervals spanning zero. For schedule-conditioned harmonic power, take the real cross product between independent particle repeats of the same schedule and then average schedules. The scalar counterpart averages squared harmonic magnitude. Gas estimates in original units are .002426 [.001250,.003592] and .001720 [.000668,.002804]. Phase averaging can hide a transmitted response. Neither readout measures total broadband energy.

Intervals are exploratory 4,000-draw percentile resamples over seed blocks. For coherent power use products between distinct original blocks with bootstrap multiplicities and renormalize. Preserve pairing across phases. For conditional power resample paired schedules. The same deterministic scalar trace is broadcast over blocks for fixed inputs, so its degenerate intervals carry no uncertainty information. Model and grid errors are outside these intervals. No continuum or quantum-measurement inference follows. A repeat on a finer grid with separate free-space calibration and symmetry checks would test the side-peak discrepancy.

## Reproduce

From the repo root with Node 24, Python and NumPy 2.3.5, use the [summary](results.json) or regenerate the paired measurements. Eight numbered gzip shards hold the primary runs and r-prefixed shards hold independent repeats. The deterministic scalar reference is stored once per fixed condition and per schedule for randomized conditions.

```sh
for i in 0 1 2 3 4 5 6 7; do
  node scripts/check_fixed_phase.js "$i" > "/tmp/$i.json"
  node scripts/check_fixed_phase.js "$i" repeat > "/tmp/r$i.json"
done
python3 scripts/analyze_fixed_phase.py /tmp/[0-7].json /tmp/r[0-7].json
python3 scripts/analyze_fixed_phase.py docs/fixed-phase/*.gz
python3 scripts/test_fixed_phase.py
python3 scripts/plot_fixed_phase.py
```

The plot uses Matplotlib. Five tests cover scalar superposition, missing data, cross-power algebra, randomized schedules and synthetic cancellation. The shared kernel reproduced the previous pilot byte for byte. No Lean source changed or full project build was run.
