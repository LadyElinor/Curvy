# G5 — bounded finite spectral-triple replication

**Status:** exact finite algebra checked in Lean and rational regressions;
numerical construction and held-out comparisons executed, not certified
spectral enclosures. No convergence theorem or global arithmetic geometry
is proved.

## Source and normalization

Pinned [Connes–Consani–Moscovici, Zeta Spectral Triples,
arXiv:2511.22755v1](https://arxiv.org/html/2511.22755v1), §§2.3, 3–6, 8:
use L=log X=2 log λ, indices −N,…,N, the q kernel (2.9)–(2.10),
Q=W_{0,2}−W_R−ΣW_p with (3.7), (3.10), (3.19) and (4.2)–(4.4).
The finite arithmetic term for k=p^r≤X is log p/√k, subtracted against q.
It agrees with the centered signed convention in [G3](adelic-shell-alignment.md).
The pole and archimedean terms are essential: "prime-only" in the
construction means **all arithmetic input is generated from primes**, not
that those non-prime terms are deleted. The `primes_only` ablation name in
the data means **delete powers r≥2**.

Q has diagonal a and off-diagonal (b_i−b_j)/(i−j); compare 5.2–5.3.
After shifting by the bottom eigenvalue, the matrix T must have a simple
even ground vector ξ with nonzero sum. Normalize Σξ=1 (the paper's δ_N
normalization includes √L). The rank-one corrected D' is D−Dξηᵀ with η
the all-ones vector. Its null direction is divided out and the remaining
form is positive; conjugate by the square-root metric, not by the
Euclidean metric on the original coordinates. Scale by 2π/L. The finite
determinant ratio multiplies 1−exp(−izL), the infinite unperturbed
regularized factor. Equation (5.25) and Theorem 5.10(ii) include a phase:
−2i exp(−izL/2) sin(zL/2) Σ ξ_j/(z−2πj/L). Analytic lattice limits are
checked separately. For |j|>N the unperturbed lattice remains, and its
zeros are not claimed as arithmetic predictions.

## Exact checked pieces

[FiniteSpectralQuotient.lean](../Curvy/FiniteSpectralQuotient.lean) proves
six field-generic identities: symmetry of divided differences,
commutator entry for injective d, correction kills normalized ξ,
T(Dξ)=−b from Tξ=0 and b·ξ=0, weighted correction entry
(TD')ᵢⱼ=Tᵢⱼ dⱼ+bᵢ, and weighted symmetry. These are algebraic
implications with explicit null conditions, not a proof that a
prime-built matrix has a simple even ground state or that its quotient
converges. The pinned Lean check (warnings as errors), [topic
audit](../scripts/audit_finite_spectral_quotient.lean) and individual
LeanChecker replay all exited 0. Standard axioms only.

[check_spectral_triple.py](../scripts/check_spectral_triple.py) uses exact
fractions for 36 synthetic matrices: positive even null vectors,
odd strictly decreasing b and diagonals constructed to kill ξ. The
diagonally rescaled form is a complete-graph Laplacian (zero row sums,
negative off-diagonals), with positive principal minor. This supplies
rank d−1 in these controls. It checks the six identities and 108 exact
quotient determinant evaluations at three rational non-poles. It does
not compute any analytic prime-built matrix or use zeta zeros. Registered
as an additional standard verifier control; normal mode passes, -O refuses.

## Reproducible pre-evaluation protocol

[Experiment script](../scripts/spectral_triple_experiment.py), Python
and optional `mpmath==1.3.0` (no new mandatory dependencies). Predeclared
grid X∈{10,30,100}, N∈{8,16,24}; use full prime powers, no finite-prime
terms, and no higher powers at 30/60 digits with fixed 160/256
Gauss–Legendre nodes. Direct tanh-sinh quadrature of fixed entry pairs
(indices 0, ±1, ±N), separately comparing the pole integral, is an
independent entry check. Stable differences remove endpoint cancellation.
Check matrix symmetry, reflection, commutator, eigenvector residuals,
gap and normalization, raw weighted skew before roundoff symmetrizing,
metric conditioning, positivity of shifted nonzero eigenvalues, spectral
pairing, determinant and removable lattice limits. No uncertain ground
space is forcibly quotient-ed. Compare spectra across precisions.

At 20:17 Indianapolis on 2026-12-18, **before any zero evaluation**,
observed unresolved low-precision full ground-state gaps. Preserve all
54 original rows; add the same nine full settings at 120/180 digits,
384/512 nodes (18 further rows). No grid selection. At 20:22, still
before evaluation, add a post-construction diagnostic: observed absolute
spectral difference must be at most the lower-precision quotient budget
times max(1, its spectral scale). These budgets and observed differences
are diagnostics, not rigorous interval certificates. All 11 two-precision
resolutions meet this extra test. No other case is compared with zeros.

Commands (fresh output paths; script refuses overwriting; runs may have
different wall times and harmless metadata differences):

```sh
python3 -m pip install mpmath==1.3.0
python3 scripts/spectral_triple_experiment.py construct spectra.json
python3 scripts/spectral_triple_experiment.py construct-high spectra-high.json
sha256sum spectra.json spectra-high.json
python3 scripts/spectral_triple_experiment.py evaluate spectra.json evaluation.json
python3 scripts/spectral_triple_experiment.py evaluate spectra-high.json evaluation-high.json
```

The standard-library [receipt-integrity control](../scripts/check_spectral_receipts.py) verifies all four archived hashes, the full 72-row grid, 11 resolved and 25 unresolved comparisons, and consistency of the rounded errors with the frozen positive frequencies. Normal mode passed; -O refused. It does not independently recompute a spectrum.

The recorded initial 30/60 construction preceded the optional high-mode
addition, whose only change to that grid's output metadata was node
counts. Its numerical algorithm is retained. The post-construction
validator was added after both construction runs were launched but before
evaluation; it does not change either frozen spectrum.
Original receipts, compressed losslessly with gzip -n (use gzip -dc):

| Frozen or evaluated receipt | SHA-256 of *uncompressed* JSON |
|---|---|
| [30/60 frozen spectra](spectral-triple-spectra.json.gz) | 098b93f2e9bedbfd4cae627482259272b8c613c80abe9af5b2b0ce36a2198535 |
| [120/180 frozen spectra](spectral-triple-spectra-high.json.gz) | 5ee49e4d7ac1a854e7412accd39ec6fb8347d6b742f735779547df80e16393cd |
| [30/60 evaluation](spectral-triple-evaluation.json) | 4e0db616009af15f9c8fc7820f29c34fb6d1b7d7d954016b704b3530c8b9b9f2 |
| [120/180 evaluation](spectral-triple-evaluation-high.json) | b464ca620961243df7990903e31e5bf1f880270d2eb9f7a262203b3c9b5c398e |

Both frozen hashes were recorded before either evaluation and unchanged
after both. Only evaluate calls mpmath.zetazero, reading the frozen
data rather than reconstructing or modifying the operator. Held-out
targets: first six positive ordinates, ordered, 60 decimal digits.
Construction times (seconds): 49.16, 83.78, 129.013, 225.914, respectively.

## Results — finite numerical diagnostics

Original 30/60 grid: 0/9 full settings met two-precision conditions;
0/9 no-prime settings had usable even ground state (at 60 digits
sum |Σv| ≤1.4e−60 and reflection discrepancy ≥1.13 for unit bottom
vectors). The no-higher-powers variant resolved at both precisions only
at X=100,N=16 and 24; its first-six mean absolute errors were 22.780225
and 22.777435, compared with the unperturbed block lattice 22.076972.
Hence neither resolved ablation case approaches the held-out ordinates.
This is a finite failure/negative control, not a theorem about all
possible ablated models. Unresolved settings have six missing matches;
there is no forced spectral comparison.

High-precision full grid: 9/9 met both precision checks. Quotient rank
2N and 2N real numerical eigenvalues, with N positive values and
reflected negative values; all recorded clusters singleton at the
declared numerical tolerance (not a proof of exact multiplicity).
The bottom gap ranged from 8.11e−68 to 4.60e−19 and the maximum
condition number was 6.17e67. The maximum observed changes in
spectrum between 120/180 digits were 4.43e−51; the largest
lower-precision scale/budget was 2.61e−6. The budgets are deliberately
conservative diagnostics, not certified error bars.

Across all 180-digit full cases, maximum direct-vs-structured entry
difference ≈6.85e−179, pole direct difference ≈1.93e−180, normalized
raw quotient skew ≈3.77e−115, normalized quotient eigensystem residual
≈4.65e−115, normalized weighted-symmetry residual ≈4.59e−180,
normalized null residual ≈3.82e−148, absolute reflection pairing
error ≈2.62e−111, relative scaled determinant error ≈1.05e−151,
scaled lattice-limit discrepancy ≈2.51e−150. Finite sample quadratures
are not interval proofs of the entry formula or conditioning.

| X | N | Mean absolute error first six, full perturbed block | Max error | Unperturbed first-six MAE | First positive tail ordinate |
|---:|---:|---:|---:|---:|---:|
| 10 | 8 | 2.66735 | 12.0333 | 17.3017 | 24.5588 |
| 10 | 16 | 4.77e−14 | 2.86e−13 | 17.3017 | 46.3888 |
| 10 | 24 | 1.30e−22 | 7.78e−22 | 17.3017 | 68.2188 |
| 30 | 8 | 2.24593 | 9.46513 | 20.3866 | 16.6261 |
| 30 | 16 | 1.22e−9 | 7.31e−9 | 20.3866 | 31.4049 |
| 30 | 24 | 4.14e−33 | 2.49e−32 | 20.3866 | 46.1836 |
| 100 | 8 | 3.00005 | 13.4557 | 22.0770 | 12.2794 |
| 100 | 16 | 1.56e−7 | 9.37e−7 | 22.0770 | 23.1944 |
| 100 | 24 | 4.34e−25 | 2.60e−24 | 22.0770 | 34.1094 |

Errors are ordered block-to-target comparisons, rounded for this table;
the tail can interleave with those six values and is **not** a matched
zero or excluded from the actual operator. Some target differences
are below the diagnostic budget or 60-digit target resolution; a
printed zero difference is not equality. No parameters were selected
by these errors. At fixed X, raising N improves the first-six
agreement on this grid. Cross-X monotonicity is not established.

## Boundary and next question

This reproduces an arithmetic-input numerical phenomenon from CCM,
not a new proof of it. The exact algebra helps expose why the metric
must be retained. The tiny gap and tiny sum of the unit ground vector
make the finite quotient exceptionally ill-conditioned; 30/60 digits
are insufficient to resolve a useful numerical block at these
settings. A naive Euclidean diagonalization or an arbitrary choice
of an unresolved bottom vector would produce meaningless results.

The source's §8 leaves the infinite-dimensional ground-state simplicity
and evenness and a sufficiently strong convergence to Xi unresolved.
Finite accuracy, held-out comparisons, exact determinant controls and
reported external ERH proofs do not establish these geometric/analytic
steps. A future, separate programme could try rigorous interval
enclosures of the smallest gap and the normalized vector for one
predeclared setting (X=10,N=8), then a controlled N limit at fixed X.
No indefinite numerical parameter search is needed to close G5.
