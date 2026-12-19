# G6 — ERH source-to-Curvy transfer review

Scope: a bounded audit of reusable statements, not a reproduction of the external
ERH proof, not an import of that proof, and not a new RH theorem in Curvy.

## Source and status

Read the public source [openai/math, 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)
at that revision, in particular the `OAI/NumberTheory/ExtendedRiemannHypothesis` interfaces
listed below. Its Lean 4.34.1 and Mathlib d13f23b7 pins differ from Curvy's
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Neither changed here.
The source `Main.riemannHypothesis` asserts Mathlib's RH; `dedekindZeta_criticalLine`
states a pole-removed entire continuation and the strip critical-line conclusion
for every number field. Its other targets concern Hecke and Artin L-functions under
the precise omitted-factor and continuation definitions.

External verification receipts, **not our local replay**:

- [Rubinstein's guide and reports](https://math.uwaterloo.ca/~mrubinst/openai_erh/)
  (guide v1.1 dated 14 December 2026, pp. 1–3; 12 December report of complete Lean
  verification, 1083 files). The guide discusses the Chebyshev divisibility
  model, tensor generalization, scale choices, and competing price bounds;
  it does not give a Curvy integer-extraction theorem.
- [Sutherland's verification](https://math.mit.edu/~drew/erh/index.html)
  (14 December report for the pinned revision: 1081 ERH modules, 2008 combined
  replays, five headline declarations use only standard axioms). Distinguish
  earlier per-module lean4lean verification from the reported version
  incompatibility of lean4lean on the later Lean 4.36 export; other reported
  checkers passed. These reports support externally checked proofs, not a
  successful import into Curvy.
- [Statement bridges](https://math.mit.edu/~drew/bridges/index.html), including
  the reported `oai_iff_fc` bridge: separately review target definitions and
  equivalences rather than equate similar names. No bridge to Curvy's
  geometric realization is given by these checks.

## Transfer matrix

| Source statement / dependency | Curvy relevance and disposition |
|---|---|
| `Primes/Round/Proof.lean` private `log_separation` | **Transferred and independently checked.** `Curvy.PrimeLogSeparation.log_separation`: distinct positive integers a,b at most U have log-time distance at least 1/U. Also checked `unique_near_log`: strict open neighborhoods of radius 1/(2U) around such atoms are disjoint. Applies to any distinct integers, including prime powers, without deciding primality. Source uses the elementary log inequality; the new local proof uses the pinned Mathlib log lemmas. No foreign module imported. This gives an explicit shrinking isolation radius for finite prime-window or spectral tests, not uniform separation on the full infinite support. |
| `Primes/Target.lean` `PrimeTarget`, `Primes/Theorem.lean` `primeTarget`, `Primes/Excess.lean` `Scale.Excess`, `Primes/Scale.lean` `BandExcess` | **Nontransfer at present.** Failure of `CriticalLine` produces a Galois field with Chebotarev; for each prime q it produces fixed h and scale parameters P, with frequent excess at large scales. Each scale has m=b^J=q^u (fixed J≥100000), X=m²b^100, regular fundamental band L and buffered core, regular dilation band H. All s in H satisfy core.weight(s/X) ≥ log q/d + b/m with d the field degree. Curvy's [PrimeWindow criterion](prime-window.md) requires upper bounds for every y in arbitrarily late full windows [Y,Y^1.5], or the stated block deficit condition. The filter frequency, domain, weighting and sign differ. Frequent excess on selected bands is not a uniform bound or a violation in every full Curvy window. In particular it does not substitute for `prime_violations` or establish `Upper`. Need a common test/kernel and a quantified domination with explicit constants before transfer. |
| `Primes/Frob.lean` `mass`, `primeWeight`, `Primes/Dirichlet.lean` | **Nontransfer of weights.** Requires actual field, unramified finite place, and Frobenius; `Scale.Excess` uses the inverse-selected h and mass(h⁻¹,p)(p−1)log p/p². The analytic inputs include positivity, bound log p/p, residue boundary 1/d. G3 shell normalization log p and signed explicit-formula atoms −log p/√(p^k) are different objects. A map would need to preserve arithmetic Frobenius, support, measure/test twist and whole prime-power contribution. Neither the local Haar result nor the towers build that map. |
| `Comparison/CoreTest.lean` `project_eval`, `Available.project`; `Comparison/TagTest.lean` `Good.project_of_mem` | **Interface analogy only.** Evaluation under projection is definitional; availability requires W.comap f ≤ V.center and the label algebra maps, and tag goodness requires every base low to appear under pullback. These are not unconditional overlap-extension theorems. G2's finite nonnegative rational tables glue under a shared marginal and tree hypothesis; a tensor-test transfer needs a concrete morphism respecting centering, low signals and tests. Cyclic failures remain possible for the unrelated marginal problem. |
| `Price/View/Cost.lean` `center`, `Comparison/Gain.lean` `Admissible`, `GainLowerBound`, `Activation/Statement.lean` `ArithmeticBound`, `Comparison/CriticalLine.lean` `critical_line_of_comparison` | **Architecture, not imported inequality.** Costs concern coefficient-one centered views. Admissibility includes low-signal and output-height bounds and all good tag/spectral tests. The constructive bound obtains arbitrarily high per-lane gain eventually in the same scale for any pair of prices, with a fixed size C; the arithmetic side supplies a chosen common pair of prices and eventual cap under excess at fixed parameters g,C. The contradiction intersects the frequent excess with both eventual bounds, taking R greater than the cap. Curvy's [layer-blocks](layer-blocks.md) and integer output/valuation results supply no such admissible tensor views, lanes, common prices, or uniform bounds. In particular a determinant or an exact finite valuation count is not `ArithmeticBound`. A future transfer would need a constructed view embedding and two independently checked price estimates with these quantifiers. |
| `Main.lean` `riemannHypothesis`, `FormalConjectures.lean` | **No external import.** Existing [RH bridge](rh-bridge.md) has an explicit RH premise or sufficient criteria pointing to RH. Under Curvy's pinned Mathlib, `RiemannHypothesis` is a definition, not a locally available proof. Even providing RH would not reverse `rh_of_primes` or prove Curvy's stronger window or geometric estimates. Preserve all those hypotheses and the draft-only status. |

## Checked bounded output

`Curvy/PrimeLogSeparation.lean` is imported by the root; `scripts/audit_prime_log_separation.lean`
covers both declarations. Independent pinned Lean check with warnings as errors,
axiom print and individual LeanChecker replay exited 0; both use only
`propext`, `Classical.choice`, `Quot.sound`. The common-root source check
also exited 0 with the new G5 and G6 compiled modules and unchanged G4 build
outputs. The full candidate gate is tracked separately in the checkpoint.

The next genuinely mathematical question is not an instruction to reenact ERH:
can a log-time cutoff isolation argument be combined with an actual
centred view/test map that preserves both costs and quantifiers? Absent such a
map, the four other source-interface transfers are explicitly closed as
nontransfers for this finite programme. Nothing here changes a global
geometric or RH claim.
