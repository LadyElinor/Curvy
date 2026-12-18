# Research integration checkpoint

Date: 2026-12-17 (Indianapolis). Parent: `4aba617a1eb1edf9b8b292d946b1db41ae6e55b4` (draft PR #2). New dedicated branch: `research/prime-gas-spectral-integration`. [Plan](research-integration-plan.md).

- G0: Baseline source inventory checked through connector. Drafts #1 and #2 open, not merged. Lean 4.36.0 and pinned Mathlib inspected; existing PacketPrimeTrace already proves forward sum and prime-power injectivity. No full build or replay of the new branch in this run.
- G1: [Prime-gas note](prime-gas-dirichlet.md) and [exact finite control](../scripts/check_prime_gas.py). Local Python run: 288 exact cases, 11,168 coefficient cells, 1,048 prime-power weight checks with exact mass tail bounds. Optimized Python refused. Finite coefficient identity tested independently, not a Lean or analytic convergence proof; no infinite numerical/spectral claim.
- G2–G7: pending.

**Next concrete action:** find a build-capable environment with the pinned dependencies; run G0 release gate and record exact commit/toolchain. Implement Lean G1 coefficient identity: for a single prime and finite repetitions, prove the formal exponential recurrence with rational weights, or use the pinned Mathlib formal power series identity. Compare with PacketPrimeTrace.laplaceTerm via the log derivative weight. Do not use a fake proof or claim full suite success unavailable. If build blocked, independently develop and check G2 finite rational gluing controls, and record blocker before advancing.

**Evidence statuses:** verified finite computation, established analytic identity (written derivation/source), open formal bridge, open global geometric realization. All prior verification receipts retain their own pinned scope.
