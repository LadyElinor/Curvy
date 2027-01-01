module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Global

/-! Use the actual modes and wave closure proofs. Omission invariance is an
additional control on the information available to the spectral construction. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.FundamentalCurve
open OAI.Analysis.Langlands MeasureTheory
open scoped ENNReal Real ContDiff

namespace CurvyAudit

/-- No test of this kernel can distinguish coefficients at omitted primes. -/
theorem kernel_omitted (S : Set Nat.Primes) (a : ℝ)
    {b c : Nat.Primes × ℕ+ → ℂ} (h : ∀ q, q.1 ∉ S → b q = c q) (f : ℝ → ℂ) :
    timeKernel S a b f = timeKernel S a c f := by
  classical
  unfold timeKernel
  congr 1
  apply tsum_congr
  intro q
  by_cases hq : q.1 ∈ S
  · simp [hq]
  · simp [hq, h q hq]

/-- The entire predicate defining the chosen pair is invariant, not merely
its values on a finite test set. -/
theorem pair_omitted (S : Set Nat.Primes) (a : ℝ)
    {b c : Nat.Primes × ℕ+ → ℂ} (h : ∀ q, q.1 ∉ S → b q = c q)
    (M : Measure ℝ) (r : ℝ → ℝ) :
    IsSpectralPair S a b M r ↔ IsSpectralPair S a c M r := by
  have e : RepresentsKernel S a b M r = RepresentsKernel S a c M r := by
    unfold RepresentsKernel
    simp only [kernel_omitted S a h]
  exact ⟨fun hp => { hp with represents := e ▸ hp.represents },
    fun hp => { hp with represents := e.symm ▸ hp.represents }⟩

theorem chosen_pair_omitted (S : Set Nat.Primes) (a : ℝ)
    {b c : Nat.Primes × ℕ+ → ℂ} (h : ∀ q, q.1 ∉ S → b q = c q) :
    spectralPair S a b = spectralPair S a c := by
  unfold spectralPair
  congr 1
  funext v
  exact propext (pair_omitted S a h v.1 v.2)

section

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {E E' : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h h' : Nat.Primes → Measure G}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- The atomic measure and continuous residual cannot recover omitted labels.
Equality of the chosen objects alone does not assert existence of a valid pair. -/
theorem modes_omitted (heq : ∀ p, p ∉ S → h p = h' p) (ρ : UDual G) :
    modeMeasure S h ρ = modeMeasure S h' ρ ∧
      modeResidual S h ρ = modeResidual S h' ρ := by
  have ep := chosen_pair_omitted S (poleCoeff ρ)
    (b := traceCoeff h ρ) (c := traceCoeff h' ρ) (fun q hq => by simp [traceCoeff, heq q.1 hq])
  exact ⟨congrArg Prod.fst ep, congrArg Prod.snd ep⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- Even the mixed energy input cannot distinguish probability laws at
omitted primes, provided the retained laws are fixed. -/
theorem energy_omitted (he : IsSpectralEnergy E S h)
    (heq : ∀ p, p ∉ S → h p = h' p)
    (hp : ∀ p, IsProbabilityMeasure (h' p)) : IsSpectralEnergy E S h' := by
  classical
  have ef (U V : TimeGroup G → ℝ) : rawForward S h U V = rawForward S h' U V := by
    unfold rawForward
    congr 1
    apply tsum_congr
    intro q
    by_cases hq : q.1 ∈ S
    · simp [Set.indicator, hq]
    · simp [heq q.1 hq]
  have ec : rawCross S h = rawCross S h' := by
    funext U V
    simp only [rawCross, ef]
  exact { he with prob := hp, mixed := ec ▸ he.mixed }

theorem spectrum_from_energy (he : IsSpectralEnergy E S h) : IsSpectrum S h := by
  let : ModesTheory.{u} := modesTheory
  exact he.spectrum

/-- Conditional uniqueness: both global energies must satisfy the upstream
mixed, cap and energy laws. Local return data alone are not these hypotheses. -/
theorem energy_unique_on_signals (he : IsSpectralEnergy E S h)
    (he' : IsSpectralEnergy E' S h') (heq : ∀ p, p ∉ S → h p = h' p)
    {f : TimeGroup G → ℝ} (hf : IsSignal f) (hf0 : 0 ≤ f) : E f = E' f := by
  let : ModesTheory.{u} := modesTheory
  rw [he.eq_spectralEnergy hf hf0, he'.eq_spectralEnergy hf hf0]
  congr 1
  exact funext fun ρ => (modes_omitted heq ρ).1

/-- This is only the support-to-zero implication; no converse is asserted. -/
theorem scalar_support_from_energy (he : IsSpectralEnergy E S h) {t : ℝ}
    (ht : t ∈ (spectralMeasure S 1 1).support) :
    riemannZeta (1 / 2 + Complex.I * t) = 0 :=
  (spectrum_from_energy he).scalar.zeros t ht

/-- At a real-type zero mode the normalized mass lower bound is two,
not an integrality statement. -/
theorem real_zero_mass_from_energy (he : IsSpectralEnergy E S h) (ρ : UDual G)
    (hr : HasRealType ρ) (ht : 0 ∈ (modeMeasure S h ρ).support) :
    2 ≤ modeZ S h ρ {0} := by
  have h1 : (2 : ℝ) ≤ (modeZ S h ρ {0}).toReal := by
    rw [modeZ, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have hm := (spectrum_from_energy he).mass_zero ρ hr ht
    change 4 * Real.pi ≤ (ρ.dim : ℝ) * (modeMeasure S h ρ {0}).toReal at hm
    linarith
  simpa using (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le

end

/-- The remaining level-wave inputs are transfer and arithmetic tilt,
not abstract modes and wave theory instances. -/
theorem closedLevelWave [HaveTapeTransfer] [Arith.HaveTiltTrick] : HaveLevelWave :=
  @haveLevelWave_of ‹HaveTapeTransfer› ‹Arith.HaveTiltTrick› modesTheory waveTheory

theorem closedWave [HaveTapeTransfer] [Arith.HaveTiltTrick] [HaveSC] : HaveWave :=
  @haveWave_of closedLevelWave ‹HaveSC›

end CurvyAudit
