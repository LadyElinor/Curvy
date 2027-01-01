module
public import ModesWaveBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.PairedTiltTrick
public import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.Probability.Langlands.Call

/-! Actual ambient closure, infinite-road obstruction and the information
needed to identify tilted slope laws. No arithmetic category is constructed
by the local theorems. -/

public noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.ArithmeticIntersections
open OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open OAI.Probability.Langlands
open OAI.NumberTheory.Langlands.FundamentalCurve
open MeasureTheory
open scoped BigOperators

namespace CurvyAudit

/-- Coprime places are genuinely distinct: the unit window has positive
degree and is local at that place. -/
theorem place_not_coprime_self {R : Arith} (v : R.Place) : ¬ v.Coprime v := by
  intro h
  have hz := h.isZero (v.isLocal_window 0 1) (v.isLocal_window 0 1)
  have hd := R.deg_eq_zero_of hz
  rw [v.deg_window, width] at hd
  norm_num at hd
  exact v.weight_pos.ne' hd

theorem coprime_places_injective {R : Arith} (v : ℕ → R.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : Function.Injective v := by
  intro i j e
  by_contra hn
  have hc : (v i).Coprime (v j) := h hn
  rw [e] at hc
  exact place_not_coprime_self (v j) hc

/-- A finite set of places cannot supply the input by cycling through
it. This is about the upstream road, not a general no-go for finite geometry. -/
theorem coprime_places_infinite {R : Arith} (v : ℕ → R.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : (Set.range v).Infinite :=
  Set.infinite_range_of_injective (coprime_places_injective v h)

/-- Positive place weights cancel in the normalized local tilt budget. -/
theorem road_weighted_budget {R : Arith} [Full R] (r : TiltTrick.Road R)
    (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, (r.v i).weight * r.rate (c / n) i = c := by
  simp only [r.weight_rate, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel₀ c (by exact_mod_cast hn)

/-- Use the actual tilt closure, not an assumed HaveTiltTrick instance. -/
theorem ambient_from_full_road {R : Arith} [Full R] (v : ℕ → R.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : Ambient R :=
  @HaveTiltTrick.ambient HaveTiltTrick.proved R _ v h

theorem levelWave_after_tilt [HaveTapeTransfer] : HaveLevelWave :=
  @closedLevelWave ‹HaveTapeTransfer› HaveTiltTrick.proved

theorem wave_after_tilt [HaveTapeTransfer] [HaveSC] : HaveWave :=
  @haveWave_of levelWave_after_tilt ‹HaveSC›

section Calls

variable {μ ν κ μ' ν' κ' : Measure ℝ}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
  [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] [IsFiniteMeasure κ']

omit [IsFiniteMeasure κ] [IsFiniteMeasure κ'] in
/-- Quantitative form of the three coordinated approximations in the
paired-tilt argument; masses are in total units, not probability units. -/
theorem joint_call_error
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hμ' : Integrable id μ') (hν' : Integrable id ν')
    {a b d : ℝ}
    (left : ∀ t, |callPayoff μ t - callPayoff μ' t| ≤ a)
    (right : ∀ t, |callPayoff ν t - callPayoff ν' t| ≤ b)
    (joint : ∀ t, |callPayoff κ t - callPayoff κ' t| ≤ d)
    (productLaw : κ' = μ' ∗ ν') (t : ℝ) :
    |callPayoff κ t - callPayoff (μ ∗ ν) t| ≤
      d + ν.real Set.univ * a + μ'.real Set.univ * b := by
  rw [productLaw] at joint
  have h := abs_callPayoff_conv_sub_le hμ hμ' hν hν' left right t
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (callPayoff (μ' ∗ ν') t) _).trans (by linarith [joint t])

/-- Uniformly arbitrarily accurate simultaneous realizations identify the
joint law. Equality at isolated test strikes is not this hypothesis. -/
theorem joint_call_limit
    (hμ : Integrable id μ) (hν : Integrable id ν) (hκ : Integrable id κ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (l r : Measure ℝ),
      IsFiniteMeasure l ∧ IsFiniteMeasure r ∧ Integrable id l ∧ Integrable id r ∧
      l.real Set.univ = μ.real Set.univ ∧
      (∀ t, |callPayoff μ t - callPayoff l t| ≤ ε) ∧
      (∀ t, |callPayoff ν t - callPayoff r t| ≤ ε) ∧
      (∀ t, |callPayoff κ t - callPayoff (l ∗ r) t| ≤ ε)) : κ = μ ∗ ν := by
  apply measure_ext_of_callPayoff hκ (integrable_id_conv hμ hν)
  intro t
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hd
  let C := 1 + ν.real Set.univ + μ.real Set.univ
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := δ / C
  obtain ⟨l,r,fl,fr,hl,hr,hm,ha,hb,hj⟩ := approx ε (div_pos hd hC)
  let := fl
  let := fr
  have e := joint_call_error (κ' := l ∗ r) hμ hν hl hr ha hb hj rfl t
  rw [hm] at e
  have he : C * ε = δ := by dsimp [ε]; field_simp
  linarith [e, he, show C * ε = ε + ν.real Set.univ * ε + μ.real Set.univ * ε by dsimp [C]; ring]

end Calls

/-- Two equally massive, equal-mean laws can evade any bounded set of
strike probes, while disagreeing at a later strike. -/
theorem bounded_strike_blind (a : ℝ) :
    let μ : Measure ℝ := Measure.dirac a + Measure.dirac (a + 2)
    let ν : Measure ℝ := Measure.dirac (a + 1) + Measure.dirac (a + 1)
    μ Set.univ = ν Set.univ ∧
    (∫ x, x ∂μ) = (∫ x, x ∂ν) ∧
    (∀ t ≤ a, callPayoff μ t = callPayoff ν t) ∧
    callPayoff μ (a + 1) ≠ callPayoff ν (a + 1) := by
  dsimp only
  have i (x : ℝ) : Integrable (fun y : ℝ => y) (Measure.dirac x) := integrable_dirac (by finiteness)
  refine ⟨by simp, ?_, ?_⟩
  · rw [integral_add_measure (i _) (i _), integral_add_measure (i _) (i _)]
    simp only [integral_dirac]
    ring
  · simp only [callPayoff_add_measure (i _) (i _), callPayoff_dirac]
    constructor
    · intro t h
      rw [max_eq_left (by linarith : 0 ≤ a-t),
        max_eq_left (by linarith : 0 ≤ a+2-t),
        max_eq_left (by linarith : 0 ≤ a+1-t)]
      ring
    · rw [show a - (a+1) = -1 by ring, show a+2-(a+1) = 1 by ring, sub_self]
      norm_num

end CurvyAudit
