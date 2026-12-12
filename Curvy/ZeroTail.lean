module

public import Curvy.StripDecay
public import Curvy.ZeroMultiplicity

/-! # Absolute zero sums under a quadratic counting bound -/

@[expose] public section
namespace Curvy.ZeroTail

open Complex Filter SpectralTransform
open scoped ContDiff
noncomputable section

def Zero := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}

def height (z : Zero) := |z.val.im|
def order (z : Zero) : ℝ := analyticOrderNatAt riemannZeta z.val

theorem order_pos (z : Zero) : 0 < order z := by
  have hn : z.val ≠ 1 := fun h => by simpa [h] using z.property.2.2
  unfold order
  exact Nat.cast_pos.mpr (ENat.toNat_pos
    ((analyticOn_riemannZeta z.val hn).analyticOrderAt_ne_zero.mpr z.property.1)
    (zeta_analyticOrderAt_ne_top hn))

theorem below_finite (T : ℝ) : {z : Zero | height z ≤ T}.Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (0 : ℝ) 1) (Set.Icc (-T) T)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  apply ((hK.inter_riemannZetaZeros_finite).preimage
    (f := fun z : Zero => z.val) Subtype.val_injective.injOn).subset
  intro z hz
  exact ⟨Complex.mem_reProdIm.mpr ⟨⟨z.property.2.1.le, z.property.2.2.le⟩, abs_le.mp hz⟩,
    mem_riemannZetaZeros.mpr z.property.1⟩

def below (T : ℝ) := (below_finite T).toFinset

@[simp] theorem mem_below {z : Zero} {T : ℝ} : z ∈ below T ↔ height z ≤ T :=
  (below_finite T).mem_toFinset

def QuadraticCount (A : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∑ z ∈ below T, order z ≤ A * T ^ 2

def argument (z : Zero) : ℂ := (z.val - 1 / 2) / I

def term (g : ℝ → ℂ) (z : Zero) := (order z : ℂ) * angular g (argument z)

theorem coordinates (z : Zero) :
    (argument z).re = z.val.im ∧ |(argument z).im| ≤ 1 := by
  have h := z.property.2
  simp [argument, div_eq_mul_inv, inv_I, abs_le]
  constructor <;> linarith

variable {g : ℝ → ℂ} {A C : ℝ}

def Decay (g : ℝ → ℂ) (C : ℝ) : Prop :=
  ∀ w : ℂ, |w.im| ≤ 1 → ‖w‖ ^ 3 * ‖angular g w‖ ≤ C

theorem shell_from {L : ℝ} (ha : ∀ T : ℝ, L ≤ T → ∑ z ∈ below T, order z ≤ A * T ^ 2) (hc : 0 ≤ C) (hd : Decay g C)
    {R : ℝ} (hr : 1 ≤ R) (hl : L ≤ R) (s : Finset Zero)
    (hs : ∀ z ∈ s, R < height z ∧ height z ≤ 2 * R) :
    ∑ z ∈ s, ‖term g z‖ ≤ 4 * A * C / R := by
  have hp : 0 < R := by linarith
  have hsub : s ⊆ below (2 * R) := fun z hz => mem_below.mpr (hs z hz).2
  calc
    _ ≤ ∑ z ∈ s, order z * (C / R ^ 3) := by
      apply Finset.sum_le_sum
      intro z hz
      have ho : 0 ≤ order z := by unfold order; positivity
      rw [term, norm_mul, norm_real, Real.norm_of_nonneg ho]
      apply mul_le_mul_of_nonneg_left _ ho
      apply (le_div_iff₀ (by positivity : 0 < R ^ 3)).mpr
      rw [mul_comm]
      have he : R ≤ ‖argument z‖ := (hs z hz).1.le.trans (by
        rw [height, ← (coordinates z).1]; exact abs_re_le_norm _)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le he 3)
        (norm_nonneg _)).trans (hd _ (coordinates z).2)
    _ = (∑ z ∈ s, order z) * (C / R ^ 3) := (Finset.sum_mul ..).symm
    _ ≤ A * (2 * R) ^ 2 * (C / R ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intros; unfold order; positivity)).trans (ha _ (by linarith))
    _ = _ := by field_simp; ring

theorem shell (ha : QuadraticCount A) (hc : 0 ≤ C) (hd : Decay g C)
    {R : ℝ} (hr : 1 ≤ R) (s : Finset Zero)
    (hs : ∀ z ∈ s, R < height z ∧ height z ≤ 2 * R) :
    ∑ z ∈ s, ‖term g z‖ ≤ 4 * A * C / R :=
  shell_from ha hc hd hr hr s hs

theorem finite_tail_from {L : ℝ} (ha : ∀ T : ℝ, L ≤ T → ∑ z ∈ below T, order z ≤ A * T ^ 2)
    (ha0 : 0 ≤ A) (hc : 0 ≤ C) (hd : Decay g C)
    {R : ℝ} (hr : 1 ≤ R) (hl : L ≤ R) (s : Finset Zero) (hs : ∀ z ∈ s, R < height z) :
    ∑ z ∈ s, ‖term g z‖ ≤ 8 * A * C / R := by
  have hp : 0 < R := by linarith
  obtain ⟨B, hb⟩ := (s.finite_toSet.image height).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have hmax : ∀ z ∈ s, height z ≤ 2 ^ n * R := by
    intro z hz
    exact (hb (Set.mem_image_of_mem _ hz)).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) hr))
  clear hb hn
  induction n generalizing s R with
  | zero =>
    have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
      (hs z hz).not_ge (by simpa using hmax z hz)
    rw [h, Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z => height z ≤ 2 * R)]
    have h1 := shell_from ha hc hd hr hl (s.filter fun z => height z ≤ 2 * R) (by
      intro z hz
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hz
      exact ⟨hs z h, h'⟩)
    have h2 := ih (R := 2 * R) (by linarith) (by linarith) (s.filter fun z => ¬height z ≤ 2 * R)
      (by intro z hz; exact lt_of_not_ge (Finset.mem_filter.mp hz).2)
      (by linarith) (by
        intro z hz
        rw [← mul_assoc, ← pow_succ]
        exact hmax z (Finset.mem_filter.mp hz).1)
    exact (add_le_add h1 h2).trans_eq (by field_simp; ring)

theorem finite_tail (ha : QuadraticCount A) (ha0 : 0 ≤ A) (hc : 0 ≤ C) (hd : Decay g C)
    {R : ℝ} (hr : 1 ≤ R) (s : Finset Zero) (hs : ∀ z ∈ s, R < height z) :
    ∑ z ∈ s, ‖term g z‖ ≤ 8 * A * C / R :=
  finite_tail_from ha ha0 hc hd hr hr s hs

theorem absolute (ha : QuadraticCount A) (ha0 : 0 ≤ A) (hc : 0 ≤ C) (hd : Decay g C) :
    Summable (fun z => ‖term g z‖) := by
  classical
  apply summable_of_sum_le (c := (∑ z ∈ below 1, ‖term g z‖) + 8 * A * C / 1)
    (fun _ => norm_nonneg _)
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z => height z ≤ 1)]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_below.mpr (Finset.mem_filter.mp hz).2) (fun _ _ _ => norm_nonneg _)
  · exact finite_tail ha ha0 hc hd le_rfl _ fun z hz => lt_of_not_ge (Finset.mem_filter.mp hz).2

theorem truncation (ha : QuadraticCount A) (ha0 : 0 ≤ A) (hc : 0 ≤ C) (hd : Decay g C)
    {R : ℝ} (hr : 1 ≤ R) :
    ‖(∑' z, term g z) - ∑ z ∈ below R, term g z‖ ≤ 8 * A * C / R := by
  classical
  have h := (absolute ha ha0 hc hd).of_norm.hasSum
  apply le_of_tendsto ((h.sub_const (∑ z ∈ below R, term g z)).norm)
  filter_upwards [eventually_ge_atTop (below R)] with s hs
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (finite_tail ha ha0 hc hd hr _ fun z hz =>
    lt_of_not_ge fun h => (Finset.mem_sdiff.mp hz).2 (mem_below.mpr h))

/-- For smooth compact time tests only a counting estimate remains as input. -/
theorem zero_sum (ha : QuadraticCount A) (ha0 : 0 ≤ A)
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    Summable (fun z => ‖term g z‖) ∧
    Tendsto (fun R => ∑ z ∈ below R, term g z) atTop (nhds (∑' z, term g z)) ∧
    ∀ R : ℝ, 1 ≤ R →
      ‖(∑' z, term g z) - ∑ z ∈ below R, term g z‖ ≤ 8 * A * StripDecay.constant g 3 / R := by
  let C := StripDecay.constant g 3
  have hc := StripDecay.constant_nonneg g 3
  have hd := StripDecay.strip_decay hg hs 3
  have h := absolute ha ha0 hc (show Decay g C from hd)
  refine ⟨h, ?_, fun _ hr => truncation ha ha0 hc hd hr⟩
  apply h.of_norm.hasSum.comp
  apply tendsto_atTop.2
  intro s
  obtain ⟨B, hb⟩ := (s.finite_toSet.image height).bddAbove
  filter_upwards [eventually_ge_atTop B] with R hR
  exact fun z hz => mem_below.mpr ((hb (Set.mem_image_of_mem _ hz)).trans hR)

end
end Curvy.ZeroTail
