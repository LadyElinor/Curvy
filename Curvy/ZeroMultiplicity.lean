module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.ZetaZeros

/-! # Counting zeta zeros with their analytic orders

We count each zero as a point of the open critical strip before projecting to its
ordinate. The lower height endpoint is excluded and the upper endpoint is included.
-/

@[expose] public section

namespace Curvy

/-- Points where a complex function vanishes in the positive-height part of the
open critical strip up to and including height `T`. -/
def zerosInStripUpTo (f : ℂ → ℂ) (T : ℝ) : Set ℂ :=
  {z | f z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T}

theorem zetaZerosInStripUpTo_finite (T : ℝ) : (zerosInStripUpTo riemannZeta T).Finite := by
  have hK : IsCompact (Complex.reProdIm (Set.Icc (0 : ℝ) 1) (Set.Icc 0 T)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset ?_
  rintro z ⟨hz, hlo, hhi, hpos, hT⟩
  exact ⟨Complex.mem_reProdIm.mpr ⟨⟨hlo.le, hhi.le⟩, ⟨hpos.le, hT⟩⟩,
    mem_riemannZetaZeros.mpr hz⟩

/-- The order is finite everywhere off the pole: ζ is analytic on the connected
punctured plane and nonzero at 0. -/
theorem zeta_analyticOrderAt_ne_top {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hzero : analyticOrderAt riemannZeta 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by rw [riemannZeta_zero]; norm_num))
  apply analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (x := 0) (by simp) hz
  simp [hzero]

/-- With the pole excluded, the natural-number order at every counted zero is positive. -/
theorem zeta_zero_order_pos {T : ℝ} {z : ℂ} (hz : z ∈ zerosInStripUpTo riemannZeta T) :
    0 < analyticOrderNatAt riemannZeta z := by
  have hne : z ≠ 1 := fun h ↦ by simpa [h] using hz.2.2.2.1
  exact ENat.toNat_pos
    ((analyticOn_riemannZeta z hne).analyticOrderAt_ne_zero.mpr hz.1)
    (zeta_analyticOrderAt_ne_top hne)

/-- Sum of analytic orders at a specified finite set of points. -/
noncomputable def zeroCountOn (f : ℂ → ℂ) (points : Finset ℂ) : ℕ :=
  ∑ z ∈ points, analyticOrderNatAt f z

/-- Positive-height zeta count with multiplicities, including zeros at `T`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  zeroCountOn riemannZeta (zetaZerosInStripUpTo_finite T).toFinset

@[simp] theorem zetaZeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zetaZeroCount T = 0 := by
  have hempty : (zetaZerosInStripUpTo_finite T).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_, _, _, hpos, hup⟩ := (zetaZerosInStripUpTo_finite T).mem_toFinset.mp hz
    exact (not_lt_of_ge hT) (hpos.trans_le hup)
  simp [zetaZeroCount, zeroCountOn, hempty]

theorem zetaZeroCount_mono : Monotone zetaZeroCount := by
  intro T U hTU
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.trans hTU⟩

/-- Counting the distinct ordinates in the bounded strip is bounded by the
analytic multiplicity count of the same zeros. -/
theorem zetaHeightCard_le_zeroCount (T : ℝ) :
    ((zetaZerosInStripUpTo_finite T).toFinset.image Complex.im).card ≤ zetaZeroCount T := by
  classical
  refine Finset.card_image_le.trans ?_
  calc
    _ = ∑ _z ∈ (zetaZerosInStripUpTo_finite T).toFinset, 1 := by simp
    _ ≤ zetaZeroCount T := Finset.sum_le_sum fun z hz ↦
      zeta_zero_order_pos ((zetaZerosInStripUpTo_finite T).mem_toFinset.mp hz)

/-- A double root and a simple root in the strip are counted at their common
positive upper boundary. Their one distinct ordinate has total multiplicity three. -/
theorem double_simple_same_height {a b : ℂ} (hab : a ≠ b) (him : a.im = b.im)
    (haRe : a.re ∈ Set.Ioo 0 1) (hbRe : b.re ∈ Set.Ioo 0 1) (haIm : 0 < a.im) :
    let f := fun z : ℂ ↦ (z - a) ^ 2 * (z - b)
    let points : Finset ℂ := {a, b}
    zerosInStripUpTo f a.im = (points : Set ℂ) ∧
      (points.image Complex.im).card = 1 ∧ zeroCountOn f points = 3 := by
  classical
  let f := fun z : ℂ ↦ (z - a) ^ 2 * (z - b)
  have hf (z : ℂ) : AnalyticAt ℂ f z :=
    ((analyticAt_id.sub analyticAt_const).pow 2).mul (analyticAt_id.sub analyticAt_const)
  have ha : analyticOrderAt f a = (2 : ℕ) :=
    (hf a).analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ z - b,
      analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr hab, by simp [f, smul_eq_mul]⟩
  have hb : analyticOrderAt f b = (1 : ℕ) :=
    (hf b).analyticOrderAt_eq_natCast.mpr ⟨fun z ↦ (z - a) ^ 2,
      (analyticAt_id.sub analyticAt_const).pow 2, pow_ne_zero _ (sub_ne_zero.mpr hab.symm),
      by simp [f, smul_eq_mul, mul_comm]⟩
  change zerosInStripUpTo f a.im = (({a, b} : Finset ℂ) : Set ℂ) ∧ _ ∧
    zeroCountOn f {a, b} = 3
  refine ⟨?_, by simp [him], ?_⟩
  · ext z
    have hroots : f z = 0 ↔ z = a ∨ z = b := by simp [f, sub_eq_zero]
    change (f z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ a.im) ↔ _
    rw [hroots]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, haRe.1, haRe.2, haIm, le_rfl⟩
    · exact ⟨Or.inr rfl, hbRe.1, hbRe.2, him ▸ haIm, him.ge⟩
  · simp [zeroCountOn, hab, analyticOrderNatAt, ha, hb]

end Curvy
