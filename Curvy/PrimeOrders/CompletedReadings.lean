module

public import Curvy.PrimeOrders.ColumnImage
public import Curvy.PrimeOrders.Readings

/-! # Two readings with completed coordinates

The second output is taken on the kernel of its own first reading.
The two pivot choices may be independent.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {s : ℂ_[p]} {r : ℝ} {a b : Column p}

def output (s : ℂ_[p]) (c : Column p) : Layer p := c.1 + inl s * c.2

theorem first_eq (s : ℂ_[p]) (a : Column p) :
    (output s a).fst = a.1.fst + s*a.2.fst := rfl

theorem second_eq (s : ℂ_[p]) (b : Column p) :
    (output s b).snd = b.1.snd + s*b.2.snd := by
  rw [output,snd_add,DualNumber.snd_mul,fst_inl,snd_inl,zero_mul,add_zero]

def radius (s : ℂ_[p]) (r : ℝ) := max r (‖s‖/r)
def peak (s : ℂ_[p]) (r : ℝ) := max ((radius s r)^2) ‖D s‖

theorem radius_pos (s : ℂ_[p]) (hr : 0 < r) : 0 < radius s r :=
  hr.trans_le (le_max_left _ _)

theorem sign_error (x : ℂ_[p]) : ‖D (-x) + D x‖ ≤ ‖x‖ := by
  have h : ‖D (-1 : ℂ_[p])‖ ≤ 1 := by
    have e := sum_error (x:=(-1:ℂ_[p])) (y:=1) (by simp) (by simp)
    simpa only [neg_add_cancel,D_zero,D_one,add_zero,zero_sub,norm_neg] using e
  have e := product_error (-1) x
  rw [neg_one_mul,norm_neg] at e
  have he : ‖D (-1) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  convert plus e he using 2
  ring

theorem scaled_second (s : ℂ_[p]) (ha : Allowed r a) :
    ‖s*a.2.fst‖ ≤ radius s r := by
  rw [norm_mul,radius,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left ha.2.1 (norm_nonneg _)).trans (le_max_right _ _)

theorem first_le (s : ℂ_[p]) (ha : Allowed r a) :
    ‖(output s a).fst‖ ≤ radius s r :=
  plus (ha.1.1.trans (le_max_left _ _)) (scaled_second s ha)

theorem kernel_residual (hb : Allowed r b) (hk : (output s b).fst = 0) :
    ‖(output s b).snd - b.2.fst * D s‖ ≤ radius s r := by
  have e₁ := hb.1.2.trans (show r ≤ radius s r from le_max_left _ _)
  have e₂ : ‖s*(b.2.snd+D b.2.fst)‖ ≤ radius s r := by
    rw [norm_mul,radius,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hb.2.2 (norm_nonneg _)).trans (le_max_right _ _)
  have e₃ := (product_error s b.2.fst).trans (scaled_second s hb)
  have e₄ := (sign_error (s*b.2.fst)).trans (scaled_second s hb)
  rw [first_eq] at hk
  rw [eq_neg_of_add_eq_zero_left hk] at e₁
  rw [second_eq]
  convert plus (plus e₁ e₂) (plus e₃ (show ‖-(D (-(s*b.2.fst)) + D (s*b.2.fst))‖ ≤ _
    by rw [norm_neg]; exact e₄)) using 2
  ring

theorem kernel_budget (hr : 0 < r) (hb : Allowed r b) (hk : (output s b).fst = 0) :
    radius s r * ‖b.2.fst‖ ≤ 1 := by
  rw [radius,max_mul_of_nonneg _ _ (norm_nonneg _),div_mul_eq_mul_div]
  rw [first_eq] at hk
  apply max_le
  · exact (mul_le_mul_of_nonneg_left hb.2.1 hr.le).trans (mul_inv_cancel₀ hr.ne').le
  · rw [div_le_iff₀ hr,one_mul,← norm_mul,eq_neg_of_add_eq_zero_right hk,norm_neg]
    exact hb.1.1

theorem peak_bound (hr : 0 < r) (ha : Allowed r a) (hb : Allowed r b)
    (hk : (output s b).fst = 0) :
    ‖(output s a).fst‖ * ‖(output s b).snd‖ ≤ peak s r := by
  have hM := (radius_pos s hr).le
  have h₂ : ‖(output s b).snd‖ ≤ max (radius s r) (‖b.2.fst‖*‖D s‖) := by
    rw [← norm_mul]
    exact (perturb ((kernel_residual hb hk).trans (le_max_left _ _))).mpr (le_max_right _ _)
  refine (mul_le_mul (first_le s ha) h₂ (norm_nonneg _) hM).trans ?_
  rw [mul_max_of_nonneg _ _ hM,← mul_assoc,← sq]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (kernel_budget hr hb hk))

/-- Norm products for the relaxed single-slot ranges. -/
def products (s : ℂ_[p]) (r : ℝ) : Set ℝ :=
  {q | ∃ a b : Column p, Allowed r a ∧ Allowed r b ∧ (output s b).fst = 0 ∧
      ‖(output s a).fst‖ * ‖(output s b).snd‖ = q}

def pivots (s : ℂ_[p]) (T : Layer p) : Set ℝ :=
  {q | ∃ w v : Input p, (output s (column T v)).fst = 0 ∧
      ‖(output s (column T w)).fst‖ * ‖(output s (column T v)).snd‖ = q}

theorem pivot_range {T : Layer p} (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (s : ℂ_[p]) :
    pivots s T = products s ‖T.fst‖ := by
  ext x
  constructor
  · rintro ⟨w,v,hk,rfl⟩
    exact ⟨_,_,(column_image hT hn _).mp ⟨w,rfl⟩,(column_image hT hn _).mp ⟨v,rfl⟩,hk,rfl⟩
  · rintro ⟨a,b,ha,hb,hk,rfl⟩
    obtain ⟨w,rfl⟩ := (column_image hT hn _).mpr ha
    obtain ⟨v,rfl⟩ := (column_image hT hn _).mpr hb
    exact ⟨w,v,hk,rfl⟩

end Curvy.PrimeOrders.LocalX.Periods
end
