module

public import Curvy.PrimeOrders.DualLift

/-! # Exact ranges for both scaled coordinates

At a fixed scale t the column consists of t times the first Witt input
and the inverse of t times the second. The two membership tests are
necessary and sufficient even for nonalgebraic coordinates.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} {r : ℝ}
  {T u : Layer p}

theorem plus (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (PadicComplex.isNonarchimedean p _ _).trans (max_le hx hy)

theorem perturb (h : ‖x-y‖ ≤ r) : ‖x‖ ≤ r ↔ ‖y‖ ≤ r := by
  constructor
  · intro hx
    rw [norm_sub_rev] at h
    simpa using plus h hx
  · intro hy
    simpa using plus h hy

@[simp] theorem D_zero (p : ℕ) [Fact p.Prime] : D (0 : ℂ_[p]) = 0 := zero_mul _

theorem product_error (x y : ℂ_[p]) :
    ‖D (x*y) - (x*D y + D x*y)‖ ≤ ‖x*y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [show D (x*y) - (x*D y + D x*y) = x*y*(ℓ (x*y) - (ℓ x + ℓ y))
      by unfold D; ring,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (log_product hx hy)

theorem bdd_mul (hT : Fits ‖T.fst‖ T) (hu : ‖u.fst‖ ≤ r) :
    ‖(T*u).snd + D (T*u).fst - T.fst*(u.snd+D u.fst)‖ ≤ ‖T.fst‖*r := by
  have h := plus ((product_error T.fst u.fst).trans
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _) :
      ‖T.fst*u.fst‖ ≤ ‖T.fst‖*r))
    (show ‖(T.snd+D T.fst)*u.fst‖ ≤ ‖T.fst‖*r by
      rw [norm_mul];exact mul_le_mul hT.2 hu (norm_nonneg _) (norm_nonneg _))
  rw [fst_mul,DualNumber.snd_mul]
  convert h using 2
  ring

theorem scale_iff (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (r : ℝ) (u : Layer p) :
    Fits (‖T.fst‖*r) (T*u) ↔ Fits r u := by
  have ht := norm_pos_iff.mpr hn
  have he : ‖(T*u).fst‖ ≤ ‖T.fst‖*r ↔ ‖u.fst‖ ≤ r := by
    rw [fst_mul,norm_mul,mul_le_mul_iff_right₀ ht]
  unfold Fits
  rw [he]
  exact and_congr_right fun hu => (perturb (bdd_mul hT hu)).trans (by
    rw [norm_mul,mul_le_mul_iff_right₀ ht])

theorem bracket_fit (x : O p) :
    Fits ‖(read p (bracket x)).fst‖ (read p (bracket x)) := by
  rw [read_bracket]
  exact ⟨le_rfl,by rw [coord_snd,coord_fst,neg_add_cancel,norm_zero];exact norm_nonneg _⟩

theorem scale_pow (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (k : ℕ) :
    Fits ‖(T^k).fst‖ (T^k) := by
  induction k with
  | zero => simp [Fits]
  | succ n ih =>
    rw [pow_succ',fst_mul,norm_mul]
    exact (scale_iff hT hn _ _).mpr ih

theorem scale_inv (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) :
    Fits ‖(T⁻¹).fst‖ T⁻¹ := by
  rw [← scale_iff hT hn,TrivSqZeroExt.mul_inv_cancel hn,fst_inv,norm_inv,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn)]
  simp [Fits]

theorem scaled_image (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (u : Layer p) :
    (∃ w : W p, T * read p w = u) ↔ Fits ‖T.fst‖ u := by
  have e (v : Layer p) : Fits ‖T.fst‖ (T*v) ↔ ∃ w : W p, read p w = v := by
    simpa only [mul_one,integral_image] using scale_iff hT hn 1 v
  constructor
  · rintro ⟨w,rfl⟩
    exact (e _).mpr ⟨_,rfl⟩
  · intro hu
    have hv : T * (T⁻¹ * u) = u := by
      rw [← mul_assoc,TrivSqZeroExt.mul_inv_cancel hn,one_mul]
    obtain ⟨w,hw⟩ := (e (T⁻¹*u)).mp (by rwa [hv])
    exact ⟨w,by rw [hw,hv]⟩

abbrev Input (p : ℕ) [Fact p.Prime] := W p × W p
abbrev Column (p : ℕ) [Fact p.Prime] := Layer p × Layer p

def column (T : Layer p) (w : Input p) : Column p := (T*read p w.1,T⁻¹*read p w.2)

def Allowed (r : ℝ) (c : Column p) := Fits r c.1 ∧ Fits r⁻¹ c.2

theorem column_image (hT : Fits ‖T.fst‖ T) (hn : T.fst ≠ 0) (c : Column p) :
    (∃ w, column T w = c) ↔ Allowed ‖T.fst‖ c := by
  have he := scaled_image (scale_inv hT hn) (by rw [fst_inv]; exact inv_ne_zero hn) c.2
  rw [fst_inv,norm_inv] at he
  rw [Allowed,← scaled_image hT hn,← he]
  exact ⟨fun ⟨w,hw⟩ => ⟨⟨w.1,congrArg Prod.fst hw⟩,⟨w.2,congrArg Prod.snd hw⟩⟩,
    fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨(a,b),Prod.ext ha hb⟩⟩

end Curvy.PrimeOrders.LocalX.Periods
end
