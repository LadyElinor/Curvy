module

public import Curvy.PrimeOrders.FlagBounds

/-! # Two isolated readings on an algebraic column

The input supplies algebraic coordinates and first coefficients within
the stated errors. The second reading is restricted to the kernel of
the first. The two outputs can come from different columns, as required
for independent pivot bounds. No minimum or lift existence is assumed.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Coefficients
open Real Frequencies ThreeSites

variable {p : ℕ} [Fact p.Prime] {d : Coefficients p}
  {x y s : PadicAlgCl p} {r : ℝ}

private theorem add_bound {a b : ℂ_[p]} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a+b‖ ≤ r := (PadicComplex.isNonarchimedean p _ _).trans (max_le ha hb)

private theorem mult_error (d : Coefficients p) (s y : PadicAlgCl p) :
    ‖d.D (s*y) - ((s:ℂ_[p])*d.D y + (y:ℂ_[p])*d.D s)‖ ≤ ‖s*y‖ := by
  by_cases hs : s = 0
  · simp [hs,D]
  by_cases hy : y = 0
  · simp [hy,D]
  have he : d.D (s*y) - ((s:ℂ_[p])*d.D y + (y:ℂ_[p])*d.D s) =
      ((s*y : PadicAlgCl p) : ℂ_[p])*(d.L (s*y)-(d.L s+d.L y)) := by
    simp only [D,PadicComplex.coe_eq,map_mul]
    ring
  rw [he,norm_mul,PadicComplex.norm_extends]
  exact mul_le_of_le_one_right (norm_nonneg _) (d.product _ _ hs hy)

private theorem sign_error (d : Coefficients p) (hp : 5 ≤ p) (x : PadicAlgCl p) :
    ‖d.D (-x) + d.D x‖ ≤ ‖x‖ := by
  have he := d.mult_error (-1) x
  rw [neg_one_mul,norm_neg] at he
  have ha : ‖d.D (-1)‖ ≤ 1 := ((d.unit le_rfl).neg hp le_rfl).coeff
  have hb : ‖(x:ℂ_[p])*d.D (-1)‖ ≤ ‖x‖ := by
    rw [norm_mul,PadicComplex.norm_extends]
    exact mul_le_of_le_one_right (norm_nonneg _) ha
  have h := add_bound he hb
  simp only [PadicComplex.coe_eq,map_neg,map_one] at h
  convert h using 2
  ring

/-- The size of a first-order error in one coordinate. -/
def fits (d : Coefficients p) (x : PadicAlgCl p) (a : ℂ_[p]) (r : ℝ) : Prop :=
  ‖x‖ ≤ r ∧ ‖a + d.D x‖ ≤ r

/-- The term y D(s) survives the kernel condition up to the larger
of the two scaled errors. -/
theorem residual (hp : 5 ≤ p) {a b : ℂ_[p]}
    (hx : d.fits x a r) (hy : d.fits y b r⁻¹) (ker : x+s*y = 0) :
    ‖a+(s:ℂ_[p])*b-(y:ℂ_[p])*d.D s‖ ≤ max r (‖s‖/r) := by
  have h₁ := hx.2.trans (le_max_left r (‖s‖/r))
  have h₂ : ‖(s:ℂ_[p])*(b+d.D y)‖ ≤ max r (‖s‖/r) := by
    rw [norm_mul,PadicComplex.norm_extends,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hy.2 (norm_nonneg _)).trans (le_max_right _ _)
  have ht : ‖s*y‖ ≤ max r (‖s‖/r) := by
    rw [norm_mul,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hy.1 (norm_nonneg _)).trans (le_max_right _ _)
  have h₃ := (d.mult_error s y).trans ht
  have h₄ := (d.sign_error hp (s*y)).trans ht
  have h₅ := add_bound (add_bound h₁ h₂) (add_bound h₃ (show ‖-(d.D (-(s*y))+d.D (s*y))‖ ≤ _
    by rw [norm_neg]; exact h₄))
  rw [eq_neg_of_add_eq_zero_left ker] at h₅
  convert h₅ using 2
  ring

theorem first (s : PadicAlgCl p) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r⁻¹) :
    ‖x+s*y‖ ≤ max r (‖s‖/r) := by
  refine (PadicAlgCl.isNonarchimedean p _ _).trans (max_le_max hx ?_)
  rw [norm_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

/-- Product of the norm of any first output and that of any second
output on the kernel. The bound is independent of the columns. -/
theorem output_product (hp : 5 ≤ p) (hr : 0 < r) {a b : ℂ_[p]} {u v : PadicAlgCl p}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r⁻¹)
    (hx : d.fits x a r) (hy : d.fits y b r⁻¹) (ker : x+s*y = 0) :
    ‖u+s*v‖ * ‖a+(s:ℂ_[p])*b‖ ≤ max ((max r (‖s‖/r))^2) ‖d.D s‖ := by
  let M := max r (‖s‖/r)
  have hM : 0 ≤ M := hr.le.trans (le_max_left _ _)
  have h : M * ‖y‖ ≤ 1 := by
    have hs : ‖s‖*‖y‖ ≤ r := by
      rw [← norm_mul,eq_neg_of_add_eq_zero_right ker,norm_neg]
      exact hx.1
    rw [show M = max r (‖s‖/r) from rfl,max_mul_of_nonneg _ _ (norm_nonneg _)]
    apply max_le
    · exact (mul_le_mul_of_nonneg_left hy.1 hr.le).trans (mul_inv_cancel₀ hr.ne').le
    · rw [div_mul_eq_mul_div]
      exact (div_le_one hr).mpr hs
  have hb : ‖a+(s:ℂ_[p])*b‖ ≤ max M (‖y‖ * ‖d.D s‖) := by
    have he := PadicComplex.isNonarchimedean p
      (a+(s:ℂ_[p])*b-(y:ℂ_[p])*d.D s) ((y:ℂ_[p])*d.D s)
    rw [sub_add_cancel,norm_mul (y:ℂ_[p]),PadicComplex.norm_extends] at he
    exact he.trans (max_le_max (residual hp hx hy ker) le_rfl)
  refine (mul_le_mul (first s hu hv) hb (norm_nonneg _) hM).trans ?_
  rw [mul_max_of_nonneg _ _ hM,← mul_assoc M ‖y‖,← sq]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) h)

/-- Convert the product estimate into the three affine pieces integrated
by the isolated test. The normalization is v(p) = 1. -/
def size (p : ℕ) (z : ℝ) := exp (-z * ThreeSites.L p)

theorem size_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    size p n = distance p n := by
  have h : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [size,ThreeSites.L,neg_mul,exp_neg,exp_nat_mul,exp_log h,distance]

theorem size_min (p : ℕ) (a b : ℝ) :
    size p (min a b) = max (size p a) (size p b) := by
  have h := log_natCast_nonneg p
  rcases le_total a b with he|he
  · rw [min_eq_left he,max_eq_left]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) h)
  · rw [min_eq_right he,max_eq_right]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) h)

theorem two_size (p : ℕ) (z c e : ℝ) :
    max ((max (size p (z/2)) (size p c/size p (z/2)))^2) (size p e) =
      size p (two z c e) := by
  have h : size p c/size p (z/2) = size p (c-z/2) := by
    unfold size
    rw [← exp_sub]
    congr 1
    ring
  have sq' (x : ℝ) : size p x ^ 2 = size p (2*x) := by
    unfold size
    rw [sq,← exp_add]
    congr 1
    ring
  rw [h,← size_min,sq',mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),two,
    show 2*(z/2) = z by ring,show 2*(c-z/2) = 2*c-z by ring,
    size_min,size_min,size_min,max_assoc,max_comm (size p (2*c-z))]

theorem two_readings (hp : 5 ≤ p) {z c e : ℝ} {a b : ℂ_[p]} {u v : PadicAlgCl p}
    (hs : ‖s‖ ≤ size p c) (hd : ‖d.D s‖ ≤ size p e)
    (hu : ‖u‖ ≤ size p (z/2)) (hv : ‖v‖ ≤ (size p (z/2))⁻¹)
    (hx : d.fits x a (size p (z/2))) (hy : d.fits y b (size p (z/2))⁻¹)
    (ker : x+s*y = 0) :
    ‖u+s*v‖ * ‖a+(s:ℂ_[p])*b‖ ≤ size p (two z c e) := by
  have hr : 0 < size p (z/2) := exp_pos _
  rw [← two_size]
  refine (output_product hp hr hu hv hx hy ker).trans (max_le_max ?_ hd)
  exact pow_le_pow_left₀ (hr.le.trans (le_max_left _ _))
    (max_le_max le_rfl (div_le_div_of_nonneg_right hs hr.le)) _

/-- Joint conclusion at a measured mark. The two columns below are
independent. Only the second must satisfy the kernel equation. -/
theorem measured_readings (d : Coefficients p) (hp : 5 ≤ p) (t : ThreeSites.Triple)
    {i j r u ζ : PadicAlgCl p}
    (hm : 3 ≤ t.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = base t p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) :
    let m := t.c.factorization p
    let e := if p ∣ m then m else m-1
    ∃ v : PadicAlgCl p, v^3 = i*j ∧ primitive ζ v ∧
      ∀ g : PadicAlgCl p, d.Good 1 g → ‖g‖ = 1 →
        let q := det ζ v u/g
        ∀ (z : ℝ) (x₀ y₀ x₁ y₁ : PadicAlgCl p) (a b : ℂ_[p]),
          ‖x₀‖ ≤ size p (z/2) → ‖y₀‖ ≤ (size p (z/2))⁻¹ →
          d.fits x₁ a (size p (z/2)) → d.fits y₁ b (size p (z/2))⁻¹ →
          x₁+q*y₁ = 0 →
          ‖x₀+q*y₀‖ * ‖a+(q:ℂ_[p])*b‖ ≤ size p (two z m e) := by
  obtain ⟨_,_,v,hv,hv',_,h⟩ := d.measured_flag hp t hm hi hj hr ha hu hz
  refine ⟨v,hv,hv',?_⟩
  intro g hg hg'
  obtain ⟨hc,he⟩ := h g hg hg'
  dsimp only
  intro z x₀ y₀ x₁ y₁ a b hx hy hx' hy' hk
  exact two_readings hp (by rw [size_nat];exact hc.le) (by rw [size_nat];exact he)
    hx hy hx' hy' hk

end Curvy.PrimeOrders.LocalX.Coefficients
end
