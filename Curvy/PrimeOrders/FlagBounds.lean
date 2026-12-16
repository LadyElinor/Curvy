module

public import Curvy.PrimeOrders.TameRoots
import Mathlib.Tactic.LinearCombination

/-! # The contact and first-order bounds at a measured flag

The denominator of a flag chart can be any unit whose first coefficient
is integral. This includes either unit coordinate of the primitive mark.
At a contact of order m, a bound by p times the chart norm is exactly
the derivative floor m-1, including the case of zero derivative.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Coefficients
open ThreeSites

variable {p : ℕ} [Fact p.Prime] {d : Coefficients p}
  {y u v ζ i j r : PadicAlgCl p} {R : ℝ}

/-- Factor before differentiating. The cofactor of the close
cube roots is an integral unit with integral coefficient. -/
theorem cube_difference (hR : 1 ≤ R) (a : d.Good 1 u) (b : d.Good 1 v)
    (hne : u ≠ v) (he : ‖u^3-v^3‖ = ‖u-v‖)
    (hl : ‖d.L (u^3-v^3)‖ ≤ R) : ‖d.L (u-v)‖ ≤ R := by
  have e : u^3-v^3 = (u-v)*(u^2+u*v+v^2) := by ring
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖u^2+u*v+v^2‖ = 1 := by
    rw [e,norm_mul] at he
    exact mul_left_cancel₀ hn (by rw [mul_one,he])
  have h : d.Good 1 (u^2+u*v+v^2) := by
    rw [sq,sq]
    exact ((a.mul a le_rfl).add (a.mul b le_rfl) le_rfl).add (b.mul b le_rfl) le_rfl
  have hg := cancel_unit hR (norm_ne_zero_iff.mp (he.trans_ne hn)) hl h hu
  rwa [e,mul_div_cancel_right₀ _ (nz hu)] at hg

theorem rho (d : Coefficients p) (hp : 5 ≤ p) (hz : ζ^2+ζ+1 = 0) :
    d.Good 1 ζ ∧ d.Good 1 (ζ-ζ^2) := by
  have he : ζ^3 = 1 := by linear_combination (ζ-1)*hz
  have h := cube_root hp le_rfl (show ‖ζ^3‖ = 1 by rw [he,norm_one])
    (show d.Good 1 (ζ^3) by rw [he]; exact d.unit le_rfl)
  exact ⟨h,h.sub (by rw [sq]; exact h.mul h le_rfl) hp le_rfl⟩

theorem chart (hR : 1 ≤ R) (hp : 5 ≤ p) (hz : ζ^2+ζ+1 = 0) (hne : u ≠ v)
    (hl : ‖d.L (u-v)‖ ≤ R) (a : d.Good 1 y) (hy : ‖y‖ = 1) :
    ‖det ζ v u/y‖ = ‖u-v‖ ∧ ‖d.D (det ζ v u/y)‖ ≤ R*‖u-v‖ := by
  have e : det ζ v u = (u-v)*(ζ-ζ^2) := by unfold det; ring
  have hn : ‖det ζ v u/y‖ = ‖u-v‖ := by
    rw [e,norm_div,norm_mul,unit_rho hp hz,hy,mul_one,div_one]
  refine ⟨hn,?_⟩
  rw [norm_D,hn,mul_comm R]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [e]
  exact cancel_unit hR (mul_ne_zero (sub_ne_zero.mpr hne) (nz (unit_rho hp hz)))
    (scale_by_unit hR (sub_ne_zero.mpr hne) hl (d.rho hp hz).2 (unit_rho hp hz)) a hy

theorem times_p {m : ℕ} (hm : 0 < m) :
    (p:ℝ)*distance p m = distance p (m-1) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [distance,Nat.succ_sub_one,pow_succ,mul_inv_rev]
  rw [← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem inner_norm (hp : 5 ≤ p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : ‖r-1‖ < 1) (hu : u ∈ points i (j*r)) :
    ‖u^3-i*j‖ = ‖r-1‖ := by
  have ha := (inner_units hp hj hr).1
  have hb : ‖j-1‖ = 1 := by
    rw [norm_sub_rev]
    simpa using (inner_units hp hj (r:=1) (by simp)).1
  rw [(Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mp hu,
    inner_difference hp i hj hr,
    norm_div,norm_mul,norm_mul,ha,unit_i hi,hb,one_mul,mul_one,div_one]

/-- For either j = i or j = -i, all three points above j*r have a
nearby flag of cube i*j. The two error laws give the first-order
bound in every chart with a controlled unit denominator.
If p divides the order, no unit of depth is lost. -/
theorem measured_flag (d : Coefficients p) (hp : 5 ≤ p) (t : Triple)
    (hm : 3 ≤ t.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = base t p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) :
    d.Good 1 u ∧ primitive ζ u ∧ ∃ v : PadicAlgCl p,
      v^3 = i*j ∧ primitive ζ v ∧ ‖u-v‖ = distance p (t.c.factorization p) ∧
      ∀ y : PadicAlgCl p, d.Good 1 y → ‖y‖ = 1 →
        ‖det ζ v u/y‖ = distance p (t.c.factorization p) ∧
        ‖d.D (det ζ v u/y)‖ ≤ distance p
          (if p ∣ t.c.factorization p then t.c.factorization p else t.c.factorization p-1) := by
  have hc := ((Fact.out : p.Prime).dvd_iff_one_le_factorization t.hc.ne').mpr
    (show 1 ≤ t.c.factorization p by omega)
  have hn : r ≠ 1 := fun h =>
    (base_regular t).2 (by rw [← hr,h,one_pow])
  have he : ‖r-1‖ = distance p (t.c.factorization p) := by
    rw [← fourth hp ha,hr,displacement t hc]
  have h₀ := inner_norm hp hi hj ha hu
  have h₁ := h₀.trans he
  have h₂ := h₀.trans_lt ha
  have h₃ : ‖i*j‖ = 1 := by rw [norm_mul,unit_i hi,unit_i hj,one_mul]
  let B : ℝ := if p ∣ t.c.factorization p then 1 else p
  have hB : 1 ≤ B := by unfold B; split; exacts [le_rfl,one_le p]
  have hC : B ≤ p := by unfold B; split; exacts [one_le p,le_rfl]
  have hL : ‖d.L t.c‖ ≤ B := by
    unfold B
    split
    · exact d.divisible t.hc.ne' (by assumption)
    · exact d.integer t.hc.ne'
  have a := d.near_four hp t hc hB hL hr ha
  have b := inner_coeff hB hp hi hj ha hn a.1 a.2
  rw [← (Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mp hu] at b
  have hg : d.Good 1 (u^3-i*j) := by
    refine ⟨h₂.le,?_⟩
    rw [norm_D]
    refine (mul_le_mul_of_nonneg_left (b.trans hC) (norm_nonneg _)).trans ?_
    rw [h₁,mul_comm,times_p (by omega)]
    exact (dist_bounds hp (by omega)).2.le
  have hc' := (d.sign hp hi).mul (d.sign hp hj) le_rfl
  have hg' := hg.add hc' le_rfl
  rw [sub_add_cancel] at hg'
  have gu := cube_root hp le_rfl (perturb h₃ h₂) hg'
  obtain ⟨v,⟨hv,hd⟩,_⟩ := one_flag hp h₃ h₂
  have hv' : ‖v^3‖ = 1 := by rwa [hv]
  have gv := cube_root hp le_rfl hv' (show d.Good 1 (v^3) by rwa [hv])
  have hne : u ≠ v := sub_ne_zero.mp (norm_ne_zero_iff.mp
    ((hd.trans h₁).trans_ne (dist_bounds hp (by omega)).1.ne'))
  have hl := cube_difference hB gu gv hne (by rw [hv,hd]) (by rwa [hv])
  refine ⟨gu,primitive_of_unit hp hz (unit_cube (perturb h₃ h₂)),v,hv,
    primitive_of_unit hp hz (unit_cube hv'),hd.trans h₁,?_⟩
  intro y gy hy
  obtain ⟨eq,bound⟩ := chart hB hp hz hne hl gy hy
  refine ⟨eq.trans (hd.trans h₁),?_⟩
  rw [hd,h₁] at bound
  unfold B at bound
  split <;> rename_i hs
  · simpa [hs] using bound
  · rw [ite_eq_right hs,times_p (by omega)] at bound
    exact bound

end Curvy.PrimeOrders.LocalX.Coefficients
end
