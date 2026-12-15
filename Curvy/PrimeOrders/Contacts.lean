module

public import Curvy.PrimeOrders.LocalRoots
import Mathlib.Tactic.LinearCombination

/-! # Contact with the two triangles over a good prime

A cube lying near a sign determines a unique nearby flag. The
determinant of the primitive rows has exactly this norm.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX

variable {p : ℕ} [Fact p.Prime] {u v s ζ : PadicAlgCl p}

theorem unit_cube (h : ‖u^3‖ = 1) : ‖u‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 3 ≠ 0)).mp
    (by rwa [← norm_pow])

theorem one_flag (hp : 5 ≤ p) (hs : ‖s‖ = 1) (h : ‖u^3-s‖ < 1) :
    ∃! v : PadicAlgCl p, v^3 = s ∧ ‖u-v‖ = ‖u^3-s‖ := by
  have hu := perturb hs h
  have hn : u^3 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hd : ‖s/u^3-1‖ = ‖u^3-s‖ := by
    rw [div_sub_one hn,norm_div,hu,div_one,norm_sub_rev]
  obtain ⟨r,hr,hr'⟩ := lift_cube hp (hd.trans_lt h)
  have hv : (r*u)^3 = s := by rw [mul_pow,hr,div_mul_cancel₀ _ hn]
  have he : ‖u-r*u‖ = ‖u^3-s‖ := by
    rw [norm_sub_rev,show r*u-u = (r-1)*u by ring,norm_mul,unit_cube hu,mul_one,hr',hd]
  refine ⟨r*u,⟨hv,he⟩,?_⟩
  rintro v ⟨hv',he'⟩
  have hl : ‖v-r*u‖ < 1 := by
    rw [show v-r*u = -(u-v)+(u-r*u) by ring]
    apply lt_of_le_of_lt (PadicAlgCl.isNonarchimedean p _ _)
    rw [norm_neg,he',he,max_self]
    exact h
  have hz := cube hp (unit_cube (by rwa [hv])) hl
  rw [hv',hv,sub_self,norm_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)

def primitive (ζ u : PadicAlgCl p) : Prop :=
  max ‖1-u‖ ‖ζ-ζ^2*u‖ = 1

def det (ζ u v : PadicAlgCl p) :=
  (1-u)*(ζ-ζ^2*v)-(1-v)*(ζ-ζ^2*u)

theorem unit_rho (hp : 5 ≤ p) (hz : ζ^2+ζ+1 = 0) :
    ‖ζ-ζ^2‖ = 1 := by
  have h : (ζ-ζ^2)^2 = -3 := by linear_combination (ζ^2-3*ζ+3)*hz
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← norm_pow,h,norm_neg,unit_three hp]

theorem primitive_of_unit (hp : 5 ≤ p) (hz : ζ^2+ζ+1 = 0) (hu : ‖u‖ = 1) :
    primitive ζ u := by
  have hz' : ‖ζ‖ = 1 := by
    apply unit_cube
    rw [show ζ^3 = 1 by linear_combination (ζ-1)*hz,norm_one]
  unfold primitive
  apply le_antisymm
  · apply max_le
    · rw [sub_eq_add_neg]
      refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
      rw [norm_neg,hu,norm_one,max_self]
    · rw [sub_eq_add_neg]
      refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
      rw [norm_neg,norm_mul,norm_pow,hz',hu,one_pow,one_mul,max_self]
  · have h := PadicAlgCl.isNonarchimedean p (ζ-ζ^2*u) (-(ζ^2*(1-u)))
    rw [show ζ-ζ^2*u+ -(ζ^2*(1-u)) = ζ-ζ^2 by ring,unit_rho hp hz,norm_neg,
      norm_mul,norm_pow,hz',one_pow,one_mul,max_comm] at h
    exact h

/-- This determinant uses primitive representatives on both sides. -/
theorem flag_contact (hp : 5 ≤ p) (hz : ζ^2+ζ+1 = 0) (hs : ‖s‖ = 1)
    (h : ‖u^3-s‖ < 1) :
    primitive ζ u ∧ ∃! v : PadicAlgCl p,
      v^3 = s ∧ primitive ζ v ∧ ‖det ζ u v‖ = ‖u^3-s‖ := by
  have e (v : PadicAlgCl p) : ‖det ζ u v‖ = ‖u-v‖ := by
    rw [show det ζ u v = (ζ-ζ^2)*(v-u) by unfold det; ring,
      norm_mul,unit_rho hp hz,one_mul,norm_sub_rev]
  refine ⟨primitive_of_unit hp hz (unit_cube (perturb hs h)),?_⟩
  obtain ⟨v,⟨hv,hd⟩,hv'⟩ := one_flag hp hs h
  refine ⟨v,⟨hv,primitive_of_unit hp hz (unit_cube (by rwa [hv])),(e v).trans hd⟩,?_⟩
  rintro v' ⟨h₁,_,h₂⟩
  exact hv' v' ⟨h₁,(e _).symm.trans h₂⟩

theorem excludes_other (hp : 5 ≤ p) (h : ‖u+1‖ < 1) : ‖u-1‖ = 1 := by
  apply perturb (x:=-2) (by rw [norm_neg,unit_two hp])
  rwa [show u-1- -2 = u+1 by ring]

end Curvy.PrimeOrders.LocalX
end
