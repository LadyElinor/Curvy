module

public import Curvy.PrimeOrders.ThetaKernel
public import Curvy.PrimeOrders.FirstJet
public import Mathlib.RingTheory.WittVector.Compare

/-! # The first neighbourhood after inverting p

The section is relative to the p-adic integers. No continuity of the
section or its coefficients is used.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

def constants (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* W p :=
  (WittVector.map (ZMod.castHom (dvd_refl p) (Tilt p))).comp (WittVector.fromPadicInt p)

def base (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])

theorem base_bound (z : ℤ_[p]) : ‖base p z‖ ≤ 1 := by
  rw [base,RingHom.comp_apply,IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
    ← PadicComplex.coe_eq,PadicComplex.norm_extends',PadicInt.algebraMap_apply]
  exact z.property

/-- Check the scalar embedding using all the truncations modulo powers of p. -/
theorem theta_constants (z : ℤ_[p]) : θ p (constants p z) = base p z := by
  let F := (θ p).comp (constants p)
  change F z = base p z
  rw [← sub_eq_zero,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto (vanishing p)
  filter_upwards with n
  let m := (PadicInt.toZModPow n z).val
  have h : (p:ℤ_[p])^n ∣ z-m := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨v,hv⟩ := h
  rw [show z = (p:ℤ_[p])^n*v + m from sub_eq_iff_eq_add.mp hv,
    map_add,map_add,map_natCast,map_natCast,add_sub_add_right_eq_sub,map_mul,map_mul,
    map_pow,map_pow,map_natCast,map_natCast,← mul_sub,norm_mul,norm_pow]
  rw [sub_eq_add_neg]
  exact mul_le_of_le_one_right (by positivity)
    ((PadicComplex.isNonarchimedean p _ _).trans (max_le (theta_bound _)
      (by rw [norm_neg]; exact base_bound _)))

abbrev A (p : ℕ) [Fact p.Prime] := Localization.Away (p : W p)
abbrev j (p : ℕ) [Fact p.Prime] := algebraMap (W p) (A p)

def eval (p : ℕ) [Fact p.Prime] : A p →+* ℂ_[p] :=
  IsLocalization.Away.lift (p : W p) (g:=θ p)
    (by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (p_ne p))

@[simp] theorem eval_j (w : W p) : eval p (j p w) = θ p w :=
  IsLocalization.Away.lift_eq (p : W p) _ _

theorem wp_ne (p : ℕ) [Fact p.Prime] : (p : W p) ≠ 0 := by
  intro h
  have e := congrArg (θ p) h
  rw [map_natCast,map_zero] at e
  exact p_ne p e

scoped instance domain (p : ℕ) [Fact p.Prime] : IsDomain (A p) :=
  IsLocalization.Away.isDomain _ (wp_ne p)

theorem j_injective : Function.Injective (j p) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (wp_ne p))

theorem eval_zero (x : A p) : eval p x = 0 ↔ j p (ξ p) ∣ x := by
  obtain ⟨n,w,hw⟩ := IsLocalization.Away.surj (p : W p) x
  have u : IsUnit (j p p ^ n) := (IsLocalization.Away.algebraMap_isUnit (p : W p)).pow n
  refine ⟨fun h => u.dvd_mul_right.mp ?_,?_⟩
  · change x * j p p ^ n = j p w at hw
    rw [hw]
    apply map_dvd
    rw [← theta_zero,← eval_j,← hw,map_mul,h,zero_mul]
  · rintro ⟨a,rfl⟩
    rw [map_mul,eval_j,theta_xi,zero_mul]

theorem eval_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (eval p) := by
  intro x
  obtain ⟨n,hn⟩ := (((vanishing p).const_mul ‖x‖).eventually
    (gt_mem_nhds (show ‖x‖ * 0 < 1 by simp))).exists
  let y : O p := ⟨x*(p:ℂ_[p])^n,(mem_iff _).mpr (by rw [norm_mul,norm_pow]; exact hn.le)⟩
  obtain ⟨a,ha⟩ := ((IsLocalization.Away.algebraMap_isUnit (p : W p) (S:=A p)).pow n).dvd
    (a:=j p (bracket y))
  refine ⟨a,mul_left_cancel₀ (pow_ne_zero n (p_ne p)) ?_⟩
  have h := congrArg (eval p) ha
  change eval p (j p (bracket y)) = eval p (j p p ^ n * a) at h
  rw [eval_j,theta_bracket,map_mul,map_pow,eval_j,map_natCast] at h
  exact h.symm.trans (mul_comm x _)

local instance cpAlg : Algebra ℤ_[p] ℂ_[p] := (base p).toAlgebra
local instance aAlg : Algebra ℤ_[p] (A p) := ((j p).comp (constants p)).toAlgebra

def residue (p : ℕ) [Fact p.Prime] : A p →ₐ[ℤ_[p]] ℂ_[p] where
  __ := eval p
  commutes' z := (eval_j (constants p z)).trans (theta_constants z)

theorem smooth (p : ℕ) [Fact p.Prime] : Algebra.FormallySmooth ℤ_[p] ℂ_[p] := by
  let := IsScalarTower.of_algebraMap_eq
    (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=ℂ_[p]) fun _ => rfl
  have : Algebra.FormallySmooth ℤ_[p] ℚ_[p] :=
    .of_isLocalization (nonZeroDivisors ℤ_[p])
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis ℚ_[p] ℂ_[p]
  have := h.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ_[p] ℂ_[p] :=
    .of_algebraicIndependent_of_isSeparable h.1
  exact .comp _ ℚ_[p] _

def jet (p : ℕ) [Fact p.Prime] : FirstJet (residue p) (j p (ξ p)) := by
  have := smooth p
  exact Classical.choice (firstJet_nonempty _ _
    (fun he => xi_ne p (j_injective (he.trans (map_zero _).symm)))
    (eval_surjective p) eval_zero)

def δ (p : ℕ) [Fact p.Prime] : W p →+ ℂ_[p] :=
  (jet p).D.comp (j p).toAddMonoidHom

@[simp] theorem delta_xi (p : ℕ) [Fact p.Prime] : δ p (ξ p) = 1 := (jet p).unit

@[simp] theorem delta_constants (z : ℤ_[p]) : δ p (constants p z) = 0 := (jet p).scalar z

theorem delta_mul (x y : W p) : δ p (x*y) = θ p x * δ p y + θ p y * δ p x := by
  change (jet p).D (j p (x*y)) = _
  rw [map_mul,(jet p).product,← eval_j x,← eval_j y]
  rfl

@[simp] theorem delta_one (p : ℕ) [Fact p.Prime] : δ p 1 = 0 := by
  simpa only [map_one] using delta_constants (1 : ℤ_[p])

@[simp] theorem delta_p (p : ℕ) [Fact p.Prime] : δ p p = 0 := by
  simpa only [map_natCast] using delta_constants (p : ℤ_[p])

theorem delta_kernel {w : W p} (h : θ p w = 0) : ‖δ p w‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := (theta_zero w).mp h
  rw [delta_mul,delta_xi,theta_xi,zero_mul,zero_add,mul_one]
  exact theta_bound _

end Curvy.PrimeOrders.LocalX.Periods
end
