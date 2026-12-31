module

public import Curvy.Cubic.HeckeCompletion
public import Curvy.Cubic.ResidueBridge
public import Curvy.FiniteFieldCurve

/-! # The inverse limit of finite arithmetic determinant quotients

The source and its coordinate action use no completed function. The comparison
obstruction concerns this algebraic limit, with no topology on its vectors.
-/

@[expose] public section
namespace Curvy.LocalLimit
open Geometry CubicField Descent CubicClassGroup
noncomputable section

variable {ι : Type} (d : ι → E)

def relation (S : Finset ι) : E := ∏ i ∈ S, d i
def relations (S : Finset ι) := Ideal.span ({relation d S} : Set E)
abbrev Stage (S : Finset ι) := E ⧸ relations d S
def project (S : Finset ι) := Ideal.Quotient.mkₐ ℂ (relations d S)

variable {S T U : Finset ι}

def restrict (h : S ⊆ T) : Stage d T →ₐ[ℂ] Stage d S :=
  Ideal.Quotient.factorₐ ℂ (Ideal.span_singleton_le_span_singleton.mpr
    (Finset.prod_dvd_prod_of_subset S T d h))

theorem restrict_project (h : S ⊆ T) (f : E) :
    restrict d h (project d T f) = project d S f := rfl

theorem restrict_comp (h : S ⊆ T) (k : T ⊆ U) (x : Stage d U) :
    restrict d h (restrict d k x) = restrict d (h.trans k) x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relations d U) x
  rfl

theorem intertwine (h : S ⊆ T) (x : Stage d T) :
    restrict d h (project d T coordinate * x) =
      project d S coordinate * restrict d h x := by rw [map_mul, restrict_project]

def compatible : Subalgebra ℂ (∀ S, Stage d S) where
  carrier := {x | ∀ S T (h : S ⊆ T), restrict d h (x T) = x S}
  algebraMap_mem' c S T h := (restrict d h).commutes c
  add_mem' := by
    intro x y hx hy S T h
    exact ((restrict d h).map_add (x T) (y T)).trans (congrArg₂ (· + ·) (hx S T h) (hy S T h))
  mul_mem' := by
    intro x y hx hy S T h
    exact ((restrict d h).map_mul (x T) (y T)).trans (congrArg₂ (· * ·) (hx S T h) (hy S T h))

abbrev K := ↥(compatible d)

def component (S : Finset ι) : K d →ₐ[ℂ] Stage d S where
  toFun x := x.val S
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def diagonal : E →ₐ[ℂ] K d where
  toFun f := ⟨fun S => project d S f, fun _ _ h => restrict_project d h f⟩
  map_zero' := by apply Subtype.ext; funext S; exact map_zero (project d S)
  map_one' := by apply Subtype.ext; funext S; exact map_one (project d S)
  map_add' a b := by apply Subtype.ext; funext S; exact map_add (project d S) a b
  map_mul' a b := by apply Subtype.ext; funext S; exact map_mul (project d S) a b
  commutes' c := by apply Subtype.ext; funext S; exact (project d S).commutes c

theorem onto (S : Finset ι) : Function.Surjective (component d S) := by
  intro x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (relations d S) x
  exact ⟨diagonal d f,rfl⟩

def atPoint (z : ℂ) : E →ₐ[ℂ] ℂ where
  toFun f := f.val z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def readout (z : ℂ) (h : (relation d S).val z = 0) : Stage d S →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (atPoint z) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, show atPoint z (relation d S) = 0 from h, zero_mul])

private theorem unit_of_right {R : Type} [CommMonoid R] {x : R} (y : R) (h : x*y = 1) :
    IsUnit x := ⟨⟨x,y,h,(mul_comm y x).trans h⟩,rfl⟩

theorem stage_unit (z : ℂ) (h : (relation d S).val z ≠ 0) :
    IsUnit (project d S (shift z)) := by
  obtain ⟨f,hf⟩ := factor_at (relation d S) z
  have he : project d S (relation d S) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have eq := congrArg (project d S) hf
  rw [map_sub, he, map_mul, AlgHom.commutes, zero_sub] at eq
  obtain ⟨v,hv⟩ := ((isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ (Stage d S))).neg.exists_right_inv
  exact unit_of_right (project d S f * v) (by rw [← mul_assoc, ← eq]; exact hv)

/-- The inverses agree automatically by uniqueness, even for repeated local factors. -/
theorem unit_iff (z : ℂ) :
    IsUnit (diagonal d (shift z)) ↔ ∀ i, (d i).val z ≠ 0 := by
  classical
  constructor
  · intro hu i hi
    have hv : (relation d {i}).val z = 0 := by simpa [relation] using hi
    have hx := (hu.map (component d {i})).map (readout d z hv)
    change IsUnit (z-z) at hx
    simp at hx
  · intro hn
    have hu (S : Finset ι) : IsUnit (project d S (shift z)) := by
      apply stage_unit
      change atPoint z (∏ i ∈ S, d i) ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i
    choose v hv using fun S => (hu S).exists_right_inv
    have hc : v ∈ compatible d := by
      intro S T h
      apply (hu S).mul_left_cancel
      rw [hv, ← restrict_project d h, ← map_mul, hv, map_one]
    refine unit_of_right (⟨v,hc⟩ : K d) ?_
    apply Subtype.ext
    funext S
    exact hv S

/-- A functional at a detected point, compatible with every finer stage. -/
def observe (i : ι) (z : ℂ) (h : (d i).val z = 0) : K d →ₐ[ℂ] ℂ :=
  (readout d (S := {i}) z (by simpa [relation] using h)).comp (component d {i})

theorem observes (i : ι) (z : ℂ) (h : (d i).val z = 0) (x : K d) :
    observe d i z h (diagonal d coordinate * x) = z * observe d i z h x := by
  rw [map_mul]
  rfl

theorem observe_finer (i : ι) (z : ℂ) (h : (d i).val z = 0)
    (hi : ({i} : Finset ι) ⊆ S) (x : K d) :
    readout d (S := {i}) z (by simpa [relation] using h)
      (restrict d hi (component d S x)) = observe d i z h x := by
  have he : restrict d hi (component d S x) = component d {i} x := x.property _ _ hi
  rw [he]
  rfl

/-- A comparison to any generalized eigenblock must vanish if the source
shift is invertible. Only complex linearity and generator intertwining enter. -/
theorem jets_zero {V : Type} [AddCommGroup V] [Module ℂ V] (z : ℂ)
    (hu : IsUnit (diagonal d (shift z))) (N : Module.End ℂ V) (n : ℕ)
    (hn : N ^ n = 0) (F : K d →ₗ[ℂ] V)
    (hf : ∀ x, F (diagonal d coordinate * x) = z • F x + N (F x)) : F = 0 := by
  have step (x : K d) : F (diagonal d (shift z) * x) = N (F x) := by
    have he : diagonal d coordinate = diagonal d (shift z) + algebraMap ℂ (K d) z := by
      rw [← (diagonal d).commutes]
      exact (congrArg (diagonal d) (sub_add_cancel coordinate (algebraMap ℂ E z)).symm).trans
        ((diagonal d).map_add (shift z) (algebraMap ℂ E z))
    have hh := hf x
    rw [he, add_mul, ← Algebra.smul_def, map_add, map_smul, add_comm (z • F x)] at hh
    exact add_right_cancel hh
  have it (k : ℕ) (x : K d) :
      F (diagonal d (shift z) ^ k * x) = (N ^ k) (F x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, step, ih, pow_succ']
      rfl
  obtain ⟨v,hv⟩ := (hu.pow n).exists_right_inv
  apply LinearMap.ext
  intro x
  have he := it n (v*x)
  rw [← mul_assoc, hv, one_mul, hn] at he
  exact he

private theorem parameter_diff (p : Nat.Primes) :
    Differentiable ℂ (fun s : ℂ => (p.val : ℂ)^(-s)) :=
  differentiable_id.neg.const_cpow (.inl (by exact_mod_cast p.property.ne_zero))

/-- The actual cubic Frobenius denominators, with inertia already restricted. -/
def arithmetic (p : Nat.Primes) : E :=
  ⟨fun s => CubicField.euler p ((p.val : ℂ)^(-s)), by
    change Differentiable ℂ _
    have hd := parameter_diff p
    simp only [CubicField.euler, Frobenius.Circle.euler, Matrix.det_fin_two,
      Matrix.det_fin_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop⟩

local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

theorem packet_level (p : Nat.Primes) (n : ℕ) (s : ℂ) :
    (arithmetic p).val s = (main.rightPencil p n s).det * (line.rightPencil p n s).det := by
  rw [Frobenius.Circle.det_right, Frobenius.Circle.det_right]
  rfl

theorem arithmetic_unit {z : ℂ} (hz : 0 < z.re) :
    IsUnit (diagonal arithmetic (shift z)) := by
  rw [unit_iff]
  intro p
  simpa [arithmetic] using finite_determinant_ne_zero {p} hz

/-- A nontrivial boundary eigenfunctional already comes from inertia at 229. -/
theorem bad_zero : (arithmetic bad).val 0 = 0 := by
  change CubicField.euler bad _ = _
  rw [at_229.2]
  simp

def classLocal (p : Nat.Primes) : E :=
  ⟨fun s => (residuePlace p).kind.artin ((p.val : ℂ)^(-s)), by
    change Differentiable ℂ _
    have hd := parameter_diff p
    cases (residuePlace p).kind <;> simp only [LocalType.artin] <;> fun_prop⟩

theorem class_unit {z : ℂ} (hz : 0 < z.re) :
    IsUnit (diagonal classLocal (shift z)) := by
  rw [unit_iff]
  intro p
  let X := (p.val : ℂ)^(-z)
  have hn (n : ℕ) (hn : n ≠ 0) : 1-X^n ≠ 0 := by
    have h := pow_lt_one₀ (norm_nonneg _) (norm_parameter p hz) hn
    intro e
    have he := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one, norm_pow] at he
    exact h.ne he.symm
  have h1 : 1-X ≠ 0 := by simpa using hn 1 one_ne_zero
  change (residuePlace p).kind.artin X ≠ 0
  cases (residuePlace p).kind with
  | split => exact pow_ne_zero _ h1
  | transposition => exact hn 2 (by decide)
  | ramified => exact h1
  | threeCycle =>
    intro h
    change 1+X+X^2 = 0 at h
    apply hn 3 (by decide)
    linear_combination (1-X)*h

theorem same_source (h : NormReciprocity) : arithmetic = classLocal := by
  funext p
  apply Subtype.ext
  funext z
  exact (class_place_agreement _ p (all_places_iff.mpr h p) _).trans
    (ClassPlace229.denominator_eq _ _)

/-- The target evaluation is constructed on the actual exterior quotient. -/
def targetEval (C : HeckeCompletion) (D : Levels) (z : ℂ) (hz : C.u.val z = 0) :
    HeckeH D →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (atPoint z) (by
    intro f hf
    rw [C.image D] at hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, show atPoint z C.layers.u = 0 from hz, zero_mul])

theorem misses_point (C : HeckeCompletion) (D : Levels) (z : ℂ) (hz : C.u.val z = 0)
    (hu : IsUnit (diagonal d (shift z)))
    (F : K d →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal d coordinate * x) = heckeDescend D coordinate * F x)
    (x : K d) : targetEval C D z hz (F x) = 0 := by
  let e := targetEval C D z hz
  have h := jets_zero d z hu (0 : Module.End ℂ ℂ) 1 (by simp)
    (e.toLinearMap.comp F) (by
      intro y
      change e (F _) = z * e (F y) + (0 : Module.End ℂ ℂ) _
      rw [hf, map_mul, LinearMap.zero_apply, add_zero]
      rfl)
  exact DFunLike.congr_fun h x

/-- Reflection puts at least one member of every zero pair in the obstructed region. -/
theorem not_onto (C : HeckeCompletion) (D : Levels) (hz : ∃ z, C.u.val z = 0)
    (hu : ∀ z : ℂ, 0 < z.re → IsUnit (diagonal d (shift z)))
    (F : K d →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal d coordinate * x) = heckeDescend D coordinate * F x) :
    ¬ Function.Surjective F := by
  obtain ⟨w,hw⟩ := hz
  have ex : ∃ z : ℂ, C.u.val z = 0 ∧ 0 < z.re := by
    by_cases hp : 0 < w.re
    · exact ⟨w,hw,hp⟩
    · exact ⟨1-w,(C.reflected w).trans hw,by simp; linarith⟩
  obtain ⟨z,hz,hp⟩ := ex
  intro h
  obtain ⟨x,hx⟩ := h 1
  have he := misses_point d C D z hz (hu z hp) F hf x
  rw [hx, map_one] at he
  exact one_ne_zero he

/-- The nontrivial-target version needs no separate zero witness. -/
theorem no_comparison (C : HeckeCompletion) (D : Levels) [Nontrivial (HeckeH D)]
    (hu : ∀ z : ℂ, 0 < z.re → IsUnit (diagonal d (shift z)))
    (F : K d →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal d coordinate * x) = heckeDescend D coordinate * F x) :
    ¬ Function.Surjective F := by
  apply not_onto d C D _ hu F hf
  by_contra! hn
  let v : E := ⟨fun z => (C.u.val z)⁻¹, (diff C.u).inv hn⟩
  have hi : C.u * v = 1 := by
    apply Subtype.ext
    funext z
    exact mul_inv_cancel₀ (hn z)
  have he : (1 : E) ∈ (LinearMap.range (heckeD D) : Ideal E) := by
    rw [C.image D]
    exact Ideal.mem_span_singleton.mpr ⟨v,hi.symm⟩
  have hz : heckeDescend D 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [map_one] at hz
  exact one_ne_zero hz

/-- A global numerator from the finite-field control, in the same s coordinate. -/
def curve (_ : Unit) : E :=
  ⟨fun z => 1 + 3 * (5 : ℂ)^(-z) + 5 * ((5 : ℂ)^(-z))^2, by
    change Differentiable ℂ _
    have hd : Differentiable ℂ (fun z : ℂ => (5 : ℂ)^(-z)) :=
      differentiable_id.neg.const_cpow (.inl (by norm_num))
    fun_prop⟩

theorem curve_numerator (z : ℂ) (t : ℚ) (ht : (5 : ℂ)^(-z) = (t : ℂ)) :
    (curve ()).val z = (FiniteFieldCurve.numerator t : ℂ) := by
  simp [curve, ht, FiniteFieldCurve.numerator]

open Complex in
theorem curve_witness : ∃ z : ℂ, 0 < z.re ∧ (curve ()).val z = 0 := by
  let t : ℂ := (-3 + (Real.sqrt 11 : ℂ)*I)/10
  have hs : (Real.sqrt 11 : ℂ)^2 = 11 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have he : 1 + 3*t + 5*t^2 = 0 := by
    unfold t
    linear_combination ((Real.sqrt 11 : ℂ)^2 / 20) * I_sq - hs / 20
  have ht : t ≠ 0 := by intro h; norm_num [h] at he
  have hn : ‖t‖ < 1 := by
    have h : ‖t‖^2 = 1/5 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      norm_num [t, div_re, div_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
    nlinarith
  let z := -log t / log 5
  have hl : log 5 ≠ 0 := by
    intro h
    have hh := exp_log (by norm_num : (5 : ℂ) ≠ 0)
    rw [h, exp_zero] at hh
    norm_num at hh
  have hz : (5 : ℂ)^(-z) = t := by
    rw [cpow_def_of_ne_zero (by norm_num), show log 5 * -z = log t by unfold z; field_simp, exp_log ht]
  refine ⟨z,?_,by simpa [curve, hz] using he⟩
  by_contra! h
  rw [← hz, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
    norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re] at hn
  exact hn.not_ge (Real.one_le_rpow (by norm_num) (by linarith))

/-- Positive control. A nonzero spectral readout exists in the same construction. -/
theorem curve_readout : ∃ z : ℂ, 0 < z.re ∧ ∃ L : K curve →ₐ[ℂ] ℂ,
    L (diagonal curve 1) = 1 ∧ ∀ x, L (diagonal curve coordinate * x) = z * L x := by
  obtain ⟨z,hz,h⟩ := curve_witness
  exact ⟨z,hz,observe curve () z h,rfl,observes curve () z h⟩

/-- A second candidate keeps both orientations in each relation. -/
def paired (p : Nat.Primes) : E :=
  arithmetic p * ⟨fun z => (arithmetic p).val (1-z),
    (diff (arithmetic p)).comp ((differentiable_const 1).sub differentiable_id)⟩

theorem paired_level (p : Nat.Primes) (m n : ℕ) (s : ℂ) :
    (paired p).val s =
      ((main.rightPencil p m s).det * (line.rightPencil p m s).det) *
      ((main.leftPencil p n s).det * (line.leftPencil p n s).det) := by
  rw [← packet_level, Frobenius.Circle.det_left, Frobenius.Circle.det_left,
    main_dual_euler, line_dual_euler]
  rfl

theorem paired_unit {z : ℂ} (hl : 0 < z.re) (hr : z.re < 1) :
    IsUnit (diagonal paired (shift z)) := by
  rw [unit_iff]
  intro p
  exact mul_ne_zero ((unit_iff arithmetic z).mp (arithmetic_unit hl) p)
    ((unit_iff arithmetic (1-z)).mp (arithmetic_unit (by simp; linarith)) p)

theorem paired_misses (C : HeckeCompletion) (D : Levels) (z : ℂ) (hz : C.u.val z = 0)
    (hl : 0 < z.re) (hr : z.re < 1)
    (F : K paired →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal paired coordinate * x) = heckeDescend D coordinate * F x)
    (x : K paired) : targetEval C D z hz (F x) = 0 :=
  misses_point paired C D z hz (paired_unit hl hr) F hf x

theorem arithmetic_obstruction (C : HeckeCompletion) (D : Levels) [Nontrivial (HeckeH D)]
    (F : K arithmetic →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal arithmetic coordinate * x) = heckeDescend D coordinate * F x) :
    ¬ Function.Surjective F :=
  no_comparison arithmetic C D (fun _ h => arithmetic_unit h) F hf

theorem class_obstruction (C : HeckeCompletion) (D : Levels) [Nontrivial (HeckeH D)]
    (F : K classLocal →ₗ[ℂ] HeckeH D)
    (hf : ∀ x, F (diagonal classLocal coordinate * x) = heckeDescend D coordinate * F x) :
    ¬ Function.Surjective F :=
  no_comparison classLocal C D (fun _ h => class_unit h) F hf

end
end Curvy.LocalLimit
