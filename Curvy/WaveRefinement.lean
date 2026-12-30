module

public import Curvy.PacketAveraging
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # A refinement-compatible split two-term complex

The coefficient module can contain any finite collection of prime/phase sectors.
The differential removes the common packet component. Refinements here have
regular product fibers; no assertion about arbitrary unequal fibers is made.
-/

@[expose] public noncomputable section

namespace Curvy.WaveRefinement

set_option linter.unusedSectionVars false

open scoped BigOperators

variable (K : Type*) [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : Type*) [Fintype Q] [Nonempty Q]

def constant : V →ₗ[K] (Q → V) where
  toFun v := fun _ => v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mean : (Q → V) →ₗ[K] V where
  toFun f := (Fintype.card Q : K)⁻¹ • ∑ q, f q
  map_add' f g := by
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' a f := by
    simp [← Finset.smul_sum, smul_comm _ a]

@[simp] theorem mean_constant (v : V) : mean K Q (constant K Q v) = v := by
  have h : (Fintype.card Q : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean, constant, ← Nat.cast_smul_eq_nsmul K, smul_smul, h]

def contrast : Submodule K (Q → V) := LinearMap.ker (mean K Q)

def differential : (Q → V) →ₗ[K] contrast (K := K) (V := V) Q :=
  ((LinearMap.id : (Q → V) →ₗ[K] (Q → V)) - (constant K Q).comp (mean K Q)).codRestrict _ (fun f => by
    change mean K Q (f - constant K Q (mean K Q f)) = 0
    simp)

@[simp] theorem differential_val (f : Q → V) :
    (differential (K := K) Q f : Q → V) = f - constant K Q (mean K Q f) := rfl

@[simp] theorem differential_constant (v : V) :
    differential (K := K) Q (constant K Q v) = 0 := by
  ext q
  simp [differential_val]

@[simp] theorem differential_contrast (w : contrast (K := K) (V := V) Q) :
    differential K Q (w : Q → V) = w := by
  have hw : mean K Q (w : Q → V) = 0 := w.property
  apply Subtype.ext
  simp [hw]

theorem differential_surjective : Function.Surjective
    (differential (K := K) (V := V) Q) := fun w =>
  ⟨w, differential_contrast K Q w⟩

theorem kernel_common (f : Q → V) :
    differential (K := K) Q f = 0 ↔ f = constant K Q (mean K Q f) := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    exact sub_eq_zero.mp h'
  · intro h
    rw [h, differential_constant]

/-- Explicit common/contrast decomposition, hence actual degree-zero and
degree-one cohomology rather than a formal difference of matrix ranks. -/
def split : (Q → V) ≃ₗ[K] V × contrast (K := K) (V := V) Q where
  toFun f := (mean K Q f, differential K Q f)
  invFun w := constant K Q w.1 + (w.2 : Q → V)
  left_inv f := by
    change constant K Q (mean K Q f) + (f - constant K Q (mean K Q f)) = f
    abel
  right_inv w := by
    have hw : mean K Q (w.2 : Q → V) = 0 := w.2.property
    ext
    · simp [hw]
    · simp
  map_add' f g := by simp
  map_smul' a f := by simp

variable (T : V →ₗ[K] V) (a : K)

def pointwise : (Q → V) →ₗ[K] (Q → V) where
  toFun f q := T (f q)
  map_add' f g := by ext q; simp
  map_smul' a f := by ext q; simp

@[simp] theorem mean_pointwise (f : Q → V) :
    mean K Q (pointwise K Q T f) = T (mean K Q f) := by
  simp [mean, pointwise, map_sum]

@[simp] theorem pointwise_constant (v : V) :
    pointwise K Q T (constant K Q v) = constant K Q (T v) := rfl

def oddReturn : contrast (K := K) (V := V) Q →ₗ[K] contrast (K := K) (V := V) Q :=
  (a • pointwise K Q T).domRestrict _ |>.codRestrict _ (fun w => by
    have hw : mean K Q (w : Q → V) = 0 := w.property
    change mean K Q (a • pointwise K Q T (w : Q → V)) = 0
    simp [hw])

def evenReturn : (Q → V) →ₗ[K] (Q → V) :=
  ((constant K Q).comp (T.comp (mean K Q))) +
    ((contrast (K := K) (V := V) Q).subtype.comp ((oddReturn K Q T a).comp (differential K Q)))

@[simp] theorem mean_evenReturn (f : Q → V) :
    mean K Q (evenReturn K Q T a f) = T (mean K Q f) := by
  have h : mean K Q ((oddReturn K Q T a (differential K Q f) :
    contrast (K := K) (V := V) Q) : Q → V) = 0 := (oddReturn K Q T a (differential K Q f)).property
  simp [evenReturn, h]

theorem chain_map (f : Q → V) :
    differential K Q (evenReturn K Q T a f) = oddReturn K Q T a (differential K Q f) := by
  simp [evenReturn]

theorem common_return (v : V) :
    evenReturn K Q T a (constant K Q v) = constant K Q (T v) := by
  simp [evenReturn]

theorem split_return (f : Q → V) :
    split K Q (evenReturn K Q T a f) =
      LinearMap.prodMap T (oddReturn K Q T a) (split K Q f) := by
  change (mean K Q (evenReturn K Q T a f), differential K Q (evenReturn K Q T a f)) =
    (T (mean K Q f), oddReturn K Q T a (differential K Q f))
  rw [mean_evenReturn, chain_map]

/-- The actual signed trace of the finite two-term complex equals the
trace on its surviving common coefficient module, independently of contrast phase. -/
theorem supertrace [FiniteDimensional K V] :
    LinearMap.trace K (Q → V) (evenReturn K Q T a) -
      LinearMap.trace K (contrast (K := K) (V := V) Q) (oddReturn K Q T a) =
      LinearMap.trace K V T := by
  have h : (split K Q).conj (evenReturn K Q T a) =
      LinearMap.prodMap T (oddReturn K Q T a) := by
    apply LinearMap.ext
    intro w
    change split K Q (evenReturn K Q T a ((split K Q).symm w)) = _
    rw [split_return, LinearEquiv.apply_symm_apply]
  have ht := LinearMap.trace_conj' (evenReturn K Q T a) (split K Q)
  rw [h, LinearMap.trace_prodMap'] at ht
  rw [← ht]
  abel

variable (R : Type*) [Fintype R] [Nonempty R]

def refine : (Q → V) →ₗ[K] (Q × R → V) where
  toFun f qr := f qr.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem refine_injective : Function.Injective (refine (K := K) (V := V) Q R) := by
  intro f g h
  obtain ⟨r⟩ := ‹Nonempty R›
  funext q
  exact congrFun h (q,r)

@[simp] theorem mean_refine (f : Q → V) :
    mean K (Q × R) (refine K Q R f) = mean K Q f := by
  have hr : (Fintype.card R : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, LinearMap.coe_mk, AddHom.coe_mk, refine, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, ← Finset.smul_sum, mul_inv_rev, smul_smul]
  rw [mul_comm (Fintype.card R : K)⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]

@[simp] theorem refine_constant (v : V) :
    refine K Q R (constant K Q v) = constant K (Q × R) v := rfl

def refineOdd : contrast (K := K) (V := V) Q →ₗ[K] contrast (K := K) (V := V) (Q × R) :=
  ((refine K Q R).domRestrict _).codRestrict _ (fun w => by
    have h : mean K Q (w : Q → V) = 0 := w.property
    change mean K (Q × R) (refine K Q R (w : Q → V)) = 0
    simpa using h)

theorem refine_differential (f : Q → V) :
    differential K (Q × R) (refine K Q R f) = refineOdd K Q R (differential K Q f) := by
  apply Subtype.ext
  show _ = refine K Q R (f - constant K Q (mean K Q f))
  simp

theorem refine_oddReturn (w : contrast (K := K) (V := V) Q) :
    refineOdd K Q R (oddReturn K Q T a w) = oddReturn K (Q × R) T a (refineOdd K Q R w) := by
  apply Subtype.ext
  rfl

theorem refine_evenReturn (f : Q → V) :
    refine K Q R (evenReturn K Q T a f) = evenReturn K (Q × R) T a (refine K Q R f) := by
  ext qr
  simp only [evenReturn, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    mean_refine, refine_constant, refine_differential, ← refine_oddReturn]
  rfl

theorem refine_composition (S : Type*) [Fintype S] [Nonempty S] (f : Q → V)
    (q : Q) (r : R) (s : S) :
    refine K (Q × R) S (refine K Q R f) ((q,r),s) =
      refine K Q (R × S) f (q,(r,s)) := rfl

/-- Downward averaging is an exact left inverse to replication. -/
def coarsen : (Q × R → V) →ₗ[K] (Q → V) where
  toFun f q := mean K R (fun r => f (q,r))
  map_add' f g := by
    funext q
    exact map_add (mean K R) (fun r => f (q,r)) (fun r => g (q,r))
  map_smul' a f := by
    funext q
    exact map_smul (mean K R) a (fun r => f (q,r))

@[simp] theorem coarsen_refine (f : Q → V) :
    coarsen K Q R (refine K Q R f) = f := by
  funext q
  change mean K R (constant K R (f q)) = f q
  simp

@[simp] theorem coarsen_constant (v : V) :
    coarsen K Q R (constant K (Q × R) v) = constant K Q v := by
  funext q
  change mean K R (constant K R v) = v
  exact mean_constant K R v

theorem mean_coarsen (f : Q × R → V) :
    mean K Q (coarsen K Q R f) = mean K (Q × R) f := by
  simp only [mean, coarsen, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type, ← Finset.smul_sum, smul_smul, mul_inv_rev]
  rw [mul_comm]

theorem coarsen_pointwise (T : V →ₗ[K] V) (f : Q × R → V) :
    coarsen K Q R (pointwise K (Q × R) T f) =
      pointwise K Q T (coarsen K Q R f) := by
  funext q
  exact mean_pointwise K R T (fun r => f (q,r))

theorem coarsen_differential (f : Q × R → V) :
    coarsen K Q R (differential K (Q × R) f : Q × R → V) =
      (differential K Q (coarsen K Q R f) : Q → V) := by
  simp [mean_coarsen]

theorem packet_average (f : Q → ℚ) (q : Q) :
    constant ℚ Q (mean ℚ Q f) q = (Packet.average Q).mulVec f q := by
  rw [Packet.average_mulVec]
  rfl

end Curvy.WaveRefinement
