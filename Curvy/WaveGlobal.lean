module

public import Curvy.WaveRefinement

/-! # Coherent sections across an entire refinement tower

An algebraic inverse limit of finite packet levels with compatible means.
No topological completion or summability of infinitely many prime blocks
is asserted.
-/

@[expose] public noncomputable section
namespace Curvy.WaveGlobal

set_option linter.unusedSectionVars false

open WaveRefinement

variable (K : Type*) [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : ℕ → Type*) [∀ n, Fintype (Q n)] [∀ n, Nonempty (Q n)]

/-- A tower of normalized restrictions. Regular product refinements supply
these laws via coarsen_constant and mean_coarsen. -/
structure Tower where
  step : ∀ n : ℕ, (Q (n+1) → V) →ₗ[K] (Q n → V)
  preservesConstant : ∀ n (v : V), step n (constant K (Q (n+1)) v) = constant K (Q n) v
  preservesMean : ∀ n (f : Q (n+1) → V), mean K (Q n) (step n f) = mean K (Q (n+1)) f

variable (D : Tower K (V := V) Q)

def sections : Submodule K (∀ n : ℕ, Q n → V) where
  carrier := {f | ∀ n, D.step n (f (n+1)) = f n}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg n
    change D.step n (f (n+1) + g (n+1)) = f n + g n
    rw [map_add, hf n, hg n]
  smul_mem' := by
    intro a f hf n
    change D.step n (a • f (n+1)) = a • f n
    rw [map_smul, hf n]

def globalConstant : V →ₗ[K] sections K Q D where
  toFun v := ⟨fun n => constant K (Q n) v, fun n => D.preservesConstant n v⟩
  map_add' u v := by apply Subtype.ext; funext n; exact map_add (constant K (Q n)) u v
  map_smul' a v := by apply Subtype.ext; funext n; exact map_smul (constant K (Q n)) a v

def globalMean : sections K Q D →ₗ[K] V where
  toFun f := mean K (Q 0) (f.val 0)
  map_add' f g := map_add (mean K (Q 0)) (f.val 0) (g.val 0)
  map_smul' a f := map_smul (mean K (Q 0)) a (f.val 0)

theorem mean_all (f : sections K Q D) (n : ℕ) :
    mean K (Q n) (f.val n) = globalMean K Q D f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← D.preservesMean n, f.property n, ih]

@[simp] theorem mean_globalConstant (v : V) :
    globalMean K Q D (globalConstant K Q D v) = v := mean_constant K (Q 0) v

def globalContrast : Submodule K (sections K Q D) :=
  LinearMap.ker (globalMean K Q D)

def globalDifferential : sections K Q D →ₗ[K] globalContrast K Q D :=
  ((LinearMap.id : sections K Q D →ₗ[K] sections K Q D) -
    (globalConstant K Q D).comp (globalMean K Q D)).codRestrict _ (fun f => by
      change globalMean K Q D (f - globalConstant K Q D (globalMean K Q D f)) = 0
      simp)

theorem global_differential_level (f : sections K Q D) (n : ℕ) :
    (globalDifferential K Q D f).val.val n =
      (differential K (Q n) (f.val n) : Q n → V) := by
  change f.val n - constant K (Q n) (globalMean K Q D f) = _
  rw [differential_val, mean_all]

theorem global_surjective : Function.Surjective (globalDifferential K Q D) := by
  intro w
  refine ⟨w.val, ?_⟩
  apply Subtype.ext
  change w.val - globalConstant K Q D (globalMean K Q D w.val) = w.val
  have h : globalMean K Q D w.val = 0 := w.property
  simp [h]

theorem global_kernel (f : sections K Q D) :
    globalDifferential K Q D f = 0 ↔ f = globalConstant K Q D (globalMean K Q D f) := by
  constructor
  · intro h
    exact sub_eq_zero.mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    change f - globalConstant K Q D (globalMean K Q D f) = 0
    exact sub_eq_zero.mpr h

variable (T : V →ₗ[K] V) (a : K)
variable (hT : ∀ n (f : Q (n+1) → V),
    D.step n (pointwise K (Q (n+1)) T f) = pointwise K (Q n) T (D.step n f))

/-- Product-fiber conditional means commute with all coefficient maps
(coarsen_pointwise). Hence these returns act on coherent sections. -/
def globalPointwise : sections K Q D →ₗ[K] sections K Q D where
  toFun f := ⟨fun n => pointwise K (Q n) T (f.val n), fun n => by
    rw [hT, f.property n]⟩
  map_add' f g := by apply Subtype.ext; funext n; exact map_add (pointwise K (Q n) T) _ _
  map_smul' b f := by apply Subtype.ext; funext n; exact map_smul (pointwise K (Q n) T) _ _

@[simp] theorem mean_globalPointwise (f : sections K Q D) :
    globalMean K Q D (globalPointwise K Q D T hT f) =
      T (globalMean K Q D f) := mean_pointwise K (Q 0) T (f.val 0)

def globalOddReturn : globalContrast K Q D →ₗ[K] globalContrast K Q D :=
  ((a • globalPointwise K Q D T hT).domRestrict _).codRestrict _ (fun w => by
    have hw : globalMean K Q D w.val = 0 := w.property
    change globalMean K Q D (a • globalPointwise K Q D T hT w.val) = 0
    simp [hw])

def globalEvenReturn : sections K Q D →ₗ[K] sections K Q D :=
  (globalConstant K Q D).comp (T.comp (globalMean K Q D)) +
    (globalContrast K Q D).subtype.comp
      ((globalOddReturn K Q D T a hT).comp (globalDifferential K Q D))

@[simp] theorem global_differential_constant (v : V) :
    globalDifferential K Q D (globalConstant K Q D v) = 0 := by
  apply Subtype.ext
  change globalConstant K Q D v - globalConstant K Q D
    (globalMean K Q D (globalConstant K Q D v)) = 0
  simp

@[simp] theorem global_differential_contrast (w : globalContrast K Q D) :
    globalDifferential K Q D w.val = w := by
  apply Subtype.ext
  change w.val - globalConstant K Q D (globalMean K Q D w.val) = w.val
  have hw : globalMean K Q D w.val = 0 := w.property
  simp [hw]

theorem global_chain_map (f : sections K Q D) :
    globalDifferential K Q D (globalEvenReturn K Q D T a hT f) =
      globalOddReturn K Q D T a hT (globalDifferential K Q D f) := by
  simp [globalEvenReturn]

theorem global_common_return (v : V) :
    globalEvenReturn K Q D T a hT (globalConstant K Q D v) =
      globalConstant K Q D (T v) := by
  simp [globalEvenReturn]

theorem global_return_level (f : sections K Q D) (n : ℕ) :
    (globalEvenReturn K Q D T a hT f).val n =
      evenReturn K (Q n) T a (f.val n) := by
  change constant K (Q n) (T (globalMean K Q D f)) +
    a • pointwise K (Q n) T ((globalDifferential K Q D f).val.val n) = _
  rw [global_differential_level, ← mean_all K Q D f n]
  rfl

end Curvy.WaveGlobal

namespace Curvy.WaveGlobal.ProductTower
open Curvy.WaveRefinement

universe u

/-- A concrete tower with arbitrary nonempty finite fiber at every step. -/
def levels (B : Type u) (R : ℕ → Type u) : ℕ → Type u
  | 0 => B
  | n+1 => levels B R n × R n

instance levelFinite (B : Type u) [Fintype B] (R : ℕ → Type u) [∀ n, Fintype (R n)] :
    ∀ n, Fintype (levels B R n)
  | 0 => ‹Fintype B›
  | n+1 => @instFintypeProd _ _ (levelFinite B R n) (inferInstance : Fintype (R n))

instance levelNonempty (B : Type u) [Nonempty B] (R : ℕ → Type u) [∀ n, Nonempty (R n)] :
    ∀ n, Nonempty (levels B R n)
  | 0 => ‹Nonempty B›
  | n+1 => @instNonemptyProd _ _ (levelNonempty B R n) (inferInstance : Nonempty (R n))

variable (K : Type*) [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : Type u) [Fintype B] [Nonempty B]
variable (R : ℕ → Type u) [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]

def tower : Tower K (V := V) (levels B R) where
  step n := coarsen K (levels B R n) (R n)
  preservesConstant n v := coarsen_constant K (levels B R n) (R n) v
  preservesMean n f := mean_coarsen K (levels B R n) (R n) f

theorem tower_pointwise (T : V →ₗ[K] V) (n : ℕ) (f : levels B R (n+1) → V) :
    (tower K B R).step n (pointwise K (levels B R (n+1)) T f) =
      pointwise K (levels B R n) T ((tower K B R).step n f) :=
  coarsen_pointwise K (levels B R n) (R n) T f

end Curvy.WaveGlobal.ProductTower
