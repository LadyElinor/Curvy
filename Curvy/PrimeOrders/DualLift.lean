module

public import Curvy.PrimeOrders.BracketLaws
public import Mathlib.Algebra.DualNumber

/-! # Dual coordinates for the period quotient and its integral image
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Periods

open TrivSqZeroExt
attribute [local instance] cpAlg aAlg
variable {p : ℕ} [Fact p.Prime]

abbrev Layer (p : ℕ) [Fact p.Prime] := DualNumber ℂ_[p]

def coord (x a : ℂ_[p]) : Layer p := (x,a)

@[simp] theorem coord_fst (x a : ℂ_[p]) : (coord x a).fst = x := rfl
@[simp] theorem coord_snd (x a : ℂ_[p]) : (coord x a).snd = a := rfl

/-- Joint evaluation on the localization. -/
def pair (p : ℕ) [Fact p.Prime] : A p →+* Layer p where
  toFun a := coord (eval p a) ((jet p).D a)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change (jet p).D 1 = 0
    simpa only [map_one] using (jet p).scalar 1)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul (eval p) x y) ?_
    rw [DualNumber.snd_mul]
    exact ((jet p).product x y).trans (congrArg ((eval p x * (jet p).D y) + ·) (mul_comm _ _))

theorem pair_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (pair p) := by
  intro z
  obtain ⟨a,ha⟩ := eval_surjective p z.fst
  obtain ⟨b,hb⟩ := eval_surjective p (z.snd - (jet p).D a)
  refine ⟨a+j p (ξ p)*b,TrivSqZeroExt.ext ?_ ?_⟩
  · change eval p _ = _
    rw [map_add,map_mul,eval_j,theta_xi,zero_mul,add_zero,ha]
  · change (jet p).D _ = _
    rw [map_add,(jet p).product,(jet p).unit]
    change (jet p).D a + (eval p (j p (ξ p)) * _ + eval p b * 1) = _
    rw [eval_j,theta_xi,zero_mul,zero_add,mul_one,hb,add_sub_cancel]

theorem pair_kernel (p : ℕ) [Fact p.Prime] :
    RingHom.ker (pair p) = Ideal.span {j p (ξ p)^2} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  have h (b : A p) : (jet p).D (j p (ξ p) * b) = eval p b := by
    rw [(jet p).product,(jet p).unit]
    change eval p (j p (ξ p)) * _ + eval p b * 1 = _
    rw [eval_j,theta_xi,zero_mul,zero_add,mul_one]
  constructor
  · intro he
    obtain ⟨b,rfl⟩ := (eval_zero x).mp (congrArg fst he)
    obtain ⟨a,ha⟩ := (eval_zero b).mp ((h b).symm.trans (congrArg snd he))
    exact ⟨a,by rw [ha,sq,mul_assoc]⟩
  · rintro ⟨b,rfl⟩
    rw [sq,mul_assoc]
    exact TrivSqZeroExt.ext ((eval_zero _).mpr (dvd_mul_right _ _))
      ((h _).trans ((eval_zero _).mpr (dvd_mul_right _ _)))

def firstEquiv (p : ℕ) [Fact p.Prime] :
    A p ⧸ Ideal.span {j p (ξ p)^2} ≃+* Layer p :=
  (Ideal.quotEquivOfEq (pair_kernel p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (pair_surjective p))

def read (p : ℕ) [Fact p.Prime] : W p →+* Layer p := (pair p).comp (j p)

theorem read_eq (w : W p) : read p w = coord (θ p w) (δ p w) :=
  TrivSqZeroExt.ext (eval_j _) rfl

theorem read_bracket (x : O p) : read p (bracket x) = coord (inc p x) (-D (inc p x)) := by
  rw [read_eq,theta_bracket,D_inc,neg_neg]

theorem two_lifts (x : O p) :
    read p (bracket x) + read p (ξ p) * inl (D (inc p x)) = inl (inc p x) := by
  rw [read_bracket,read_eq,theta_xi,delta_xi]
  apply TrivSqZeroExt.ext <;>
    simp

theorem read_constants (z : ℤ_[p]) : read p (constants p z) = inl (base p z) := by
  rw [read_eq,theta_constants,delta_constants]
  rfl

/-- Both coordinates are in the completion. -/
def Fits (r : ℝ) (u : Layer p) : Prop :=
  ‖u.fst‖ ≤ r ∧ ‖u.snd + D u.fst‖ ≤ r

theorem integral_image (u : Layer p) : (∃ w : W p, read p w = u) ↔ Fits 1 u := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [read_eq]
    exact ⟨theta_bound w,integral_error w⟩
  · rintro ⟨hx,ha⟩
    let x : O p := ⟨u.fst,(mem_iff _).mpr hx⟩
    let a : O p := ⟨u.snd+D u.fst,(mem_iff _).mpr ha⟩
    refine ⟨bracket x + ξ p * bracket a,?_⟩
    rw [map_add,map_mul,read_bracket,read_bracket,read_eq,theta_xi,delta_xi]
    apply TrivSqZeroExt.ext
    · simp only [fst_add,coord_fst,fst_mul,zero_mul,add_zero]; rfl
    · simp only [snd_add,DualNumber.snd_mul,coord_snd,coord_fst,zero_mul,zero_add,one_mul]
      change -D u.fst+(u.snd+D u.fst) = u.snd
      ring

end Curvy.PrimeOrders.LocalX.Periods
end
