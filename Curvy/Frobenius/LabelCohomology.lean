module

public import Curvy.Frobenius.Labels
public import Mathlib.LinearAlgebra.Trace

/-! # The return on the kernel of the twisted label differential -/

@[expose] public section
namespace Curvy.Frobenius.Label
open Matrix Kronecker TwoLabel
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

abbrev H (ι : Type*) [DecidableEq ι] [Fintype ι] :=
  LinearMap.ker (Circle.labelMap ι).toLin'

theorem difference (v : Fin 2 × ι → ℂ) (i : ι) :
    (Circle.labelMap ι).toLin' v (0,i) = 2 * v (1,i) := by
  change ((Circle.labelMap ι) *ᵥ v) (0,i) = _
  simp [Circle.labelMap, differential, mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.one_apply]

/-- The cokernel is zero, by halving the requested difference. -/
theorem onto (ι : Type*) [DecidableEq ι] [Fintype ι] :
    Function.Surjective (Circle.labelMap ι).toLin' := by
  intro w
  refine ⟨fun x => w (0,x.2) / 2, ?_⟩
  funext ⟨j,i⟩
  rw [Subsingleton.elim j 0, difference]
  ring

theorem cycles (v : Fin 2 × ι → ℂ) :
    v ∈ H ι ↔ ∀ i, v (1,i) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have he := difference v i
    rw [h, Pi.zero_apply, eq_comm] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  · intro h
    funext ⟨j,i⟩
    rw [Subsingleton.elim j 0, difference, h, mul_zero, Pi.zero_apply]

def common (ι : Type*) [DecidableEq ι] [Fintype ι] : (ι → ℂ) ≃ₗ[ℂ] H ι where
  toFun u := ⟨fun x => if x.1 = 0 then u x.2 else 0, (cycles _).mpr (by simp)⟩
  invFun v i := v.val (0,i)
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext ⟨j,i⟩
    fin_cases j
    · rfl
    · exact ((cycles v.val).mp v.property i).symm
  map_add' _ _ := by
    apply Subtype.ext
    funext ⟨j,i⟩
    fin_cases j <;> simp
  map_smul' _ _ := by
    apply Subtype.ext
    funext ⟨j,i⟩
    fin_cases j <;> simp

theorem common_apply (u : ι → ℂ) (x : Fin 2 × ι) :
    (common ι u).val x = if x.1 = 0 then u x.2 else 0 := rfl

variable {G : Type*} [Group G] (S : Circle G ι) (p : Nat.Primes)

/-- The endomorphism on the actual kernel in common coordinates. -/
def induced (k : ℕ) := (common ι).conj ((S.localMatrix p ^ (k+1)).toLin')

theorem realizes (b : ℝ) (v : H ι) :
    (induced S p 0 v).val = S.even p 1 b *ᵥ v.val := by
  obtain ⟨u,rfl⟩ := (common ι).surjective v
  rw [induced, pow_one]
  change (common ι ((S.localMatrix p) *ᵥ ((common ι).symm (common ι u)))).val = _
  rw [LinearEquiv.symm_apply_apply]
  funext ⟨j,i⟩
  fin_cases j <;> simp [common_apply, Circle.even, evenReturn, mulVec, dotProduct,
    Fintype.sum_prod_type, diagonal_apply]

theorem realizes_power (b : ℝ) (k : ℕ) (v : H ι) :
    (induced S p k v).val = (S.even p 1 b ^ (k+1)) *ᵥ v.val := by
  induction k with
  | zero => rw [pow_one, realizes]
  | succ k ih =>
    have step : induced S p (k+1) v = induced S p 0 (induced S p k v) := by
      let u := (common ι).symm v
      change common ι ((S.localMatrix p ^ (k+1+1)) *ᵥ u) =
        common ι ((S.localMatrix p ^ 1) *ᵥ
          ((common ι).symm (common ι ((S.localMatrix p ^ (k+1)) *ᵥ u))))
      rw [LinearEquiv.symm_apply_apply, pow_one, mulVec_mulVec, pow_succ']
    rw [step, realizes S p b, ih, mulVec_mulVec, ← pow_succ']

theorem trace (k : ℕ) :
    LinearMap.trace ℂ (H ι) (induced S p k) = S.character (p,k) := by
  rw [induced, LinearMap.trace_conj', Matrix.trace_toLin'_eq]
  rfl

theorem cancellation (b : ℝ) (k : ℕ) :
    S.alternating p 1 b k = LinearMap.trace ℂ (H ι) (induced S p k) := by
  simp [trace, Circle.alternating_eq]

end
end Curvy.Frobenius.Label
