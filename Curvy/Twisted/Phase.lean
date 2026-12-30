module

public import Curvy.Twisted.Complex

/-! # The gamma and conductor corrections on the two exterior lines -/

@[expose] public section
namespace Curvy.Twisted
open Geometry Descent Frobenius Complex DirichletCharacter Filter Topology
open scoped LSeries.notation
noncomputable section

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
variable (D : Levels) (hχ : χ ≠ 1) (hp : χ.IsPrimitive)

include hχ in
theorem completed_log {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completedLFunction χ) s =
      logDeriv (gammaFactor χ) s + logDeriv (LSeries ↗χ) s := by
  have hg : gammaFactor χ =ᶠ[𝓝 s] completedLFunction χ / LFunction χ := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact (eq_div_iff (LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz.le)).mpr
      (by rw [LFunction_eq_LSeries χ hz, right_completed χ hz])
  have hl : LFunction χ =ᶠ[𝓝 s] LSeries ↗χ := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact LFunction_eq_LSeries χ hz
  rw [(logDeriv_congr_nhds hg).self_of_nhds,
    logDeriv_div s (completedLFunction_ne_zero_of_one_le_re χ (.inl hχ) hs.le)
      (LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs.le)
      (differentiable_completedLFunction hχ s) (differentiable_LFunction hχ s),
    (logDeriv_congr_nhds hl).self_of_nhds, sub_add_cancel]

include hχ hp in
/-- Differentiation removes the constant root number, but keeps the conductor. -/
theorem reflected_log {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completedLFunction χ) (1-s) =
      -Complex.log N - logDeriv (completedLFunction χ⁻¹) s := by
  let w := fun z : ℂ => (N : ℂ)^(z - 1/2)
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hw : w s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn)
  have hd : HasDerivAt w (w s * Complex.log N * 1) s :=
    ((hasDerivAt_id' s).sub_const (1/2)).const_cpow (Or.inl hn)
  have hl : logDeriv w s = Complex.log N := by
    rw [logDeriv_apply, hd.deriv, mul_one, mul_div_cancel_left₀ _ hw]
  have hψ : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hr := rootNumber_ne_zero hp
  have ht := (hasDerivAt_id' s).const_sub (1 : ℂ)
  have e := logDeriv_comp (f := completedLFunction χ)
    (differentiable_completedLFunction hχ (1-s)) ht.differentiableAt
  have he : completedLFunction χ ∘ (fun z => 1-z) =
      (fun z => w z * rootNumber χ) * completedLFunction χ⁻¹ :=
    funext hp.completedLFunction_one_sub
  rw [he, ht.deriv, logDeriv_mul (f := fun z => w z * rootNumber χ)
    (g := completedLFunction χ⁻¹) s (mul_ne_zero hw hr)
    (completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hψ) hs.le)
    (hd.differentiableAt.mul_const _) (differentiable_completedLFunction hψ s),
    logDeriv_mul_const s _ hr, hl] at e
  linear_combination e

def rightSignal (χ : DirichletCharacter ℂ N) (z : ℂ) :=
  logDeriv (gammaFactor χ) z + ∑' r, (cyclotomic χ).rightReturn D z r

def leftSignal (χ : DirichletCharacter ℂ N) (z : ℂ) :=
  -Complex.log N - logDeriv (gammaFactor χ⁻¹) (1-z) + ∑' r, (cyclotomic χ).leftReturn D z r

include hχ in
theorem right_signal {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completedLFunction χ) s = rightSignal D χ s := by
  rw [rightSignal, (cyclotomic_right χ D hs).tsum_eq, completed_log hχ hs]
  rfl

include hχ hp in
theorem left_signal {s : ℂ} (hs : s.re < 0) :
    logDeriv (completedLFunction χ) s = leftSignal D χ s := by
  have ht : 1 < (1-s).re := by simp; linarith
  have he := reflected_log hχ hp ht
  rw [sub_sub_cancel, completed_log (inv_ne_one.mpr hχ) ht] at he
  rw [he, leftSignal, (cyclotomic_left χ D hs).tsum_eq, logDeriv_apply (LSeries ↗(χ⁻¹))]
  ring

end
end Curvy.Twisted
