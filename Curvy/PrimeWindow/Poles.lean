module

public import Curvy.PrimeWindow.Landau
public import Curvy.ZeroMultiplicity
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # The transform of the centered prime sum

The divided difference of the logarithmic derivative of (s−1)ζ(s)
removes the whole singularity at 1, including the Euler constant.
At a nontrivial zero p the residue is −ord(p)/(p(p−1)).
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Complex Filter Topology
noncomputable section

local notation "γ" => (Real.eulerMascheroniConstant : ℂ)

def transform (s : ℂ) : ℂ := (1 + γ - dslope (logDeriv riemannZeta₁) 1 s) / s

private theorem regular_ne {s : ℂ} (h : riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
  by_cases hs : s = 1
  · simp [hs]
  rw [riemannZeta_eq_inv_sub_mul hs] at h
  exact right_ne_zero_of_mul h

theorem transform_regular (s : ℂ) (hs : 0 < s.re) (h : riemannZeta s ≠ 0) :
    AnalyticAt ℂ transform s := by
  have h0 : s ≠ 0 := fun e => by simp [e] at hs
  have ha := differentiable_riemannZeta₁.analyticAt s
  have hd : AnalyticAt ℂ (logDeriv riemannZeta₁) s := ha.deriv.div ha (regular_ne h)
  exact (analyticAt_const.sub (hd.dslope 1)).div analyticAt_id h0

theorem transform_eq {s : ℂ} (h0 : s ≠ 0) (hs : s ≠ 1) (h : riemannZeta s ≠ 0) :
    transform s = -logDeriv riemannZeta s / (s * (s-1)) -
      1/(s-1)^2 + (1+γ)/(s-1) := by
  have h₁ := regular_ne h
  have hn := sub_ne_zero.mpr hs
  rw [transform,dslope_of_ne _ hs,slope_def_field,logDeriv_apply,logDeriv_apply,
    deriv_riemannZeta₁_one,riemannZeta₁_one,logDeriv_apply,
    riemannZeta_eq_inv_sub_mul hs,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs]
  field_simp
  ring

/-- The local order enters linearly even at a multiple zero. -/
theorem transform_pole (p : ℂ) (hl : 0 < p.re) (hu : p.re < 1) (hz : riemannZeta p = 0) :
    ∃ (c : ℂ) (H : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ H p ∧
      ∀ᶠ t in 𝓝 p, t ≠ p → transform t = H t + c/(t-p) := by
  have h0 : p ≠ 0 := fun e => by simp [e] at hl
  have h1 : p ≠ 1 := fun e => by simp [e] at hu
  have hn := sub_ne_zero.mpr h1
  have ha := analyticOn_riemannZeta p h1
  have hf := zeta_analyticOrderAt_ne_top h1
  let m := analyticOrderNatAt riemannZeta p
  have hm : 0 < m := ENat.toNat_pos (ha.analyticOrderAt_ne_zero.mpr hz) hf
  obtain ⟨G,hg,hne,he⟩ := ha.analyticOrderAt_ne_top.mp hf
  simp only [smul_eq_mul] at he
  let W (s : ℂ) := -1 / (s * (s-1))
  let V (s : ℂ) := -1/(s-1)^2 + (1+γ)/(s-1)
  have hw : AnalyticAt ℂ W p := analyticAt_const.div
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) (mul_ne_zero h0 hn)
  have hv : AnalyticAt ℂ V p := (analyticAt_const.div
    ((analyticAt_id.sub analyticAt_const).pow 2) (pow_ne_zero _ hn)).add
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hn)
  have hc : (m:ℂ)*W p ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (div_ne_zero (by simp) (mul_ne_zero h0 hn))
  have hd : AnalyticAt ℂ (logDeriv G) p := hg.deriv.div hg hne
  refine ⟨m*W p,fun t => logDeriv G t * W t + m * dslope W p t + V t,hc,
    ((hd.mul hw).add (analyticAt_const.mul (hw.dslope p))).add hv,?_⟩
  filter_upwards [logDeriv_congr_nhds he,he,hg.eventually_analyticAt,
    hg.continuousAt.eventually_ne hne,eventually_ne_nhds h0,eventually_ne_nhds h1]
    with t ht ht' ho he' ht0 ht1
  intro htp
  have htne : (t-p)^m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr htp)
  have htz : riemannZeta t ≠ 0 := ht'.trans_ne (mul_ne_zero htne he')
  have hd' := (hasDerivAt_id' t).sub_const p
  rw [transform_eq ht0 ht1 htz, ht, logDeriv_fun_mul (f := fun z => (z-p)^m)
    (g := G) t htne he' (hd'.differentiableAt.pow _) ho.differentiableAt,
    logDeriv_fun_pow hd'.differentiableAt,logDeriv_apply (fun z => z-p),hd'.deriv,
    dslope_of_ne W htp,slope_def_field]
  unfold W V
  ring

end
end Curvy.PrimeWindow
