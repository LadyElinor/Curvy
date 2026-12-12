module

public import Curvy.ThetaSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Analytic.Order

/-! # The successive powers of a shifted coordinate on the theta quotient -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology Set
noncomputable section

def depth (p : ℂ) := analyticOrderNatAt symbol p

theorem split_symbol (p : ℂ) :
    ∃ G : E, G.val p ≠ 0 ∧ relation = shift p ^ depth p * G := by
  have ha : AnalyticOnNhd ℂ symbol univ := fun z _ => symbol_entire.analyticAt z
  have hn : analyticOrderAt symbol p ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (x := 0) (mem_univ _) (mem_univ _)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (show symbol 0 ≠ 0 by simp [symbol]))]
    simp
  have hm : analyticOrderAt symbol p = depth p := (ENat.natCast_toNat hn).symm
  obtain ⟨H, hh, h0, he⟩ := (symbol_entire.analyticAt p).analyticOrderAt_eq_natCast.mp hm
  classical
  let G := fun z => if z = p then H z else symbol z / (z-p)^depth p
  have hd : Differentiable ℂ G := by
    intro z
    by_cases h : z = p
    · subst z
      apply hh.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      by_cases hw' : w = p
      · simp [G, hw']
      simp [G, hw', hw, smul_eq_mul, pow_ne_zero _ (sub_ne_zero.mpr hw')]
    · have hf : Differentiable ℂ (fun w => (w-p)^depth p) := by fun_prop
      apply ((symbol_entire z).div (hf z)
        (pow_ne_zero _ (sub_ne_zero.mpr h))).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds h] with w hw
      simp [G, hw]
  refine ⟨⟨G, hd⟩, by simp [G, h0], ?_⟩
  apply Subtype.ext
  funext z
  change symbol z = (z-p)^depth p * G z
  by_cases h : z = p
  · subst z
    simpa [G, smul_eq_mul] using he.self_of_nhds
  simp [G, h, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

/-- The generator of the kth layer belongs to the next ideal exactly
when this layer is zero. -/
def active (p : ℂ) (k : ℕ) := ¬ delta p ^ (k+1) ∣ delta p ^ k

theorem layer_scalar (p : ℂ) (k : ℕ) (f : E) :
    delta p ^ (k+1) ∣ delta p ^ k * project f -
      delta p ^ k * algebraMap ℂ Space (f.val p) := by
  obtain ⟨h,hh⟩ := factor_at f p
  refine ⟨project h, ?_⟩
  rw [← mul_sub, ← AlgHom.commutes project, ← map_sub, hh, map_mul, pow_succ, mul_assoc]
  rfl

theorem active_iff (p : ℂ) (k : ℕ) : active p k ↔ k < depth p := by
  obtain ⟨G,hG,hr⟩ := split_symbol p
  constructor
  · contrapose!
    intro hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b,hb⟩ := factor_at G p
    let a := algebraMap ℂ E (G.val p)⁻¹
    have ha : algebraMap ℂ E (G.val p) * a = 1 := by
      unfold a
      rw [← map_mul, mul_inv_cancel₀ hG, map_one]
    have h : shift p ^ (depth p + l) =
        shift p ^ (depth p + l + 1) * (-b*a) + relation * (shift p ^ l * a) := by
      rw [hr, sub_eq_iff_eq_add.mp hb, pow_succ, pow_add]
      linear_combination -(shift p ^ depth p * shift p ^ l) * ha
    have he := congrArg project h
    rw [map_add, map_mul, map_mul project relation, (killed _).mpr dvd_rfl, zero_mul, add_zero,
      map_pow, map_pow] at he
    exact fun hn => hn ⟨_, he⟩
  · intro hk hd
    obtain ⟨v,hv⟩ := hd
    obtain ⟨f,rfl⟩ := project_surj v
    obtain ⟨q,hq⟩ := (killed (shift p ^ k - shift p ^ (k+1) * f)).mp (by
      rw [map_sub, map_mul, map_pow, map_pow]; exact sub_eq_zero.mpr hv)
    rw [hr] at hq
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ depth p from hk)
    let F := fun z : ℂ => (z-p) * f.val z + (z-p)^(l+1) * G.val z * q.val z
    have hc : Continuous F := by
      have := (diff f).continuous
      have := (diff G).continuous
      have := (diff q).continuous
      unfold F
      fun_prop
    have he : (fun _ : ℂ => (1 : ℂ)) =ᶠ[𝓝[≠] p] F := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have ht := congrArg (fun u : E => u.val z) hq
      change (z-p)^k - (z-p)^(k+1)*f.val z = (z-p)^depth p*G.val z*q.val z at ht
      rw [hl, pow_add _ (k+1), pow_succ] at ht
      apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr (show z ≠ p from hz)))
      unfold F
      rw [pow_succ]
      linear_combination ht
    have hu := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (hc.continuousAt.continuousWithinAt (s := {p}ᶜ) (x := p) |>.tendsto) he
    simp [F] at hu

def actsBy (p : ℂ) (k : ℕ) (x : Space) (c : ℂ) :=
  delta p ^ (k+1) ∣ delta p ^ k * x - delta p ^ k * algebraMap ℂ Space c

theorem actsBy_unique {p : ℂ} {k : ℕ} (hk : active p k) {x : Space} {a b : ℂ}
    (ha : actsBy p k x a) (hb : actsBy p k x b) : a = b := by
  by_contra hn
  have h := dvd_sub hb ha
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← map_sub] at h
  obtain ⟨v,hv⟩ := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
    (algebraMap ℂ Space)).exists_right_inv
  have he := dvd_mul_of_dvd_left h v
  rw [mul_assoc, hv, mul_one] at he
  exact hk he

theorem exists_scalar (p : ℂ) (k : ℕ) (x : Space) : ∃ c, actsBy p k x c := by
  obtain ⟨f,rfl⟩ := project_surj x
  exact ⟨_, layer_scalar p k f⟩

/-- The index set enumerates precisely the surviving layers by active_iff. -/
def graded (p : ℂ) (x : Space) :=
  Matrix.diagonal fun k : Fin (depth p) => (exists_scalar p k x).choose

theorem graded_project (p : ℂ) (f : E) :
    graded p (project f) = Matrix.diagonal (fun _ : Fin (depth p) => f.val p) := by
  unfold graded
  congr 1
  funext k
  exact actsBy_unique ((active_iff p k).mpr k.isLt)
    (exists_scalar p k _).choose_spec (layer_scalar p k f)

theorem graded_trace (p : ℂ) (f : E) :
    (graded p (project f)).trace = (depth p : ℂ) * f.val p := by
  simp [graded_project, Matrix.trace_diagonal]

end
end Curvy.Geometry
