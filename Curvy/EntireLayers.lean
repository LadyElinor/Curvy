module

public import Curvy.ThetaSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Analytic.Order

/-! # The successive powers of a shifted coordinate modulo an entire function -/

@[expose] public section
namespace Curvy.Geometry
open Complex Filter Topology Set
noncomputable section

/-- The base point witnesses that the defining function is nonzero. -/
structure EntireLayers where
  u : E
  base : ℂ
  nonzero : u.val base ≠ 0

namespace EntireLayers
variable (S : EntireLayers)

def ideal := Ideal.span ({S.u} : Set E)
abbrev Space := E ⧸ S.ideal
def project := Ideal.Quotient.mkₐ ℂ S.ideal
def delta (p : ℂ) := S.project (shift p)

theorem killed (f : E) : S.project f = 0 ↔ S.u ∣ f := by
  change Ideal.Quotient.mk S.ideal f = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ideal, Ideal.mem_span_singleton]

theorem project_surj : Function.Surjective S.project := Ideal.Quotient.mk_surjective

def depth (p : ℂ) := analyticOrderNatAt S.u.val p

theorem split_symbol (p : ℂ) :
    ∃ G : E, G.val p ≠ 0 ∧ S.u = shift p ^ S.depth p * G := by
  have ha : AnalyticOnNhd ℂ S.u.val univ := fun z _ => (diff S.u).analyticAt z
  have hn : analyticOrderAt S.u.val p ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (x := S.base) (mem_univ _) (mem_univ _)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (show S.u.val S.base ≠ 0 from S.nonzero))]
    simp
  have hm : analyticOrderAt S.u.val p = S.depth p := (ENat.natCast_toNat hn).symm
  obtain ⟨H, hh, h0, he⟩ := ((diff S.u).analyticAt p).analyticOrderAt_eq_natCast.mp hm
  classical
  let G := fun z => if z = p then H z else S.u.val z / (z-p)^S.depth p
  have hd : Differentiable ℂ G := by
    intro z
    by_cases h : z = p
    · subst z
      apply hh.differentiableAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      by_cases hw' : w = p
      · simp [G, hw']
      simp [G, hw', hw, smul_eq_mul, pow_ne_zero _ (sub_ne_zero.mpr hw')]
    · have hf : Differentiable ℂ (fun w => (w-p)^S.depth p) := by fun_prop
      apply (((diff S.u) z).div (hf z)
        (pow_ne_zero _ (sub_ne_zero.mpr h))).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds h] with w hw
      simp [G, hw]
  refine ⟨⟨G, hd⟩, by simp [G, h0], ?_⟩
  apply Subtype.ext
  funext z
  change S.u.val z = (z-p)^S.depth p * G z
  by_cases h : z = p
  · subst z
    simpa [G, smul_eq_mul] using he.self_of_nhds
  simp [G, h, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

/-- The generator of the kth layer belongs to the next ideal exactly
when this layer is zero. -/
def active (p : ℂ) (k : ℕ) := ¬ S.delta p ^ (k+1) ∣ S.delta p ^ k

theorem layer_scalar (p : ℂ) (k : ℕ) (f : E) :
    S.delta p ^ (k+1) ∣ S.delta p ^ k * S.project f -
      S.delta p ^ k * algebraMap ℂ S.Space (f.val p) := by
  obtain ⟨h,hh⟩ := factor_at f p
  refine ⟨S.project h, ?_⟩
  rw [← mul_sub, ← AlgHom.commutes S.project, ← map_sub, hh, map_mul, pow_succ, mul_assoc]
  rfl

theorem active_iff (p : ℂ) (k : ℕ) : S.active p k ↔ k < S.depth p := by
  obtain ⟨G,hG,hr⟩ := S.split_symbol p
  constructor
  · contrapose!
    intro hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b,hb⟩ := factor_at G p
    let a := algebraMap ℂ E (G.val p)⁻¹
    have ha : algebraMap ℂ E (G.val p) * a = 1 := by
      unfold a
      rw [← map_mul, mul_inv_cancel₀ hG, map_one]
    have h : shift p ^ (S.depth p + l) =
        shift p ^ (S.depth p + l + 1) * (-b*a) + S.u * (shift p ^ l * a) := by
      rw [hr, sub_eq_iff_eq_add.mp hb, pow_succ, pow_add]
      linear_combination -(shift p ^ S.depth p * shift p ^ l) * ha
    have he := congrArg S.project h
    rw [map_add, map_mul, map_mul S.project S.u, (S.killed _).mpr dvd_rfl, zero_mul, add_zero,
      map_pow, map_pow] at he
    exact fun hn => hn ⟨_, he⟩
  · intro hk hd
    obtain ⟨v,hv⟩ := hd
    obtain ⟨f,rfl⟩ := S.project_surj v
    obtain ⟨q,hq⟩ := (S.killed (shift p ^ k - shift p ^ (k+1) * f)).mp (by
      rw [map_sub, map_mul, map_pow, map_pow]; exact sub_eq_zero.mpr hv)
    rw [hr] at hq
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ S.depth p from hk)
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
      change (z-p)^k - (z-p)^(k+1)*f.val z = (z-p)^S.depth p*G.val z*q.val z at ht
      rw [hl, pow_add _ (k+1), pow_succ] at ht
      apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.mpr (show z ≠ p from hz)))
      unfold F
      rw [pow_succ]
      linear_combination ht
    have hu := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (hc.continuousAt.continuousWithinAt (s := {p}ᶜ) (x := p) |>.tendsto) he
    simp [F] at hu

def actsBy (p : ℂ) (k : ℕ) (x : S.Space) (c : ℂ) :=
  S.delta p ^ (k+1) ∣ S.delta p ^ k * x - S.delta p ^ k * algebraMap ℂ S.Space c

theorem actsBy_unique {p : ℂ} {k : ℕ} (hk : S.active p k) {x : S.Space} {a b : ℂ}
    (ha : S.actsBy p k x a) (hb : S.actsBy p k x b) : a = b := by
  by_contra hn
  have h := dvd_sub hb ha
  rw [sub_sub_sub_cancel_left, ← mul_sub, ← map_sub] at h
  obtain ⟨v,hv⟩ := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
    (algebraMap ℂ S.Space)).exists_right_inv
  have he := dvd_mul_of_dvd_left h v
  rw [mul_assoc, hv, mul_one] at he
  exact hk he

theorem exists_scalar (p : ℂ) (k : ℕ) (x : S.Space) : ∃ c, S.actsBy p k x c := by
  obtain ⟨f,rfl⟩ := S.project_surj x
  exact ⟨_, S.layer_scalar p k f⟩

/-- The index set enumerates precisely the surviving layers by S.active_iff. -/
def graded (p : ℂ) (x : S.Space) :=
  Matrix.diagonal fun k : Fin (S.depth p) => (S.exists_scalar p k x).choose

theorem graded_project (p : ℂ) (f : E) :
    S.graded p (S.project f) = Matrix.diagonal (fun _ : Fin (S.depth p) => f.val p) := by
  unfold graded
  congr 1
  funext k
  exact S.actsBy_unique ((S.active_iff p k).mpr k.isLt)
    (S.exists_scalar p k _).choose_spec (S.layer_scalar p k f)

theorem graded_trace (p : ℂ) (f : E) :
    (S.graded p (S.project f)).trace = (S.depth p : ℂ) * f.val p := by
  simp [S.graded_project, Matrix.trace_diagonal]

end EntireLayers
end
end Curvy.Geometry
