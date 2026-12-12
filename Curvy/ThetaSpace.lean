module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # An algebraic dilation model from the heat kernel of the integer lattice -/

@[expose] public section
namespace Curvy.Geometry

open Complex Filter Topology HurwitzZeta MeasureTheory
open scoped Real
noncomputable section

def heat (x : ℝ) := ∑' n : ℕ, 2 * Real.exp (-π * ((n : ℝ) + 1)^2 * x)

def folded (x : ℝ) : ℂ :=
  if 1 < x then (heat x : ℂ) else
    if 0 < x ∧ x < 1 then ↑((1/x) ^ (1/2 : ℝ) * heat (1/x)) else 0

def symbol (s : ℂ) := s * (s-1) * (mellin folded (s/2) / 2) + 1

theorem heat_eq {x : ℝ} (hx : 0 < x) : heat x = cosKernel 0 x - 1 := by
  simpa [heat] using (hasSum_nat_cosKernel₀ 0 hx).tsum_eq

theorem folded_eq : folded = (hurwitzEvenFEPair 0).f_modif := by
  funext x
  by_cases hx : 0 < x
  · rcases lt_trichotomy 1 x with ht | ht | ht
    · simp [folded, ht, heat_eq hx, WeakFEPair.f_modif, hurwitzEvenFEPair,
        evenKernel_eq_cosKernel_of_zero, ht.not_gt]
    · subst x; simp [folded, WeakFEPair.f_modif]
    · have hi : 1 < 1/x := (one_lt_div hx).mpr ht
      have hp : 0 < 1/x := by positivity
      have hm : (hurwitzEvenFEPair 0).g_modif (1/x) = ↑(cosKernel 0 (1/x) - 1 : ℝ) := by
        rw [one_div] at hi
        simp [WeakFEPair.g_modif, hurwitzEvenFEPair, hi, hi.not_gt]
      have he := (hurwitzEvenFEPair 0).hf_modif_FE (1/x) hp
      rw [one_div_one_div, hm, smul_eq_mul] at he
      rw [he]
      simp [folded, hx, ht, ht.not_gt, heat_eq (show 0 < x⁻¹ by positivity), hurwitzEvenFEPair]
  · have hh : ¬1 < x := by linarith
    simp [folded, hx, hh, WeakFEPair.f_modif]

theorem symbol_entire : Differentiable ℂ symbol := by
  have hd : Differentiable ℂ (mellin folded) := by
    rw [folded_eq]
    exact (hurwitzEvenFEPair 0).differentiable_Λ₀
  unfold symbol
  fun_prop

def entire : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  mul_mem' := fun hf hg => Differentiable.mul hf hg
  add_mem' := fun hf hg => Differentiable.add hf hg
  algebraMap_mem' := fun _ => differentiable_const _

abbrev E := ↥entire

def relation : E := ⟨symbol, symbol_entire⟩
def coordinate : E := ⟨id, differentiable_id⟩
def ideal := Ideal.span ({relation} : Set E)
abbrev Space := E ⧸ ideal
def project := Ideal.Quotient.mkₐ ℂ ideal
def generator := project coordinate
def shift (p : ℂ) : E := coordinate - algebraMap ℂ E p
def delta (p : ℂ) := project (shift p)

def flow (t : ℝ) : Space :=
  project ⟨fun z : ℂ => exp ((z-1/2)*t), by change Differentiable ℂ _; fun_prop⟩

theorem flow_zero : flow 0 = 1 := by
  unfold flow
  convert map_one project using 2
  ext z
  simp

theorem flow_add (t u : ℝ) : flow (t+u) = flow t * flow u := by
  unfold flow
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  funext z
  change exp ((z-1/2)*↑(t+u)) = exp ((z-1/2)*t) * exp ((z-1/2)*u)
  rw [ofReal_add, mul_add, exp_add]

theorem killed (f : E) : project f = 0 ↔ relation ∣ f := by
  change Ideal.Quotient.mk ideal f = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, ideal, Ideal.mem_span_singleton]

theorem project_surj : Function.Surjective project := Ideal.Quotient.mk_surjective

theorem diff (f : E) : Differentiable ℂ f.val := f.property

theorem factor_at (f : E) (p : ℂ) : ∃ g : E, f - algebraMap ℂ E (f.val p) = shift p * g := by
  refine ⟨⟨dslope f.val p, show Differentiable ℂ _ from fun z =>
    (((diff f).analyticAt z).dslope p).differentiableAt⟩, ?_⟩
  apply Subtype.ext
  funext z
  change f.val z - f.val p = (z-p) * dslope f.val p z
  by_cases h : z = p
  · simp [h]
  rw [dslope_of_ne _ h, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem spectrum (p : ℂ) : ¬IsUnit (delta p) ↔ symbol p = 0 := by
  constructor
  · contrapose!
    intro hn
    obtain ⟨f,hf⟩ := factor_at relation p
    have h := congrArg project hf
    rw [map_sub, (killed _).mpr dvd_rfl, map_mul, AlgHom.commutes] at h
    have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ Space)
    obtain ⟨v,hv⟩ := hu.neg.exists_right_inv
    have hi : delta p * (project f * v) = 1 := by
      rw [← mul_assoc, delta, ← h, zero_sub]; exact hv
    exact ⟨⟨_, _, hi, (mul_comm (project f * v : Space) (delta p)).trans hi⟩, rfl⟩
  · intro hp hu
    obtain ⟨u,he⟩ := hu.exists_right_inv
    obtain ⟨g,rfl⟩ := project_surj u
    obtain ⟨k,hk⟩ := (killed (shift p * g - 1)).mp (by rw [map_sub, map_one, map_mul]; exact sub_eq_zero.mpr he)
    have h := congrArg (fun F : E => F.val p) hk
    change (p-p)*g.val p - 1 = symbol p * k.val p at h
    simp [hp] at h

end
end Curvy.Geometry
