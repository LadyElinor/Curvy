module

public import Curvy.Companions.Distinct
public import Curvy.ReturnClasses.ArithmeticSupport

/-! # Least gaps detected by the extracted local determinants

Use exactly the prime incidences of the four faces, at a common finite
precision. Once the quotient sizes stabilize, the set of accepted gaps
equals the set in the primitive optimization problem, simultaneously for
all possible assignments. Hence the six-label obstruction persists.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Detected
open Companions
open Filter
noncomputable section

variable (q : Chain) (k : ℕ)

def signal (x y z : ℕ) : ℝ :=
  let F := Support.diagramAt k q
  ∏ i, Joint.extract (F.p i) (Joint.joint (F.p i) (F.depth i)
    (incoming q x y i) (outgoing q y z i))

def gaps : Set ℝ := {r | ∃ (m : Profile) (x y z : ℕ), m.positive ∧
  0 < x ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z ∧ signal q k x y z ≠ 0 ∧
  primitive x y z ∧ q.span x z = r}

theorem gaps_eq (hk : ∀ j, ∀ i : Place (face q j), (face q j).N.factorization i.val ≤ k) :
    gaps q k = q.gaps := by
  have iff' {m : Profile} {x y z : ℕ} (h : q.realizes m x y z) :
      signal q k x y z ≠ 0 ↔ q.reuses x y z := by
    unfold signal
    dsimp only
    rw [Joint.product]
    exact (Support.diagram_test k hk h).2
  ext r
  constructor
  · rintro ⟨m,x,y,z,hm,hx,hy,hz,h,hn,hp,e⟩
    exact ⟨m,x,y,z,hm,hx,hy,hz,h,(iff' h).mp hn,hp,e⟩
  · rintro ⟨m,x,y,z,hm,hx,hy,hz,h,hu,hp,e⟩
    exact ⟨m,x,y,z,hm,hx,hy,hz,h,(iff' h).mpr hu,hp,e⟩

/-- One cutoff works for all assignments of a given diagram. -/
theorem eventually_minimum : ∀ᶠ k in atTop, IsLeast (gaps q k) q.gap := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup (fun j => (face q j).N))] with k hk
  have h (j : Fin 4) (i : Place (face q j)) : (face q j).N.factorization i.val ≤ k :=
    (Support.sufficient (face q j) i).trans
      ((Finset.le_sup (f := fun j => (face q j).N) (Finset.mem_univ j)).trans hk)
  rw [gaps_eq q k h]
  exact q.gap_isLeast

theorem no_uniform (ε C : ℝ) (he : ε ≤ 1/4) (hC : 0 < C) :
    ∃ q : Chain, q.sixDistinct ∧ ∀ᶠ k in atTop, (gaps q k).Nonempty ∧
      ∀ r ∈ gaps q k, C * (q.support : ℝ)^ε < r := by
  obtain ⟨n,hd,hl⟩ := Distinct.no_uniform ε C he hC
  refine ⟨Distinct.chain n,hd,?_⟩
  filter_upwards [eventually_minimum (Distinct.chain n)] with k h
  exact ⟨⟨_,h.1⟩,fun _ hr => hl.trans_le (h.2 hr)⟩

end
end Curvy.ReturnClasses.Detected
