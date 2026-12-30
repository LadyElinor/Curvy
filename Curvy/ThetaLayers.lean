module

public import Curvy.EntireLayers

/-! # Specialization of the entire quotient layers to the theta symbol -/

@[expose] public section
namespace Curvy.Geometry
noncomputable section

def thetaLayers : EntireLayers := ⟨relation, 0, by change symbol 0 ≠ 0; simp [symbol]⟩

def depth (p : ℂ) := analyticOrderNatAt symbol p

theorem split_symbol (p : ℂ) :
    ∃ G : E, G.val p ≠ 0 ∧ relation = shift p ^ depth p * G :=
  thetaLayers.split_symbol p

/-- The generator of the kth layer belongs to the next ideal exactly
when this layer is zero. -/
def active (p : ℂ) (k : ℕ) := ¬ delta p ^ (k+1) ∣ delta p ^ k

theorem layer_scalar (p : ℂ) (k : ℕ) (f : E) :
    delta p ^ (k+1) ∣ delta p ^ k * project f -
      delta p ^ k * algebraMap ℂ Space (f.val p) :=
  thetaLayers.layer_scalar p k f

theorem active_iff (p : ℂ) (k : ℕ) : active p k ↔ k < depth p :=
  thetaLayers.active_iff p k

def actsBy (p : ℂ) (k : ℕ) (x : Space) (c : ℂ) :=
  delta p ^ (k+1) ∣ delta p ^ k * x - delta p ^ k * algebraMap ℂ Space c

theorem actsBy_unique {p : ℂ} {k : ℕ} (hk : active p k) {x : Space} {a b : ℂ}
    (ha : actsBy p k x a) (hb : actsBy p k x b) : a = b :=
  thetaLayers.actsBy_unique hk ha hb

theorem exists_scalar (p : ℂ) (k : ℕ) (x : Space) : ∃ c, actsBy p k x c :=
  thetaLayers.exists_scalar p k x

/-- The index set enumerates precisely the surviving layers by active_iff. -/
def graded (p : ℂ) (x : Space) : Matrix (Fin (depth p)) (Fin (depth p)) ℂ :=
  thetaLayers.graded p x

theorem graded_project (p : ℂ) (f : E) :
    graded p (project f) = Matrix.diagonal (fun _ : Fin (depth p) => f.val p) :=
  thetaLayers.graded_project p f

theorem graded_trace (p : ℂ) (f : E) :
    (graded p (project f)).trace = (depth p : ℂ) * f.val p :=
  thetaLayers.graded_trace p f

end
end Curvy.Geometry
