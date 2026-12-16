module

public import Curvy.RiemannVonMangoldt
public import Curvy.ExteriorTrace

/-! # Counting the algebraic spectrum of the exterior complex

The defining sum uses only nonunits and their local filtration lengths.
The comparison counts analytic orders, even for points sharing a height.
-/

@[expose] public section
namespace Curvy.Descent
open Filter Asymptotics Geometry
noncomputable section

variable (D : Levels) (T : ℝ)

def positiveThrough : Set ℂ :=
  {z | ¬ IsUnit (descend D (shift z)) ∧ 0 < z.im ∧ z.im ≤ T}

theorem positiveThrough_eq : positiveThrough D T = zerosInStripUpTo riemannZeta T := by
  ext z
  simp [positiveThrough, spec_iff, zerosInStripUpTo, and_assoc]

theorem finiteThrough : (positiveThrough D T).Finite := by
  rw [positiveThrough_eq]
  exact zetaZerosInStripUpTo_finite T

def spectralCount : ℕ := ∑ z ∈ (finiteThrough D T).toFinset, lengthAt D z

theorem spectralCount_eq : spectralCount D T = zetaZeroCount T := by
  unfold spectralCount zetaZeroCount zeroCountOn
  apply Finset.sum_congr
  · ext z
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, positiveThrough_eq]
  · intro z hz
    rw [Set.Finite.mem_toFinset, ← positiveThrough_eq D T] at hz
    exact multiplicity D ⟨z, hz.1⟩

theorem spectralCount_low (hT : T ≤ 6) : spectralCount D T = 0 := by
  have H : (finiteThrough D T).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hn, h, ht⟩ := (finiteThrough D T).mem_toFinset.mp hz
    have he : 293/7 < z.im^2 := height_sq_gt (spectrumEquiv D ⟨z, hn⟩)
    nlinarith
  rw [spectralCount, H, Finset.sum_empty]

theorem spectralCount_estimate (hT : 4 ≤ T) :
    |(spectralCount D T : ℝ) - smoothCount T| ≤ Counting.rate * Real.log T := by
  rw [spectralCount_eq]
  exact Counting.inclusive_estimate hT

theorem spectralCount_error :
    (fun t => (spectralCount D t : ℝ) - smoothCount t) =O[atTop] Real.log := by
  simp_rw [spectralCount_eq]
  exact riemann_von_mangoldt

end
end Curvy.Descent
