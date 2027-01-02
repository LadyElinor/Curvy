import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI

/-! Separate the supply needed to upgrade the machine from normalization
at a single level. Instantiate the projection of resonance. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open First OrdFrame Arith

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    {B : Base} [B.Regular] [Full B.R]
    {k : ℕ} {m : o.Axes} {W : o.Width}

/-- A neutral pairing at one level with the required output rank. -/
def RankPair (M : Machine o T) (B : Base) [B.R.Coherent] [B.R.Complete]
    (k : ℕ) (m : o.Axes) (W : o.Width) : Prop :=
  ∃ (X : B.R.Bundle) (P : ScorePair (M.Slab (T.K k) m W) X.Cut),
    X.Neutral ∧ (M.reed (T.K k) m W).Admits P ∧
    P.Resonant (M.ar k) _ (B.pal (T.K k)) X ∧ X.rank = W.w

omit [B.Regular] in
/-- The scalar condition uses only the rank of the paired top cuts. -/
theorem curvyRankIff {X : B.R.Bundle} (P : ScorePair (M.Slab (T.K k) m W) X.Cut)
    (hm : 0 < m.ρ) (hw : 0 < W.w) :
    X.rank = W.w ↔ P.ratio = (m.r (T.K k))⁻¹ := by
  have eq : X.rank = P.ratio * (m.r (T.K k) * W.w) := by
    have h := P.top.rk
    rw [M.mass, Sb.rk_top] at h
    exact h
  rw [eq, ← mul_assoc]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hw.ne' (h.trans (one_mul _).symm))
  · intro h
    rw [h, inv_mul_cancel₀ (m.r_pos hm _).ne', one_mul]

omit [B.Regular] in
/-- The two positive scalar requests used in the upstream route. -/
theorem curvyExtract (h : M.Offer B) :
    M.Supplied B ∧ ∀ k (W : o.Width), 0 < W.w → RankPair M B k o.stdAxes W := by
  constructor
  · intro k m W hm hw
    obtain ⟨X, P, hp⟩ := h.scalar k m W hm hw 1 one_pos
    exact ⟨X, P, hp.neutral, hp.admits, hp.resonant k⟩
  · intro k W hw
    have hm : 0 < o.stdAxes.ρ := one_pos
    obtain ⟨X, P, hp⟩ := h.scalar k o.stdAxes W hm hw _
      (inv_pos.mpr (o.stdAxes.r_pos hm (T.K k)))
    exact ⟨X, P, hp.neutral, hp.admits, hp.resonant k, (curvyRankIff P hm hw).mpr hp.ratio⟩

variable [WidthTheory]

/-- This consequence of the upgrade precedes normalization and hub assembly.
It remains conditional on the width theory, including its invoice conclusion. -/
theorem curvyBeforeRoots (med : M.Medium) (prim : M.Primed) (supply : M.Supplied B)
    (F : GField) : IsSpectrum (ramPrimes F) (frobLaw F) :=
  (WidthTheory.upgrade med prim supply).2.spectrum F

variable [HaveCanSpec] [GroupingSpec B.R]

theorem curvyLoadPair {X : B.R.Bundle} {P : ScorePair (M.Slab (T.K k) m W) X.Cut}
    (fullM : M.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hn : X.Neutral) (ha : (M.reed (T.K k) m W).Admits P)
    (hr : P.Resonant (M.ar k) _ (B.pal (T.K k)) X) :
    ∃ x : Hub B.R, x.X = X ∧
      x.Foundation B.pal (.Iic (T.K k)) (P.ratio * m.r (T.K k)) W.w := by
  let := resonanceTheory
  obtain ⟨E, hf, hs⟩ := ha.exists_sync (fullM.toSlots.valid hm hw)
  refine ⟨Hub.ofReed X E, rfl, Hub.foundation_of_sync fullM hm hw hn hr
    (Hub.covers_ofReed X E) ?_ ?_⟩ <;> rwa [Hub.reed_ofReed]

theorem curvyFromRank (fullM : M.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (p : RankPair M B k m W) :
    ∃ x : Hub B.R, x.Rooted B.pal (.Iic (T.K k)) 1 W.w := by
  obtain ⟨X, P, hn, ha, hr, rank⟩ := p
  have ratio := (curvyRankIff P hm hw).mp rank
  obtain ⟨x, _, hx⟩ := curvyLoadPair fullM hm hw hn ha hr
  rw [ratio, inv_mul_cancel₀ (m.r_pos hm _).ne'] at hx
  exact ⟨x, hx.toRooted⟩

/-- Only the standard axes at integer widths need a normalized witness
for this route to the root input of static assembly. -/
theorem curvyIntegerRoots (med : M.Medium) (prim : M.Primed) (supply : M.Supplied B)
    (pairs : ∀ k (W : o.Width) (n : ℕ), W.w = (n : ℝ) + 1 → RankPair M B k o.stdAxes W)
    (k n : ℕ) :
    ∃ x : Hub B.R, x.Rooted B.pal (.Iic (T.K k)) 1 (n+1) := by
  have h : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨W, hw⟩ : ∃ W : o.Width, W.w = (n : ℝ) + 1 := ⟨_, width_w h.le⟩
  have fullM := (WidthTheory.upgrade med prim supply).1
  have r := curvyFromRank fullM (show 0 < o.stdAxes.ρ from one_pos)
    (hw.symm ▸ h : 0 < W.w) (pairs k W n hw)
  rwa [hw] at r

#print axioms curvyRankIff
#print axioms curvyExtract
#print axioms curvyBeforeRoots
#print axioms curvyLoadPair
#print axioms curvyFromRank
#print axioms curvyIntegerRoots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
