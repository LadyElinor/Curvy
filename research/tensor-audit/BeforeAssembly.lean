import OAI.NumberTheory.Langlands.ArithmeticIntersections.WidthProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Aurora
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PriceFuse

/-! Inspect the path to the spectrum interface without using the invoice. -/
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open First Price Arith

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    {B : Base} [B.Regular] [B.R.Full]
    [FirstTests] [PricingTheory] [Win.RoomAPI] [HaveCanSpec]
    [HaveTiltTrick] [HaveGroupingKit]

/-- One paired level works simultaneously for every subfield of that
level. Neither a ratio nor a distinguished width has to be prescribed. -/
theorem curvyOneLevel (fullM : M.Full) {k : ℕ} {m : o.Axes} {W : o.Width}
    (hm : 0 < m.ρ) (hw : 0 < W.w) (pair : M.Paired B k m W)
    (F : GField) (hi : F ≤ T.K k) : IsSpectrum (ramPrimes F) (frobLaw F) := by
  obtain ⟨Y, E, P, r⟩ := pair.relay fullM.toMedium hm hw
  rw [← Hub.reed_ofReed Y E] at r
  obtain ⟨D, _, down⟩ := r.down (Hub.covers_ofReed Y E) hi
  have : B.R.Ambient := ambient
  exact (down.active fullM hi).spectrum (standardGood _) down.full.toValid.r_pos hw

/-- After fullness, positive paired witnesses need only cover each field.
The covering level, axes and width can all vary with the field. -/
theorem curvyCofinal (fullM : M.Full)
    (cover : ∀ F : GField, ∃ (k : ℕ) (m : o.Axes) (W : o.Width),
      F ≤ T.K k ∧ 0 < m.ρ ∧ 0 < W.w ∧ M.Paired B k m W)
    (F : GField) : IsSpectrum (ramPrimes F) (frobLaw F) := by
  obtain ⟨_, _, _, hi, hm, hw, p⟩ := cover F
  exact curvyOneLevel fullM hm hw p F hi

#print axioms curvyOneLevel
#print axioms curvyCofinal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
