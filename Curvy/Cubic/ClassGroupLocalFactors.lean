module

public import Curvy.Cubic.ClassGroupCertificates
public import Curvy.Cubic.Returns

/-! # Tie the polynomial factorization table to the concrete prime circles. -/

@[expose] public section
namespace Curvy.CubicClassGroup
open Curvy.CubicField

theorem actual_at_two (X : ℂ) :
    euler p₂ X = LocalType.transposition.artin X :=
  two.2.2.2 X

theorem actual_at_three (X : ℂ) :
    euler p₃ X = LocalType.threeCycle.artin X :=
  three.2.2.2.2 X

theorem actual_at_229 (X : ℂ) :
    euler bad X = LocalType.ramified.artin X :=
  at_229.2 X

theorem actual_cubic_at_229 (X : ℂ) :
    (1-X)*euler bad X = LocalType.ramified.cubic X := by
  rw [actual_at_229, LocalType.cubic_factor]

end Curvy.CubicClassGroup
