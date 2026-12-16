import Curvy

-- The same fully expanded contract is checked by check_rh_release.py on Lean 4.34.1.
example : RiemannHypothesis ↔
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1/2 :=
  Iff.rfl

#print axioms Curvy.Descent.rh_iff_spectrum
#print axioms Curvy.Descent.oscillatory
#print axioms Curvy.Descent.oscillatory_iff
#print axioms Curvy.Descent.rh_iff_oscillatory
#print axioms Curvy.Descent.real_parameters
#print axioms Curvy.Descent.twisted_growth

#print axioms Curvy.Descent.evaluate
#print axioms Curvy.Descent.character
#print axioms Curvy.Descent.character_apply
#print axioms Curvy.Descent.length_pos
#print axioms Curvy.Descent.pairing
#print axioms Curvy.Descent.energy
#print axioms Curvy.Descent.pairing_self
#print axioms Curvy.Descent.energy_nonneg
#print axioms Curvy.Descent.energy_zero
#print axioms Curvy.Descent.energy_preserved
#print axioms Curvy.Descent.rh_iff_isometry

#print axioms Curvy.Descent.separates
#print axioms Curvy.Descent.simple
#print axioms Curvy.Descent.repeated_witness
#print axioms Curvy.Descent.divide_simple
#print axioms Curvy.Descent.separates_iff

#print axioms Curvy.Descent.translate
#print axioms Curvy.Descent.scalar
#print axioms Curvy.Descent.PositiveForm
#print axioms Curvy.Descent.enoughForms
#print axioms Curvy.Descent.form_zero
#print axioms Curvy.Descent.eigenvector
#print axioms Curvy.Descent.forms_force_rh
#print axioms Curvy.Descent.forms_force_simple
#print axioms Curvy.Descent.pointForm
#print axioms Curvy.Descent.forms_iff
