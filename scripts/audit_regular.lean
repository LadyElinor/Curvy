import Curvy.Cubic.Regular
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicField.Regular.eps_sign
#print axioms Curvy.CubicField.Regular.regular
#print axioms Curvy.CubicField.Regular.extract
#print axioms Curvy.CubicField.Regular.bijective
#print axioms Curvy.CubicField.Regular.decompose
#print axioms Curvy.CubicField.Regular.determinant
#print axioms Curvy.CubicField.Regular.good
#print axioms Curvy.CubicField.Regular.inclusion_injective
#print axioms Curvy.CubicField.Regular.fixed_iff
#print axioms Curvy.CubicField.Regular.restricted
#print axioms Curvy.CubicField.Regular.ramified
#print axioms Curvy.CubicField.Regular.local_factor
#print axioms Curvy.CubicField.Regular.regular_product

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.Regular then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No regular declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} regular declarations"
