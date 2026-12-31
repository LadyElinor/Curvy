import Curvy.Cubic.ResidueBridge
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicClassGroup.cubic_fixed
#print axioms Curvy.CubicClassGroup.residue_cases
#print axioms Curvy.CubicClassGroup.inert_agrees
#print axioms Curvy.CubicClassGroup.inert_ideal
#print axioms Curvy.CubicClassGroup.root_ideal_norm
#print axioms Curvy.CubicClassGroup.principal_iff_norm
#print axioms Curvy.CubicClassGroup.all_places_iff
#print axioms Curvy.CubicClassGroup.residue_product

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.ResidueBridge then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No residue-bridge declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} residue-bridge declarations"
