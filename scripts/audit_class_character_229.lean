import Curvy.Cubic.ClassCharacter229
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicClassGroup.character229
#print axioms Curvy.CubicClassGroup.value_eq_one_iff
#print axioms Curvy.CubicClassGroup.split_three_ideals
#print axioms Curvy.CubicClassGroup.inert_two_maximal
#print axioms Curvy.CubicClassGroup.ramified_unique
#print axioms Curvy.CubicClassGroup.at_229_class
#print axioms Curvy.CubicClassGroup.characterBasis_cycle
#print axioms Curvy.CubicClassGroup.characterBasis_swap
#print axioms Curvy.CubicClassGroup.finite_regular_factor
#print axioms Curvy.CubicClassGroup.class_euler_product

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.ClassCharacter229 then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No class-character declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} class-character declarations"
