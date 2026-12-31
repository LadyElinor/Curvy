import Curvy.Cubic.ClassGroupCertificates
import Curvy.Cubic.ClassGroupLocalFactors
import Curvy.Cubic.ClassGroupReduction
import Curvy.Cubic.ClassGroupMinkowski
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

#print axioms Curvy.CubicClassGroup.norm_step
#print axioms Curvy.CubicClassGroup.descent_bounds
#print axioms Curvy.CubicClassGroup.small_norm_is_square
#print axioms Curvy.CubicClassGroup.norm_three_impossible
#print axioms Curvy.CubicClassGroup.norm_five_impossible
#print axioms Curvy.CubicClassGroup.cube_three
#print axioms Curvy.CubicClassGroup.mixed_three_five
#print axioms Curvy.CubicClassGroup.conjugate_three
#print axioms Curvy.CubicClassGroup.conjugate_five
#print axioms Curvy.CubicClassGroup.P31_proper
#print axioms Curvy.CubicClassGroup.P31_nonprincipal
#print axioms Curvy.CubicClassGroup.LocalType.cubic_factor
#print axioms Curvy.CubicClassGroup.LocalType.regular_factor
#print axioms Curvy.CubicClassGroup.actual_at_two
#print axioms Curvy.CubicClassGroup.actual_at_three
#print axioms Curvy.CubicClassGroup.actual_at_229
#print axioms Curvy.CubicClassGroup.actual_cubic_at_229
#print axioms Curvy.CubicClassGroup.ideal_class_order
#print axioms Curvy.CubicClassGroup.class_number_of_generation
#print axioms Curvy.CubicClassGroup.small_ideal_representative
#print axioms Curvy.CubicClassGroup.class_number_of_small_ideals

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`Curvy.Cubic.ClassGroupCertificates, `Curvy.Cubic.ClassGroupLocalFactors,
    `Curvy.Cubic.ClassGroupReduction, `Curvy.Cubic.ClassGroupMinkowski]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if modules.contains mod then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No new declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} declarations in the four new modules"
