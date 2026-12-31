import Curvy.Cubic.ClassNumber229
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicClassGroup.discr229_fundamental
#print axioms Curvy.CubicClassGroup.integerEquiv
#print axioms Curvy.CubicClassGroup.integralBasis229
#print axioms Curvy.CubicClassGroup.degree229
#print axioms Curvy.CubicClassGroup.discriminant229
#print axioms Curvy.CubicClassGroup.complexPlaces229
#print axioms Curvy.CubicClassGroup.prime_quotient_root
#print axioms Curvy.CubicClassGroup.small_maximal_ideal
#print axioms Curvy.CubicClassGroup.generator_order
#print axioms Curvy.CubicClassGroup.small_ideal_class_in_generator
#print axioms Curvy.CubicClassGroup.classNumber229

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`Curvy.Cubic.ClassGroupIntegralBasis, `Curvy.Cubic.ClassGroupSmallIdeals,
    `Curvy.Cubic.ClassNumber229]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if modules.contains mod then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No new declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} declarations in the three new modules"
