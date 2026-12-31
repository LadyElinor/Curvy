import Curvy.Cubic.HeckeCompletion
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicField.main_dual_euler
#print axioms Curvy.CubicField.left_reflected
#print axioms Curvy.CubicField.finite_determinant_ne_zero
#print axioms Curvy.CubicField.completionOfPair
#print axioms Curvy.CubicField.heckeRange_independent
#print axioms Curvy.CubicField.HeckeCompletion.graph
#print axioms Curvy.CubicField.HeckeCompletion.kernel
#print axioms Curvy.CubicField.HeckeCompletion.degreeOne
#print axioms Curvy.CubicField.heckeArch_log
#print axioms Curvy.CubicField.HeckeCompletion.packet_trace
#print axioms Curvy.CubicField.HeckeCompletion.window_independent
#print axioms Curvy.CubicField.HeckeCompletion.vanishes_on_boundary

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.HeckeCompletion then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No Hecke-completion declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} Hecke-completion declarations"
