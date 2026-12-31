import Curvy.Cubic.OrderTransfer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.CubicField.ExteriorComparison.shared_order
#print axioms Curvy.CubicField.ExteriorComparison.finite_comparison
#print axioms Curvy.CubicField.ExteriorComparison.graded_comparison

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.OrderTransfer then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No order-transfer declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} order-transfer declarations"
