import Curvy.Cubic.HeightTrace
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.Contour.disk_estimate_of_orders
#print axioms Curvy.Contour.grid_gap_for
#print axioms Curvy.CubicField.HeckeCompletion.scaled_order
#print axioms Curvy.CubicField.HeckeCompletion.Growth.count
#print axioms Curvy.CubicField.HeckeCompletion.Growth.safe
#print axioms Curvy.CubicField.HeckeCompletion.Growth.horizontal
#print axioms Curvy.CubicField.HeckeCompletion.Growth.vertical_integrable
#print axioms Curvy.CubicField.HeckeCompletion.Growth.absolute
#print axioms Curvy.CubicField.HeckeCompletion.Growth.truncation
#print axioms Curvy.CubicField.HeckeCompletion.Growth.window_limit
#print axioms Curvy.CubicField.HeckeCompletion.Growth.rectangles
#print axioms Curvy.CubicField.HeckeCompletion.Growth.across_error
#print axioms Curvy.CubicField.HeckeCompletion.Growth.infinite_trace
#print axioms Curvy.CubicField.HeckeCompletion.growth_of_exterior_size
#print axioms Curvy.CubicField.HeckeCompletion.infinite_trace_of_exterior_size

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.HeightTrace || mod == `Curvy.DiskEstimate || mod == `Curvy.EdgeEstimate then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No height-trace declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} height-trace declarations"
