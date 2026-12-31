import Curvy.Cubic.LocalLimit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean
#print axioms Curvy.LocalLimit.restrict_comp
#print axioms Curvy.LocalLimit.intertwine
#print axioms Curvy.LocalLimit.onto
#print axioms Curvy.LocalLimit.unit_iff
#print axioms Curvy.LocalLimit.observes
#print axioms Curvy.LocalLimit.observe_finer
#print axioms Curvy.LocalLimit.jets_zero
#print axioms Curvy.LocalLimit.packet_level
#print axioms Curvy.LocalLimit.arithmetic_unit
#print axioms Curvy.LocalLimit.bad_zero
#print axioms Curvy.LocalLimit.class_unit
#print axioms Curvy.LocalLimit.same_source
#print axioms Curvy.LocalLimit.misses_point
#print axioms Curvy.LocalLimit.not_onto
#print axioms Curvy.LocalLimit.no_comparison
#print axioms Curvy.LocalLimit.curve_numerator
#print axioms Curvy.LocalLimit.curve_witness
#print axioms Curvy.LocalLimit.curve_readout
#print axioms Curvy.LocalLimit.paired_level
#print axioms Curvy.LocalLimit.paired_unit
#print axioms Curvy.LocalLimit.paired_misses
#print axioms Curvy.LocalLimit.arithmetic_obstruction
#print axioms Curvy.LocalLimit.class_obstruction

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod == `Curvy.Cubic.LocalLimit then
      for decl in data.constNames do
        let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl} depends on unexpected axioms {unexpected}"
        checked := checked + 1
  if checked == 0 then throwError "No local-limit declarations checked"
  logInfo m!"Checked axiom dependencies of {checked} local-limit declarations"
