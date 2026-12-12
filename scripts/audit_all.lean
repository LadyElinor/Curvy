import Curvy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Check declarations by their defining module, including declarations outside
   the Curvy namespace. The topic-specific reports are for human inspection. -/
open Lean

run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    unless (`Curvy).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constNames do
      let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
      unless unexpected.isEmpty do
        throwError "{mod}: {decl} depends on unexpected axioms {unexpected}"
      count := count + 1
  if count == 0 then throwError "No Curvy declarations found"
  for path in ← System.FilePath.walkDir "Curvy" do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless header.moduleNames.contains mod do
        throwError "{path} is unreachable from the Curvy root"
  logInfo m!"Checked axiom dependencies of {count} declarations in {modules} Curvy modules"
