import LeanChecker

/-! Use exactly the pinned compiler's replayFromImports on named modules.
Unlike the leanchecker CLI's prefix discovery, do not scan every Mathlib
artifact for each exact module name.  Each selected module is replayed
into an environment consisting of its imports. -/
open Lean

#eval show IO Unit from do
  let some names ← IO.getEnv "CURVY_EXACT_REPLAY" |
    throw (IO.userError "missing CURVY_EXACT_REPLAY")
  let args := names.splitOn " "
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "supply exact module names")
  for arg in args do
    let m := arg.toName
    if m.isAnonymous then throw (IO.userError s!"invalid module name: {arg}")
    replayFromImports m
    IO.println s!"PASS replay {m}"
