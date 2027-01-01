import Lean.Elab.ParseImportsFast
import Lean.Elab.Import

/- Run only with openai/math's pinned compiler, outside either Lake library.
   Follow OAI modules, retaining external imports as opaque leaves. -/
open Lean

def main (args : List String) : IO Unit := do
  let root :: seeds := args | throw (IO.userError "expected source root and modules")
  if seeds.isEmpty then throw (IO.userError "no roots")
  let mut pending := seeds.toArray
  let mut done : Std.HashSet String := {}
  while let some m := pending.back? do
    pending := pending.pop
    if done.contains m then continue
    done := done.insert m
    let path := root ++ "/" ++ m.replace "." "/" ++ ".lean"
    let src ← IO.FS.readFile path
    let h ← parseImports' src path
    let (header, _, msgs) ← Parser.parseHeader (Parser.mkInputContext src path)
    if msgs.hasErrors || h.imports != Elab.HeaderSyntax.imports header ||
        h.isModule != Elab.HeaderSyntax.isModule header then
      throw (IO.userError s!"header error or parser disagreement in {m}")
    let mut row := m
    for imp in h.imports do
      let child := imp.module.toString false
      row := row ++ "\t" ++ child
      if child.startsWith "OAI." || child == "OAI" then
        pending := pending.push child
    IO.println row
