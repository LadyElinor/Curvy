import Lean.Environment
import Lean.Util.Path

/-! Inspect the actual kernel declarations in a private import, including opaque
    values. This is a reference graph. Use leanchecker separately for replay. -/

open Lean

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.checked.get.find? n | throw <| IO.userError s!"missing constant {n}"
  return ci

def main (args : List String) : IO Unit := do
  let mod :: src :: queries := args | throw <| IO.userError "MODULE THEOREM [TARGET ...]"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (level := .private)
  let root := src.toName
  let .thmInfo _ ← get env root | throw <| IO.userError s!"expected a theorem at {root}"
  for q in queries do discard <| get env q.toName
  let mut queue := #[root]
  let mut parents : Std.HashMap Name (Name × String) := {}
  parents := parents.insert root (root, "root")
  let mut i := 0
  let mut axs := #[]
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let ci ← get env n
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      axs := axs.push n
    let body := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let ctors := match ci with
      | .inductInfo v => v.ctors.toArray
      | _ => #[]
    for (edge, refs) in [("body", body), ("type", ci.type.getUsedConstants), ("ctor", ctors)] do
      for child in refs.qsort Name.lt do
        unless parents.contains child do
          parents := parents.insert child (n, edge)
          queue := queue.push child
  IO.println s!"{root} declarations={queue.size} axioms={axs.qsort Name.lt}"
  for q in queries do
    let mut x := q.toName
    if !parents.contains x then
      IO.println s!"unreached {x}"
      continue
    let mut path := toString x
    while x != root do
      let (p, edge) := parents[x]!
      path := s!"{p} -{edge}-> {path}"
      x := p
    IO.println path
