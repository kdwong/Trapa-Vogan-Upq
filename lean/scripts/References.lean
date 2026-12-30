import Lean

/-! Direct uses of named library theorems. Inspect the values of the
declarations in each imported Upq module, including auxiliary proofs.
A use in a declaration type alone is not counted. -/

open Lean

def main (args : List String) : IO Unit := do
  let [output] := args | throw <| IO.userError "Provide a destination for the table."
  initSearchPath (← findSysroot)
  let mut todo := [`Upq]
  let mut seen : NameSet := {}
  let mut proofs : Std.HashMap Name Name := {}
  let mut uses : Std.HashMap Name NameSet := {}
  while let m :: ms := todo do
    todo := ms
    if seen.contains m then continue
    unless [`Upq, `LanglandsLean, `TauCeti, `SharedGK, `ClassicalFPP, `AlgebraicFPP].any
        (·.isPrefixOf m) do continue
    seen := seen.insert m
    let file ← findOLean m
    let full := file.addExtension "private"
    let files := if ← full.pathExists then #[file, file.addExtension "server", full] else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data for {m}"
    for imp in data.imports do todo := imp.module :: todo
    if (`Upq).isPrefixOf m then
      let mut ds : NameSet := {}
      for ci in data.constants do
        if let some v := ci.value? (allowOpaque := true) then
          ds := v.foldConsts ds fun n s => s.insert n
      uses := uses.insert m ds
    else
      for ci in data.constants do
        if let .thmInfo _ := ci then
          unless (privateToUserName ci.name).isInternalDetail do
            proofs := proofs.insert ci.name m
  let mut rows : Array String := #[]
  for (m, ds) in uses do
    for dep in ds do
      if let some owner := proofs[dep]? then
        rows := rows.push s!"{m}\t{owner}\t{privateToUserName dep}"
  let h ← IO.FS.Handle.mk output .write
  h.putStrLn "module\tlibrary\ttheorem"
  for row in rows.qsort (· < ·) do h.putStrLn row
  h.flush
  IO.println s!"{uses.size} project modules and {rows.size} uses of named library theorems."
