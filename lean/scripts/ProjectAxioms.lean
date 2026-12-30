import Lean

/-! Determine the Upq axioms occurring transitively in the named theorem
declarations. References in their types are included. Traverse private and
auxiliary declarations as well, even though their names are not compared.
The imported libraries precede Upq and cannot depend on the Upq axioms. -/

open Lean

/-- All names whose dependencies lead to a given declaration. -/
private def reaches (uses : Std.HashMap Name NameSet) (a : Name)
    (omitName : Name := .anonymous) : NameSet := Id.run do
  let mut work := [a]
  let mut found : NameSet := {}
  while let n :: more := work do
    work := more
    if n == omitName || found.contains n then continue
    found := found.insert n
    for t in uses.getD n {} do work := t :: work
  return found

def main (args : List String) : IO Unit := do
  let [output] := args | throw <| IO.userError "Provide a destination for the table."
  initSearchPath (← findSysroot)
  let mut todo := [`Upq]
  let mut seen : NameSet := {}
  let mut thms : Std.HashMap Name Name := {}
  let mut uses : Std.HashMap Name NameSet := {}
  let mut axioms : NameSet := {}
  while let m :: ms := todo do
    todo := ms
    if seen.contains m || !(`Upq).isPrefixOf m then continue
    seen := seen.insert m
    let file ← findOLean m
    let full := file.addExtension "private"
    let files := if ← full.pathExists then #[file, file.addExtension "server", full] else #[file]
    let some (data, _) := (← readModuleDataParts files).back?
      | throw <| IO.userError s!"Missing data for {m}"
    for imp in data.imports do todo := imp.module :: todo
    for ci in data.constants do
      if let .axiomInfo _ := ci then axioms := axioms.insert ci.name
      if let .thmInfo _ := ci then
        unless isPrivateName ci.name || ci.name.isInternalDetail || ci.name.hasMacroScopes do
          thms := thms.insert ci.name m
      for dep in ci.getUsedConstantsAsSet do
        if dep == `sorryAx then throw <| IO.userError s!"Unproved declaration {ci.name}"
        uses := uses.insert dep ((uses.getD dep {}).insert ci.name)
  let mut required : Std.HashMap Name NameSet := {}
  for a in axioms do
    for n in reaches uses a do
      required := required.insert n ((required.getD n {}).insert a)
  -- Check whether every path to compactResolution passes through the
  -- previously established lifting theorem for compact invariants.
  let viaOther := reaches uses `Upq.External.compactResolution `Upq.Compact.reynolds
  let mut rows : Array String := #[]
  for (n, m) in thms do
    let axiomsUsed := required.getD n {}
    let deps := axiomsUsed.toList.map toString
    let via := if !axiomsUsed.contains `Upq.External.compactResolution then ""
      else if viaOther.contains n then "other path" else "via Compact.reynolds"
    rows := rows.push s!"{m}\t{n}\t{String.intercalate ", " (deps.mergeSort (· < ·))}\t{via}"
  let h ← IO.FS.Handle.mk output .write
  h.putStrLn "module\ttheorem\tassumptions\tcompact_resolution"
  for row in rows.qsort (· < ·) do h.putStrLn row
  h.flush
  IO.println s!"{seen.toList.length} modules, {axioms.toList.length} project axioms and {rows.size} named theorem declarations."
