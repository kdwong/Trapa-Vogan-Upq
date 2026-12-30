import Lean.Replay

/-! Recheck the project declarations in the kernel, loading the common
external libraries only once. With --libraries, replay every imported
ABPTV, TauCeti, SharedGK, ClassicalFPP and AlgebraicFPP declaration as well. For split modules
read the private part containing the proof terms, as in FPP's Replay.lean.
With --used-libraries, retain the imported declarations in the transitive
dependency closure of the project declarations, including their types.  -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Upq
  let usedOnly := args.contains "--used-libraries"
  let library := args.contains "--libraries" || usedOnly
  let foundation (n : Name) :=
    [`LanglandsLean, `TauCeti, `SharedGK, `ClassicalFPP, `AlgebraicFPP].any (·.isPrefixOf n)
  -- The compatibility files and the Lie integration files can themselves
  -- import a foundation. Include them before constructing the base environment.
  let supporting (n : Name) :=
    [`Compat, `LieGroups, `DifferentialGeometry].any (·.isPrefixOf n)
  let included (n : Name) := root.isPrefixOf n || (library && (foundation n || supporting n))
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut imports : Array Import := #[]
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut external := 0
  let mut extra := 0
  let mut project : NameSet := {}
  let mut names : NameSet := {}
  let mut skipped : NameSet := {}
  let mut axioms : Array Name := #[]
  while let m :: ms := todo do
    todo := ms
    if seen.contains m then continue
    seen := seen.insert m
    if !included m then
      imports := imports.push { module := m }
      continue
    let file ← findOLean m
    let full := file.addExtension "private"
    let split ← full.pathExists
    let files := if split then #[file, file.addExtension "server", full] else #[file]
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data for {m}"
    unless data.isModule == split do throw <| IO.userError s!"Missing private data in {m}"
    if root.isPrefixOf m then count := count + 1
    else if foundation m then external := external + 1
    else extra := extra + 1
    for imp in data.imports do todo := imp.module :: todo
    for ci in data.constants do
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unproved declaration {ci.name}"
      if names.contains ci.name then
        if let some old := localDecls[ci.name]? then
          unless old.type == ci.type do throw <| IO.userError s!"Two types for {ci.name}"
        continue
      names := names.insert ci.name
      if root.isPrefixOf m then project := project.insert ci.name
      if let .axiomInfo _ := ci then
        unless root.isPrefixOf m do throw <| IO.userError s!"Library axiom {ci.name}"
        axioms := axioms.push ci.name
      if !ci.isUnsafe && !ci.isPartial then
        localDecls := localDecls.insert ci.name ci
      else skipped := skipped.insert ci.name
  unless localDecls.contains `Upq.theorem11 && localDecls.contains `Upq.first_signatures do
    throw <| IO.userError "The root must include both statements of Theorem 1.1."
  for n in [`Upq.UnitaryPair.finite_space, `Upq.UnitaryPair.envelopingDensity,
      `Upq.UnitaryPair.simpleQuotient, `Upq.UnitaryPair.compactSection,
      `Upq.Aq.Realized.ambientPresentation, `Upq.Aq.Realized.leviPresentation,
      `Upq.Aq.Realized.upperPresentation, `Upq.Aq.Realized.reductive, `Upq.Aq.Realized.connected,
      `Upq.Aq.Parabolic.induction_twist, `Upq.Aq.induction_exists, `Upq.Aq.Parabolic.cochain,
      `Upq.Aq.Parabolic.in_one_degree, `Upq.Aq.Parabolic.admissible,
      `Upq.theorem13, `Upq.weakly_fair_characters, `Upq.theorem13_explicit,
      `Upq.theorem13_degree, `Upq.theorem13_roots, `Upq.theorem13_characters,
      `Upq.theorem13_spectrum, `Upq.theorem13_image, `Upq.Aq.lemma301,
      `Upq.Aq.Parabolic.weakly_fair_unitary, `Upq.corollary14] do
    unless localDecls.contains n do
      throw <| IO.userError s!"The root is missing {n}."
  if library then
    for n in [`ClassicalFPP.InductionStage.compact_embedding, `ClassicalFPP.InductionStage.isolated_multiplicity,
        `ClassicalFPP.LieCochain.relativePairCochainTensorHomEquiv,
        `ClassicalFPP.GKCoordinates.Presentation.conjugate_inclusion] do
      unless localDecls.contains n do throw <| IO.userError s!"Missing library theorem {n}."
  if usedOnly then
    let mut needed : Std.HashMap Name ConstantInfo := {}
    let mut neededTodo := project.toList
    while let n :: ns := neededTodo do
      neededTodo := ns
      if needed.contains n then continue
      let some ci := localDecls[n]? | continue
      needed := needed.insert n ci
      for dep in ci.getUsedConstantsAsSet do neededTodo := dep :: neededTodo
      if let .inductInfo i := ci then
        neededTodo := i.all ++ neededTodo
    IO.println s!"Selected {needed.size} declarations in the dependency closure of the project."
    IO.println s!"{localDecls.size - needed.size} other declarations in the library modules are outside this closure."
    localDecls := needed
  let localCount := project.toList.countP localDecls.contains
  IO.println s!"Checking {localCount} declarations in {count} project modules."
  if library then
    IO.println s!"Checking {localDecls.size - localCount} declarations in {external} ABPTV, TauCeti and FPP modules."
  if library then IO.println s!"Included {extra} supporting modules in the library declaration count."
  IO.println s!"Omitted {skipped.toList.length} unsafe or partial declarations."
  for n in skipped do IO.println s!"  {n}"
  for (n, ci) in localDecls do
    for dep in ci.getUsedConstantsAsSet do
      if skipped.contains dep then
        throw <| IO.userError s!"Reference from {n} to omitted declaration {dep}"
  IO.println "No checked declaration refers to an omitted declaration."
  IO.println s!"The project declares {axioms.size} axioms."
  for n in axioms.qsort Name.quickLt do IO.println n
  (← IO.getStdout).flush
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  let already := env.allImportedModuleNames.filter included
  unless already.isEmpty do
    throw <| IO.userError s!"Inputs selected for replay are already present: {already}"
  let checked := (← env.replay localDecls).toKernelEnv
  for (n, ci) in localDecls do
    let some entry := checked.find? n | throw <| IO.userError s!"Missing declaration {n}"
    unless entry.type == ci.type do throw <| IO.userError s!"Type mismatch for {n}"
  IO.println "Kernel replay completed."
