import Lean.CoreM
import Lean.Replay

/-! Replay the project's declarations in Lean's kernel with only the
external dependencies imported. Run after building the target modules.
This script is independent of the MapFolding library. -/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  -- Traverse the actual import graph, starting from the requested roots.
  let mut remaining :=
    if args.isEmpty then [`MapFolding.FastCorrectness] else args.map String.toName
  let mut seen : NameSet := {}
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut thms := 0
  let mut excluded := 0
  while let m :: tail := remaining do
    remaining := tail
    if seen.contains m then continue
    seen := seen.insert m
    if !(`MapFolding).isPrefixOf m then
      throw <| IO.userError s!"unexpected module {m}"
    let file ← findOLean m
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName file
      if ← part.pathExists then files := files.push part
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw <| IO.userError s!"empty olean {m}"
    count := count + 1
    for dep in data.imports do
      if (`MapFolding).isPrefixOf dep.module then
        remaining := dep.module :: remaining
      else if !external.contains dep then
        external := external.push dep
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"axiom in {m}: {ci.name}"
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        throw <| IO.userError s!"unproved declaration in {m}: {ci.name}"
      if ci.isUnsafe || ci.isPartial then excluded := excluded + 1
      if let .thmInfo _ := ci then thms := thms + 1
      decls := decls.insert ci.name ci
  IO.println s!"Loaded {count} modules, {decls.size} constants and {thms} theorem entries."
  IO.println s!"The kernel replay excludes {excluded} unsafe or partial declarations."
  -- Match Lean's replay checker. Only external declarations may be
  -- in the initial environment. The kernel checks the project itself.
  let (_, s) ← importModulesCore external |>.run
  let base ← finalizeImport s external {} 0 false false (isModule := true)
  for n in base.header.moduleNames do
    if (`MapFolding).isPrefixOf n then
      throw <| IO.userError s!"project declaration leaked through {n}"
  let checked ← base.toKernelEnv.replay decls
  for (n, ci) in decls do
    if !ci.isUnsafe && !ci.isPartial && (checked.find? n).isNone then
      throw <| IO.userError s!"no checked declaration for {n}"
  IO.println s!"Kernel replay succeeded over {external.size} external imports."
