import Lean.CoreM
import Lean.Replay

/-! Replay project declarations in Lean's kernel. A pass may import only
external dependencies and modules checked by previous passes in this run.
Run after building the target modules. -/

open Lean

def replayGroup (roots : List Name) (verified : NameSet) : IO NameSet := do
  IO.eprintln s!"Replaying {roots}"
  -- Traverse the actual import graph, starting from the requested roots.
  let mut remaining := roots
  let mut seen := verified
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
      if (`MapFolding).isPrefixOf dep.module && !verified.contains dep.module then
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
  IO.eprintln s!"Loaded {count} modules, {decls.size} constants and {thms} theorem entries."
  IO.eprintln s!"The kernel replay excludes {excluded} unsafe or partial declarations."
  -- An indirect import must not introduce any unchecked project module.
  let (_, s) ← importModulesCore external |>.run
  let base ← finalizeImport s external {} 0 false false (isModule := true)
  for n in base.header.moduleNames do
    if (`MapFolding).isPrefixOf n && !verified.contains n then
      throw <| IO.userError s!"project declaration leaked through {n}"
  let checked ← base.toKernelEnv.replay decls
  for (n, ci) in decls do
    if !ci.isUnsafe && !ci.isPartial && (checked.find? n).isNone then
      throw <| IO.userError s!"no checked declaration for {n}"
  IO.eprintln s!"Kernel replay succeeded over {external.size} imports."
  return seen

-- Release the kernel's working memory between large computations. Each
-- subprocess starts with no trusted project modules. Only accept its list
-- of checked modules after the whole subprocess has succeeded.
def replaySeparate (root : Name) : IO NameSet := do
  IO.eprintln s!"Starting independent replay of {root}"
  let result ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-j1", "-M2048", "--run", "checks/Replay.lean", "--group", root.toString]
  }
  IO.eprint result.stderr
  if result.exitCode != 0 then
    throw <| IO.userError s!"replay failed for {root}: {result.stdout}"
  let mut checked : NameSet := {}
  for line in result.stdout.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let m := line.trimAscii.toString.toName
    if !(`MapFolding.ThreeRows).isPrefixOf m then
      throw <| IO.userError s!"unexpected group output: {line}"
    checked := checked.insert m
  unless checked.contains root do
    throw <| IO.userError s!"missing replay result for {root}"
  return checked

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let ["--group", root] := args then
    let checked ← replayGroup [root.toName] {}
    for m in checked do IO.println m
    return
  let roots := if args.isEmpty then [`MapFolding.FastCorrectness] else args.map String.toName
  let mut verified : NameSet := {}
  -- Keep the largest kernel reductions and order certificates separate
  -- from each other and from the multitape machine library.
  if roots.any (fun n => n == `MapFolding || n == `MapFolding.Classification ||
      n == `MapFolding.Abstract || n == `MapFolding.AbstractBridge ||
      n == `MapFolding.Complexity.ThreeRowTime || n == `MapFolding.ThreeRows.UniformReduction) then
    for m in [`MapFolding.ThreeRows.TransferEast, `MapFolding.ThreeRows.TransferWest,
              `MapFolding.ThreeRows.SlotPairs, `MapFolding.ThreeRows.FrameChecks] do
      for n in ← replaySeparate m do verified := verified.insert n
  verified ← replayGroup roots verified
  IO.println s!"Verified {verified.size} project modules."
