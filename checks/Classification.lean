import MapFolding.Abstract

/-! Report the axioms of the joint classification after building the library. -/

open MapFolding.Common

#print axioms ThreeRows.Bounded.mapFolding_npComplete
#print axioms fixed_height_results
#print axioms twoRows_mem_P
#print axioms fixed_height_classification
#print axioms rectangle_npComplete
#print axioms MapFolding.Abstract.mapFolding

-- Follow the elaborated statement, including implicit arguments and instances,
-- through its definitions. Only the proof may depend on the implementation.
open Lean in
run_cmd do
  let main := ``MapFolding.Abstract.mapFolding
  for ax in ← collectAxioms main do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {main}"
  let env ← getEnv
  let mut pending := (← getConstInfo main).type.getUsedConstants.toList
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "unknown origin of {name}"
    let mod := env.header.moduleNames[idx]!
    if !(`MapFolding).isPrefixOf mod then continue
    unless mod == `MapFolding.Abstract do
      throwError "abstract statement depends on {name} from {mod}"
    for dep in (← getConstInfo name).getUsedConstantsAsSet do
      pending := dep :: pending
