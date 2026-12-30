import MapFolding.Common.Write
import MapFolding.Complexity.OneRow
import MapFolding.Complexity.Rectangle
import MapFolding.Complexity.Hardness
import MapFolding.Complexity.Assemble
import MapFolding.Complexity.Caps
import MapFolding.Complexity.Links

/-! Fixed-height complexity results in the shared rectangular encoding.
See checks/Classification.lean for the joint theorem with the external
three-row construction. -/

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM GluingCandidate

theorem wordCNF_poly : ComputableInPolyTime wordCNF (encList encJunction) encCNF :=
  wordCNF_of_cap_link capTest linkTest capTest_poly linkTest_poly capTest_eq linkTest_eq

theorem twoRowsCNF_poly : ComputableInPolyTime twoRowsCNF encInput encCNF :=
  computableInPolyTime_twoRowsCNF_of_wordCNF wordCNF_poly

/-- The executable Boolean procedure itself has a multi-tape time certificate. -/
theorem decideTwoRows_poly : ComputableInPolyTime decideTwoRows encInput encBool :=
  ComputableInPolyTime.bool_not.comp (HornSAT.computableInPolyTime_solve.comp twoRowsCNF_poly)

theorem twoRows_mem_P : {x | language 2 x} ∈ P encInput :=
  twoRows_mem_P_of_compiler twoRowsCNF_poly

theorem small_height_mem_P {m : Nat} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    {x | language m x} ∈ P encInput :=
  mem_P_language_of_le hm hm' twoRows_mem_P

end MapFolding.Common
