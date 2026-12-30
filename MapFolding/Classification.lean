import MapFolding.Common.Write
import MapFolding.Complexity.OneRow
import MapFolding.Complexity.Rectangle
import MapFolding.Complexity.Hardness
import MapFolding.Complexity.Assemble
import MapFolding.Complexity.Caps
import MapFolding.Complexity.Links
import MapFolding.Complexity.ThreeRowTime

/-! Fixed-height and uniform complexity results for the shared rectangular
encoding. Both reductions use cslib-frontier's multitape machine model. -/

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

theorem fixed_height_results :
    (∀ m, {x | language m x} ∈ NP encInput) ∧
    {x | language 1 x} ∈ P encInput ∧
    (∀ x, decideTwoRows x = true ↔ language 2 x) ∧
    ∀ m, 3 ≤ m → NPComplete encInput {x | language m x} :=
  ⟨MapFolding.Complexity.language_mem_NP, oneRow_mem_P, decideTwoRows_correct,
    fun _ hm => ThreeRows.Bounded.mapFolding_npComplete hm⟩

/-- For each fixed positive height, map folding is in P up to height two
and NP-complete from height three onwards. -/
theorem fixed_height_classification :
    (∀ m, 1 ≤ m → m ≤ 2 → {x | language m x} ∈ P encInput) ∧
    (∀ m, 3 ≤ m → NPComplete encInput {x | language m x}) :=
  ⟨fun _ h h' => small_height_mem_P h h', fixed_height_results.2.2.2⟩

/-- Both dimensions may also be supplied as part of the input. -/
theorem rectangle_npComplete : NPComplete encRectangle rectangleLanguage :=
  rectangle_npComplete_of_threeRows (ThreeRows.Bounded.mapFolding_npComplete (m := 3) le_rfl).2

end MapFolding.Common
