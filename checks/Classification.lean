import ThreeRowTime
import MapFolding.Classification

/-! Both results in a single environment, with the same language and encoding. -/

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM

theorem fixed_height_results :
    (∀ m, {x | language m x} ∈ NP encInput) ∧
    {x | language 1 x} ∈ P encInput ∧
    (∀ x, decideTwoRows x = true ↔ language 2 x) ∧
    ∀ m, 3 ≤ m → NPComplete encInput {x | language m x} :=
  ⟨MapFolding.Complexity.language_mem_NP, oneRow_mem_P, decideTwoRows_correct,
    fun _ hm => ThreeRows.Bounded.mapFolding_npComplete hm⟩

theorem fixed_height_classification :
    (∀ m, 1 ≤ m → m ≤ 2 → {x | language m x} ∈ P encInput) ∧
    (∀ m, 3 ≤ m → NPComplete encInput {x | language m x}) :=
  ⟨fun _ h h' => small_height_mem_P h h', fixed_height_results.2.2.2⟩

/-- Both dimensions may also be supplied as part of the input. -/
theorem rectangle_npComplete : NPComplete encRectangle rectangleLanguage :=
  rectangle_npComplete_of_threeRows (ThreeRows.Bounded.mapFolding_npComplete (m := 3) le_rfl).2

#print axioms fixed_height_results
#print axioms twoRows_mem_P
#print axioms fixed_height_classification
#print axioms rectangle_npComplete

end MapFolding.Common
