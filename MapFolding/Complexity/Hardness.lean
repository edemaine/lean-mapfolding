import MapFolding.Complexity.Triples
import MapFolding.Complexity.GridOrder
import MapFolding.Complexity.Pad

/-! The interface to the three-row construction. The compiler must write the
actual rectangular input on the output tape. A bound on its width alone
does not imply this hypothesis. -/

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM

theorem npComplete_of_threeRows {m : Nat} (hm : 3 ≤ m)
    (hard : NPHard encInput {x | language 3 x}) :
    NPComplete encInput {x | language m x} :=
  ⟨MapFolding.Complexity.language_mem_NP m, npHard_language_of_le (by decide) hm hard⟩

theorem npComplete_of_triples {m : Nat} (hm : 3 ≤ m)
    (compile : Triples.Input → Input)
    (correct : ∀ s, Triples.satisfiable s ↔ language 3 (compile s))
    (poly : ComputableInPolyTime compile Triples.encInput encInput) :
    NPComplete encInput {x | language m x} :=
  npComplete_of_threeRows hm (Triples.language_npHard.trans ⟨compile, poly, correct⟩)

end MapFolding.Common
