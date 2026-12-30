import MapFolding.Common.Write
import MapFolding.Complexity.OneRow
import MapFolding.Complexity.Hardness
import MapFolding.Complexity.Junctions
import MapFolding.Complexity.Combine

/-! Fixed-height complexity results for the rectangular encoding.
The external replay in checks/ThreeRowTime.lean supplies the three-row
construction. Only the two-row implication depends on the time bound
for compiling the junction word. -/

namespace MapFolding.Common
open Cslib.Complexity Turing.MultiTapeTM

/-- The only data needed to emit the complete formula are the candidate
count and the four local tests at a single opening. Out-of-range indices
are never queried by the reduction. -/
theorem wordCNF_poly_of_oracle
    (r : Rules.RawOracle (List Junction × Nat))
    (poly : r.PolyTime (encProd (encList encJunction) encUnary))
    (agree : ∀ w : List Junction, ∀ e : Fin (w.length + 2),
      r.Agrees (w, e.val) (GluingCandidate.hornOracles w e)) :
    ComputableInPolyTime wordCNF (encList encJunction) encCNF := by
  unfold wordCNF
  refine Blocks.computableInPolyTime_combine
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_list encJunction)
      (ComputableInPolyTime.const 2))
    (Rules.computableInPolyTime_rawRefutationCNF r poly) ?_
  exact fun w e => Rules.rawRefutationCNF_eq (agree w e)

theorem small_height_mem_P {m : Nat} (hm : 1 ≤ m) (hm' : m ≤ 2)
    (poly : ComputableInPolyTime wordCNF (encList encJunction) encCNF) :
    {x | language m x} ∈ P encInput := by
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · exact oneRow_mem_P
  · exact twoRows_mem_P_of_wordCNF poly

end MapFolding.Common
