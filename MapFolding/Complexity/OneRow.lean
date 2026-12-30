import MapFolding.Common.Encoding
import MapFolding.Common.OneRow
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# One-row map folding is in P

Every `1 × n` crease assignment is flat-foldable (`flatFoldable_oneRow`), so
membership in `language 1` reduces to checking that the width `n` is positive
and the label list has length `n - 1`. We certify this Boolean decider in
polynomial time under `encInput = encProd encUnary (encList encBool)` and deduce
`MapFolding.Common.oneRow_mem_P : {x | language 1 x} ∈ Cslib.Complexity.P encInput`.
-/

namespace MapFolding.Common

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- A `1 × n` instance belongs to `language 1` iff its width is positive and
its label list has length `n - 1`. -/
theorem language_one_iff (x : Input) :
    language 1 x ↔ 0 < x.1 ∧ x.2.length = x.1 - 1 := by
  simp [language, labelCount, flatFoldable_oneRow]

/-- Decision procedure for `1 × n` map folding: test that the width is positive
and the label list has length `width - 1`. -/
def decideOneRow (x : Input) : Bool :=
  decide (0 < x.1) && (x.2.length == x.1 - 1)

theorem decideOneRow_eq_true_iff (x : Input) :
    decideOneRow x = true ↔ language 1 x := by
  rw [language_one_iff]
  simp [decideOneRow]

/-- `decideOneRow` is computable in polynomial time under `encInput`. -/
theorem computableInPolyTime_decideOneRow :
    ComputableInPolyTime decideOneRow encInput encBool := by
  unfold decideOneRow encInput
  have hfst : ComputableInPolyTime (fun x : Input => x.1)
      (encProd encUnary (encList encBool)) encUnary :=
    fst encUnary (encList encBool)
  have hsnd : ComputableInPolyTime (fun x : Input => x.2)
      (encProd encUnary (encList encBool)) (encList encBool) :=
    snd encUnary (encList encBool)
  have hpos : ComputableInPolyTime (fun x : Input => decide (0 < x.1))
      (encProd encUnary (encList encBool)) encBool :=
    unary_lt' (const 0) hfst
  have hlen : ComputableInPolyTime (fun x : Input => x.2.length)
      (encProd encUnary (encList encBool)) encUnary :=
    length_list' hsnd
  have hsub : ComputableInPolyTime (fun x : Input => x.1 - 1)
      (encProd encUnary (encList encBool)) encUnary :=
    unary_sub' hfst (const 1)
  have heq : ComputableInPolyTime (fun x : Input => x.2.length == x.1 - 1)
      (encProd encUnary (encList encBool)) encBool :=
    unary_beq hlen hsub
  exact bool_and.comp (hpos.prod heq)

/-- One-row (`1 × n`) map folding is in `P` under `encInput`. -/
theorem oneRow_mem_P : {x | language 1 x} ∈ Cslib.Complexity.P encInput :=
  ⟨decideOneRow, computableInPolyTime_decideOneRow, fun x => (decideOneRow_eq_true_iff x).symm⟩

end MapFolding.Common
