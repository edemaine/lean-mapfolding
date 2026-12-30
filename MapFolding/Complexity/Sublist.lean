import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-time computability of `List.isSublist`

This module proves that `List.isSublist` is computable in polynomial time for any type `α` with
`[BEq α] [LawfulBEq α]` and any binary encoding `enc : α ↪ List Bool`, without assuming
`Inhabited α` or any other extra structure.

The algorithm folds over the second list with the first list as accumulator, consuming a matching
head via `List.tail`, and tests whether the remaining accumulator is empty. Since each step never
increases the encoded accumulator length, `ComputableInPolyTime.foldl_of_bounded_growth` applies
with additive growth `0`.
-/

namespace MapFolding.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- One fold step for `List.isSublist`: drop the head of `acc` when it matches `b`.
When `acc` is empty, `acc.tail` is `[]`, so both branches return `[]`. -/
def sublistStep {α : Type} [BEq α] (acc : List α) (b : α) : List α :=
  if acc.headD b == b then acc.tail else acc

/-- Exact agreement between folding `sublistStep` over `l₂` from `l₁` and `List.isSublist`. -/
theorem foldl_sublistStep_isEmpty {α : Type} [BEq α] (l₁ l₂ : List α) :
    (l₂.foldl sublistStep l₁).isEmpty = l₁.isSublist l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ <;> rfl
  | cons b bs ih =>
    cases l₁ with
    | nil =>
      simpa [List.foldl_cons, sublistStep, List.isSublist] using ih []
    | cons a as =>
      simp only [List.foldl_cons, sublistStep, List.headD_cons, List.tail_cons, List.isSublist]
      rw [ih]
      by_cases h : (a == b) = true <;> simp [h]

/-- Each `sublistStep` never increases the encoded length of the accumulator list. -/
theorem length_encList_sublistStep_le {α : Type} [BEq α] (enc : α ↪ List Bool)
    (acc : List α) (b : α) :
    (encList enc (sublistStep acc b)).length ≤ (encList enc acc).length := by
  cases acc with
  | nil =>
    simp [sublistStep]
  | cons a as =>
    simp only [sublistStep, List.headD_cons, List.tail_cons]
    by_cases h : (a == b) = true
    · simp only [h, ↓reduceIte, encList_cons, List.length_append]
      exact Nat.le_add_left _ _
    · simp only [h]
      exact le_rfl

/-- The fold step `sublistStep` is computable in polynomial time using encoded equality. -/
theorem sublistStep_poly {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun q : List α × α => sublistStep q.1 q.2)
      (encProd (encList enc) enc) (encList enc) := by
  have hfst : ComputableInPolyTime (fun q : List α × α => q.1)
      (encProd (encList enc) enc) (encList enc) :=
    fst (encList enc) enc
  have hsnd : ComputableInPolyTime (fun q : List α × α => q.2)
      (encProd (encList enc) enc) enc :=
    snd (encList enc) enc
  have hhead : ComputableInPolyTime (fun q : List α × α => q.1.headD q.2)
      (encProd (encList enc) enc) enc :=
    listHeadDWithInput hfst hsnd
  have hcond : ComputableInPolyTime (fun q : List α × α => q.1.headD q.2 == q.2)
      (encProd (encList enc) enc) encBool :=
    ComputableInPolyTime.beq hhead hsnd
  have htail : ComputableInPolyTime (fun q : List α × α => q.1.tail)
      (encProd (encList enc) enc) (encList enc) :=
    (listTail enc).comp hfst
  exact hcond.ite htail hfst

/-- `List.isSublist` is computable in polynomial time for any lawful `BEq` type and encoding. -/
@[fun_prop]
theorem isSublist_poly {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => p.1.isSublist p.2)
      (encProd (encList enc) (encList enc)) encBool := by
  have hfold : ComputableInPolyTime
      (fun p : List α × List α => p.2.foldl sublistStep p.1)
      (encProd (encList enc) (encList enc)) (encList enc) :=
    foldl_of_bounded_growth
      (snd (encList enc) (encList enc))
      (fst (encList enc) (encList enc))
      (sublistStep_poly enc)
      (growth := 0)
      (fun state value => by
        simpa only [Nat.add_zero] using length_encList_sublistStep_le enc state value)
  have hempty : ComputableInPolyTime
      (fun p : List α × List α => (p.2.foldl sublistStep p.1).isEmpty)
      (encProd (encList enc) (encList enc)) encBool :=
    (listIsEmpty' enc).comp hfold
  exact hempty.of_enc_eq fun p => congrArg encBool (foldl_sublistStep_isEmpty p.1 p.2).symm

end MapFolding.Complexity
