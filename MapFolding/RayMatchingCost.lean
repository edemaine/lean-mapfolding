import MapFolding.RayMatching
import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sublist

/-! Machine-model and query bounds for the greedy stage of ray matching. -/

namespace MapFolding.RayMatching

open Turing.MultiTapeTM

/-- Once the cumulative turns have been attached to the rays, the greedy test
runs in polynomial time on a multitape Turing machine with any framed
encoding of an annotated ray. -/
theorem annotatedSubsequence_polyTime (enc : (Int × Ray) ↪ List Bool) :
    ComputableInPolyTime
      (fun p : List (Int × Ray) × List (Int × Ray) => p.1.isSublist p.2)
      (encProd (encList enc) (encList enc)) encBool :=
  ComputableInPolyTime.isSublist enc


/-- One query compares the annotated rays at the heads of the two lists. -/
inductive RayQuery : Type → Type where
  | equal (a b : Int × Ray) : RayQuery Bool

def answer {α : Type} : RayQuery α → α
  | .equal a b => a == b

private def matchQueries : List (Int × Ray) → List (Int × Ray) → Cslib.FreeM RayQuery Bool
  | [], _ => pure true
  | _ :: _, [] => pure false
  | a :: as, b :: bs => do
    let equal ← Cslib.FreeM.lift (.equal a b)
    if equal then matchQueries as bs else matchQueries (a :: as) bs
termination_by _ bottom => bottom.length

private theorem eval_matchQueries (top bottom : List (Int × Ray)) :
    (matchQueries top bottom).eval answer = top.isSublist bottom := by
  induction bottom generalizing top with
  | nil => cases top <;> simp [matchQueries, List.isSublist]
  | cons b bs ih =>
    cases top with
    | nil => simp [matchQueries, List.isSublist]
    | cons a as =>
      by_cases h : a = b <;> simp [matchQueries, List.isSublist, answer, h, ih]

private theorem matchQueries_bound (top bottom : List (Int × Ray)) :
    (matchQueries top bottom).countQueries answer ≤ bottom.length := by
  induction bottom generalizing top with
  | nil => cases top <;> simp [matchQueries]
  | cons b bs ih =>
    cases top with
    | nil => simp [matchQueries]
    | cons a as =>
      by_cases h : a = b
      · simpa [matchQueries, answer, h, Nat.add_comm 1] using Nat.add_le_add_left (ih as) 1
      · simpa [matchQueries, answer, h, Nat.add_comm 1] using Nat.add_le_add_left (ih (a :: as)) 1

/-- The edge checker with its annotated-ray comparisons exposed as CSLib queries. -/
def checkQueries (left right : Int) (top bottom : List Ray) : Cslib.FreeM RayQuery Bool := do
  let aligned ← matchQueries (annotate left top) (annotate 0 bottom)
  return aligned && decide (balance bottom = left + balance top + right)

theorem eval_checkQueries (left right : Int) (top bottom : List Ray) :
    (checkQueries left right top bottom).eval answer = check left right top bottom := by
  simp [checkQueries, check, eval_matchQueries]

/-- The greedy scan compares at most one ray pair per bottom ray. -/
theorem checkQueries_bound (left right : Int) (top bottom : List Ray) :
    (checkQueries left right top bottom).countQueries answer ≤ bottom.length := by
  have length_annotate (start : Int) (rays : List Ray) :
      (annotate start rays).length = rays.length := by
    induction rays generalizing start with
    | nil => rfl
    | cons r rs ih => simp [annotate, ih]
  simpa [checkQueries, length_annotate] using matchQueries_bound (annotate left top) (annotate 0 bottom)

open Cslib.Algorithms.Lean

/-- One visit and one addition for each ray in the balance scan. -/
def balanceWork : List Ray → TimeM Nat Int
  | [] => pure 0
  | r :: rest => do
    TimeM.tick 2
    return r.turn + (← balanceWork rest)

@[simp] theorem balanceWork_ret (rays : List Ray) : (balanceWork rays).ret = balance rays := by
  induction rays with
  | nil => rfl
  | cons r rest ih => simp [balanceWork, balance, ih]

@[simp] theorem balanceWork_time (rays : List Ray) : (balanceWork rays).time = 2 * rays.length := by
  induction rays with
  | nil => rfl
  | cons r rest ih => simp [balanceWork, ih]; omega

private def annotateWork (start : Int) : List Ray → TimeM Nat (List (Int × Ray))
  | [] => pure []
  | r :: rest => do
    TimeM.tick 2
    return (start, r) :: (← annotateWork (start + r.turn) rest)

@[simp] private theorem annotateWork_ret (start : Int) (rays : List Ray) :
    (annotateWork start rays).ret = annotate start rays := by
  induction rays generalizing start with
  | nil => rfl
  | cons r rest ih => simp [annotateWork, annotate, ih]

@[simp] private theorem annotateWork_time (start : Int) (rays : List Ray) :
    (annotateWork start rays).time = 2 * rays.length := by
  induction rays generalizing start with
  | nil => rfl
  | cons r rest ih => simp [annotateWork, ih]; omega

private def matchWork (top bottom : List (Int × Ray)) : TimeM Nat Bool :=
  ⟨(matchQueries top bottom).eval answer, (matchQueries top bottom).countQueries answer⟩

/-- The greedy strip checker in a unit-cost model for word-sized
arithmetic and comparisons, charging its list scans as well. -/
def checkWork (left right : Int) (top bottom : List Ray) : TimeM Nat Bool := do
  let top' ← annotateWork left top
  let bottom' ← annotateWork 0 bottom
  let matched ← matchWork top' bottom'
  TimeM.tick 1
  if !matched then return false
  let topBalance ← balanceWork top
  let bottomBalance ← balanceWork bottom
  TimeM.tick 3
  return decide (bottomBalance = left + topBalance + right)

@[simp] theorem checkWork_ret (left right : Int) (top bottom : List Ray) :
    (checkWork left right top bottom).ret = check left right top bottom := by
  cases r : (annotate left top).isSublist (annotate 0 bottom) <;>
    simp [checkWork, matchWork, check, eval_matchQueries, r]

theorem checkWork_time_le (left right : Int) (top bottom : List Ray) :
    (checkWork left right top bottom).time ≤ 4 * top.length + 5 * bottom.length + 4 := by
  have length_annotate (start : Int) (rays : List Ray) : (annotate start rays).length = rays.length := by
    induction rays generalizing start with
    | nil => rfl
    | cons r rs ih => simp [annotate, ih]
  have comparisons := matchQueries_bound (annotate left top) (annotate 0 bottom)
  rw [length_annotate] at comparisons
  cases r : (annotate left top).isSublist (annotate 0 bottom) <;>
    simp [checkWork, matchWork, eval_matchQueries, r] <;> omega

end MapFolding.RayMatching
