import MapFolding.FastSearch

/-! A linear allowance for simplifying the input before the cached search.
All passes in the metered program use a running counter. In particular
right folds reverse the input explicitly and pay for both traversals. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean

namespace Preprocess

private abbrev Work := TimeM Nat

private theorem push_length (j : Junction) (t : List Junction) :
    (push j t).length ≤ t.length + 1 := by
  cases t with
  | nil => exact le_rfl
  | cons k t =>
    simp only [push]
    split <;> simp
    omega

theorem cancel_length (w : List Junction) : (cancel w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons j t ih => exact (push_length j (cancel t)).trans (Nat.succ_le_succ ih)

private theorem drop_length (w : List Junction) : (dropTurns w).length ≤ w.length :=
  (List.dropWhile_sublist _).length_le

theorem core_length (w : List Junction) : (core w).length ≤ w.length := by
  unfold core trim
  rw [List.length_reverse]
  apply (drop_length _).trans
  rw [List.length_reverse]
  exact (drop_length _).trans (cancel_length _)

/-- Charge each step as it is taken. The accumulator carries both the
partial result and the number of operations so far. -/
private def pass {α : Type} (step : α → Junction → α) (k : Nat)
    (w : List Junction) (start : Work α) : Work α :=
  w.foldl (fun a j => do
    let state ← a
    TimeM.tick k
    return step state j) start

private theorem pass_eq {α : Type} (step : α → Junction → α) (k : Nat)
    (w : List Junction) (start : Work α) :
    pass step k w start = ⟨w.foldl step start.ret, start.time + k * w.length⟩ := by
  induction w generalizing start with
  | nil => exact TimeM.ext rfl (by simp [pass])
  | cons j t ih =>
    rw [pass, List.foldl_cons]
    unfold pass at ih
    rw [ih]
    apply TimeM.ext
    · rfl
    · simp only [TimeM.time_bind, TimeM.time_pure, TimeM.time_tick,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- One final test, and four units per element for the list test,
head and tail reads, and allocation of the reversed cell. -/
private def revWork (w : List Junction) : Work (List Junction) :=
  pass (fun acc j => j :: acc) 4 w ⟨[], 1⟩

private theorem rev_eq (w : List Junction) : revWork w = ⟨w.reverse, 1 + 4 * w.length⟩ := by
  simp only [revWork, pass_eq, List.foldl_flip_cons_eq_append', List.append_nil]

private def rightWork {α : Type} (step : Junction → α → α) (k : Nat)
    (w : List Junction) (init : α) : Work α := do
  let r ← revWork w
  pass (fun acc j => step j acc) k r ⟨init, 1⟩

private theorem right_eq {α : Type} (step : Junction → α → α) (k : Nat)
    (w : List Junction) (init : α) :
    rightWork step k w init = ⟨w.foldr step init, 2 + (4 + k) * w.length⟩ := by
  apply TimeM.ext
  · simp only [rightWork, TimeM.ret_bind, rev_eq, pass_eq, List.foldl_reverse]
  · simp only [rightWork, TimeM.time_bind, rev_eq, pass_eq, List.length_reverse, Nat.add_mul]
    omega

/-- Test the list and inspect the junction, its kind and the branch. -/
private def skipWork : List Junction → Nat → Work (List Junction)
  | [], n => ⟨[], n+1⟩
  | j :: t, n => if !j.switchWalls then skipWork t (n+4) else ⟨j :: t, n+4⟩

private theorem skip_spec (w : List Junction) (n : Nat) :
    (skipWork w n).ret = dropTurns w ∧ (skipWork w n).time ≤ n + 4 * w.length + 1 := by
  induction w generalizing n with
  | nil => simp [skipWork, dropTurns]
  | cons j t ih =>
    simp only [skipWork, dropTurns, List.dropWhile_cons, List.length_cons]
    split
    · obtain ⟨r, b⟩ := ih (n+4)
      exact ⟨r, by omega⟩
    · exact ⟨rfl, by dsimp; omega⟩

/-- Pay ten operations per cancellation step after reversal. This
covers reading both lists, testing the two letters and updating the
stack. Trimming scans the two ends in opposite directions. -/
def coreWork (w : List Junction) : TimeM Nat (List Junction) := do
  let c ← rightWork push 10 w []
  let l ← skipWork c 0
  let r ← revWork l
  let t ← skipWork r 0
  revWork t

theorem coreWork_spec (w : List Junction) :
    (coreWork w).ret = core w ∧ (coreWork w).time ≤ 30 * w.length + 6 := by
  have left := skip_spec (cancel w) 0
  have right := skip_spec (dropTurns (cancel w)).reverse 0
  have a := cancel_length w
  have b := drop_length (cancel w)
  have c := drop_length (dropTurns (cancel w)).reverse
  simp only [List.length_reverse] at right c
  have fold : w.foldr push [] = cancel w := rfl
  simp only [coreWork, TimeM.ret_bind, TimeM.time_bind, right_eq, rev_eq, fold,
    left.1, right.1]
  exact ⟨rfl, by omega⟩

/-- A summary step costs at most twelve units, including the list
reads, Boolean tests, summary update and allocation. -/
def searchWork (w : List Junction) : TimeM Nat Bool := do
  let s ← rightWork note 12 w {}
  TimeM.tick 2
  if s.adjacent then return false
  else if s.valley then solveWordCachedWork w
  else return true

theorem searchWork_spec (w : List Junction) :
    (searchWork w).ret = search w ∧
    (searchWork w).time ≤ 16 * w.length + 4 + 4000000000 * (w.length + 1)^9 := by
  have b := solveWordCachedWork_polynomial w
  have fold : w.foldr note {} = scan w := rfl
  cases a : (scan w).adjacent <;> cases v : (scan w).valley <;>
    simp only [searchWork, search, right_eq, fold, a, v, TimeM.ret_bind, TimeM.time_bind,
      TimeM.time_tick, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure,
      solveWordCachedWork_refines, true_and] <;> omega

theorem searchWork_linear (w : List Junction)
    (fast : (scan w).adjacent = true ∨ (scan w).valley = false) :
    (searchWork w).time ≤ 16 * w.length + 4 := by
  have fold : w.foldr note {} = scan w := rfl
  rcases fast with a | v
  · simp only [searchWork, right_eq, fold, a, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, ↓reduceIte]
    omega
  · cases a : (scan w).adjacent <;>
      simp only [searchWork, right_eq, fold, a, v, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, Bool.false_eq_true, ↓reduceIte] <;> omega

end Preprocess

open Preprocess

/-- The cached search only receives a word no longer than the input. -/
def solveWordFastWork (w : List Junction) : TimeM Nat Bool := do
  let u ← coreWork w
  searchWork u

theorem solveWordFastWork_spec (w : List Junction) :
    (solveWordFastWork w).ret = solveWordFast w ∧
    (solveWordFastWork w).time ≤ 46 * w.length + 10 + 4000000000 * ((core w).length + 1)^9 := by
  obtain ⟨hc, bc⟩ := coreWork_spec w
  obtain ⟨hs, bs⟩ := searchWork_spec (core w)
  have shorter := core_length w
  simp only [solveWordFastWork, TimeM.ret_bind, TimeM.time_bind, hc, hs]
  exact ⟨rfl, by omega⟩

theorem solveWordFastWork_linear (w : List Junction)
    (fast : (scan (core w)).adjacent = true ∨ (scan (core w)).valley = false) :
    (solveWordFastWork w).time ≤ 46 * w.length + 10 := by
  obtain ⟨hc, bc⟩ := coreWork_spec w
  have bs := searchWork_linear (core w) fast
  have shorter := core_length w
  simp only [solveWordFastWork, TimeM.time_bind, hc]
  omega

def solveAssignmentFastWork {n : Nat} (mv : Assignment (n+1)) : TimeM Nat Bool := do
  let decoded ← decodeJunctionsWork mv
  TimeM.tick 1
  match decoded with
  | none => return false
  | some w => solveWordFastWork w

/-- Only the length of the reduced word enters the degree-nine term. -/
theorem solveAssignmentFastWork_reduced {n k : Nat} (mv : Assignment (n+1))
    (short : ∀ w, mv.junctions = some w → (core w).length ≤ k) :
    (solveAssignmentFastWork mv).ret = solveAssignmentFast mv ∧
    (solveAssignmentFastWork mv).time ≤ 65 * n + 12 + 4000000000 * (k+1)^9 := by
  have d := decodeJunctionsWork_bound mv
  simp only [solveAssignmentFastWork, solveAssignmentFast, TimeM.ret_bind, TimeM.time_bind,
    TimeM.time_tick, ← decodeJunctionsWork_ret]
  cases h : (decodeJunctionsWork mv).ret with
  | none => exact ⟨rfl, by simp only [TimeM.time_pure]; omega⟩
  | some w =>
    have len := decodeJunctionsWork_length mv h
    have small := short w ((decodeJunctionsWork_ret mv).symm.trans h)
    have mono : ((core w).length + 1)^9 ≤ (k + 1)^9 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ small) 9
    obtain ⟨r, b⟩ := solveWordFastWork_spec w
    rw [len] at b
    exact ⟨r, by dsimp; omega⟩

theorem solveAssignmentFastWork_spec {n : Nat} (mv : Assignment (n+1)) :
    (solveAssignmentFastWork mv).ret = solveAssignmentFast mv ∧
    (solveAssignmentFastWork mv).time ≤ 65 * n + 12 + 4000000000 * (n+1)^9 := by
  apply solveAssignmentFastWork_reduced
  intro w h
  exact (core_length w).trans (decodeJunctionsWork_length mv ((decodeJunctionsWork_ret mv).trans h)).le

theorem solveAssignmentFastWork_linear {n : Nat} (mv : Assignment (n+1))
    (fast : ∀ w, mv.junctions = some w →
      (scan (core w)).adjacent = true ∨ (scan (core w)).valley = false) :
    (solveAssignmentFastWork mv).time ≤ 65 * n + 12 := by
  have d := decodeJunctionsWork_bound mv
  simp only [solveAssignmentFastWork, TimeM.time_bind, TimeM.time_tick]
  cases h : (decodeJunctionsWork mv).ret with
  | none => simp only [TimeM.time_pure]; omega
  | some w =>
    have len := decodeJunctionsWork_length mv h
    have b := solveWordFastWork_linear w (fast w ((decodeJunctionsWork_ret mv).symm.trans h))
    rw [len] at b
    dsimp
    omega

end MapFolding.GluingCandidate
