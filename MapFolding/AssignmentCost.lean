import MapFolding.SearchCost

/-! Map-level word-RAM cost accounting for `solveAssignment`, closing the
polynomial-time bound from an `Assignment (n + 1)` directly to the cached
gluing search `solveWordCachedWork`.

Unit-cost word-RAM primitives counted explicitly in `TimeM Nat` (matching
`StripCost.lean` and `SearchCost.lean`):
- 1 unit per crease-table read (`mv.vertical 0 _`, `mv.vertical 1 _`,
  `mv.seam _`),
- 1 unit per word-sized arithmetic/index step or bounds check (`j.succ`,
  `start + 1`, loop termination check),
- 1 unit per Boolean operation or comparison (`^^`, `!`, `==`),
- 1 unit per conditional/option branch,
- 1 unit per cons-cell allocation (`dir :: rest`).

Traversing the `n` interior vertices left-to-right with early rejection on
the first even vertex takes at most `19 * n + 1` units, and dispatching to
`solveWordCachedWork` on a valid `n`-junction word gives a total degree-9
bound of `4000000020 * (n + 1) ^ 9`. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean

/-- Read the local junction labels of a two-row map and run the cached
gluing search if every junction is odd. -/
def solveAssignment {n : Nat} (mv : Assignment (n + 1)) : Bool :=
  (mv.junctions.map solveWordCached).getD false

/-- Read the four crease labels incident to interior vertex `j`:
1 unit each for the four crease accesses plus 1 unit for the `j.succ` index
increment (5 units total). -/
def readIncidentWork {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    TimeM Nat IncidentLabels := do
  let cut : Fin (n + 1 - 1) := Fin.cast (Nat.add_sub_cancel n 1).symm j
  TimeM.tick 1
  let north := mv.vertical 0 cut
  TimeM.tick 1
  let south := mv.vertical 1 cut
  TimeM.tick 1
  let eastIdx := j.succ
  TimeM.tick 1
  let east := mv.seam eastIdx
  TimeM.tick 1
  let west := mv.seam j.castSucc
  return ⟨north, south, east, west⟩

@[simp] theorem readIncidentWork_ret {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    (readIncidentWork mv j).ret = mv.incident j := rfl

@[simp] theorem readIncidentWork_time {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    (readIncidentWork mv j).time = 5 := rfl

/-- Test local Maekawa parity and classify an odd vertex into its minority
compass direction:
- 5 units for parity (`3` XORs + `1` negation + `1` branch), returning `none`
  early on even vertices;
- 4 additional units (`2` Boolean equality tests + `2` branches) on odd
  vertices to select `.north`, `.south`, `.east`, or `.west` (9 units max). -/
def classifyJunctionWork (x : IncidentLabels) : TimeM Nat (Option Junction) := do
  TimeM.tick 5
  if !x.odd then
    return none
  else
    TimeM.tick 2
    if x.north == x.west then
      TimeM.tick 2
      if x.south == x.west then return some .east else return some .south
    else
      TimeM.tick 2
      if x.south == x.west then return some .north else return some .west

@[simp] theorem classifyJunctionWork_ret (x : IncidentLabels) :
    (classifyJunctionWork x).ret = x.junction := by
  unfold classifyJunctionWork IncidentLabels.junction
  cases x.odd <;> cases (x.north == x.west) <;> cases (x.south == x.west) <;> rfl

theorem classifyJunctionWork_bound (x : IncidentLabels) :
    (classifyJunctionWork x).time ≤ 9 := by
  unfold classifyJunctionWork
  cases x.odd <;> cases (x.north == x.west) <;> cases (x.south == x.west) <;> decide

/-- Read and classify a single interior vertex `j` (at most 14 units). -/
def decodeVertexWork {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    TimeM Nat (Option Junction) := do
  let inc ← readIncidentWork mv j
  classifyJunctionWork inc

@[simp] theorem decodeVertexWork_ret {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    (decodeVertexWork mv j).ret = (mv.incident j).junction := by
  simp [decodeVertexWork]

theorem decodeVertexWork_bound {n : Nat} (mv : Assignment (n + 1)) (j : Fin n) :
    (decodeVertexWork mv j).time ≤ 14 := by
  simp only [decodeVertexWork, TimeM.time_bind, readIncidentWork_time, readIncidentWork_ret]
  have h := classifyJunctionWork_bound (mv.incident j)
  omega

/-- Left-to-right recursive scan of the remaining `rem` interior vertices
starting at index `start`, with early exit on the first even vertex.
Per vertex:
- 2 units for loop check and index increment,
- at most 14 units for `decodeVertexWork`,
- 1 unit to branch on the decoded vertex,
- 1 unit to branch on the recursive suffix,
- 1 unit to allocate the cons cell `dir :: rest` (at most 19 units/vertex),
plus 1 unit for the base-case termination check. -/
private def scanJunctionsWork {n : Nat} (mv : Assignment (n + 1)) :
    (start rem : Nat) → start + rem = n → TimeM Nat (Option (List Junction))
  | _, 0, _ => do
    TimeM.tick 1
    return some []
  | start, rem + 1, h => do
    TimeM.tick 2
    let j : Fin n := ⟨start, by omega⟩
    let step ← decodeVertexWork mv j
    TimeM.tick 1
    match step with
    | none => return none
    | some dir =>
      let tail ← scanJunctionsWork mv (start + 1) rem (by omega)
      TimeM.tick 1
      match tail with
      | none => return none
      | some rest =>
        TimeM.tick 1
        return some (dir :: rest)

private theorem scanJunctionsWork_ret {n : Nat} (mv : Assignment (n + 1)) :
    ∀ (start rem : Nat) (h : start + rem = n),
      (scanJunctionsWork mv start rem h).ret =
        ((List.finRange n).drop start).mapM (fun j => (mv.incident j).junction)
  | start, 0, h => by
    have hs : start = n := by omega
    subst hs
    have hdrop : (List.finRange start).drop start = [] :=
      List.drop_eq_nil_of_le (by simp)
    simp [scanJunctionsWork, hdrop]
  | start, rem + 1, h => by
    have hlt : start < (List.finRange n).length := by simp; omega
    have hdrop : (List.finRange n).drop start =
        (⟨start, by omega⟩ : Fin n) :: (List.finRange n).drop (start + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp
    rw [hdrop, List.mapM_cons]
    have ih := scanJunctionsWork_ret mv (start + 1) rem (by omega)
    simp only [scanJunctionsWork, TimeM.ret_bind, decodeVertexWork_ret]
    cases h1 : (mv.incident ⟨start, by omega⟩).junction with
    | none => rfl
    | some dir =>
      simp only [TimeM.ret_bind, ih]
      cases h2 : ((List.finRange n).drop (start + 1)).mapM (fun j => (mv.incident j).junction) with
      | none => rfl
      | some rest => rfl

private theorem scanJunctionsWork_bound {n : Nat} (mv : Assignment (n + 1)) :
    ∀ (start rem : Nat) (h : start + rem = n),
      (scanJunctionsWork mv start rem h).time ≤ 19 * rem + 1
  | _, 0, _ => by simp [scanJunctionsWork]
  | start, rem + 1, h => by
    have hv := decodeVertexWork_bound mv ⟨start, by omega⟩
    have ih := scanJunctionsWork_bound mv (start + 1) rem (by omega)
    simp only [scanJunctionsWork, TimeM.time_bind, TimeM.time_tick]
    cases (decodeVertexWork mv ⟨start, by omega⟩).ret with
    | none =>
      simp only [TimeM.time_pure]
      omega
    | some dir =>
      simp only [TimeM.time_bind, TimeM.time_tick]
      cases (scanJunctionsWork mv (start + 1) rem (by omega)).ret with
      | none =>
        simp only [TimeM.time_pure]
        omega
      | some rest =>
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        omega

private theorem scanJunctionsWork_length {n : Nat} (mv : Assignment (n + 1)) :
    ∀ (start rem : Nat) (h : start + rem = n) {word : List Junction},
      (scanJunctionsWork mv start rem h).ret = some word → word.length = rem
  | _, 0, _, word, hret => by
    simp [scanJunctionsWork] at hret
    subst hret
    rfl
  | start, rem + 1, h, word, hret => by
    simp only [scanJunctionsWork, TimeM.ret_bind] at hret
    cases h1 : (decodeVertexWork mv ⟨start, by omega⟩).ret with
    | none =>
      rw [h1] at hret
      simp at hret
    | some dir =>
      rw [h1] at hret
      simp only [TimeM.ret_bind] at hret
      cases h2 : (scanJunctionsWork mv (start + 1) rem (by omega)).ret with
      | none =>
        rw [h2] at hret
        simp at hret
      | some rest =>
        rw [h2] at hret
        simp only [TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq] at hret
        subst hret
        simp [scanJunctionsWork_length mv (start + 1) rem (by omega) h2]

/-- Costed left-to-right decoding of all `n` interior junctions of an
`Assignment (n + 1)` into its N/S/E/W compass word. -/
def decodeJunctionsWork {n : Nat} (mv : Assignment (n + 1)) :
    TimeM Nat (Option (List Junction)) :=
  scanJunctionsWork mv 0 n (Nat.zero_add n)

@[simp] theorem decodeJunctionsWork_ret {n : Nat} (mv : Assignment (n + 1)) :
    (decodeJunctionsWork mv).ret = mv.junctions := by
  simpa [decodeJunctionsWork, Assignment.junctions] using
    scanJunctionsWork_ret mv 0 n (Nat.zero_add n)

theorem decodeJunctionsWork_bound {n : Nat} (mv : Assignment (n + 1)) :
    (decodeJunctionsWork mv).time ≤ 19 * n + 1 :=
  scanJunctionsWork_bound mv 0 n (Nat.zero_add n)

theorem decodeJunctionsWork_length {n : Nat} (mv : Assignment (n + 1)) {word : List Junction}
    (h : (decodeJunctionsWork mv).ret = some word) : word.length = n :=
  scanJunctionsWork_length mv 0 n (Nat.zero_add n) h

/-- Metered end-to-end map-level flat-foldability decision procedure:
decodes the local junctions of `mv : Assignment (n + 1)` with explicit
word-RAM cost accounting and runs `solveWordCachedWork` if every vertex
is odd. -/
def solveAssignmentWork {n : Nat} (mv : Assignment (n + 1)) : TimeM Nat Bool := do
  let decoded ← decodeJunctionsWork mv
  TimeM.tick 1
  match decoded with
  | none => return false
  | some word => solveWordCachedWork word

@[simp] theorem solveAssignmentWork_ret {n : Nat} (mv : Assignment (n + 1)) :
    (solveAssignmentWork mv).ret = solveAssignment mv := by
  simp only [solveAssignmentWork, solveAssignment, TimeM.ret_bind, decodeJunctionsWork_ret]
  cases mv.junctions with
  | none => rfl
  | some word => exact solveWordCachedWork_refines word

/-- End-to-end degree-nine word-RAM work bound for `solveAssignmentWork`,
combining the linear `19 * n + 1` junction decode with the
`4000000000 * (n + 1) ^ 9` bound on `solveWordCachedWork`. -/
theorem solveAssignmentWork_polynomial {n : Nat} (mv : Assignment (n + 1)) :
    (solveAssignmentWork mv).time ≤ 4000000020 * (n + 1) ^ 9 := by
  have hdec := decodeJunctionsWork_bound mv
  have hpow : n + 1 ≤ (n + 1) ^ 9 := Nat.le_self_pow (by decide : 9 ≠ 0) (n + 1)
  have hlin : 19 * n + 2 ≤ 20 * (n + 1) ^ 9 := by omega
  simp only [solveAssignmentWork, TimeM.time_bind, TimeM.time_tick]
  cases h : (decodeJunctionsWork mv).ret with
  | none =>
    simp only [TimeM.time_pure]
    omega
  | some word =>
    dsimp only
    have hlen : word.length = n := decodeJunctionsWork_length mv h
    have hsolve : (solveWordCachedWork word).time ≤ 4000000000 * (n + 1) ^ 9 := by
      simpa only [hlen] using solveWordCachedWork_polynomial word
    omega

end MapFolding.GluingCandidate
