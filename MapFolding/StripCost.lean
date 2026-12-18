import MapFolding.GluingOracle
import MapFolding.RayMatchingCost

/-! Cost of the gluing oracles in a word-RAM model. List traversals are
charged by visited cells. A word-sized comparison, arithmetic operation,
or array access has unit cost. Fixed-size straight-line blocks are
charged together, using upper bounds. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean RayMatching

private abbrev Work := TimeM Nat

private def readRays : List Junction → Work (Option (List Ray))
  | [] => pure (some [])
  | j :: rest => do
    TimeM.tick 2
    match toRay j with
    | none => return none
    | some r => return (← readRays rest).map (r :: ·)

@[simp] private theorem readRays_ret (letters : List Junction) :
    (readRays letters).ret = letters.mapM toRay := by
  induction letters with
  | nil => rfl
  | cons j rest ih =>
    cases h : toRay j <;> simp [readRays, List.mapM_cons, h, ih]
    cases rest.mapM toRay <;> rfl

private theorem readRays_bound (letters : List Junction) :
    (readRays letters).time ≤ 2 * letters.length := by
  induction letters with
  | nil => simp [readRays]
  | cons j rest ih =>
    cases h : toRay j <;> simp [readRays, h]
    omega

private theorem readRays_length {letters : List Junction} {rays : List Ray}
    (read : (readRays letters).ret = some rays) : rays.length = letters.length := by
  induction letters generalizing rays with
  | nil => simp [readRays] at read; simp [← read]
  | cons j rest ih =>
    simp only [readRays, TimeM.ret_bind] at read
    cases r : toRay j <;> rw [r] at read
    · contradiction
    rename_i ray
    change (readRays rest).ret.map (ray :: ·) = some rays at read
    cases next : (readRays rest).ret with
    | none => rw [next] at read; contradiction
    | some tail =>
      rw [next, Option.map_some, Option.some.injEq] at read
      rw [← read, List.length_cons, ih next, List.length_cons]

private def orientRaysWork (rightward : Bool) (block : List Junction) : Work (Option (List Ray)) := do
  let decoded ← readRays block
  if rightward then return decoded
  match decoded with
  | none => return none
  | some rays =>
    TimeM.tick rays.length
    return some rays.reverse

@[simp] private theorem orientRaysWork_ret (rightward : Bool) (block : List Junction) :
    (orientRaysWork rightward block).ret =
      (block.mapM toRay >>= fun rays => some (if rightward then rays else rays.reverse)) := by
  cases rightward <;> cases h : block.mapM toRay <;> simp [orientRaysWork, h]

private theorem orientRaysWork_bound (rightward : Bool) (block : List Junction) :
    (orientRaysWork rightward block).time ≤ 3 * block.length := by
  have scanned := readRays_bound block
  cases h : (readRays block).ret with
  | none => cases rightward <;> (simp only [orientRaysWork, TimeM.time_bind, h, TimeM.time_pure,
      Bool.false_eq_true, ↓reduceIte]; omega)
  | some rays =>
    have size := readRays_length h
    cases rightward <;> (simp only [orientRaysWork, TimeM.time_bind, h, TimeM.time_pure,
      TimeM.time_tick, Bool.false_eq_true, ↓reduceIte]; omega)

private def runSliceWork (word : List Junction) (left right : Fin (word.length + 1)) :
    Work (Option (List Ray)) := do
  let first := min left.val right.val
  let last := max left.val right.val
  let lr := goingRight word first
  -- Take and count the direction prefix, then test the slice endpoints.
  TimeM.tick (2 * first + 6)
  if (if lr then left.val ≤ right.val else right.val ≤ left.val) then
    -- The drop and take use at most last visits in total.
    TimeM.tick last
    orientRaysWork lr ((word.drop first).take (last - first))
  else return none

@[simp] private theorem runSliceWork_ret (word : List Junction) (left right : Fin (word.length + 1)) :
    (runSliceWork word left right).ret = runSlice word left right := by
  cases dir : goingRight word (min left.val right.val) <;> simp [runSliceWork, runSlice, dir]
  all_goals split <;> simp

private theorem runSliceWork_bound (word : List Junction) (left right : Fin (word.length + 1)) :
    (runSliceWork word left right).time ≤ 8 * (word.length + 1) := by
  let block := (word.drop (min left.val right.val)).take (max left.val right.val - min left.val right.val)
  have hi : max left.val right.val ≤ word.length := max_le (Nat.le_of_lt_succ left.isLt) (Nat.le_of_lt_succ right.isLt)
  have lo : min left.val right.val ≤ word.length := min_le_max.trans hi
  have size : block.length ≤ word.length := (List.take_sublist _ _).length_le.trans
    (List.drop_sublist _ _).length_le
  have scanned (d : Bool) : (orientRaysWork d block).time ≤ 3 * word.length :=
    (orientRaysWork_bound d block).trans (Nat.mul_le_mul_left 3 size)
  cases dir : goingRight word (min left.val right.val) <;> simp [runSliceWork, dir]
  all_goals
    split
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have h := scanned false
      have h' := scanned true
      dsimp only [block] at h h'
      omega
    · simp only [TimeM.time_pure]
      omega

private theorem runSlice_length_le {word : List Junction} {a b : Fin (word.length + 1)} {rays : List Ray}
    (read : runSlice word a b = some rays) : rays.length ≤ word.length := by
  let block := (word.drop (min a.val b.val)).take (max a.val b.val - min a.val b.val)
  have small : block.length ≤ word.length := (List.take_sublist _ _).length_le.trans
    (List.drop_sublist _ _).length_le
  have measured : (runSliceWork word a b).ret = some rays := by simpa only [runSliceWork_ret]
  cases dir : goingRight word (min a.val b.val) <;> simp [runSliceWork, dir] at measured
  all_goals split at measured
  all_goals try contradiction
  all_goals
    simp only [TimeM.ret_bind, orientRaysWork_ret] at measured
    cases h : block.mapM toRay with
    | none =>
      dsimp only [block] at h
      simp [h] at measured
    | some result =>
      have len := readRays_length (by simpa only [readRays_ret] using h)
      dsimp only [block] at h
      simp [h] at measured
      rw [← measured]
      simpa [len] using small

private def boundarySliceWork (word : List Junction) (left right : Option (Fin (word.length + 1))) :
    Work (Option (Option (List Ray))) := do
  TimeM.tick 1
  match left, right with
  | some a, some b => return (← runSliceWork word a b).map some
  | none, none => return some none
  | _, _ => return none

@[simp] private theorem boundarySliceWork_ret (word : List Junction) (left right : Option (Fin (word.length + 1))) :
    (boundarySliceWork word left right).ret = boundarySlice word left right := by
  cases left <;> cases right <;> simp [boundarySliceWork, boundarySlice]

private theorem boundarySliceWork_bound (word : List Junction) (left right : Option (Fin (word.length + 1))) :
    (boundarySliceWork word left right).time ≤ 9 * (word.length + 1) := by
  cases left with
  | none => cases right <;> simp [boundarySliceWork] <;> omega
  | some a =>
    cases right with
    | none => simp [boundarySliceWork]; omega
    | some b => have bound := runSliceWork_bound word a b; simp [boundarySliceWork]; omega

private theorem boundarySlice_length_le {word : List Junction} {a b : Option (Fin (word.length + 1))}
    {rays : List Ray} (read : boundarySlice word a b = some (some rays)) : rays.length ≤ word.length := by
  cases a <;> cases b <;> simp [boundarySlice] at read
  next a b =>
    exact runSlice_length_le (word := word) (a := a) (b := b) (by
      cases r : runSlice word a b <;> simp [r] at read ⊢
      exact read)

private def readStripWork (word : List Junction) (left right : Mouth word.length) :
    Work (Option (Option (List Ray) × Option (List Ray))) := do
  TimeM.tick 2
  if left.rightward && !right.rightward then
    match ← boundarySliceWork word left.upper right.upper with
    | none => return none
    | some top =>
      return (← boundarySliceWork word left.lower right.lower).map (top, ·)
  else return none

@[simp] private theorem readStripWork_ret (word : List Junction) (left right : Mouth word.length) :
    (readStripWork word left right).ret = readStrip word left right := by
  cases h : left.rightward && !right.rightward <;> simp [readStripWork, readStrip, h]
  cases top : boundarySlice word left.upper right.upper <;> cases bot : boundarySlice word left.lower right.lower <;>
    simp [bot]

private theorem readStripWork_bound (word : List Junction) (left right : Mouth word.length) :
    (readStripWork word left right).time ≤ 20 * (word.length + 1) := by
  have top := boundarySliceWork_bound word left.upper right.upper
  have bottom := boundarySliceWork_bound word left.lower right.lower
  cases h : left.rightward && !right.rightward <;>
    cases r : boundarySlice word left.upper right.upper <;>
    simp [readStripWork, h, r] <;> omega

private def finiteTransitionWork (before after : GapState) (top bottom : List Ray) : Work Bool := do
  TimeM.tick 7
  match top with
  | [] => return decide (after = before.append ⟨true, (← balanceWork bottom)⟩)
  | _ :: _ =>
    let firstGap := (← balanceWork bottom) - (← balanceWork top) - after.net
    if after.covered && (before.append ⟨true, firstGap⟩).valid then
      checkWork firstGap after.net top bottom
    else return false

@[simp] private theorem finiteTransitionWork_ret (before after : GapState) (top bottom : List Ray) :
    (finiteTransitionWork before after top bottom).ret = checkFiniteTransition before after top bottom := by
  cases top <;> simp [finiteTransitionWork, checkFiniteTransition]
  split <;> simp_all

private theorem finiteTransitionWork_bound (before after : GapState) (top bottom : List Ray) :
    (finiteTransitionWork before after top bottom).time ≤ 6 * top.length + 7 * bottom.length + 11 := by
  have greedy := checkWork_time_le (balance bottom - balance top - after.net) after.net top bottom
  cases top with
  | nil => simp [finiteTransitionWork]; omega
  | cons ray rest =>
    simp only [finiteTransitionWork, TimeM.time_bind, TimeM.time_tick, balanceWork_time,
      balanceWork_ret]
    split <;> simp_all <;> omega

private def finiteAtEndWork (before : GapState) (top bottom : List Ray) : Work Bool :=
  match top with
  | [] => do
    TimeM.tick 4
    return (before.append ⟨true, (← balanceWork bottom)⟩).valid
  | _ :: _ => finiteTransitionWork before ⟨true, 0⟩ top bottom

@[simp] private theorem finiteAtEndWork_ret (before : GapState) (top bottom : List Ray) :
    (finiteAtEndWork before top bottom).ret = checkFiniteAtEnd before top bottom := by
  cases top <;> simp [finiteAtEndWork, checkFiniteAtEnd]

private theorem finiteAtEndWork_bound (before : GapState) (top bottom : List Ray) :
    (finiteAtEndWork before top bottom).time ≤ 6 * top.length + 7 * bottom.length + 11 := by
  cases top with
  | nil => simp [finiteAtEndWork]; omega
  | cons r rest => exact finiteTransitionWork_bound _ _ _ _

/-- Costed strip oracle, including slicing both walls and testing the
coverage transition. -/
def checkFacingWork (word : List Junction) (left right : Mouth word.length) (before after : Option GapState) :
    Work Bool := do
  let strip ← readStripWork word left right
  let start := before.getD GapState.initial
  TimeM.tick 10
  match strip with
  | none => return false
  | some (none, _) => return true
  | some (some top, none) =>
    let finish := exposedTransition start top
    return match after with
      | none => finish.valid
      | some required => decide (finish = required)
  | some (some top, some bottom) =>
    match after with
    | none => finiteAtEndWork start top bottom
    | some required => finiteTransitionWork start required top bottom

@[simp] theorem checkFacingWork_ret (word : List Junction) (left right : Mouth word.length)
    (before after : Option GapState) :
    (checkFacingWork word left right before after).ret = checkFacingWithCoverage word left right before after := by
  simp only [checkFacingWork, checkFacingWithCoverage, TimeM.ret_bind, readStripWork_ret]
  rcases readStrip word left right with _ | ⟨_ | top, _ | bottom⟩ <;> cases after <;> simp

theorem checkFacingWork_bound (word : List Junction) (left right : Mouth word.length)
    (before after : Option GapState) :
    (checkFacingWork word left right before after).time ≤ 44 * (word.length + 1) := by
  have scan := readStripWork_bound word left right
  rcases read : readStrip word left right with _ | ⟨_ | top, _ | bottom⟩
  all_goals try (simp [checkFacingWork, read]; omega)
  have fields := readStrip_fields read
  have topLen := boundarySlice_length_le fields.2.2.1
  have botLen := boundarySlice_length_le fields.2.2.2
  cases after with
  | none =>
    have bound := finiteAtEndWork_bound (before.getD GapState.initial) top bottom
    simp [checkFacingWork, read]
    omega
  | some required =>
    have bound := finiteTransitionWork_bound (before.getD GapState.initial) required top bottom
    simp [checkFacingWork, read]
    omega

private def mouthWork (word : List Junction) (g : GluingCandidate word.length) (p : Port) :
    Work (Option (Mouth word.length)) := do
  -- The station lookup, its direction scan, and the mouth fields.
  TimeM.tick (12 * (word.length + 1))
  return mouth word g p

/-- Costed matching of the ports of two prepared candidates. -/
def checkPortsWork (word : List Junction) (v u : CandidateState word.length) (p q : Port) :
    Work Bool := do
  let a ← mouthWork word v.gluing p
  let b ← mouthWork word u.gluing q
  TimeM.tick 8
  match a, b with
  | some a, some b =>
    if a.rightward then checkFacingWork word a b (endpointState v p) (endpointState u q)
    else checkFacingWork word b a (endpointState u q) (endpointState v p)
  | _, _ => return false

@[simp] theorem checkPortsWork_ret (word : List Junction) (v u : CandidateState word.length) (p q : Port) :
    (checkPortsWork word v u p q).ret = checkPortsWithCoverage word v u p q := by
  cases a : mouth word v.gluing p <;> cases b : mouth word u.gluing q <;>
    simp [checkPortsWork, checkPortsWithCoverage, mouthWork, a, b]
  split <;> simp

theorem checkPortsWork_bound (word : List Junction) (v u : CandidateState word.length) (p q : Port) :
    (checkPortsWork word v u p q).time ≤ 76 * (word.length + 1) := by
  cases a : mouth word v.gluing p <;> cases b : mouth word u.gluing q <;>
    simp [checkPortsWork, mouthWork, a, b]
  all_goals try omega
  rename_i l r
  split
  · have := checkFacingWork_bound word l r (endpointState v p) (endpointState u q)
    omega
  · have := checkFacingWork_bound word r l (endpointState u q) (endpointState v p)
    omega

private def finiteCapWork (word : List Junction) (m : Mouth word.length) : Work (Option (Mouth word.length)) := do
  -- Each run-end scan uses a direction prefix and at most four linear
  -- passes in the chosen direction. The closing-turn lookup is linear.
  TimeM.tick (20 * (word.length + 1))
  return finiteCap word m

private def checkFiniteCapWork (word : List Junction) (g : CandidateState word.length) (p : Port) :
    Work Bool := do
  match ← mouthWork word g.gluing p with
  | none => return false
  | some m =>
    match ← finiteCapWork word m with
    | none => return false
    | some cap =>
      TimeM.tick 6
      if m.rightward then checkFacingWork word m cap (endpointState g p) none
      else checkFacingWork word cap m none (endpointState g p)

@[simp] private theorem checkFiniteCapWork_ret (word : List Junction) (g : CandidateState word.length) (p : Port) :
    (checkFiniteCapWork word g p).ret = checkFiniteCap word g p := by
  cases read : mouth word g.gluing p <;> simp [checkFiniteCapWork, checkFiniteCap, mouthWork, read]
  rename_i m
  cases close : finiteCap word m <;> simp [finiteCapWork, close]
  split <;> simp

private theorem checkFiniteCapWork_bound (word : List Junction) (g : CandidateState word.length) (p : Port) :
    (checkFiniteCapWork word g p).time ≤ 82 * (word.length + 1) := by
  cases read : mouth word g.gluing p <;> simp [checkFiniteCapWork, mouthWork, read]
  rename_i m
  cases close : finiteCap word m <;> simp [finiteCapWork, close]
  all_goals try omega
  rename_i cap
  split
  · have := checkFacingWork_bound word m cap (endpointState g p) none
    omega
  · have := checkFacingWork_bound word cap m none (endpointState g p)
    omega

private def openingStripWork (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) : Work Bool := do
  -- The opening lookup uses the same indexed read and direction prefix
  -- as an ordinary mouth. Its result is shared in this call.
  TimeM.tick (12 * (word.length + 1))
  let tip ← mouthWork word g.gluing p
  match incidentGaps word exterior, tip with
  | some (true, _, lower), some tip =>
    TimeM.tick 5
    if tip.lower.isNone then checkFacingWork word ⟨true, some lower, none, 0⟩ tip none (endpointState g p)
    else return false
  | _, _ => return false

@[simp] private theorem openingStripWork_ret (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) :
    (openingStripWork word exterior g p).ret = checkOpeningStrip word exterior g p := by
  simp only [openingStripWork, TimeM.ret_bind, checkOpeningStrip, mouthWork, TimeM.ret_pure]
  rcases incidentGaps word exterior with _ | ⟨_ | _, up, lower⟩ <;>
    cases h : mouth word g.gluing p <;> simp
  rename_i tip
  cases empty : tip.lower <;> simp_all

private theorem openingStripWork_bound (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) :
    (openingStripWork word exterior g p).time ≤ 73 * (word.length + 1) := by
  rcases read : incidentGaps word exterior with _ | ⟨_ | _, up, lower⟩ <;>
    cases h : mouth word g.gluing p <;> simp [openingStripWork, mouthWork, read, h]
  all_goals try omega
  rename_i tip
  split
  · have bound := checkFacingWork_bound word ⟨true, some lower, none, 0⟩ tip none (endpointState g p)
    omega
  · simp only [TimeM.time_pure]
    omega

/-- Costed closure of an inactive port, including tests for a finite cap
and for the lower opening. -/
def checkCapWork (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) : Work Bool := do
  if ← checkFiniteCapWork word g p then return true
  TimeM.tick 10
  if g.gluing.topGap.isNone && g.gluing.bottomGap.isNone &&
      (p == .opposite || (p == .lower && g.gluing.station == exterior)) then return true
  openingStripWork word exterior g p

@[simp] theorem checkCapWork_ret (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) :
    (checkCapWork word exterior g p).ret = checkCap word exterior g p := by
  cases c : checkFiniteCap word g p <;> simp [checkCapWork, checkCap, c]
  split <;> simp_all

theorem checkCapWork_bound (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) :
    (checkCapWork word exterior g p).time ≤ 165 * (word.length + 1) := by
  have finite := checkFiniteCapWork_bound word g p
  have opening := openingStripWork_bound word exterior g p
  cases c : checkFiniteCap word g p <;> simp [checkCapWork, c]
  all_goals try omega
  split <;> (try simp only [TimeM.time_pure]) <;> omega

end MapFolding.GluingCandidate
