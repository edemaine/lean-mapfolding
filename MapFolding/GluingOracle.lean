import MapFolding.GapTransition
import MapFolding.GluingCandidate

/-! Extract the strip data at facing ports of two gluing candidates.
This is the local word test. A global realization must still make the
indicated boundary runs and their relative heights consistent. -/

namespace MapFolding.GluingCandidate

open RayMatching

/-- The two ports toward the incident centerline runs, and the port on the
other side of the gluing line. -/
inductive Port
  | upper | lower | opposite
  deriving DecidableEq

/-- A gap is finite when it belongs to one run. `none` denotes the unbounded
side of an exterior strip. -/
structure Mouth (n : Nat) where
  rightward : Bool
  upper : Option (Fin (n + 1))
  lower : Option (Fin (n + 1))
  offset : Int

/-- The finite gaps next to a station on its upper and lower incident run.
The Boolean identifies the side occupied by those runs. -/
def incidentGaps (word : List Junction) (q : Fin (word.length + 2)) :
    Option (Bool × Fin (word.length + 1) × Fin (word.length + 1)) :=
  if q.val = 0 then some (true, 0, 0)
  else if h : q.val = word.length + 1 then
    let last := Fin.last word.length
    some (!goingRight word last.val, last, last)
  else
    let before : Fin (word.length + 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
    let after : Fin (word.length + 1) := ⟨q.val, by have := q.isLt; omega⟩
    let side := !goingRight word before.val
    match word[before.val]? with
    | some .east => some (side, before, after)
    | some .west => some (side, after, before)
    | _ => none

/-- At a leftmost station both incident runs extend to the right. -/
def stationFacesRight (word : List Junction) (q : Fin (word.length + 2)) : Bool :=
  ((incidentGaps word q).map Prod.fst).getD false

/-- Read the two facing boundary gaps and the upper balance datum for a
candidate port. At an incident upper run the station is an actual end of
the gap, so that boundary contributes zero. -/
def mouth (word : List Junction) (g : GluingCandidate word.length) (p : Port) :
    Option (Mouth word.length) := do
  let (side, up, down) ← incidentGaps word g.station
  match p with
  | .upper => return ⟨side, g.topGap, some up, g.difference⟩
  | .lower => return ⟨side, some down, g.bottomGap, 0⟩
  | .opposite => return ⟨!side, g.topGap, g.bottomGap, g.difference⟩

/-- Decode the rays within a run. A turn terminates the run. -/
def toRay : Junction → Option Ray
  | .north => some .north
  | .south => some .south
  | _ => none

/-- Read a same-run slice in physical left-to-right order. A turn in the
slice, or gaps supplied in reversed physical order, makes it fail. -/
def runSlice (word : List Junction) (left right : Fin (word.length + 1)) :
    Option (List Ray) := do
  let first := min left.val right.val
  let last := max left.val right.val
  let lr := goingRight word first
  if (if lr then left.val ≤ right.val else right.val ≤ left.val) then
    let rays ← ((word.drop first).take (last - first)).mapM toRay
    return if lr then rays else rays.reverse
  else none

/-- Index a run of the compass word by the number of preceding turns. -/
def runNumber (word : List Junction) (gap : Nat) : Nat :=
  (word.take gap).countP (fun j => decide (j = .east ∨ j = .west))

private theorem no_turns_of_rays {block : List Junction} {rays : List Ray}
    (decoded : block.mapM toRay = some rays) :
    block.countP (fun j => decide (j = .east ∨ j = .west)) = 0 := by
  induction block generalizing rays with
  | nil => rfl
  | cons j rest ih =>
    cases j <;> cases tail : rest.mapM toRay <;> simp [List.mapM_cons, toRay, tail] at decoded
    all_goals exact ih tail

private theorem runNumber_of_ray_block {word : List Junction} {lo hi : Nat}
    (ordered : lo ≤ hi) {rays : List Ray}
    (decoded : ((word.drop lo).take (hi - lo)).mapM toRay = some rays) :
    runNumber word lo = runNumber word hi := by
  have eq : word.take hi = word.take lo ++ (word.drop lo).take (hi - lo) := by
    rw [← List.take_append_drop lo (word.take hi), List.take_take, Nat.min_eq_left ordered, List.drop_take]
  simp only [runNumber, eq, List.countP_append, no_turns_of_rays decoded, Nat.add_zero] at *

/-- A successful finite wall slice joins two gaps of the same run, in
the physical order prescribed by that run's direction. -/
theorem runSlice_span {word : List Junction} {left right : Fin (word.length + 1)} {rays : List Ray}
    (slice : runSlice word left right = some rays) :
    runNumber word left.val = runNumber word right.val ∧
      (if goingRight word left.val then left.val ≤ right.val else right.val ≤ left.val) := by
  let lo := min left.val right.val
  let hi := max left.val right.val
  let block := (word.drop lo).take (hi - lo)
  let rightward := goingRight word lo
  change (if (if rightward then left.val ≤ right.val else right.val ≤ left.val) then
    (block.mapM toRay).bind (fun letters => some (if rightward then letters else letters.reverse))
    else none) = some rays at slice
  have span : if rightward then left.val ≤ right.val else right.val ≤ left.val := by
    by_contra bad
    simp only [bad, ↓reduceIte, reduceCtorEq] at slice
  simp only [span, ↓reduceIte] at slice
  have decoded : ∃ letters, block.mapM toRay = some letters := by
    cases eq : block.mapM toRay with
    | none => simp [eq] at slice
    | some letters => exact ⟨letters, rfl⟩
  obtain ⟨letters, checked⟩ := decoded
  have whole := runNumber_of_ray_block (word := word) (lo := lo) (hi := hi) (min_le_max) checked
  have same : runNumber word left.val = runNumber word right.val := by
    rcases Nat.le_total left.val right.val with h | h
    · simpa [lo, hi, Nat.min_eq_left h, Nat.max_eq_right h] using whole
    · simpa [lo, hi, Nat.min_eq_right h, Nat.max_eq_left h] using whole.symm
  have dir : goingRight word left.val = rightward := by
    rcases Nat.le_total left.val right.val with h | h
    · simp [rightward, lo, Nat.min_eq_left h]
    · have rightSide : runNumber word left.val = runNumber word lo := by
        simpa [lo, Nat.min_eq_right h] using same
      exact congrArg (fun n : Nat => n % 2 == 0) rightSide
  exact ⟨same, dir ▸ span⟩

/-- For one boundary of a strip, both mouths must lie on a single finite
run or both must be unbounded. -/
def boundarySlice (word : List Junction)
    (left right : Option (Fin (word.length + 1))) : Option (Option (List Ray)) :=
  match left, right with
  | none, none => some none
  | some a, some b => (runSlice word a b).map some
  | _, _ => none

/-- Each boundary of a strip either joins gaps of a single run or is
unbounded at both mouths. -/
def WallSpan (word : List Junction) (left right : Option (Fin (word.length + 1))) : Prop :=
  match left, right with
  | none, none => True
  | some a, some b => runNumber word a.val = runNumber word b.val ∧
      (if goingRight word a.val then a.val ≤ b.val else b.val ≤ a.val)
  | _, _ => False

theorem boundarySlice_span {word : List Junction} {left right : Option (Fin (word.length + 1))}
    {rays : Option (List Ray)} (h : boundarySlice word left right = some rays) : WallSpan word left right := by
  cases left <;> cases right
  · trivial
  · simp [boundarySlice] at h
  · simp [boundarySlice] at h
  · rename_i a b
    cases run : runSlice word a b with
    | none => simp [boundarySlice, run] at h
    | some rays => exact runSlice_span run

/-- Extract the strip bounded by two mutually facing mouths. -/
def readStrip (word : List Junction) (left right : Mouth word.length) :
    Option (Option (List Ray) × Option (List Ray)) := do
  if left.rightward && !right.rightward then
    let top ← boundarySlice word left.upper right.upper
    let bottom ← boundarySlice word left.lower right.lower
    return (top, bottom)
  else none

/-- Reading a strip identifies its two wall slices and the horizontal
directions at its left and right mouths. -/
theorem readStrip_fields {word : List Junction} {left right : Mouth word.length}
    {top bottom : Option (List Ray)} (read : readStrip word left right = some (top, bottom)) :
    left.rightward = true ∧ right.rightward = false ∧
      boundarySlice word left.upper right.upper = some top ∧
      boundarySlice word left.lower right.lower = some bottom := by
  cases dl : left.rightward <;> cases dr : right.rightward <;>
    simp [readStrip, dl, dr] at read
  cases hu : boundarySlice word left.upper right.upper with
  | none => simp [hu] at read
  | some upper =>
    cases hl : boundarySlice word left.lower right.lower with
    | none => simp [hu, hl] at read
    | some lower =>
      obtain ⟨rfl, rfl⟩ : upper = top ∧ lower = bottom := by simpa [hu, hl] using read
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem readStrip_wall_spans {word : List Junction} {left right : Mouth word.length}
    {top bottom : Option (List Ray)} (read : readStrip word left right = some (top, bottom)) :
    WallSpan word left.upper right.upper ∧ WallSpan word left.lower right.lower := by
  obtain ⟨_, _, top, bottom⟩ := readStrip_fields read
  exact ⟨boundarySlice_span top, boundarySlice_span bottom⟩

/-- Finite strips use the greedy matcher. A strip with an unbounded boundary
has no marks on that boundary and no matching constraint across the strip. -/
def checkFacing (word : List Junction) (left right : Mouth word.length) : Bool :=
  match readStrip word left right with
  | none => false
  | some (some top, some bottom) =>
    (GluingStrip.mk left.offset right.offset top bottom).check
  | _ => true

theorem checkFacing_finite {word : List Junction} {left right : Mouth word.length}
    {top bottom : List Ray} (strip : readStrip word left right = some (some top, some bottom)) :
    checkFacing word left right = true ↔ Arrangable (-left.offset) right.offset top bottom := by
  rw [checkFacing, strip, GluingStrip.check_iff]

/-- Edge validity after the separator has chosen one port at each candidate. -/
def checkPorts (word : List Junction) (v u : GluingCandidate word.length) (p q : Port) :
    Bool :=
  match mouth word v p, mouth word u q with
  | some a, some b => if a.rightward then checkFacing word a b else checkFacing word b a
  | _, _ => false


/-- The extra bit records whether the upper marker gap was fully covered to
the left of the cut. -/
structure CandidateState (n : Nat) where
  gluing : GluingCandidate n
  covered : Bool

def CandidateState.all (n : Nat) : List (CandidateState n) :=
  (GluingCandidate.all n).flatMap fun g => [⟨g, true⟩, ⟨g, false⟩]

theorem CandidateState.length_all_bound (n : Nat) :
    (CandidateState.all n).length ≤ 32 * (n + 1) ^ 4 := by
  have h := GluingCandidate.length_all_bound n
  simp [CandidateState.all, List.length_flatMap, List.map_const']
  omega

/-- At an incident upper run endpoint the current gap is started or finished
there. An upper contact instead carries the prefix state of its upper gap. -/
def endpointState {n : Nat} (g : CandidateState n) (p : Port) : Option GapState :=
  match p with
  | .lower => none
  | .upper | .opposite => some ⟨g.covered, g.gluing.difference⟩

/-- Check a strip with coverage states. At the left run endpoint the incoming
state is empty. At the right run endpoint the outgoing gap must pass its
completed-gap check. -/
def checkFacingWithCoverage (word : List Junction) (left right : Mouth word.length)
    (before after : Option GapState) : Bool :=
  let start := before.getD GapState.initial
  match readStrip word left right with
  | none => false
  | some (none, _) => true
  | some (some top, none) =>
    let finish := exposedTransition start top
    match after with
    | none => finish.valid
    | some required => decide (finish = required)
  | some (some top, some bottom) =>
    match after with
    | none => checkFiniteAtEnd start top bottom
    | some required => checkFiniteTransition start required top bottom

/-- A successful check of a finite facing strip supplies positioned
rays and the boundary states used when adjoining the next strip. -/
theorem checkFacingWithCoverage_positioned {word : List Junction} {left right : Mouth word.length}
    {before after : Option GapState} {top bottom : List Ray}
    (strip : readStrip word left right = some (some top, some bottom))
    (checked : checkFacingWithCoverage word left right before after = true)
    (bottomMarks : List Mark) (bottomWord : bottomMarks.map Prod.snd = bottom)
    (ordered : bottomMarks.Pairwise (fun p q => p.1 < q.1)) :
    ∃ next topMarks, topMarks.map Prod.snd = top ∧
      PositionedTransition (before.getD GapState.initial) next topMarks bottomMarks ∧
      match after with
      | none => next.valid = true
      | some expected => next = expected := by
  cases after with
  | none =>
    have accepts : checkFiniteAtEnd (before.getD GapState.initial) top bottom = true := by
      simpa [checkFacingWithCoverage, strip] using checked
    obtain ⟨next, transition, finished⟩ := (checkFiniteAtEnd_iff _ _ _).mp accepts
    obtain ⟨topMarks, topWord, placed⟩ := transition.positioned bottomMarks bottomWord ordered
    exact ⟨next, topMarks, topWord, placed, finished⟩
  | some expected =>
    have accepts : checkFiniteTransition (before.getD GapState.initial) expected top bottom = true := by
      simpa [checkFacingWithCoverage, strip] using checked
    obtain ⟨topMarks, topWord, placed⟩ := ((checkFiniteTransition_iff _ _ _ _).mp accepts).positioned bottomMarks bottomWord ordered
    exact ⟨expected, topMarks, topWord, placed, rfl⟩

/-- Evaluate the strip between two selected ports of the hidden tree. -/
def checkPortsWithCoverage (word : List Junction)
    (v u : CandidateState word.length) (p q : Port) : Bool :=
  match mouth word v.gluing p, mouth word u.gluing q with
  | some a, some b =>
    if a.rightward then
      checkFacingWithCoverage word a b (endpointState v p) (endpointState u q)
    else
      checkFacingWithCoverage word b a (endpointState u q) (endpointState v p)
  | _, _ => false


/-- A checked port-to-port strip, with its mouths and marker words in
physical left-to-right order. -/
structure PortStrip (word : List Junction) (v u : CandidateState word.length) (p q : Port) where
  left : Mouth word.length
  right : Mouth word.length
  before : Option GapState
  after : Option GapState
  top : Option (List Ray)
  bottom : Option (List Ray)
  mouths :
    (mouth word v.gluing p = some left ∧ mouth word u.gluing q = some right ∧
        before = endpointState v p ∧ after = endpointState u q) ∨
      (mouth word v.gluing p = some right ∧ mouth word u.gluing q = some left ∧
        before = endpointState u q ∧ after = endpointState v p)
  read : readStrip word left right = some (top, bottom)
  checked : checkFacingWithCoverage word left right before after = true

theorem PortStrip.wall_spans {word : List Junction} {v u : CandidateState word.length} {p q : Port}
    (s : PortStrip word v u p q) :
    WallSpan word s.left.upper s.right.upper ∧ WallSpan word s.left.lower s.right.lower :=
  readStrip_wall_spans s.read

/-- Exchange the two candidate parameters and keep the physical order
of the mouths and ray words. -/
def PortStrip.swap {word : List Junction} {v u : CandidateState word.length} {p q : Port}
    (s : PortStrip word v u p q) : PortStrip word u v q p :=
  { s with
    mouths := s.mouths.elim
      (fun h => Or.inr ⟨h.2.1, h.1, h.2.2⟩)
      (fun h => Or.inl ⟨h.2.1, h.1, h.2.2⟩) }

/-- Place the top rays of a finite strip over fixed bottom rays, with
the recorded coverage and balance at both ends. -/
theorem PortStrip.position_finite {word : List Junction} {v u : CandidateState word.length} {p q : Port}
    (s : PortStrip word v u p q) {top bottom : List Ray} (upper : s.top = some top) (lower : s.bottom = some bottom)
    (placedBottom : List Mark) (bottomWord : placedBottom.map Prod.snd = bottom)
    (ordered : placedBottom.Pairwise (fun a b => a.1 < b.1)) :
    ∃ next placedTop, placedTop.map Prod.snd = top ∧
      PositionedTransition (s.before.getD GapState.initial) next placedTop placedBottom ∧
      match s.after with
      | none => next.valid = true
      | some expected => next = expected := by
  have read := s.read
  rw [upper, lower] at read
  exact checkFacingWithCoverage_positioned read s.checked placedBottom bottomWord ordered

/-- A checked facing pair supplies the two mouths and matching data
for the geometric strip. -/
theorem checkPortsWithCoverage_strip {word : List Junction}
    {v u : CandidateState word.length} {p q : Port}
    (checked : checkPortsWithCoverage word v u p q = true) :
    Nonempty (PortStrip word v u p q) := by
  cases vMouth : mouth word v.gluing p with
  | none => simp [checkPortsWithCoverage, vMouth] at checked
  | some a =>
    cases uMouth : mouth word u.gluing q with
    | none => simp [checkPortsWithCoverage, vMouth, uMouth] at checked
    | some b =>
      cases dir : a.rightward
      · have facing := by simpa only [checkPortsWithCoverage, vMouth, uMouth, dir, Bool.false_eq_true,
          ↓reduceIte] using checked
        cases strip : readStrip word b a with
        | none => simp [checkFacingWithCoverage, strip] at facing
        | some walls =>
          exact ⟨⟨b, a, endpointState u q, endpointState v p, walls.1, walls.2,
            Or.inr ⟨vMouth, uMouth, rfl, rfl⟩, strip, facing⟩⟩
      · have facing := by simpa only [checkPortsWithCoverage, vMouth, uMouth, dir, ↓reduceIte] using checked
        cases strip : readStrip word a b with
        | none => simp [checkFacingWithCoverage, strip] at facing
        | some walls =>
          exact ⟨⟨a, b, endpointState v p, endpointState u q, walls.1, walls.2,
            Or.inl ⟨vMouth, uMouth, rfl, rfl⟩, strip, facing⟩⟩

theorem checkPortsWithCoverage_symm {word : List Junction}
    (v u : CandidateState word.length) (p q : Port) :
    checkPortsWithCoverage word v u p q = checkPortsWithCoverage word u v q p := by
  cases vMouth : mouth word v.gluing p <;> cases uMouth : mouth word u.gluing q <;>
    simp only [checkPortsWithCoverage, vMouth, uMouth]
  rename_i a b
  cases da : a.rightward <;> cases db : b.rightward <;>
    simp [da, db, checkFacingWithCoverage, readStrip]

/-- End of a run as seen along one horizontally directed side of a mouth. -/
structure RunEnd (n : Nat) where
  station : Fin (n + 2)
  gap : Fin (n + 1)

/-- Scan from a gap to the next turn or endpoint along the chosen direction. -/
def runEnd (word : List Junction) (gap : Fin (word.length + 1))
    (rightward : Bool) : RunEnd word.length :=
  if rightward = goingRight word gap.val then
    let ahead := (word.drop gap.val).takeWhile (fun j => (toRay j).isSome)
    have bound : gap.val + ahead.length ≤ word.length := by
      have takeBound : ahead.length ≤ (word.drop gap.val).length := (List.takeWhile_sublist _).length_le
      simp only [List.length_drop] at takeBound
      have gapBound := gap.isLt
      omega
    ⟨⟨gap.val + ahead.length + 1, by omega⟩, ⟨gap.val + ahead.length, by omega⟩⟩
  else
    let ahead := (word.take gap.val).reverse.takeWhile (fun j => (toRay j).isSome)
    let i := gap.val - ahead.length
    have h : i ≤ word.length := by have := gap.isLt; dsimp [i]; omega
    ⟨⟨i, by omega⟩, ⟨i, by omega⟩⟩

/-- Moving through a letter stays on the same run at a ray and advances
one run at a turn. -/
theorem runNumber_step {word : List Junction} {i : Nat} (hi : i < word.length) :
    runNumber word (i + 1) = runNumber word i + if (toRay word[i]).isSome then 0 else 1 := by
  rw [runNumber, runNumber, List.take_succ_eq_append_getElem hi, List.countP_append]
  cases word[i] <;> simp [toRay]

private theorem takeWhile_no_turns (letters : List Junction) :
    ((letters.takeWhile (fun j => (toRay j).isSome)).countP
      (fun j => decide (j = .east ∨ j = .west))) = 0 := by
  rw [List.countP_eq_zero]
  intro j mem
  have ray := List.all_eq_true.mp (List.all_takeWhile (l := letters) (p := fun j => (toRay j).isSome)) j mem
  cases j <;> simp_all [toRay]

/-- The gap at the terminal station is on the run from which the scan starts. -/
theorem runEnd_same_run (word : List Junction) (gap : Fin (word.length + 1))
    (rightward : Bool) : runNumber word (runEnd word gap rightward).gap.val = runNumber word gap.val := by
  unfold runEnd
  split
  · let rest := word.drop gap.val
    let ahead := rest.takeWhile (fun j => (toRay j).isSome)
    change runNumber word (gap.val + ahead.length) = runNumber word gap.val
    have initial : ahead <+: rest := List.takeWhile_prefix _
    obtain ⟨tail, htail⟩ := initial
    have taken : rest.take ahead.length = ahead := by rw [← htail, List.take_left]
    rw [runNumber, runNumber, List.take_add]
    change ((word.take gap.val ++ rest.take ahead.length).countP _) = _
    rw [taken, List.countP_append, takeWhile_no_turns, Nat.add_zero]
  · let rev := (word.take gap.val).reverse
    let ahead := rev.takeWhile (fun j => (toRay j).isSome)
    change runNumber word (gap.val - ahead.length) = runNumber word gap.val
    have total : rev.length = gap.val := by simp [rev, Nat.min_eq_left (Nat.le_of_lt_succ gap.isLt)]
    have initial : ahead <+: rev := List.takeWhile_prefix _
    obtain ⟨rest, hrest⟩ := initial
    have length := congrArg List.length hrest
    simp only [List.length_append, total] at length
    have splitWord : word.take gap.val = rest.reverse ++ ahead.reverse := by
      simpa [rev, List.reverse_append] using congrArg List.reverse hrest.symm
    have first : word.take (gap.val - ahead.length) = rest.reverse := by
      have eq : gap.val - ahead.length = rest.reverse.length := by
        rw [List.length_reverse]
        omega
      calc
        _ = (word.take gap.val).take (gap.val - ahead.length) := by
          rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]
        _ = rest.reverse := by rw [splitWord, eq, List.take_left]
    simp only [runNumber, first, splitWord, List.countP_append, List.countP_reverse,
      show ahead.countP _ = 0 from takeWhile_no_turns rev, Nat.add_zero]

/-- The terminal station is at the finish of its last gap along the
traversal, or at the start of its first gap against the traversal. -/
theorem runEnd_side (word : List Junction) (gap : Fin (word.length + 1)) (rightward : Bool) :
    let stop := runEnd word gap rightward
    if rightward = goingRight word gap.val then gap.val ≤ stop.gap.val ∧ stop.station.val = stop.gap.val + 1
    else stop.gap.val ≤ gap.val ∧ stop.station.val = stop.gap.val := by
  by_cases direction : rightward = goingRight word gap.val
  · simp [runEnd, direction]
  · simp [runEnd, direction]

private theorem after_ray_prefix (letters : List Junction) :
    let count := (letters.takeWhile (fun j => (toRay j).isSome)).length
    (letters[count]?).all (fun j => (toRay j).isNone) = true := by
  let isRay := fun j => (toRay j).isSome
  let taken := letters.takeWhile isRay
  have parts : taken ++ letters.dropWhile isRay = letters := List.takeWhile_append_dropWhile
  have dropped : letters.drop taken.length = letters.dropWhile isRay := by
    conv_lhs => rw [← parts]
    exact List.drop_left
  have first : letters[taken.length]? = (letters.dropWhile isRay).head? := by
    rw [← dropped, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  change (letters[taken.length]?).all _ = true
  rw [first]
  have next := List.head?_dropWhile_not isRay letters
  cases h : (letters.dropWhile isRay).head? with
  | none => rfl
  | some j =>
    rw [h] at next
    cases j <;> simp [isRay, toRay] at next ⊢

private theorem station_of_nonray {word : List Junction} {s : Fin (word.length + 2)}
    (pos : 0 < s.val) (beforeEnd : s.val < word.length + 1)
    (turn : (word[s.val - 1]?).all (fun j => (toRay j).isNone) = true) : IsStation word s := by
  rw [List.getElem?_eq_getElem (by omega : s.val - 1 < word.length)] at turn
  have code := List.getElem?_eq_getElem (l := word) (by omega : s.val - 1 < word.length)
  cases h : word[s.val - 1] with
  | north | south => simp [h, toRay] at turn
  | east => exact Or.inr (Or.inr (Or.inl (code.trans (congrArg some h))))
  | west => exact Or.inr (Or.inr (Or.inr (code.trans (congrArg some h))))

/-- A run-end scan stops at a turn or a sheet endpoint for every word. -/
theorem runEnd_isStation (word : List Junction) (gap : Fin (word.length + 1)) (rightward : Bool) :
    IsStation word (runEnd word gap rightward).station := by
  let stop := runEnd word gap rightward
  by_cases start : stop.station = 0
  · exact Or.inl start
  by_cases finish : stop.station.val = word.length + 1
  · exact Or.inr (Or.inl finish)
  have bound := stop.station.isLt
  have pos : 0 < stop.station.val := by
    by_contra! h
    exact start (Fin.ext (Nat.eq_zero_of_le_zero h))
  apply station_of_nonray pos (by omega)
  by_cases direction : rightward = goingRight word gap.val
  · let ahead := (word.drop gap.val).takeWhile (fun j => (toRay j).isSome)
    have found : stop.station.val = gap.val + ahead.length + 1 := by simp [stop, runEnd, direction, ahead]
    rw [found, Nat.add_sub_cancel]
    simpa only [List.getElem?_drop] using after_ray_prefix (word.drop gap.val)
  · let scanned := (word.take gap.val).reverse
    let ahead := scanned.takeWhile (fun j => (toRay j).isSome)
    have found : stop.station.val = gap.val - ahead.length := by simp [stop, runEnd, direction, ahead, scanned]
    have len : (word.take gap.val).length = gap.val := by
      simp [Nat.min_eq_left (Nat.le_of_lt_succ gap.isLt)]
    have aheadBound : ahead.length < (word.take gap.val).length := by omega
    have eq : scanned[ahead.length]? = word[stop.station.val - 1]? := by
      rw [show scanned = (word.take gap.val).reverse from rfl, List.getElem?_reverse aheadBound,
        len, List.getElem?_take_of_lt (by omega)]
      congr 1
      omega
    rw [← eq]
    exact after_ray_prefix scanned

/-- A finite cap closes at a common turn of its two boundary runs. The upper
run is the incoming run at a downward turn and the outgoing run at an
upward turn. -/
def finiteCap (word : List Junction) (m : Mouth word.length) : Option (Mouth word.length) := do
  let upper ← m.upper
  let lower ← m.lower
  let u := runEnd word upper m.rightward
  let l := runEnd word lower m.rightward
  if u.station = l.station then
    let station := u.station.val
    let correctTurn :=
      match word[station - 1]? with
      | some .east => u.gap.val + 1 == station && l.gap.val == station
      | some .west => l.gap.val + 1 == station && u.gap.val == station
      | _ => false
    if correctTurn then return ⟨!m.rightward, some u.gap, some l.gap, 0⟩ else none
  else none

/-- The two finite walls of a cap end at the same turn, with their
upper and lower incident runs in the order prescribed by its letter. -/
theorem finiteCap_target {word : List Junction} {m cap : Mouth word.length}
    (closed : finiteCap word m = some cap) :
    ∃ upper lower, m.upper = some upper ∧ m.lower = some lower ∧
      let u := runEnd word upper m.rightward
      let l := runEnd word lower m.rightward
      u.station = l.station ∧ cap = ⟨!m.rightward, some u.gap, some l.gap, 0⟩ ∧
        ((word[u.station.val - 1]? = some .east ∧ u.gap.val + 1 = u.station.val ∧ l.gap.val = u.station.val) ∨
          (word[u.station.val - 1]? = some .west ∧ l.gap.val + 1 = u.station.val ∧ u.gap.val = u.station.val)) := by
  cases up : m.upper with
  | none => simp [finiteCap, up] at closed
  | some upper =>
    cases low : m.lower with
    | none => simp [finiteCap, up, low] at closed
    | some lower =>
      let u := runEnd word upper m.rightward
      let l := runEnd word lower m.rightward
      simp only [finiteCap, up, low] at closed
      change (if u.station = l.station then
        if (match word[u.station.val - 1]? with
          | some .east => u.gap.val + 1 == u.station.val && l.gap.val == u.station.val
          | some .west => l.gap.val + 1 == u.station.val && u.gap.val == u.station.val
          | _ => false) then some ⟨!m.rightward, some u.gap, some l.gap, 0⟩ else none
        else none) = some cap at closed
      by_cases same : u.station = l.station
      · rw [ite_eq_left same] at closed
        cases turn : word[u.station.val - 1]? with
        | none => simp [turn] at closed
        | some dir =>
          cases dir with
          | north | south => simp [turn] at closed
          | east =>
            simp only [turn, Bool.and_eq_true, beq_iff_eq] at closed
            split at closed
            · rename_i order
              exact ⟨upper, lower, rfl, rfl, same, (Option.some.inj closed).symm, Or.inl ⟨turn, order⟩⟩
            · contradiction
          | west =>
            simp only [turn, Bool.and_eq_true, beq_iff_eq] at closed
            split at closed
            · rename_i order
              exact ⟨upper, lower, rfl, rfl, same, (Option.some.inj closed).symm, Or.inr ⟨turn, order⟩⟩
            · contradiction
      · simp [same] at closed

/-- The local closure test for a finite inactive port. The turn has no cut
state on the inside of its connector. -/
def checkFiniteCap (word : List Junction) (g : CandidateState word.length) (p : Port) : Bool :=
  match mouth word g.gluing p with
  | none => false
  | some m =>
    match finiteCap word m with
    | none => false
    | some endMouth =>
      if m.rightward then
        checkFacingWithCoverage word m endMouth (endpointState g p) none
      else
        checkFacingWithCoverage word endMouth m none (endpointState g p)

/-- A cap on the lower exterior can face the slit at the opening along
the lower run incident to the chosen leftmost station. -/
def checkOpeningStrip (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) : Bool :=
  match incidentGaps word exterior, mouth word g.gluing p with
  | some (true, _, lower), some tip =>
    tip.lower.isNone && checkFacingWithCoverage word ⟨true, some lower, none, 0⟩ tip
      none (endpointState g p)
  | _, _ => false

/-- Account for a port without an adjacent tree vertex. The exterior can
end on the empty side of an extreme station or at the lower slit. -/
def checkCap (word : List Junction) (exterior : Fin (word.length + 2))
    (g : CandidateState word.length) (p : Port) : Bool :=
  checkFiniteCap word g p ||
    (g.gluing.topGap.isNone && g.gluing.bottomGap.isNone &&
      (p == .opposite || (p == .lower && g.gluing.station == exterior))) ||
    checkOpeningStrip word exterior g p

end MapFolding.GluingCandidate
