import MapFolding.BlockedStripBalance
import MapFolding.ValleyCorrectness

/-! Terminal turns preserve the anchored match of a two-turn valley
inside a checked drawing. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem anchored_arrangements {runs : List Run} {top bottom : Run} {anchor : Nat}
    (checked : check runs = true) (topMem : top ∈ runs) (bottomMem : bottom ∈ runs)
    (below : bottom.height < top.height) (left : bottom.left ≤ top.left) (right : top.right ≤ bottom.right)
    (marks : top.marksLeftToRight ≠ [])
    (otherUnmarked : ∀ u ∈ runs, u.height < top.height → u ≠ bottom → u.marks = [])
    (freeAtAnchor : ∀ u ∈ runs, bottom.height < u.height → u.height < top.height → u.covers anchor = false) :
    let a := top.marksLeftToRight
    let b := bottom.marksLeftToRight
    Arrangable (leading a b) (trailing a b) (a.map Prod.snd) (b.map Prod.snd) ∧
      (anchor = top.left → top.left = bottom.left → leading a b = 0) ∧
      (anchor = top.right → top.right = bottom.right → trailing a b = 0) := by
  let a := top.marksLeftToRight
  let b := bottom.marksLeftToRight
  let atAnchorOrMark (x : Nat) := x = anchor ∨ ∃ m ∈ top.marks, m.1 = x
  have orderedTop := List.all_eq_true.mp (ordered_of_check checked) top topMem
  have orderedBot := List.all_eq_true.mp (ordered_of_check checked) bottom bottomMem
  have markOfTop {m : Mark} (mem : m ∈ a) : m ∈ top.marks := by
    cases dir : top.forward <;> simpa [a, Run.marksLeftToRight, dir] using mem
  have markOfBot {m : Mark} (mem : m ∈ b) : m ∈ bottom.marks := by
    cases dir : bottom.forward <;> simpa [b, Run.marksLeftToRight, dir] using mem
  have clearAt {u : Run} (mem : u ∈ runs) (higher : bottom.height < u.height) (under : u.height < top.height)
      {x : Nat} (point : atAnchorOrMark x) : u.covers x = false := by
    rcases point with rfl | ⟨m, marked, rfl⟩
    · exact freeAtAnchor u mem higher under
    · apply Bool.eq_false_iff.mpr
      intro cover
      have found := match_of_check checked topMem mem marked under cover
      have unmarked := otherUnmarked u mem under (fun eq => higher.ne (congrArg Run.height eq).symm)
      simp [unmarked] at found
  have zero {lo hi : Nat} (seg : (lo,hi) ∈ top.segments) (loBound : top.left ≤ lo) (hiBound : hi ≤ top.right)
      (loSafe : atAnchorOrMark lo) (hiSafe : atAnchorOrMark hi) : gapBalance lo hi b = 0 := by
    have v := gapBalance_eq_zero_of_contained_unmarked_blockers checked topMem bottomMem below seg
      loBound hiBound (left.trans loBound) (hiBound.trans right) otherUnmarked
    have value := v (fun u um higher under m _ lower upper cover => by
      have leftClear := clearAt um higher under loSafe
      have rightClear := clearAt um higher under hiSafe
      simp only [Run.covers, Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
        at leftClear rightClear cover
      omega)
    cases sign : bottom.forward <;>
      simpa [gapBalance, balanceWhere, b, Run.marksLeftToRight, sign, List.filter_reverse, List.map_reverse,
        balance_reverse] using value
  have matching : a.Sublist b := by
    let window (m : Mark) := bottom.left < m.1 && m.1 < bottom.right
    have aInside : a.filter window = a := List.filter_eq_self.mpr fun m mem => by
      have bound := top.mark_inside orderedTop (markOfTop mem)
      simp [window, left.trans_lt bound.1, bound.2.trans_le right]
    have bInside : b.filter window = b := List.filter_eq_self.mpr fun m mem => by
      have bound := bottom.mark_inside orderedBot (markOfBot mem)
      simp [window, bound.1, bound.2]
    have aligns := strip_sublist checked topMem bottomMem below bottom.left bottom.right
      (fun _ lo hi => by simp [Run.covers, lo.le, hi.le])
    change (a.filter window).Sublist (b.filter window) at aligns
    simpa only [aInside, bInside] using aligns
  have segments : top.segments = top.pointsLeftToRight.zip top.pointsLeftToRight.tail := rfl
  have span : top.pointsLeftToRight = top.left :: a.map Prod.fst ++ [top.right] := top.pointsLeftToRight_eq
  have internal (p q : Mark) (pair : (p,q) ∈ a.zip a.tail) : gapBalance p.1 q.1 b = 0 := by
    obtain ⟨pre, post, shape⟩ := (adjacent_iff a p q).mp pair
    have markedP := markOfTop (List.of_mem_zip pair).1
    have markedQ := markOfTop (List.mem_of_mem_tail (List.of_mem_zip pair).2)
    have lo := (top.mark_inside orderedTop markedP).1.le
    have hi := (top.mark_inside orderedTop markedQ).2.le
    refine zero ?_ lo hi (Or.inr ⟨p,markedP,rfl⟩) (Or.inr ⟨q,markedQ,rfl⟩)
    rw [segments, adjacent_iff]
    refine ⟨top.left :: pre.map Prod.fst, post.map Prod.fst ++ [top.right], ?_⟩
    rw [span, shape]
    simp [List.append_assoc]
  refine ⟨positioned_arrangable (top.marks_increasing orderedTop)
    (bottom.marks_increasing orderedBot) matching (fun (p,q) mem => internal p q mem), ?_, ?_⟩
  · intro anchorLeft shared
    cases shape : a with
    | nil => exact (marks shape).elim
    | cons p tail =>
      have hp : p ∈ a := shape.symm ▸ List.mem_cons_self
      have pMark := markOfTop hp
      have endpoint : (top.left,p.1) ∈ top.segments := by rw [segments, span, shape]; simp
      have value := zero endpoint le_rfl (top.mark_inside orderedTop pMark).2.le
        (Or.inl anchorLeft.symm) (Or.inr ⟨p,pMark,rfl⟩)
      have same : b.filter (fun m => top.left < m.1 && m.1 < p.1) =
          b.filter (fun m => m.1 < p.1) := by
        apply List.filter_congr
        intro m mem
        simp [shared, (bottom.mark_inside orderedBot (markOfBot mem)).1]
      change leading a b = 0
      rw [shape]
      simpa only [leading, gapBalance, balanceWhere, same] using value
  · intro anchorRight shared
    let p := a.getLast marks
    have read := List.getLast?_eq_some_getLast marks
    have pMark := markOfTop (List.getLast_mem marks)
    have endpoint : (p.1,top.right) ∈ top.segments := by
      rw [segments, span, adjacent_iff]
      refine ⟨top.left :: a.dropLast.map Prod.fst, [], ?_⟩
      have split : a = a.dropLast ++ [p] := (List.dropLast_append_getLast marks).symm
      conv_lhs => rw [split]
      simp [List.append_assoc]
    have value := zero endpoint (top.mark_inside orderedTop pMark).1.le le_rfl
      (Or.inr ⟨p,pMark,rfl⟩) (Or.inl anchorRight.symm)
    have same : b.filter (fun m => p.1 < m.1 && m.1 < top.right) =
        b.filter (fun m => p.1 < m.1) := by
      apply List.filter_congr
      intro m mem
      simp [shared, (bottom.mark_inside orderedBot (markOfBot mem)).2]
    simpa only [trailing, read, gapBalance, balanceWhere, same] using value


private theorem run_axes (r : Run) :
    (r.forward = true → r.left = r.start ∧ r.right = r.finish) ∧
    (r.forward = false → r.left = r.finish ∧ r.right = r.start) := by
  constructor
  · intro h
    have lt : r.start < r.finish := of_decide_eq_true h
    exact ⟨Nat.min_eq_left lt.le, Nat.max_eq_right lt.le⟩
  · intro h
    have le : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false h)
    exact ⟨Nat.min_eq_right le, Nat.max_eq_left le⟩

/-- Read the two words from their shared turn, in either traversal
direction, when the lower run extends beyond the upper run's far end. -/
private theorem lower_outer_arm_arranged {runs : List Run} {top bottom : Run}
    (checked : check runs = true) (topMem : top ∈ runs) (bottomMem : bottom ∈ runs)
    (below : bottom.height < top.height) (nonempty : top.marks ≠ [])
    (direction : top.forward ≠ bottom.forward) (atStart : Bool)
    (turn : (if atStart then top.start else top.finish) = (if atStart then bottom.finish else bottom.start))
    (far : top.covers (if atStart then bottom.start else bottom.finish) = false)
    (otherUnmarked : ∀ u ∈ runs, u.height < top.height → u ≠ bottom → u.marks = [])
    (freeAtTurn : ∀ u ∈ runs, bottom.height < u.height → u.height < top.height →
      u.covers (if atStart then top.start else top.finish) = false) :
    ∃ v, Arrangable 0 v (if atStart then top.marks.map Prod.snd else (top.marks.map Prod.snd).reverse)
      (if atStart then (bottom.marks.map Prod.snd).reverse else bottom.marks.map Prod.snd) := by
  let anchor := if atStart then top.start else top.finish
  let farX := if atStart then bottom.start else bottom.finish
  have axes :
      (top.forward = atStart ∧ bottom.forward = !atStart ∧ anchor = top.left ∧ top.left = bottom.left ∧ farX = bottom.right) ∨
      (top.forward = !atStart ∧ bottom.forward = atStart ∧ anchor = top.right ∧ top.right = bottom.right ∧ farX = bottom.left) := by
    cases mode : atStart
    · have meet : top.finish = bottom.start := by simpa [mode] using turn
      by_cases forward : top.forward = true
      · have backward : bottom.forward = false := Bool.eq_false_iff.mpr (fun eq => direction (forward.trans eq.symm))
        obtain ⟨_, hi⟩ := (run_axes top).1 forward
        obtain ⟨loB, hiB⟩ := (run_axes bottom).2 backward
        exact Or.inr ⟨forward, backward, by simpa [anchor, mode] using hi.symm,
          hi.trans (meet.trans hiB.symm), by simpa [farX, mode] using loB.symm⟩
      · have backward : top.forward = false := Bool.eq_false_iff.mpr forward
        have forwardB : bottom.forward = true := by cases h : bottom.forward; exact (direction (backward.trans h.symm)).elim; rfl
        obtain ⟨lo, _⟩ := (run_axes top).2 backward
        obtain ⟨loB, hiB⟩ := (run_axes bottom).1 forwardB
        exact Or.inl ⟨backward, forwardB, by simpa [anchor, mode] using lo.symm,
          lo.trans (meet.trans loB.symm), by simpa [farX, mode] using hiB.symm⟩
    · have meet : top.start = bottom.finish := by simpa [mode] using turn
      by_cases forward : top.forward = true
      · have backward : bottom.forward = false := Bool.eq_false_iff.mpr (fun eq => direction (forward.trans eq.symm))
        obtain ⟨lo, _⟩ := (run_axes top).1 forward
        obtain ⟨loB, hiB⟩ := (run_axes bottom).2 backward
        exact Or.inl ⟨forward, backward, by simpa [anchor, mode] using lo.symm,
          lo.trans (meet.trans loB.symm), by simpa [farX, mode] using hiB.symm⟩
      · have backward : top.forward = false := Bool.eq_false_iff.mpr forward
        have forwardB : bottom.forward = true := by cases h : bottom.forward; exact (direction (backward.trans h.symm)).elim; rfl
        obtain ⟨_, hi⟩ := (run_axes top).2 backward
        obtain ⟨loB, hiB⟩ := (run_axes bottom).1 forwardB
        exact Or.inr ⟨backward, forwardB, by simpa [anchor, mode] using hi.symm,
          hi.trans (meet.trans hiB.symm), by simpa [farX, mode] using loB.symm⟩
  have bounds : bottom.left ≤ top.left ∧ top.right ≤ bottom.right := by
    have bot : bottom.left ≤ bottom.right :=
      (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
    change top.covers farX = false at far
    rcases axes with ⟨_, _, _, shared, other⟩ | ⟨_, _, _, shared, other⟩ <;>
      rw [other] at far <;>
      simp only [Run.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not] at far <;> omega
  have nonemptySorted : top.marksLeftToRight ≠ [] := by
    cases dir : top.forward <;> simpa [Run.marksLeftToRight, dir] using nonempty
  obtain ⟨arranged, starts, ends⟩ := anchored_arrangements checked topMem bottomMem below
    bounds.1 bounds.2 nonemptySorted otherUnmarked freeAtTurn
  rcases axes with ⟨dirA, dirB, atLeft, shared, _⟩ | ⟨dirA, dirB, atRight, shared, _⟩
  · rw [starts atLeft shared] at arranged
    cases atStart <;>
      exact ⟨_, by simpa [Run.marksLeftToRight, dirA, dirB, List.map_reverse] using arranged⟩
  · have reversed := arranged.reverse
    rw [ends atRight shared] at reversed
    cases atStart <;>
      exact ⟨_, by simpa [Run.marksLeftToRight, dirA, dirB, List.map_reverse] using reversed⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayDiagram RayMatching

private theorem arranged_valley_between_unmarked_runs {pre post : List Run} {a b c : Run}
    (checked : check (pre ++ a :: b :: c :: post) = true)
    (unmarked : ∀ r ∈ pre ++ post, r.marks = [])
    (east : b.height < a.height) (west : b.height < c.height)
    (aMarks : a.marks ≠ []) (cMarks : c.marks ≠ []) :
    (∃ v, Arrangable 0 v (a.marks.map Prod.snd).reverse (b.marks.map Prod.snd)) ∨
      (∃ v, Arrangable 0 v (c.marks.map Prod.snd) (b.marks.map Prod.snd).reverse) := by
  let runs := pre ++ a :: b :: c :: post
  have ab := joins_of_check checked ((adjacent_iff runs a b).mpr ⟨pre,c::post,rfl⟩)
  have bc := joins_of_check checked ((adjacent_iff runs b c).mpr ⟨pre ++ [a],post,by simp [runs,List.append_assoc]⟩)
  simp only [joins, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at ab bc
  have aMem : a ∈ runs := by simp [runs]
  have bMem : b ∈ runs := by simp [runs]
  have cMem : c ∈ runs := by simp [runs]
  have arms : a.height ≠ c.height := by
    intro same
    have all := heights_nodup_of_check checked
    simp only [List.map_append, List.map_cons, List.nodup_append] at all
    exact (List.nodup_cons.mp all.2.1).1 (by simp [same])
  rcases lt_or_gt_of_ne arms with aLower | cLower
  · have far : a.covers b.finish = false := by
      simpa [Nat.min_eq_left west.le, Nat.max_eq_right west.le, east, aLower] using bc.2 a aMem
    have lowUnmarked (u : Run) (mem : u ∈ runs) (low : u.height < a.height) (different : u ≠ b) :
        u.marks = [] := by
      simp only [runs, List.mem_append, List.mem_cons] at mem
      rcases mem with front | rfl | rfl | rfl | rear
      · exact unmarked _ (List.mem_append_left _ front)
      · exact (low.false).elim
      · exact (different rfl).elim
      · exact (aLower.not_gt low).elim
      · exact unmarked _ (List.mem_append_right _ rear)
    have clear (u : Run) (mem : u ∈ runs) (high : b.height < u.height) (low : u.height < a.height) :
        u.covers a.finish = false := by
      simpa [Nat.min_eq_right east.le, Nat.max_eq_left east.le, high, low] using ab.2 u mem
    exact Or.inl (lower_outer_arm_arranged checked aMem bMem east aMarks ab.1.2 false ab.1.1
      far lowUnmarked clear)
  · have far : c.covers b.start = false := by
      rw [← ab.1.1]
      simpa [Nat.min_eq_right east.le, Nat.max_eq_left east.le, west, cLower] using ab.2 c cMem
    have lowUnmarked (u : Run) (mem : u ∈ runs) (low : u.height < c.height) (different : u ≠ b) :
        u.marks = [] := by
      simp only [runs, List.mem_append, List.mem_cons] at mem
      rcases mem with front | rfl | rfl | rfl | rear
      · exact unmarked _ (List.mem_append_left _ front)
      · exact (cLower.not_gt low).elim
      · exact (different rfl).elim
      · exact (low.false).elim
      · exact unmarked _ (List.mem_append_right _ rear)
    have clear (u : Run) (mem : u ∈ runs) (high : b.height < u.height) (low : u.height < c.height) :
        u.covers c.start = false := by
      rw [← bc.1.1]
      simpa [Nat.min_eq_left west.le, Nat.max_eq_right west.le, high, low] using bc.2 u mem
    exact Or.inr (lower_outer_arm_arranged checked cMem bMem west cMarks bc.1.2.symm true bc.1.1.symm
      far lowUnmarked clear)

/-- Correctness for a ray-bounded two-turn core survives any number
of terminal turns at either end. -/
theorem solveWordCached_iff_flatFoldable_of_valley_core (first : Bool) (leading trailing : List Junction)
    (left middle right : List Ray) (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ [])
    (leadingTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (trailingTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    let core := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
    let w := leading ++ (core ++ trailing)
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
  let w := leading ++ (core ++ trailing)
  change solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get)
  rw [flatFoldable_iff_prepend_terminal_turns first leading (core ++ trailing) leadingTurns,
    flatFoldable_iff_append_terminal_turns first core trailing trailingTurns]
  constructor
  · intro accepted
    obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
    have coreRead :
        word runs = leading ++ (valleyLabels left ++ .east :: (valleyLabels middle ++ .west ::
          (valleyLabels right ++ trailing))) := by
      simpa only [w, core, List.append_assoc, List.cons_append, List.nil_append] using reads
    have turns (js : List Junction) (all : ∀ j ∈ js, j = .east ∨ j = .west) :
        ∀ j ∈ js, j.switchWalls = false := by
      intro j mem
      rcases all j mem with rfl | rfl <;> rfl
    obtain ⟨pre,a,b,c,post,rfl,unmarked,east,west,ar,br,cr⟩ :=
      read_valley_between_terminal_turns checked (turns _ leadingTurns) (turns _ trailingTurns) coreRead
    have leftHas : a.marks ≠ [] := fun empty => nonemptyLeft (ar.symm.trans (empty ▸ rfl))
    have rightHas : c.marks ≠ [] := fun empty => nonemptyRight (cr.symm.trans (empty ▸ rfl))
    have matching := arranged_valley_between_unmarked_runs checked unmarked east west leftHas rightHas
    have coreAccepted : solveWordCached core = true := (solveWordCached_iff_arrangable_valley
      left middle right nonemptyLeft nonemptyRight).mpr (by simpa only [ar,br,cr] using matching)
    exact solveWordCached_sound_of_valley first left middle right nonemptyLeft nonemptyRight coreAccepted
  · intro folded
    exact solveWordCached_prepend_turns (solveWordCached_append_turns
      (solveWordCached_complete_of_valley first left middle right nonemptyLeft nonemptyRight folded) trailingTurns)
      leadingTurns

end MapFolding.GluingCandidate
