import MapFolding.DoubleCapExposure

/-! Extend the leftmost run and construct exposed wall orders for a staggered return. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Move just the left endpoint of a run, retaining its height and rays. -/
def Run.extendLeft (r : Run) (p : Nat) : Run :=
  r.reindex (fun t => if t = r.left then p else t) id

/-- Extending a leftmost endpoint into empty space preserves the
horizontal checks, even when two runs start at the same abscissa. -/
theorem RunConditions.extend_leftmost {pre post : List Run} {r : Run} {p : Nat}
    (valid : RunConditions (pre ++ r :: post))
    (outward : p < r.left)
    (leftmost : ∀ s ∈ pre ++ post, r.left ≤ s.left) :
    RunConditions (pre ++ r.extendLeft p :: post) := by
  let moved := r.extendLeft p
  let before := pre ++ r :: post
  let after := pre ++ moved :: post
  have rMem : r ∈ before := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp valid.ordered r rMem
  have rNe := r.start_ne_finish ordered
  let move (t : Nat) := if t = r.left then p else t
  have coordinateOrder : CoordinateOrder [r] move id := by
    refine ⟨?_, fun _ _ => Iff.rfl⟩
    intro a b am bm
    have am' : a ∈ r.points := by simpa [abscissas] using am
    have bm' : b ∈ r.points := by simpa [abscissas] using bm
    have al := (r.point_between_edges ordered am').1
    have bl := (r.point_between_edges ordered bm').1
    by_cases aAt : a = r.left <;> by_cases bAt : b = r.left <;>
      simp only [move, aAt, bAt, ite_true, ite_false] <;> omega
  have geom : moved.left = p ∧ moved.right = r.right ∧ moved.marks = r.marks ∧
      moved.height = r.height := by
    have keeps : r.marks.map (fun (x,c) => (move x,c)) = r.marks := by
      conv_rhs => rw [← List.map_id r.marks]
      apply List.map_congr_left
      rintro ⟨x,c⟩ mem
      simp [move, (r.mark_inside ordered mem).1.ne.symm]
    have startLt : r.start < r.finish ∨ r.finish < r.start := lt_or_gt_of_ne rNe
    refine ⟨?_, ?_, keeps, rfl⟩
    all_goals
      rcases startLt with lt | lt
      · have near := min_eq_left lt.le
        have far := max_eq_right lt.le
        simp [moved, Run.extendLeft, Run.reindex, Run.left, Run.right, near, far, lt.ne.symm]
        have step : p < r.finish := outward.trans (by change min r.start r.finish < _; rw [near]; exact lt)
        omega
      · have near := min_eq_right lt.le
        have far := max_eq_left lt.le
        simp [moved, Run.extendLeft, Run.reindex, Run.left, Run.right, near, far, lt.ne.symm]
        have step : p < r.start := outward.trans (by change min r.start r.finish < _; rw [near]; exact lt)
        omega
  have covers (t : Nat) (within : r.left ≤ t) : moved.covers t = r.covers t := by
    simp [Run.covers, geom.1, geom.2.1, within, outward.le.trans within]
  have pointsAtLeast (s : Run) (sm : s ∈ before) : r.left ≤ s.left := by
    rcases List.mem_append.mp sm with preMem | rest
    · exact leftmost s (List.mem_append_left _ preMem)
    · rcases List.mem_cons.mp rest with rfl | postMem
      · exact le_rfl
      · exact leftmost s (List.mem_append_right _ postMem)
  have oldRun (s : Run) (sm : s ∈ after) :
      ∃ old ∈ before, old.height = s.height ∧ old.marks = s.marks ∧
        (∀ t, r.left ≤ t → s.covers t = old.covers t) ∧
        ((s = old ∧ s ∈ pre ++ post) ∨ (s = moved ∧ old = r)) := by
    rcases List.mem_append.mp sm with preMem | rest
    · exact ⟨s, List.mem_append_left _ preMem, rfl, rfl, fun _ _ => rfl,
        Or.inl ⟨rfl, List.mem_append_left _ preMem⟩⟩
    · rcases List.mem_cons.mp rest with rfl | postMem
      · exact ⟨r, rMem, rfl, geom.2.2.1.symm, covers, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ postMem), rfl, rfl, fun _ _ => rfl,
          Or.inl ⟨rfl, List.mem_append_right _ postMem⟩⟩
  have placed (s : Run) (sm : s ∈ pre ++ post) : s ∈ before ∧ s ∈ after := by
    rcases List.mem_append.mp sm with preMem | postMem
    · exact ⟨List.mem_append_left _ preMem, List.mem_append_left _ preMem⟩
    · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ postMem),
        List.mem_append_right _ (List.mem_cons_of_mem _ postMem)⟩
  have anyCover (atX : Nat) (bound : r.left ≤ atX) (p : Nat → Bool) :
      after.any (fun s => p s.height && s.covers atX) =
        before.any (fun s => p s.height && s.covers atX) := by
    simp [before, after, covers atX bound, geom.2.2.2]
  have sameBalance {old new : Run} (lo hi : Nat) (cut : r.left ≤ lo)
      (h : new.height = old.height) (cover : ∀ t, r.left ≤ t → new.covers t = old.covers t) :
      visibleBalance after new lo hi = visibleBalance before old lo hi := by
    let net (xs : List Run) (s top : Run) :=
      balanceWhere (fun (x, _) => lo < x && x < hi && visible xs s top x) s.marks
    have equal (s t : Run) (height : s.height = t.height) (marks : s.marks = t.marks) :
        net after s new = net before t old := by
      unfold net balanceWhere
      rw [marks]
      congr 2
      apply List.filter_congr
      rintro ⟨x,c⟩ _
      by_cases inside : lo < x ∧ x < hi
      · simp only [inside.1, inside.2, decide_true, Bool.true_and, visible, height, h, cover x (cut.trans inside.1.le)]
        rw [anyCover x (cut.trans inside.1.le) (fun h => decide (t.height < h) && decide (h < old.height))]
      · by_cases loX : lo < x
        · have noHi : ¬ x < hi := fun lt => inside ⟨loX, lt⟩
          simp [loX, noHi]
        · simp [loX]
    change ((after.map (fun s => net after s new)).sum) = (before.map (fun s => net before s old)).sum
    simp only [after, before, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have agree (rs : List Run) :
        (rs.map (fun s => net after s new)).sum = (rs.map (fun s => net before s old)).sum := by
      congr 1
      exact List.map_congr_left fun s _ => equal s s rfl rfl
    rw [agree pre, agree post, equal moved r geom.2.2.2 geom.2.2.1]
  have coverUnit (x : Nat) (atX : r.left ≤ x) :
      moved.left ≤ x ∧ x < moved.right ↔ r.left ≤ x ∧ x < r.right := by
    simp [geom.1, geom.2.1, atX, outward.le.trans atX]
  have sameConstrained {old new : Run} (a b : Nat) (left : r.left ≤ a)
      (height : new.height = old.height) :
      constrained after new a b = constrained before old a b := by
    apply Bool.eq_iff_iff.mpr
    rw [constrained_iff, constrained_iff]
    constructor
    · intro c x xa xb
      obtain ⟨s, sm, low, bounds⟩ := c x xa xb
      rcases List.mem_append.mp sm with preMem | rest
      · exact ⟨s, (placed s (List.mem_append_left _ preMem)).1, height ▸ low, bounds⟩
      · rcases List.mem_cons.mp rest with rfl | postMem
        · exact ⟨r, rMem, height ▸ low, (coverUnit x (left.trans xa)).mp bounds⟩
        · exact ⟨s, (placed s (List.mem_append_right _ postMem)).1, height ▸ low, bounds⟩
    · intro c x xa xb
      obtain ⟨s, sm, low, bounds⟩ := c x xa xb
      rcases List.mem_append.mp sm with preMem | rest
      · exact ⟨s, (placed s (List.mem_append_left _ preMem)).2, height.symm ▸ low, bounds⟩
      · rcases List.mem_cons.mp rest with rfl | postMem
        · exact ⟨moved, List.mem_append_right _ List.mem_cons_self, height.symm ▸ low,
            (coverUnit x (left.trans xa)).mpr bounds⟩
        · exact ⟨s, (placed s (List.mem_append_right _ postMem)).2, height.symm ▸ low, bounds⟩
  have movedOrdered : moved.wellOrdered = true :=
    (coordinateOrder.wellOrdered List.mem_cons_self).trans ordered
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro s sm
    obtain ⟨old, om, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := oldRun s sm
    · exact List.all_eq_true.mp valid.ordered s om
    · exact movedOrdered
  · simpa only [after, before, List.map_append, List.map_cons, Run.extendLeft, Run.reindex, id] using valid.heights
  · simp only [matchingRays, List.all_eq_true]
    intro s sm m mm t tm
    obtain ⟨os, osm, sh, marks, _, _⟩ := oldRun s sm
    obtain ⟨ot, otm, th, tMarks, cover, _⟩ := oldRun t tm
    have oldMark : m ∈ os.marks := marks.symm ▸ mm
    have xBound := (pointsAtLeast os osm).trans (os.mark_inside (List.all_eq_true.mp valid.ordered os osm) oldMark).1.le
    rw [← sh, ← th, cover _ xBound, ← tMarks]
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp valid.matched os osm)
      m oldMark) ot otm
  · simp only [balancedSegments, List.all_eq_true]
    intro s sm
    rintro ⟨a,b⟩ seg
    have transfer {old new : Run} (l u : Nat) (oldMem : old ∈ before)
        (seg : (l,u) ∈ old.segments) (left : r.left ≤ l) (height : new.height = old.height)
        (c : ∀ t, r.left ≤ t → new.covers t = old.covers t) :
        (!constrained after new l u || visibleBalance after new l u == 0) = true := by
      rw [sameConstrained l u left height, sameBalance l u left height c]
      exact List.all_eq_true.mp (List.all_eq_true.mp valid.balanced old oldMem) (l,u) seg
    obtain ⟨old, om, _, _, _, same | shifted⟩ := oldRun s sm
    · obtain ⟨rfl, _⟩ := same
      have aMem := (s.segment_endpoints_mem seg).1
      have left := (pointsAtLeast s om).trans
        (s.point_between_edges (List.all_eq_true.mp valid.ordered s om) aMem).1
      exact transfer a b om seg left rfl (fun _ _ => rfl)
    · obtain ⟨eqS, _⟩ := shifted
      subst s
      have eq : moved.segments = r.segments.map (fun (x,y) => (move x, move y)) :=
        coordinateOrder.segments List.mem_cons_self
      rw [eq] at seg
      obtain ⟨⟨l,u⟩, oldSeg, mapped⟩ := List.mem_map.mp seg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj mapped
      have bound := (r.point_between_edges ordered (r.segment_endpoints_mem oldSeg).1).1
      have width := r.segment_lt ordered oldSeg
      have uNe : u ≠ r.left := by omega
      by_cases atLeft : l = r.left
      · have uncovered : constrained after moved (move l) (move u) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have extent : move l = p := by simp [move, atLeft]
          have inside : p < move u := by simp [move, uNe]; omega
          obtain ⟨s, sm, lower, reaches, _⟩ := (constrained_iff ..).mp h p extent.le inside
          rcases List.mem_append.mp sm with preMem | rest
          · exact outward.not_ge ((leftmost s (List.mem_append_left _ preMem)).trans reaches)
          · rcases List.mem_cons.mp rest with rfl | postMem
            · exact (lt_irrefl _ lower).elim
            · exact outward.not_ge ((leftmost s (List.mem_append_right _ postMem)).trans reaches)
        change (!constrained after moved (move l) (move u) ||
          visibleBalance after moved (move l) (move u) == 0) = true
        simp only [uncovered, Bool.not_false, Bool.true_or]
      · simpa only [move, atLeft, uNe, ite_false] using transfer (old := r) (new := moved) l u rMem oldSeg bound rfl covers

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

private theorem extendLeft_of_forward {r : Run} (heading : r.forward = true)
    (ordered : r.wellOrdered = true) (p : Nat) :
    r.extendLeft p = { r with start := p } := by
  have travel : r.start < r.finish := of_decide_eq_true heading
  have left : r.left = r.start := min_eq_left travel.le
  have keeps : ∀ m ∈ r.marks, m.1 ≠ r.start := by
    intro m mm
    exact (left ▸ (r.mark_inside ordered mm).1).ne.symm
  have mapMarks : r.marks.map (fun m => (if m.1 = r.start then p else m.1, m.2)) = r.marks := by
    conv_rhs => rw [← List.map_id r.marks]
    exact List.map_congr_left (fun m mm => by simp [keeps m mm])
  simp [Run.extendLeft, Run.reindex, left, travel.ne.symm]
  exact mapMarks

/-- Separate the endpoints of a returning path by extending its
first run into the empty strip to its left. Its word is unchanged. -/
theorem check_staggered_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true) :
    let changed := head.extendLeft (line - 1) :: (middle ++ [last])
    check changed = true ∧ word changed = word (head :: (middle ++ [last])) := by
  let rest := middle ++ [last]
  let core := head :: rest
  let start := head.extendLeft (line - 1)
  let changed := start :: rest
  have ld : last.left = line := (min_eq_right (Nat.le_of_not_gt (of_decide_eq_false ending))).trans finishes
  have leftmost (s : Run) (mem : s ∈ rest) : line ≤ s.left := by
    rcases List.mem_append.mp mem with earlier | lastRun
    · exact (middleInside s earlier).le
    · rw [List.mem_singleton.mp lastRun, ld]
  have travel : head.start < head.finish := of_decide_eq_true heading
  have hd : head.left = line := (min_eq_left travel.le).trans starts
  have room : line - 1 < head.start := by omega
  have moved : start = {head with start := line - 1} :=
    extendLeft_of_forward heading (List.all_eq_true.mp conditions.ordered _ List.mem_cons_self) (line - 1)
  have movedDir : start.forward = true := decide_eq_true (by
    rw [show start = {head with start := line - 1} from moved]
    exact room.trans travel)
  have covered {x : Nat} (hx : line ≤ x) : start.covers x = head.covers x := by
    have newLeft : start.left = line - 1 := by
      rw [moved]
      exact min_eq_left (room.trans travel).le
    have newRight : start.right = head.finish := by
      rw [moved]
      exact max_eq_right (room.trans travel).le
    have oldRight : head.right = head.finish := max_eq_right travel.le
    simp [Run.covers, newLeft, newRight, hd, oldRight, hx, (Nat.sub_le line 1).trans hx]
  have valid : RunConditions changed :=
    conditions.extend_leftmost (pre := []) (post := rest)
      (show line - 1 < head.left from by rw [hd]; omega)
      (fun s sm => hd.symm ▸ leftmost s (by simpa only [List.nil_append] using sm))
  have fromFinish (x : Nat) (mem : x ∈ core.map Run.finish) : line ≤ x := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp sm with rfl | other
    · omega
    · exact (leftmost s other).trans (min_le_right _ _)
  have joinsExtended (a b : Run) (atX : line ≤ a.finish) : joins changed a b = joins core a b := by
    have startHeight : start.height = head.height := rfl
    simp [changed, core, joins, startHeight, covered atX]
  have stations : stationAbscissas changed = (line - 1) :: core.map Run.finish := by
    simp [changed, core, stationAbscissas, moved]
  have path : RunConnections changed := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stations, List.nodup_cons]
      exact ⟨fun mem => (show line - 1 < line by omega).not_ge (fromFinish _ mem), ends⟩
    · intro a b edge
      have newEdge : (a,b) ∈ (start :: rest).zip rest := edge
      cases restEq : rest with
      | nil => simp [restEq] at newEdge
      | cons next tail =>
        rw [restEq, List.zip_cons_cons, List.mem_cons] at newEdge
        rcases newEdge with same | later
        · cases same
          have old : joins core head b = true := joinsCore head b (by
            change (head,b) ∈ (head :: rest).zip rest
            simp [restEq])
          have link : joins changed start b = joins changed head b := by
            have finishEq : start.finish = head.finish := by rw [moved]
            have heightEq : start.height = head.height := rfl
            simp only [joins, finishEq, heightEq, movedDir, heading]
          rw [link, joinsExtended head b (by omega)]
          exact old
        · have ma : a ∈ rest := restEq.symm ▸ (List.of_mem_zip later).1
          rw [joinsExtended a b ((leftmost a ma).trans (min_le_right _ _))]
          exact joinsCore a b (by
            change (a,b) ∈ (head :: rest).zip rest
            rw [restEq, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ later)
    · intro r rm m mm atStation
      rw [stations, List.mem_cons] at atStation
      have ⟨old, om, same⟩ : ∃ old ∈ core, r.marks = old.marks := by
        rcases List.mem_cons.mp rm with rfl | later
        · exact ⟨head, List.mem_cons_self, by simp [moved]⟩
        · exact ⟨r, List.mem_cons_of_mem _ later, rfl⟩
      have oldMark := same ▸ mm
      rcases atStation with atStart | previous
      · have low : line ≤ old.left := by
          rcases List.mem_cons.mp om with rfl | later
          · exact hd.ge
          · exact leftmost _ later
        have inside := (old.mark_inside (List.all_eq_true.mp conditions.ordered old om) oldMark).1
        omega
      · exact marksClear old om m oldMark previous
  refine ⟨path.check valid movedDir, ?_⟩
  have markSame : start.marks = head.marks := by simp [moved]
  have levelSame : start.height = head.height := rfl
  change word (start :: rest) = word (head :: rest)
  simp only [word, markSame, levelSame]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram.Segment

/-- The segment of a nonempty traversal at a word column. This also
indexes a clipped traversal with coincident initial and final endpoints. -/
def ofTraversal {runs : List Run} (nonempty : runs ≠ []) (i : Fin ((word runs).length + 1)) :
    Segment runs :=
  (all runs).get (Fin.cast (all_length nonempty).symm i)

/-- The traversal data at a word column gives its height and oriented endpoints. -/
theorem traversalData_atColumn {runs : List Run} (nonempty : runs ≠ [])
    (i : Fin ((word runs).length + 1)) :
    (runs.flatMap (fun r => (r.points.zip r.points.tail).map (r.height, ·)))[i.val]? =
      some ((ofTraversal nonempty i).height, (ofTraversal nonempty i).traversalEndpoints) := by
  have index : i.val < (all runs).length := (all_length nonempty).symm ▸ i.isLt
  rw [← all_traversalData, List.getElem?_map, List.getElem?_eq_getElem index]
  rfl

/-- Min and max recover the horizontal bounds from oriented endpoints. -/
theorem traversalEndpoints_extrema_of_ordered {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    (s : Segment runs) :
    min s.traversalEndpoints.1 s.traversalEndpoints.2 = s.left ∧
      max s.traversalEndpoints.1 s.traversalEndpoints.2 = s.right := by
  have width := (s.run.segment_lt (List.all_eq_true.mp ordered s.run s.runMem) s.segmentMem).le
  cases dir : s.run.forward <;> simp [traversalEndpoints, dir, min_eq_left width, max_eq_right width,
    min_eq_right width, max_eq_left width]

/-- Moving the initial point of a rightward first run farther left
preserves the height and right endpoint of each segment and can only
decrease its left endpoint. -/
theorem ofTraversal_move_start {head : Run} {rest : List Run} {p : Nat}
    (ordered : (head :: rest).all Run.wellOrdered = true)
    (movedOrdered : ({head with start := p} :: rest).all Run.wellOrdered = true)
    (heading : head.forward = true) (outward : p ≤ head.start)
    (i : Fin ((word (head :: rest)).length + 1)) :
    let before := ofTraversal (runs := head :: rest) (List.cons_ne_nil _ _) i
    let after := ofTraversal (runs := {head with start := p} :: rest) (List.cons_ne_nil _ _) i
    after.height = before.height ∧ after.left ≤ before.left ∧ after.right = before.right := by
  let original := head :: rest
  let moved : Run := {head with start := p}
  let updated := moved :: rest
  let before := ofTraversal (runs := original) (List.cons_ne_nil _ _) i
  let after := ofTraversal (runs := updated) (List.cons_ne_nil _ _) i
  let tailPoints := head.marks.map Prod.fst ++ [head.finish]
  obtain ⟨x, xs, shape⟩ : ∃ x xs, tailPoints = x :: xs := by
    cases h : head.marks <;> simp [tailPoints, h]
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  let shared := ((x :: xs).zip xs).map (head.height, ·) ++ rest.flatMap data
  have originalData : original.flatMap data = (head.height, head.start, x) :: shared := by
    have points : head.points = head.start :: x :: xs := congrArg (List.cons head.start) shape
    simp only [original, List.flatMap_cons, data, points, List.tail_cons, List.zip_cons_cons,
      List.map_cons, List.cons_append, shared]
  have updatedData : updated.flatMap data = (head.height, p, x) :: shared := by
    have points : moved.points = p :: x :: xs := congrArg (List.cons p) shape
    simp only [updated, List.flatMap_cons, data, points, List.tail_cons, List.zip_cons_cons,
      List.map_cons, List.cons_append, shared]
    rfl
  have oldAt := traversalData_atColumn (runs := original) (List.cons_ne_nil _ _) i
  have newAt := traversalData_atColumn (runs := updated) (List.cons_ne_nil _ _) i
  change (original.flatMap data)[i.val]? = some (before.height, before.traversalEndpoints) at oldAt
  change (updated.flatMap data)[i.val]? = some (after.height, after.traversalEndpoints) at newAt
  rw [originalData] at oldAt
  rw [updatedData] at newAt
  have ⟨oldL, oldR⟩ := traversalEndpoints_extrema_of_ordered ordered before
  have ⟨newL, newR⟩ := traversalEndpoints_extrema_of_ordered movedOrdered after
  change after.height = before.height ∧ after.left ≤ before.left ∧ after.right = before.right
  cases index : i.val with
  | zero =>
    simp only [index, List.getElem?_cons_zero] at oldAt newAt
    have oldData := Prod.mk.inj (Option.some.inj oldAt)
    have newData := Prod.mk.inj (Option.some.inj newAt)
    rw [← oldData.2] at oldL oldR
    rw [← newData.2] at newL newR
    have rightward : head.start ≤ x := by
      have h := List.all_eq_true.mp ordered head List.mem_cons_self
      have goes := of_decide_eq_true heading
      have point : x ∈ tailPoints := shape.symm ▸ List.mem_cons_self
      rcases List.mem_append.mp point with mark | endpoint
      · obtain ⟨m, mem, atX⟩ := List.mem_map.mp mark
        have left := (head.mark_inside h mem).1
        rw [atX, Run.left, min_eq_left goes.le] at left
        exact left.le
      · exact (List.mem_singleton.mp endpoint).symm ▸ goes.le
    rw [← oldL, ← newL, ← oldR, ← newR, min_eq_left rightward,
      min_eq_left (outward.trans rightward), max_eq_right rightward, max_eq_right (outward.trans rightward)]
    exact ⟨newData.1.symm.trans oldData.1, outward, rfl⟩
  | succ j =>
    simp only [index, List.getElem?_cons_succ] at oldAt newAt
    obtain ⟨height, endpoints⟩ := Prod.mk.inj (Option.some.inj (newAt.symm.trans oldAt))
    rw [endpoints] at newL newR
    exact ⟨height, (newL.symm.trans oldL).le, newR.symm.trans oldR⟩

end MapFolding.RayDiagram.Segment

namespace MapFolding.RayDiagram

open ComponentAssembly

/-- A wall order nests the tunnels of the overlapping segments of its
traversal in the order of their heights. -/
def RespectsTraversalNesting {runs : List Run} {first : Bool}
    (layout : TunnelWallOrder first (word runs).get) (nonempty : runs ≠ []) : Prop :=
  ∀ p q : Gap (word runs),
    let sp := Segment.ofTraversal nonempty p
    let sq := Segment.ofTraversal nonempty q
    sp.height < sq.height → sp.Overlaps sq →
    InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayFaceAccounting

/-- A compatible order for an indexed checked drawing respects the
nesting of its traversal segments. -/
theorem traversal_orders_of_checked {runs : List Run} (valid : check runs = true)
    (orders : CompatibleDrawingOrders (word runs)) (first : Bool) :
    ∃ (nonempty : runs ≠ []) (out : TunnelWallOrder first (word runs).get),
      RespectsTraversalNesting out nonempty := by
  obtain ⟨x, h, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨out, nested⟩ := orders x h ord inj (fun {_ _} => stations) (drawn.symm ▸ valid) first
  have nonempty : runs ≠ [] := fun empty => by simp [empty, check, simpleCenterline] at valid
  have read (p : Gap (word runs)) :
      cast (congrArg Segment drawn) (gapSegment ord inj p) = Segment.ofTraversal nonempty p := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj valid drawn p]
    change Segment.ofTraversal nonempty _ = _
    rfl
  have castHeight {left right : List Run} (eq : left = right) (p : Segment left) :
      (cast (congrArg Segment eq) p).height = p.height := by
    cases eq
    rfl
  have castOverlap {left right : List Run} (eq : left = right) (p q : Segment left) :
      (cast (congrArg Segment eq) p).Overlaps (cast (congrArg Segment eq) q) ↔ p.Overlaps q := by
    cases eq
    rfl
  refine ⟨nonempty, out, ?_⟩
  dsimp only [RespectsTraversalNesting]
  intro p q lt overlap
  apply nested p q
  · have sameHeight (i : Gap (word runs)) : h (gapRun (word runs) i) = (Segment.ofTraversal nonempty i).height := by
      exact (gapSegment_height ord inj i).symm.trans
        ((castHeight drawn (gapSegment ord inj i)).symm.trans (congrArg Segment.height (read i)))
    rwa [sameHeight p, sameHeight q]
  · change (gapSegment ord inj p).Overlaps (gapSegment ord inj q)
    apply (castOverlap drawn _ _).mp
    rwa [read, read]

/-- The initial cap exposes the entering port. The second cap also
exposes the leaving port. -/
inductive ReturnCaps where
  | none
  | initial
  | both
  deriving DecidableEq

def ReturnCaps.word (caps : ReturnCaps) (core : List Junction) : List Junction :=
  match caps with
  | .none => core
  | .initial => .east :: core
  | .both => .east :: (core ++ [.west])

def ReturnCaps.cost : ReturnCaps → Nat
  | .none => 0
  | .initial => 1
  | .both => 2

def ReturnCaps.Exposes (caps : ReturnCaps) {n : Nat} {first : Bool} {labels : Fin n → Junction}
    (layout : TunnelWallOrder first labels) : Prop :=
  (caps ≠ .none → layout.InitialPageExposed) ∧
    (caps = .both → layout.TerminalPageExposed)

/-- Stagger the initial endpoint of a return path. A compatible order
for the uncapped word preserves nesting, and a compatible capped order
also exposes its ports. -/
theorem orders_of_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (headLower : head.height < last.height)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true)
    (caps : ReturnCaps)
    (orders : let core := word (head :: (middle ++ [last]))
      CompatibleDrawingOrders (caps.word core))
    (first : Bool) :
    let core := head :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word core).get,
      caps.Exposes out ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _) := by
  obtain ⟨valid, reads⟩ :=
    check_staggered_left_return conditions heading ending starts finishes positive middleInside
      ends marksClear joinsCore
  let start := head.extendLeft (line - 1)
  let staggered := start :: (middle ++ [last])
  let bound := (staggered.map Run.right).toFinset.sup id
  let level := ((staggered.map Run.height).toFinset.sup id) + 1
  have moved : start = {head with start := line - 1} :=
    extendLeft_of_forward heading (List.all_eq_true.mp conditions.ordered _ List.mem_cons_self) (line - 1)
  have travel : head.start < head.finish := of_decide_eq_true heading
  have positiveWidth : line - 1 < head.finish := by omega
  have oldLeft : head.left = line := (min_eq_left travel.le).trans starts
  have finalLeft : last.left = line := (min_eq_right (Nat.le_of_not_gt (of_decide_eq_false ending))).trans finishes
  have leftEdge : start.left = line - 1 := by rw [moved]; exact min_eq_left positiveWidth.le
  have startAt : start.start = line - 1 := congrArg Run.start moved
  have startDir : start.forward = true := by rw [moved]; exact decide_eq_true positiveWidth
  have low (r : Run) (mem : r ∈ staggered) : r.height < level :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem)))
  have within (r : Run) (mem : r ∈ staggered) : r.right ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem))
  have startClear (r : Run) (mem : r ∈ staggered) (above : start.height < r.height) :
      r.covers start.start = false := by
    rw [startAt]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (lt_irrefl _ above).elim
    · have le : line ≤ r.left := by
        rcases List.mem_append.mp rest with mid | final
        · exact (middleInside r mid).le
        · rw [List.mem_singleton.mp final, finalLeft]
      have miss : line - 1 < r.left := by omega
      simp [Run.covers, miss.not_ge]
  have finishClear (r : Run) (mem : r ∈ staggered) (above : last.height < r.height) :
      r.covers last.finish = false := by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (headLower.not_gt above).elim
    · rcases List.mem_append.mp rest with mid | final
      · rw [finishes]
        simp [Run.covers, (middleInside r mid).not_ge]
      · obtain rfl := List.mem_singleton.mp final
        exact (lt_irrefl _ above).elim
  have pastEnds (s : Segment staggered) : last.finish < s.right := by
    have ordered := List.all_eq_true.mp (ordered_of_check valid) s.run s.runMem
    have width := s.nonempty valid
    have lower := (s.bounds valid).1
    rw [finishes]
    rcases List.mem_cons.mp s.runMem with firstRun | rest
    · rw [firstRun, leftEdge] at lower
      obtain ⟨_, edge⟩ := Run.segment_endpoints_mem s.segmentMem
      rw [firstRun, moved] at edge
      rcases List.mem_cons.mp edge with atStart | other
      · change s.right = line - 1 at atStart
        omega
      · rcases List.mem_append.mp other with atMark | atFinish
        · obtain ⟨m, mem, atRight⟩ := List.mem_map.mp atMark
          rw [← atRight, ← oldLeft]
          exact (head.mark_inside
            (List.all_eq_true.mp conditions.ordered head List.mem_cons_self) mem).1
        · have h : s.right = head.finish := List.mem_singleton.mp atFinish
          omega
    · have le : line ≤ s.run.left := by
        rcases List.mem_append.mp rest with mid | final
        · exact (middleInside s.run mid).le
        · rw [List.mem_singleton.mp final, finalLeft]
      exact le.trans_lt (lower.trans_lt width)
  have coreOrders :
      ∃ layout : TunnelWallOrder first (word staggered).get,
        caps.Exposes layout ∧
        RespectsTraversalNesting layout (List.cons_ne_nil _ _) := by
    have staggeredRead : word staggered = word (head :: (middle ++ [last])) := reads
    have withCap (atEnd : Bool)
        (compatible : CompatibleDrawingOrders
          (.east :: (word staggered ++ if atEnd then [.west] else []))) :
        ∃ layout : TunnelWallOrder first (word staggered).get,
          layout.InitialPageExposed ∧ (atEnd = true → layout.TerminalPageExposed) ∧
          RespectsTraversalNesting layout (List.cons_ne_nil _ _) :=
      orders_of_compatible_return_caps (bound := bound) (level := level) valid startDir ending
        (by rw [startAt, finishes]; omega) within low startClear finishClear pastEnds atEnd compatible first
    cases cap : caps
    · obtain ⟨_, layout, nesting⟩ := traversal_orders_of_checked valid
        (by simpa only [cap, ReturnCaps.word, reads] using orders) first
      exact ⟨layout, ⟨fun impossible => (impossible rfl).elim, fun impossible => ReturnCaps.noConfusion impossible⟩, nesting⟩
    · obtain ⟨layout, initial, _, nesting⟩ := withCap false
        (by simpa only [cap, ReturnCaps.word, Bool.false_eq_true, ite_false, List.append_nil, staggeredRead] using orders)
      exact ⟨layout, ⟨fun _ => initial, fun impossible => ReturnCaps.noConfusion impossible⟩, nesting⟩
    · obtain ⟨layout, initial, terminal, nesting⟩ := withCap true
        (by simpa only [cap, ReturnCaps.word, ite_true, staggeredRead] using orders)
      exact ⟨layout, ⟨fun _ => initial, fun _ => terminal rfl⟩, nesting⟩
  obtain ⟨layout, exposed, nesting⟩ := coreOrders
  let widened := {head with start := line - 1} :: (middle ++ [last])
  have widenedOrder : widened.all Run.wellOrdered = true := by
    have h := ordered_of_check valid
    change staggered.all Run.wellOrdered = true at h
    simpa only [staggered, moved, widened] using h
  let HasOrder (r : Run) :=
    let runs := r :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word runs).get,
      caps.Exposes out ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _)
  have beforeMove : HasOrder start := ⟨layout, exposed, nesting⟩
  have transfer : HasOrder {head with start := line - 1} := moved ▸ beforeMove
  obtain ⟨out, exposed, contains⟩ := transfer
  refine ⟨out, exposed, ?_⟩
  intro p q
  dsimp only
  intro lower overlaps
  obtain ⟨hp, lp, rp⟩ := Segment.ofTraversal_move_start conditions.ordered widenedOrder heading
    (show line - 1 ≤ head.start by omega) p
  obtain ⟨hq, lq, rq⟩ := Segment.ofTraversal_move_start conditions.ordered widenedOrder heading
    (show line - 1 ≤ head.start by omega) q
  exact contains p q (by rwa [hp, hq])
    ⟨by rw [rq]; exact lp.trans_lt overlaps.1, by rw [rp]; exact lq.trans_lt overlaps.2⟩

/-- A return path whose two endpoints coincide on the left has a
layout exposing both ends, given a compatible layout of its staggered
and capped word. The first run is the lower one at the return point. -/
theorem exposed_orders_of_left_return
    {head last : Run} {middle : List Run} {line : Nat}
    (conditions : RunConditions (head :: (middle ++ [last])))
    (heading : head.forward = true) (ending : last.forward = false)
    (starts : head.start = line) (finishes : last.finish = line) (positive : 0 < line)
    (middleInside : ∀ s ∈ middle, line < s.left)
    (headLower : head.height < last.height)
    (ends : ((head :: (middle ++ [last])).map Run.finish).Nodup)
    (marksClear : ∀ s ∈ head :: (middle ++ [last]), ∀ m ∈ s.marks,
      m.1 ∉ (head :: (middle ++ [last])).map Run.finish)
    (joinsCore : ∀ a b, (a,b) ∈ (head :: (middle ++ [last])).zip (middle ++ [last]) →
      joins (head :: (middle ++ [last])) a b = true)
    (orders : CompatibleDrawingOrders (.east :: (word (head :: (middle ++ [last])) ++ [.west])))
    (first : Bool) :
    let core := head :: (middle ++ [last])
    ∃ out : TunnelWallOrder first (word core).get,
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out (List.cons_ne_nil _ _) := by
  obtain ⟨out, exposed, nesting⟩ := orders_of_left_return conditions heading ending starts finishes positive
    middleInside headLower ends marksClear joinsCore .both orders first
  exact ⟨out, exposed.1 (by decide), exposed.2 rfl, nesting⟩

end MapFolding.RayDiagram
