import MapFolding.StackAssembly
import MapFolding.StackRayCoordinates
import MapFolding.DiagramSlice
import Mathlib.Tactic.FinCases

/-! A vertical separator through marker abscissas divides the segments
into two blocks. Across the separator, the ray links reverse the
order of the walls because the incident tunnels nest in the same
order on both sides. -/

namespace MapFolding

open GluingCandidate

variable {word : List Junction} {x : WordPoint word → Nat} {atX : Nat}

/-- No segment straddles the line at `atX`. -/
structure DiagramSeparator (x : WordPoint word → Nat) (atX : Nat) : Prop where
  ordered : ∀ g, x (gapLeft word g) < x (gapRight word g)
  separated : ∀ g, x (gapRight word g) ≤ atX ∨ atX ≤ x (gapLeft word g)

namespace DiagramSeparator

/-- The block on the right of the separator. -/
def rightBlock (x : WordPoint word → Nat) (atX : Nat) (g : Fin (word.length + 1)) : Bool :=
  decide (atX ≤ x (gapLeft word g))

private theorem not_in_gap_of_same_run
    (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {g : Fin (word.length + 1)} (same : gapRun word g = gapRun word j.castSucc) :
    ¬ InGap x (markerPoint j) g := by
  intro inside
  rcases Nat.lt_or_ge j.val g.val with after | before
  · have run := (ray_same_run j ray).symm.trans same.symm
    have coordinates := Horizontal.weak_order_on_run_of_gaps ordered (congrArg Fin.val run)
      (s := markerPoint j) (u := g.castSucc) le_rfl (Nat.le_succ _) after
    have direction : goingRight word j.succ.val = goingRight word g.val :=
      congrArg (fun r : RunIndex word => r.val % 2 == 0) run
    rw [direction] at coordinates
    cases heading : goingRight word g.val <;>
      simp [heading, InGap, gapLeft, gapRight] at coordinates inside <;> omega
  · have coordinates := Horizontal.weak_order_on_run_of_gaps ordered (congrArg Fin.val same)
      (s := g.succ) (u := markerPoint j) (Nat.le_succ _) le_rfl (Nat.succ_le_succ before)
    cases heading : goingRight word g.val <;>
      simp [heading, InGap, gapLeft, gapRight] at coordinates inside <;> omega

/-- A marker gives a separator if no higher gap straddles it. Ray matching
rules out straddling by lower gaps. -/
theorem of_exposed_marker {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (exposed : ∀ g, height (gapRun word j.castSucc) < height (gapRun word g) →
      ¬ InGap x (markerPoint j) g) :
    DiagramSeparator x (x (markerPoint j)) := by
  refine ⟨order.gaps, fun g => ?_⟩
  by_contra! inside
  have atGap : InGap x (markerPoint j) g := ⟨inside.2, inside.1⟩
  rcases lt_trichotomy (height (gapRun word g)) (height (gapRun word j.castSucc)) with lower | same | higher
  · obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
    obtain ⟨top, topMem, topHeight, mark⟩ := RayDiagram.drawWord_mark_of_order order read
    obtain ⟨bottom, bottomMem, bottomHeight, left, right⟩ :=
      RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
    have below : bottom.height < top.height := by simpa only [topHeight, bottomHeight] using lower
    have edge := Horizontal.gap_in_run_span_of_gaps order.gaps g
    have covers : bottom.covers (x (markerPoint j)) = true := by
      simp [RayDiagram.Run.covers, left, right, edge.1.trans atGap.1.le, atGap.2.le.trans edge.2]
    have matchMark := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp matched top topMem)
      (x (markerPoint j), color) mark) bottom bottomMem
    have bottomMark : (x (markerPoint j), color) ∈ bottom.marks := by
      simpa [below, covers] using matchMark
    obtain ⟨k, c, readK, heightK, aligned⟩ := RayDiagram.drawWord_mark_origin_of_order order bottomMem bottomMark
    have rayK : (word.get k).switchWalls = true := by
      rw [switchWalls_eq_isRay, show toRay (word.get k) = some c from readK]
      rfl
    have runK : gapRun word g = gapRun word k.castSucc := injective (bottomHeight.symm.trans heightK)
    apply not_in_gap_of_same_run order.gaps rayK runK
    have sameX : x (markerPoint j) = x (markerPoint k) := congrArg Prod.fst aligned
    simpa only [InGap, sameX] using atGap
  · exact not_in_gap_of_same_run order.gaps ray (injective same) atGap
  · exact exposed g higher atGap

private theorem point_of_index {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    {r : RayDiagram.Run} (mem : r ∈ RayDiagram.drawWord x height)
    {g : Fin (word.length + 1)} (same : r.height = height (gapRun word g))
    (left : r.left = x (runLeftPoint g).val) (right : r.right = x (runRightPoint g).val)
    {p : WordPoint word} (lp : (firstRunGap g).val ≤ p.val) (pr : p.val ≤ (lastRunGap g).val + 1) :
    x p ∈ r.points := by
  have ends : x (firstRunGap g).castSucc ∈ r.points ∧ x (lastRunGap g).succ ∈ r.points := by
    have points := r.edge_points
    rw [left, right] at points
    cases dir : goingRight word g.val
    · simpa [runLeftPoint, runRightPoint, dir] using points.symm
    · simpa [runLeftPoint, runRightPoint, dir] using points
  rcases Nat.lt_or_eq_of_le lp with after | first
  · rcases Nat.lt_or_eq_of_le pr with before | last
    · let j : Fin word.length := ⟨p.val - 1, by have := (lastRunGap g).isLt; omega⟩
      have point : markerPoint j = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
      have old : gapRun word j.castSucc = gapRun word g := gap_same_in_span
        (show (firstRunGap g).val ≤ j.val by dsimp [j]; omega)
        (show j.val ≤ (lastRunGap g).val by dsimp [j]; omega)
      have next : gapRun word j.succ = gapRun word g := gap_same_in_span
        (show (firstRunGap g).val ≤ j.val + 1 by dsimp [j]; omega)
        (show j.val + 1 ≤ (lastRunGap g).val by dsimp [j]; omega)
      have ray : (toRay word[j.val]).isSome = true := by
        have step := runNumber_step (word := word) j.isLt
        have eq : runNumber word (j.val + 1) = runNumber word j.val := congrArg Fin.val (next.trans old.symm)
        cases present : (toRay word[j.val]).isSome <;> simp [present, eq] at step ⊢
      obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ray
      obtain ⟨s, smem, h, mark⟩ := RayDiagram.drawWord_mark_of_order order read
      have eq := RayDiagram.drawWord_run_eq_of_height injective smem mem (by rw [h, old, same])
      rw [eq, point] at mark
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mark))
    · exact (Fin.ext last : p = (lastRunGap g).succ) ▸ ends.2
  · exact (Fin.ext first : (firstRunGap g).castSucc = p) ▸ ends.1

/-- Each indexed gap is a segment of its corresponding drawn run. -/
theorem gap_segment {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    {r : RayDiagram.Run} (mem : r ∈ RayDiagram.drawWord x height)
    {g : Fin (word.length + 1)} (same : r.height = height (gapRun word g))
    (left : r.left = x (runLeftPoint g).val) (right : r.right = x (runRightPoint g).val) :
    (x (gapLeft word g), x (gapRight word g)) ∈ r.segments := by
  obtain ⟨l, h⟩ := gap_in_run (g := g) rfl
  have a := point_of_index order injective mem same left right
    (p := g.castSucc) l (Nat.le_succ_of_le h)
  have b := point_of_index order injective mem same left right
    (p := g.succ) (Nat.le_succ_of_le l) (Nat.succ_le_succ h)
  have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps g
  rw [← left, ← right] at bounds
  have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem
  refine r.segment_of_points ordered ?_ ?_ (order.gaps g) ?_
  · cases dir : goingRight word g.val
    · simpa [gapLeft, dir] using b
    · simpa [gapLeft, dir] using a
  · cases dir : goingRight word g.val
    · simpa [gapRight, dir] using a
    · simpa [gapRight, dir] using b
  · intro p hp inside
    obtain ⟨m, mark, rfl⟩ := r.marker_of_interior_point hp (Nat.lt_of_le_of_lt bounds.1 inside.1)
      (Nat.lt_of_lt_of_le inside.2 bounds.2)
    obtain ⟨j, color, read, jHeight, aligned⟩ := RayDiagram.drawWord_mark_origin_of_order order mem mark
    have ray : (word.get j).switchWalls = true := by
      rw [switchWalls_eq_isRay, show toRay (word.get j) = some color from read]
      rfl
    have sameRun := injective (same.symm.trans jHeight)
    have equalX : m.1 = x (markerPoint j) := congrArg Prod.fst aligned
    rw [equalX] at inside
    exact not_in_gap_of_same_run order.gaps ray sameRun inside

/-- Every indexed gap with a positive intersection with a window occurs
as a segment of the slice on its original run. -/
theorem gap_in_slice {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Fin (word.length + 1)) {lo hi : Nat}
    (nonempty : max lo (x (gapLeft word g)) < min hi (x (gapRight word g))) :
    ∃ r ∈ RayDiagram.slice (RayDiagram.drawWord x height) lo hi,
      r.height = height (gapRun word g) ∧
        (max lo (x (gapLeft word g)), min hi (x (gapRight word g))) ∈ r.segments := by
  obtain ⟨r, mem, atHeight, loR, hiR⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
  have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps g
  rw [← loR, ← hiR] at bounds
  have positive : max lo r.left < min hi r.right := by omega
  have rOrdered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem
  exact ⟨r.clipped lo hi, RayDiagram.mem_slice.mpr ⟨r, mem, positive, rfl⟩,
    RayDiagram.Run.clipped_height r lo hi ▸ atHeight,
    RayDiagram.Run.clip_segment rOrdered (gap_segment order injective mem atHeight loR hiR) nonempty⟩

/-- Each drawn run segment is the gap of a column on that run. -/
theorem gap_of_segment {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {r : RayDiagram.Run} (mem : r ∈ RayDiagram.drawWord x height)
    {a b : Nat} (segment : (a, b) ∈ r.segments) :
    ∃ i : Fin (word.length + 1), r.height = height (gapRun word i) ∧
      a = x (gapLeft word i) ∧ b = x (gapRight word i) := by
  have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem
  obtain ⟨aMem, bMem⟩ := RayDiagram.Run.segment_endpoints_mem segment
  have before := (r.point_between_edges ordered aMem).1
  have after := (r.point_between_edges ordered bMem).2
  have width := r.segment_lt ordered segment
  obtain ⟨g, same, left, right⟩ := RayDiagram.drawWord_run_span_of_gaps order.gaps mem
  -- Double the coordinates to sample the interior of the first unit.
  have mid : 2 * x (runLeftPoint g).val ≤ 2 * a + 1 ∧
      2 * a + 1 ≤ 2 * x (runRightPoint g).val := by
    rw [← left, ← right]
    omega
  have doubled (i : Fin (word.length + 1)) : 2 * x (gapLeft word i) < 2 * x (gapRight word i) := by
    have positive := order.gaps i
    omega
  obtain ⟨i, runEq, low, high⟩ := covered_run_has_ordered_gap (x := fun p => 2 * x p) doubled g mid
  obtain ⟨iLeft, iRight⟩ := run_endpoints_eq runEq.symm
  have sameI := same.trans (congrArg height runEq).symm
  have gap := gap_segment order injective mem sameI (by rw [← iLeft]; exact left)
    (by rw [← iRight]; exact right)
  have eq : (a, b) = (x (gapLeft word i), x (gapRight word i)) := by
    by_contra distinct
    have separate := r.segments_separated ordered segment gap distinct
    omega
  exact ⟨i, sameI, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

variable (separator : DiagramSeparator x atX)
include separator

/-- The indexed separator cuts no interior of a drawn run segment. -/
theorem isSeparator {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) : RayDiagram.IsSeparator (RayDiagram.drawWord x height) atX := by
  intro r mem a b segment inside
  obtain ⟨g, _, left, right⟩ := gap_of_segment order injective mem segment
  have separated := separator.separated g
  omega

omit separator in
/-- A slice between indexed separators retains the diagram's run conditions
and contains exactly the column gaps inside the window. -/
theorem slice_columns {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (valid : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {lo hi : Nat} (left : DiagramSeparator x lo) (right : DiagramSeparator x hi) :
    let sliced := RayDiagram.slice (RayDiagram.drawWord x height) lo hi
    RayDiagram.RunConditions sliced ∧
      ∀ g, (∃ r ∈ sliced, r.height = height (gapRun word g) ∧
        (x (gapLeft word g), x (gapRight word g)) ∈ r.segments) ↔
          lo ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ hi := by
  have l := left.isSeparator order injective
  have h := right.isSeparator order injective
  have conditions := (RayDiagram.RunConditions.of_check valid).slice l h
  refine ⟨conditions, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨r, mem, _, segment⟩
    obtain ⟨s, old, positive, rfl⟩ := RayDiagram.mem_slice.mp mem
    exact ((RayDiagram.Run.clipped_segments_iff
      (List.all_eq_true.mp (RayDiagram.ordered_of_check valid) s old) old l h positive).mp segment).2
  · rintro ⟨loG, hiG⟩
    have nonempty : max lo (x (gapLeft word g)) < min hi (x (gapRight word g)) := by
      simpa only [Nat.max_eq_right loG, Nat.min_eq_right hiG] using order.gaps g
    simpa only [Nat.max_eq_right loG, Nat.min_eq_right hiG] using gap_in_slice order injective g nonempty

theorem in_left {g : Fin (word.length + 1)} (left : rightBlock x atX g = false) :
    x (gapRight word g) ≤ atX :=
  (separator.separated g).resolve_right (of_decide_eq_false left)

omit separator in
theorem in_right {g : Fin (word.length + 1)} (right : rightBlock x atX g = true) :
    atX ≤ x (gapLeft word g) :=
  of_decide_eq_true right

private theorem rightBlock_false_iff {g : Fin (word.length + 1)} :
    rightBlock x atX g = false ↔ x (gapRight word g) ≤ atX := by
  refine ⟨separator.in_left, fun left => decide_eq_false ?_⟩
  exact fun right => (Nat.lt_of_le_of_lt right (separator.ordered g)).not_ge left

/-- The two slices contain the column gaps of their corresponding stack blocks.
Both slices retain the diagram's run conditions. -/
theorem slice_blocks {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (valid : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {cap : Nat} (bound : ∀ g, x (gapRight word g) ≤ cap) :
    let runs := RayDiagram.drawWord x height
    let left := RayDiagram.slice runs 0 atX
    let right := RayDiagram.slice runs atX cap
    RayDiagram.RunConditions left ∧ RayDiagram.RunConditions right ∧
      ∀ (side : Bool) (g : Fin (word.length + 1)),
        (∃ r ∈ (if side then right else left), r.height = height (gapRun word g) ∧
          (x (gapLeft word g), x (gapRight word g)) ∈ r.segments) ↔
            rightBlock x atX g = side := by
  let start : DiagramSeparator x 0 := ⟨order.gaps, fun _ => Or.inr (Nat.zero_le _)⟩
  let finish : DiagramSeparator x cap := ⟨order.gaps, fun g => Or.inl (bound g)⟩
  obtain ⟨leftCond, leftGap⟩ := slice_columns order injective valid start separator
  obtain ⟨rightCond, rightGap⟩ := slice_columns order injective valid separator finish
  refine ⟨leftCond, rightCond, fun side g => ?_⟩
  cases side
  · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, true_and, separator.rightBlock_false_iff] using leftGap g
  · simpa only [↓reduceIte, bound g, and_true, rightBlock, decide_eq_true_eq] using rightGap g

omit separator in
private theorem marker_between {j : Fin word.length}
    (endpoint : ∀ g : Fin (word.length + 1), x (gapLeft word g) < x (gapRight word g))
    {g : Fin (word.length + 1)} (atGap : markerPoint j = g.castSucc ∨ markerPoint j = g.succ) :
    x (gapLeft word g) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight word g) := by
  rcases atGap with eq | eq <;> rw [eq]
  all_goals
    have order := endpoint g
    cases heading : goingRight word g.val <;> simp [gapLeft, gapRight, heading] at order ⊢ <;> omega

private theorem cut_at_separator {j : Fin word.length}
    (joins : StackAssembly.joinsBlocks (rightBlock x atX) j) : x (markerPoint j) = atX := by
  have first := marker_between separator.ordered (g := j.castSucc) (Or.inr rfl)
  have second := marker_between separator.ordered (g := j.succ) (Or.inl rfl)
  unfold StackAssembly.joinsBlocks at joins
  cases a : rightBlock x atX j.castSucc <;> cases b : rightBlock x atX j.succ <;> simp [a, b] at joins
  · exact le_antisymm (first.2.trans (separator.in_left a)) ((in_right b).trans second.1)
  · exact le_antisymm (second.2.trans (separator.in_left b)) ((in_right a).trans first.1)

private theorem cut_blocks {j : Fin word.length} (on : x (markerPoint j) = atX) :
    rightBlock x atX j.castSucc = !goingRight word j.val ∧
      rightBlock x atX j.succ = goingRight word j.succ.val := by
  have prev : j.castSucc.succ = markerPoint j := rfl
  have next : j.succ.castSucc = markerPoint j := rfl
  constructor
  · cases direction : goingRight word j.val
    · simp [rightBlock, gapLeft, direction, prev, on]
    · simpa [direction] using separator.rightBlock_false_iff.mpr
        (by simp [gapRight, direction, prev, on])
  · cases direction : goingRight word j.succ.val
    · simpa [direction] using separator.rightBlock_false_iff.mpr
        (by simp only [gapRight, direction, Bool.false_eq_true, ↓reduceIte, next, on, le_rfl])
    · simp only [rightBlock, gapLeft, direction, ↓reduceIte, next, on, le_rfl, decide_true]

/-- The joining cuts are exactly the north and south markers on the
separator. A turn opens and closes on the same side of the line. -/
theorem joinsBlocks_iff {j : Fin word.length} :
    StackAssembly.joinsBlocks (rightBlock x atX) j ↔
      (word.get j).switchWalls = true ∧ x (markerPoint j) = atX := by
  have directions := RayDiagram.directions_step j
  change goingRight word j.succ.val =
    (if (toRay (word.get j)).isSome then goingRight word j.val else !goingRight word j.val) at directions
  rw [← switchWalls_eq_isRay j] at directions
  constructor
  · intro joins
    have atCut := separator.cut_at_separator joins
    refine ⟨?_, atCut⟩
    have side := separator.cut_blocks atCut
    unfold StackAssembly.joinsBlocks at joins
    rw [side.1, side.2, directions] at joins
    cases h : (word.get j).switchWalls <;> simp_all
  · rintro ⟨ray, atCut⟩
    have side := separator.cut_blocks atCut
    unfold StackAssembly.joinsBlocks
    rw [side.1, side.2, directions, ray]
    cases goingRight word j.val <;> decide

theorem geometric_blocks {j : Fin word.length} (joins : StackAssembly.joinsBlocks (rightBlock x atX) j) :
    rightBlock x atX (leftTunnelColumn word j) = false ∧
      rightBlock x atX (rightTunnelColumn word j) = true := by
  obtain ⟨ray, on⟩ := separator.joinsBlocks_iff.mp joins
  obtain ⟨endsLeft, startsRight⟩ := adjacent_ray_gaps j ray
  exact ⟨separator.rightBlock_false_iff.mpr (by rw [endsLeft, on]),
    decide_eq_true (by rw [startsRight, on])⟩

omit separator in
/-- A ray on a highest run gives a separator with a gap on each side. -/
theorem splits_at_highest_marker {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (highest : ∀ g, height (gapRun word g) ≤ height (gapRun word j.castSucc)) :
    DiagramSeparator x (x (markerPoint j)) ∧
      rightBlock x (x (markerPoint j)) (leftTunnelColumn word j) = false ∧
      rightBlock x (x (markerPoint j)) (rightTunnelColumn word j) = true := by
  have sep := of_exposed_marker order injective matched ray (fun g higher => ((highest g).not_gt higher).elim)
  exact ⟨sep, sep.geometric_blocks (sep.joinsBlocks_iff.mpr ⟨ray, rfl⟩)⟩

private theorem ray_heights_ne {height : RunIndex word → Nat} (injective : Function.Injective height)
    {j k : Fin word.length} (different : j ≠ k)
    (joinJ : StackAssembly.joinsBlocks (rightBlock x atX) j)
    (joinK : StackAssembly.joinsBlocks (rightBlock x atX) k) :
    height (gapRun word j.castSucc) ≠ height (gapRun word k.castSucc) := by
  obtain ⟨rayJ, atJ⟩ := separator.joinsBlocks_iff.mp joinJ
  obtain ⟨rayK, atK⟩ := separator.joinsBlocks_iff.mp joinK
  have impossible {p q : Fin word.length} (lt : p < q)
      (pRay : (word.get p).switchWalls = true) (same : gapRun word p.castSucc = gapRun word q.castSucc)
      (aligned : x (markerPoint p) = x (markerPoint q)) : False := by
    have span := Horizontal.run_coordinate_order_of_gaps separator.ordered
      (first := p.succ) (last := q.castSucc) (Nat.succ_le_of_lt lt)
      (congrArg Fin.val ((ray_same_run p pRay).symm.trans same))
    change (if goingRight word p.succ.val then x (markerPoint p) < x (markerPoint q)
      else x (markerPoint q) < x (markerPoint p)) at span
    rw [aligned] at span
    cases goingRight word p.succ.val <;> simp at span
  intro eq
  rcases lt_or_gt_of_ne different with before | after
  · exact impossible before rayJ (injective eq) (atJ.trans atK.symm)
  · exact impossible after rayK (injective eq.symm) (atK.trans atJ.symm)

/-- The endpoints of a ray link listed in geometric block order. -/
theorem joiningEnds_at_ray {j : Fin word.length}
    (joins : StackAssembly.joinsBlocks (rightBlock x atX) j) (p : Bool) :
    let s := if goingRight word j.val then p else !p
    StackAssembly.joiningEnds (rightBlock x atX) (StackAssembly.link word.get j p) =
      ((s, leftTunnelColumn word j), (!s, rightTunnelColumn word j)) := by
  have ray := (separator.joinsBlocks_iff.mp joins).1
  have sides := separator.geometric_blocks joins
  change word[j.val].switchWalls = true at ray
  cases direction : goingRight word j.val <;>
    simp [leftTunnelColumn, rightTunnelColumn, direction, StackAssembly.joiningEnds,
      StackAssembly.link, ray] at sides ⊢
  all_goals simp [sides.1, sides.2]

/-- The joining links at a geometric separator are automatically
noncrossing once the two block orders nest overlapping tunnels. -/
theorem joiningLinksNoncrossing {rank : StackAssembly.WallRanks word.length}
    {height : RunIndex word → Nat} (injective : Function.Injective height)
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (contains : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → GapOverlap x a b →
      InsideTunnel (wallInterval rank a) (wallInterval rank b))
    {j k : Fin word.length} (different : j ≠ k)
    (joinJ : StackAssembly.joinsBlocks (rightBlock x atX) j)
    (joinK : StackAssembly.joinsBlocks (rightBlock x atX) k) (p q : Bool) :
    StackAssembly.JoiningLinksNoncrossing (rightBlock x atX) rank (StackAssembly.link word.get j p)
      (StackAssembly.link word.get k q) := by
  obtain ⟨rayJ, atJ⟩ := separator.joinsBlocks_iff.mp joinJ
  obtain ⟨rayK, atK⟩ := separator.joinsBlocks_iff.mp joinK
  obtain ⟨jLeft, jRight⟩ := adjacent_ray_gaps j rayJ
  obtain ⟨kLeft, kRight⟩ := adjacent_ray_gaps k rayK
  obtain ⟨runJL, runJR⟩ := adjacent_ray_runs j rayJ
  obtain ⟨runKL, runKR⟩ := adjacent_ray_runs k rayK
  let l := leftTunnelColumn word j
  let r := rightTunnelColumn word j
  let l' := leftTunnelColumn word k
  let r' := rightTunnelColumn word k
  have overlapsLeft : GapOverlap x l l' := by
    have hl := separator.ordered l
    have hl' := separator.ordered l'
    rw [jLeft, atJ] at hl
    rw [kLeft, atK] at hl'
    unfold GapOverlap
    rw [kLeft, atK, jLeft, atJ]
    exact ⟨hl, hl'⟩
  have overlapsRight : GapOverlap x r r' := by
    have hr := separator.ordered r
    have hr' := separator.ordered r'
    rw [jRight, atJ] at hr
    rw [kRight, atK] at hr'
    unfold GapOverlap
    rw [jRight, atJ, kRight, atK]
    exact ⟨hr', hr⟩
  unfold StackAssembly.JoiningLinksNoncrossing
  rw [separator.joiningEnds_at_ray joinJ p, separator.joiningEnds_at_ray joinK q]
  let a := if goingRight word j.val then p else !p
  let b := if goingRight word k.val then q else !q
  change ¬ ((rank (a, l) < rank (b, l') ∧ rank (!a, r) < rank (!b, r')) ∨
    (rank (b, l') < rank (a, l) ∧ rank (!b, r') < rank (!a, r)))
  have ol := ordered l
  have ol' := ordered l'
  have oright := ordered r
  have oright' := ordered r'
  rcases lt_or_gt_of_ne (separator.ray_heights_ne injective different joinJ joinK) with lt | gt
  · have insideL := contains (show height (gapRun word l) < height (gapRun word l') by rwa [runJL, runKL]) overlapsLeft
    have insideR := contains (show height (gapRun word r) < height (gapRun word r') by rwa [runJR, runKR]) overlapsRight
    simp only [InsideTunnel, wallInterval] at insideL insideR
    cases b <;> cases a <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  · have insideL := contains (show height (gapRun word l') < height (gapRun word l) by rwa [runJL, runKL]) overlapsLeft.symm
    have insideR := contains (show height (gapRun word r') < height (gapRun word r) by rwa [runJR, runKR]) overlapsRight.symm
    simp only [InsideTunnel, wallInterval] at insideL insideR
    cases a <;> cases b <;> simp only [Bool.not_true, Bool.not_false] <;> omega

/-- Overlapping gaps are in the same block. -/
theorem same_block_of_overlap {a b : Fin (word.length + 1)} (overlap : GapOverlap x a b) :
    rightBlock x atX a = rightBlock x atX b := by
  cases aSide : rightBlock x atX a <;> cases bSide : rightBlock x atX b
  · rfl
  · exact ((overlap.2.trans_le (separator.in_left aSide)).not_ge (in_right bSide)).elim
  · exact ((overlap.1.trans_le (separator.in_left bSide)).not_ge (in_right aSide)).elim
  · rfl

/-- A gap passing through a turn station lies in the block of both
incident gaps. Thus a separator does not create a new turn obstruction
between the blocks. -/
theorem same_block_at_turn {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {g : Fin (word.length + 1)} (through : InGap x (markerPoint j) g) :
    rightBlock x atX g = rightBlock x atX j.castSucc ∧
      rightBlock x atX g = rightBlock x atX j.succ := by
  have stay : rightBlock x atX j.castSucc = rightBlock x atX j.succ := by
    by_contra joins
    have ray := (separator.joinsBlocks_iff.mp joins).1
    rw [turn] at ray
    contradiction
  have first := marker_between separator.ordered (g := j.castSucc) (Or.inr rfl)
  have block : rightBlock x atX g = rightBlock x atX j.castSucc := by
    cases atG : rightBlock x atX g <;> cases atJ : rightBlock x atX j.castSucc
    · rfl
    · have above := (in_right atJ).trans first.1
      have below := through.2.trans_le (separator.in_left atG)
      exact (below.not_ge above).elim
    · have above := (in_right atG).trans_lt through.1
      have below := first.2.trans (separator.in_left atJ)
      exact (above.not_ge below).elim
    · rfl
  exact ⟨block, block.trans stay⟩

/-- Joining markers on a separator share a letter when rays match, and
share a folded side when aligned markers have equal cut parity. -/
theorem joining_rays_agree {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (sameSide : AlignedRaysSameSide x height) {j k : Fin word.length}
    (joinJ : StackAssembly.joinsBlocks (rightBlock x atX) j)
    (joinK : StackAssembly.joinsBlocks (rightBlock x atX) k) :
    word.get j = word.get k ∧ j.val % 2 = k.val % 2 := by
  by_cases eq : j = k
  · subst k
    exact ⟨rfl, rfl⟩
  obtain ⟨rayJ, onJ⟩ := separator.joinsBlocks_iff.mp joinJ
  obtain ⟨rayK, onK⟩ := separator.joinsBlocks_iff.mp joinK
  have aligned := onJ.trans onK.symm
  rcases lt_or_gt_of_ne (separator.ray_heights_ne injective eq joinJ joinK) with below | above
  · exact ⟨(RayDiagram.aligned_labels_of_matchingRays order matched rayK rayJ below aligned.symm).symm,
      (sameSide k j rayK rayJ below aligned.symm).symm⟩
  · exact ⟨RayDiagram.aligned_labels_of_matchingRays order matched rayJ rayK above aligned,
      sameSide j k rayJ rayK above aligned⟩

/-- One first-seam label makes every joining ray put the left block
below the right block. -/
theorem exists_joining_direction {height : RunIndex word → Nat} (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    (sameSide : AlignedRaysSameSide x height) :
    ∃ first : Bool, ∀ j, StackAssembly.joinsBlocks (rightBlock x atX) j →
      (first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south))) = true := by
  classical
  by_cases nonempty : ∃ j, StackAssembly.joinsBlocks (rightBlock x atX) j
  · obtain ⟨root, joins⟩ := nonempty
    let direction := decide (root.val % 2 = 0) ^^ (word.get root == .south)
    refine ⟨!direction, fun j joinJ => ?_⟩
    obtain ⟨sameLetter, parity⟩ := separator.joining_rays_agree order injective matched sameSide joinJ joins
    rw [sameLetter, parity]
    change (!direction ^^ direction) = true
    cases direction <;> decide
  · exact ⟨false, fun j joinJ => (nonempty ⟨j, joinJ⟩).elim⟩

/-- Assemble two wall orders on the sides of a ray-diagram separator.
The within-block steps and links are inherited. The local phase at
each joining ray prescribes the block order, and the joining ports
must be exposed. Nesting of overlapping tunnels supplies the
remaining noncrossing conditions. -/
theorem exists_joined_layout {first : Bool} {rank : StackAssembly.WallRanks word.length}
    {height : RunIndex word → Nat} (injective : Function.Injective height)
    (ordered : ∀ i, rank (false, i) < rank (true, i))
    (laminar : ∀ {i j}, i ≠ j → rightBlock x atX i = rightBlock x atX j →
      LaminarTunnels (wallInterval rank i) (wallInterval rank j))
    (contains : ∀ {a b}, height (gapRun word a) < height (gapRun word b) → GapOverlap x a b →
      InsideTunnel (wallInterval rank a) (wallInterval rank b))
    (internalSteps : ∀ j, ¬ StackAssembly.joinsBlocks (rightBlock x atX) j →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (joiningDirection : ∀ j, StackAssembly.joinsBlocks (rightBlock x atX) j →
      (first ^^ (decide (j.val % 2 = 0) ^^ (word.get j == .south))) = true)
    (internalLinks : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
      ¬ StackAssembly.joinsBlocks (rightBlock x atX) j →
      ¬ StackAssembly.joinsBlocks (rightBlock x atX) k →
      rightBlock x atX j.castSucc = rightBlock x atX k.castSucc → ∀ a b,
        ¬ StackAssembly.linkCrosses (fun p => (rank p).val)
          (StackAssembly.link word.get j a) (StackAssembly.link word.get k b))
    (exposed : ∀ j k : Fin word.length, j.val % 2 = k.val % 2 →
      StackAssembly.joinsBlocks (rightBlock x atX) j →
      ¬ StackAssembly.joinsBlocks (rightBlock x atX) k → ∀ a b,
        StackAssembly.PortExposed (rightBlock x atX) rank
          (StackAssembly.link word.get j a) (StackAssembly.link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ a b, rightBlock x atX a = false → rightBlock x atX b = true →
        BelowTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) := by
  let upper := rightBlock x atX
  let interval := StackAssembly.joinedInterval upper rank
  have within (p q : StackAssembly.Wall word.length) (eq : upper p.2 = upper q.2) :
      StackAssembly.wallCoordinate upper rank p < StackAssembly.wallCoordinate upper rank q ↔
        rank p < rank q :=
    StackAssembly.wallCoordinate_lt_within upper rank eq
  have withinInside {a b : Fin (word.length + 1)} (eq : upper a = upper b) :
      InsideTunnel (interval a) (interval b) ↔ InsideTunnel (wallInterval rank a) (wallInterval rank b) := by
    simp only [InsideTunnel, interval, StackAssembly.joinedInterval, wallInterval,
      within (false, b) (false, a) eq.symm, within (true, a) (true, b) eq]
    rfl
  have withinBelow {a b : Fin (word.length + 1)} (eq : upper a = upper b) :
      BelowTunnel (interval a) (interval b) ↔ BelowTunnel (wallInterval rank a) (wallInterval rank b) := by
    simp only [BelowTunnel, interval, StackAssembly.joinedInterval, wallInterval, within (true, a) (false, b) eq]
    rfl
  have across {a b : Fin (word.length + 1)} (lo : upper a = false) (hi : upper b = true) :
      BelowTunnel (interval a) (interval b) :=
    StackAssembly.wallCoordinate_lt_across (a := (true, a)) (b := (false, b)) upper rank lo hi
  have steps (j : Fin word.length) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) (interval j.castSucc) (interval j.succ) := by
    by_cases joins : StackAssembly.joinsBlocks upper j
    · have ray := (separator.joinsBlocks_iff.mp joins).1
      obtain ⟨lo, hi⟩ := separator.geometric_blocks joins
      apply TunnelWallOrder.ray_step_of_left_below ray (joiningDirection j joins)
      have stepOrder := across lo hi
      cases direction : goingRight word j.val <;> simpa [leftTunnelColumn, rightTunnelColumn, direction] using stepOrder
    · have eq : upper j.castSucc = upper j.succ := not_not.mp joins
      have internal := internalSteps j joins
      cases read : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
        simpa only [read, phase, TunnelStep, withinBelow eq, withinBelow eq.symm,
          withinInside eq, withinInside eq.symm] using internal
  have links : StackAssembly.LinkConditions word.get upper rank :=
    ⟨internalLinks, exposed, fun _ _ different _ => separator.joiningLinksNoncrossing injective ordered contains different⟩
  obtain ⟨layout, order⟩ := StackAssembly.exists_joined_wall_order upper rank ordered laminar steps links
  refine ⟨layout, ?_, ?_⟩
  · intro a b lower overlap
    have nested := (withinInside (separator.same_block_of_overlap overlap)).mpr (contains lower overlap)
    exact ⟨(order (false, b) (false, a)).mpr nested.1, (order (true, a) (true, b)).mpr nested.2⟩
  · intro a b lo hi
    exact (order (true, a) (false, b)).mpr (across lo hi)

end DiagramSeparator

namespace DiagramSeparator

private def nenWord : List Junction := [.north, .east, .north]

private def nenX (p : WordPoint nenWord) : Nat := ([0, 2, 4, 2, 1] : List Nat).get p

private def nenHeight (r : RunIndex nenWord) : Nat := ([1, 0] : List Nat).get r

private def nenRank : StackAssembly.WallRanks nenWord.length := fun (wall, i) =>
  if wall then ([3, 3, 2, 2] : List (Fin 8)).get i else ([0, 0, 1, 1] : List (Fin 8)).get i

/-- The aligned north rays of this NEN diagram join two nested
two-column stacks. The partial ranks can be reused in both blocks. -/
theorem nen_joined_stack :
    ∃ layout : TunnelWallOrder false nenWord.get,
      RayDiagram.check (RayDiagram.drawWord nenX nenHeight) = true ∧ RespectsTunnelNesting layout nenX nenHeight := by
  have separator : DiagramSeparator nenX 2 := ⟨by unfold gapLeft gapRight; decide,
    by unfold gapLeft gapRight; decide⟩
  have heights : ∀ a b : Fin 2, nenHeight a = nenHeight b → a = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have injective : Function.Injective nenHeight := fun a b eq => heights a b eq
  have ordered : ∀ i : Fin 4, nenRank (false, i) < nenRank (true, i) := by decide
  have laminar : ∀ a b : Fin 4, a ≠ b → rightBlock nenX 2 a = rightBlock nenX 2 b →
      LaminarTunnels (wallInterval nenRank a) (wallInterval nenRank b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> unfold LaminarTunnels InsideTunnel BelowTunnel <;> decide
  have contains : ∀ a b : Fin 4, nenHeight (gapRun nenWord a) < nenHeight (gapRun nenWord b) →
      GapOverlap nenX a b → InsideTunnel (wallInterval nenRank a) (wallInterval nenRank b) := by
    unfold GapOverlap InsideTunnel
    decide
  obtain ⟨layout, overlaps, _⟩ := separator.exists_joined_layout (first := false) injective ordered
    (fun {a b} => laminar a b) (fun {a b} => contains a b)
    (by
      intro j internal
      fin_cases j
      · exact (internal (show StackAssembly.joinsBlocks (rightBlock nenX 2) (0 : Fin 3) from
          by unfold StackAssembly.joinsBlocks; decide)).elim
      · change InsideTunnel (wallInterval nenRank 2) (wallInterval nenRank 1)
        unfold InsideTunnel
        decide
      · exact (internal (show StackAssembly.joinsBlocks (rightBlock nenX 2) (2 : Fin 3) from
          by unfold StackAssembly.joinsBlocks; decide)).elim)
    (by
      intro j
      fin_cases j <;> unfold StackAssembly.joinsBlocks <;> decide)
    (by
      intro j k
      fin_cases j <;> fin_cases k <;> unfold StackAssembly.joinsBlocks StackAssembly.linkCrosses <;> decide)
    (by
      intro j k
      fin_cases j <;> fin_cases k <;>
        unfold StackAssembly.joinsBlocks StackAssembly.PortExposed TunnelWallOrder.BetweenWalls <;> decide)
  exact ⟨layout, by decide, overlaps⟩

end DiagramSeparator

end MapFolding
