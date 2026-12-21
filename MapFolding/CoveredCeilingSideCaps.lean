import MapFolding.CoveredCeilingSlices
import MapFolding.BoundaryCapTraversal

namespace MapFolding.RayDiagram

private theorem slice_eq_slice_zero_of_left_bound {runs : List Run} {lo hi : Nat}
    (checked : check runs = true) (left : ∀ r ∈ runs, lo ≤ r.left) :
    slice runs lo hi = slice runs 0 hi := by
  unfold slice
  have filters :
      (runs.filter fun r => max lo r.left < min hi r.right) =
      (runs.filter fun r => max 0 r.left < min hi r.right) := by
    apply List.filter_congr
    intro r rm
    rw [max_eq_right (left r rm), Nat.zero_max]
  rw [filters]
  apply List.map_congr_left
  intro r rm
  have mem := List.mem_of_mem_filter rm
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r mem
  unfold Run.clipped
  rw [max_eq_right (left r mem), Nat.zero_max]
  have equal : (r.marks.filter fun p => lo < p.1 && p.1 < hi) =
      (r.marks.filter fun p => 0 < p.1 && p.1 < hi) := by
    apply List.filter_congr
    intro p pm
    have above := (left r mem).trans_lt (r.mark_inside ordered pm).1
    simp [above, (Nat.zero_le lo).trans_lt above]
  rw [equal]

end MapFolding.RayDiagram

namespace MapFolding.RayFaceAccounting.CoveredCeilingChain

open GluingCandidate ComponentAssembly RayDiagram RayDiagram.Segment RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {injective : Function.Injective h}
variable {g : Gap w} {m : Nat}

/-- If the highest gap spans the drawing, the slice up to its first
contact admits a strictly smaller checked cap traversal. -/
theorem exists_checked_left_child_cap
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x h) = true)
    (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (span : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (positive : 0 < m) {top : Nat} (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (margin : ∀ r ∈ slice (drawWord x h) 0 (x (markerPoint (chain.ray ⟨0, positive⟩).val)),
      top + 1 + top < r.left) :
    let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
    ∃ bound, check (orientRight (capLeftSlice (drawWord x h) line top) bound) = true ∧
      drawingSize (word (orientRight (capLeftSlice (drawWord x h) line top) bound)) <
        drawingSize (word (drawWord x h)) := by
  classical
  let j := (chain.ray ⟨0, positive⟩).val
  let line := x (markerPoint j)
  let roof := gapSegment order injective g
  let runs := drawWord x h
  have sees : VisibleToGap x h j g := (chain.ray ⟨0, positive⟩).property
  have markedJ : ∃ color, toRay (w.get j) = some color := by
    cases eq : w.get j <;> simp_all [VisibleToGap, Junction.switchWalls, toRay]
  obtain ⟨color, read⟩ := markedJ
  obtain ⟨low, lowMem, lowHeight, lowMark⟩ := drawWord_mark_of_order order read
  have fresh : line ∉ stationAbscissas runs :=
    (RunConnections.of_check checked).marks low lowMem (line, color) lowMark
  have runBounds (r : Run) (rm : r ∈ runs) : roof.spanLeft ≤ r.left ∧ r.left ≠ line ∧ r.right ≠ line := by
    obtain ⟨p, _, start, finish⟩ := drawWord_run_endpoints rm
    have startMem : r.start ∈ stationAbscissas runs := by
      rw [start, drawWord_stations]
      exact List.mem_map_of_mem (mem_stationIndices_iff.mpr (firstRunGap_isStation p))
    have finishMem : r.finish ∈ stationAbscissas runs := by
      rw [finish, drawWord_stations]
      exact List.mem_map_of_mem (mem_stationIndices_iff.mpr (lastRunGap_isStation p))
    have awayStart : r.start ≠ line := fun eq => fresh (eq ▸ startMem)
    have awayFinish : r.finish ≠ line := fun eq => fresh (eq ▸ finishMem)
    have lower (q : Gap w) : roof.spanLeft ≤ x q.castSucc ∧ roof.spanLeft ≤ x q.succ := by
      have lo := (span_bounds (span q)).1
      change roof.spanLeft ≤ x (gapLeft w q) at lo
      have width := order.gaps q
      cases dir : goingRight w q.val <;>
        simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at lo width <;> omega
    refine ⟨?_, ?_, ?_⟩
    · change roof.spanLeft ≤ min r.start r.finish
      rw [start, finish]
      exact le_min (lower (firstRunGap p)).1 (lower (lastRunGap p)).2
    · unfold Run.left
      rw [min_def]
      split <;> assumption
    · unfold Run.right
      rw [max_def]
      split <;> assumption
  have valid := chain.runConditions_slice_at_child checked highest 0
  rw [← (chain.span_eq_child_ends checked covered).1,
    show (chain.component 0).val.val.spanRight = line from chain.leftEnd ⟨0, positive⟩,
    slice_eq_slice_zero_of_left_bound checked (fun r rm => (runBounds r rm).1)] at valid
  have pays (r : Run) (rm : r ∈ runs) (different : r ≠ roof.run)
      (cross : r.left < line ∧ line < r.right) : ∃ ray, (line, ray) ∈ r.marks := by
    obtain ⟨p, hp, _, _⟩ := drawWord_run_span_of_gaps order.gaps rm
    have distinct : p ≠ g := by
      intro eq
      subst p
      exact different (drawWord_run_eq_of_height injective rm roof.runMem
        (hp.trans (gapSegment_height order injective g).symm))
    exact ⟨color, matching_below_visible_contact order injective checked sees read rm
      (hp ▸ highest p distinct) (by
        change r.covers line = true
        simp [Run.covers, cross.1.le, cross.2.le])⟩
  have port (r : Run) (rm : r ∈ runs) (cross : r.left < line ∧ line < r.right) :
      r.clipped 0 line ∈ (slice runs 0 line).filter fun s => s.right = line := by
    have width : max 0 r.left < min line r.right := by simp [min_eq_left cross.2.le, cross.1]
    exact List.mem_filter.mpr ⟨mem_slice.mpr ⟨r, rm, width, rfl⟩,
      decide_eq_true ((Run.clipped_bounds width).2.1.trans (min_eq_left cross.2.le))⟩
  have roofOrdered := List.all_eq_true.mp (ordered_of_check checked) roof.run roof.runMem
  obtain ⟨leftPoint, rightPoint⟩ := roof.run.segment_endpoints_mem roof.segmentMem
  have roofPort := port roof.run roof.runMem
    ⟨(roof.run.point_between_edges roofOrdered leftPoint).1.trans_lt sees.2.1.1,
      sees.2.1.2.trans_le (roof.run.point_between_edges roofOrdered rightPoint).2⟩
  have lowPort := port low lowMem (low.mark_inside (List.all_eq_true.mp (ordered_of_check checked) low lowMem) lowMark)
  have distinct : roof.run.clipped 0 line ≠ low.clipped 0 line := by
    intro equal
    have heights := congrArg Run.height equal
    simp only [Run.clipped_height, lowHeight] at heights
    change roof.run.height = _ at heights
    rw [show roof.run.height = h (gapRun w g) from gapSegment_height order injective g] at heights
    exact sees.2.2.1.ne heights.symm
  let ports := (slice runs 0 line).filter fun s => s.right = line
  have included : {roof.run.clipped 0 line, low.clipped 0 line} ⊆ ports.toFinset := by
    intro r rm
    rcases Finset.mem_insert.mp rm with eq | eq
    · exact List.mem_toFinset.mpr (eq ▸ roofPort)
    · exact List.mem_toFinset.mpr (Finset.mem_singleton.mp eq ▸ lowPort)
  have many : 2 ≤ ports.length := by
    have count := (Finset.card_le_card included).trans (List.toFinset_card_le _)
    simpa [distinct] using count
  obtain ⟨bound, checkCap⟩ := exists_checked_capLeftSlice_of_valid_slice checked valid fresh
    (fun r rm => (runBounds r rm).2.1) bounded margin
    ⟨_, (List.mem_filter.mp roofPort).1, of_decide_eq_true (List.mem_filter.mp roofPort).2⟩
  refine ⟨bound, checkCap, ?_⟩
  change drawingSize (word (orientRight (capLeftSlice runs line top) bound)) < drawingSize (word runs)
  rw [word_orientRight]
  have size := capLeftSlice_size_of_one_unmarked_port (top := top)
    checked (fun r rm => (runBounds r rm).2.2) pays many
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) size

end MapFolding.RayFaceAccounting.CoveredCeilingChain
