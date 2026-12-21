import MapFolding.CoveredCeilingSlices
import MapFolding.BoundaryCapOrders
import MapFolding.TerminalRayCeiling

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
  DiagramSeparator TunnelInsertion RayParity StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {injective : Function.Injective h}
variable {g : Gap w} {m : Nat}

/-- The left slice at a visible contact retains its run checks and
has enough marked ports to pay for the cap traversal. -/
private structure PreparedLeftChildSlice (runs : List Run) (line : Nat) (roof : Run) : Prop where
  valid : RunConditions (slice runs 0 line)
  fresh : line ∉ stationAbscissas runs
  noLeft : ∀ r ∈ runs, r.left ≠ line
  noRight : ∀ r ∈ runs, r.right ≠ line
  pays : ∀ r ∈ runs, r ≠ roof → r.left < line ∧ line < r.right → ∃ color, (line, color) ∈ r.marks
  hasPort : ∃ r ∈ slice runs 0 line, r.right = line
  many : 2 ≤ ((slice runs 0 line).filter fun r => r.right = line).length

private theorem prepare_leftmost_child_slice
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x h) = true)
    (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (span : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (positive : 0 < m) :
    PreparedLeftChildSlice (drawWord x h) (x (markerPoint (chain.ray ⟨0, positive⟩).val))
      (gapSegment order injective g).run := by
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
  exact ⟨valid, fresh, (fun r rm => (runBounds r rm).2.1), (fun r rm => (runBounds r rm).2.2),
    pays, ⟨_, (List.mem_filter.mp roofPort).1, of_decide_eq_true (List.mem_filter.mp roofPort).2⟩, many⟩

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
        drawingSize (word (drawWord x h)) ∧
      ∀ r ∈ capLeftSlice (drawWord x h) line top, ∀ p ∈ r.points, p ≤ bound := by
  let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
  let runs := drawWord x h
  have slice := prepare_leftmost_child_slice chain checked covered highest span positive
  obtain ⟨bound, checkCap, within⟩ := exists_checked_capLeftSlice_of_valid_slice checked slice.valid slice.fresh
    slice.noLeft bounded margin slice.hasPort
  refine ⟨bound, checkCap, ?_, within⟩
  change drawingSize (word (orientRight (capLeftSlice runs line top) bound)) < drawingSize (word runs)
  rw [word_orientRight]
  have size := capLeftSlice_size_of_one_unmarked_port (top := top)
    checked slice.noRight slice.pays slice.many
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) size

variable (chain : CoveredCeilingChain order injective g m)
variable (checked : check (drawWord x h) = true)
variable (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
variable (covered : GapCovered x h g) (positive : 0 < m)

include checked highest covered in
/-- Only the ceiling gap can pass through the first contact. -/
theorem separated_at_leftmost_contact (p : Gap w) (other : p ≠ g) :
    let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
    x (gapRight w p) ≤ line ∨ line ≤ x (gapLeft w p) := by
  let j := (chain.ray ⟨0, positive⟩).val
  let line := x (markerPoint j)
  have sees : VisibleToGap x h j g := (chain.ray ⟨0, positive⟩).property
  have last : (chain.component 0).val.val.spanRight = line := chain.leftEnd ⟨0, positive⟩
  have first : (chain.component 0).val.val.spanLeft ≤ x (gapLeft w g) :=
    (chain.span_eq_child_ends checked covered).1 ▸ (span_bounds (Within.refl (gapSegment order injective g))).1
  change x (gapRight w p) ≤ line ∨ line ≤ x (gapLeft w p)
  by_cases near : line ≤ x (gapLeft w p)
  · exact Or.inr near
  by_contra! far
  have owns : chain.Owns 0 p :=
    (chain.owns_iff_span_overlap checked).mpr
      ⟨highest p other, first.trans_lt (sees.2.1.1.trans far.1), last ▸ Nat.lt_of_not_ge near⟩
  have ends := (span_bounds owns).2
  rw [(spans_ofBelowHeight _).2] at ends
  exact far.1.not_ge (ends.trans last.le)

include checked highest covered in
/-- The traversal indices retained on the first child's side alternate
in parity, including the clipped ceiling gap. -/
theorem retainedPositions_leftmost_child_alternate
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (span : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) :
    let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
    (retainedPositions (fun p => !rightBlock x line p)).IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
  let contact := (chain.ray ⟨0, positive⟩).val
  let line := x (markerPoint contact)
  let keep (p : Gap w) := !rightBlock x line p
  have sees : VisibleToGap x h contact g := (chain.ray ⟨0, positive⟩).property
  have keepRoot : keep g = true := by simp [keep, rightBlock, line, sees.2.1.1.not_ge]
  have atLine : (chain.component 0).val.val.spanRight = line := chain.leftEnd ⟨0, positive⟩
  have phase : chain.phase = contact.val % 2 := dite_eq_left positive
  have even := chain.even_contacts checked covered
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨p, eq⟩ := (gapSegment_bijective order injective).surjective (chain.component t).val.val.ofBelowHeight
    exact eq ▸ spanSidesOpposite_of_check order injective checked p
  have atTurn {j : Fin w.length} {p : Gap w} (att : IncidentCut chain.lowerColumns g j)
      (port : p = portColumn g j) (off : keep p = false) : j.val % 2 = contact.val % 2 := by
    have left : line ≤ x (gapLeft w p) := by simpa [keep, rightBlock] using off
    rcases chain.turn_ports_use_exposed_ends_of_child_span_parity (fun {_ _} => stations) checked
      covered parity att with ⟨first, _⟩ | ⟨_, page⟩
    · have right := (span_bounds first).2
      rw [(spans_ofBelowHeight _).2, ← port, atLine] at right
      exact ((order.gaps p).trans_le right).not_ge left |>.elim
    · omega
  have close (j : Fin w.length) (cross : keep j.castSucc ≠ keep j.succ) :
      j.val % 2 = contact.val % 2 := by
    have lower {p : Gap w} (other : p ≠ g) : p ∈ chain.lowerColumns := by
      apply (chain.mem_lowerColumns_iff_within checked).mpr
      exact ⟨by simpa only [Segment.height, gapSegment_height] using highest p other, span p⟩
    by_cases a : j.castSucc = g
    · have different : j.succ ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (a.trans eq.symm)
      have out : keep j.succ = false := Bool.eq_false_iff.mpr (fun yes => cross ((a ▸ keepRoot).trans yes.symm))
      exact atTurn (Or.inl ⟨a, lower different⟩) (by simp [portColumn, a]) out
    by_cases b : j.succ = g
    · have out : keep j.castSucc = false := Bool.eq_false_iff.mpr (fun yes => cross (yes.trans (b ▸ keepRoot).symm))
      exact atTurn (Or.inr ⟨b, lower a⟩) (by simp [portColumn, a]) out
    have ends (p : Gap w) (other : p ≠ g) :
        (keep p = true → x (gapRight w p) ≤ line) ∧
        (keep p = false → line ≤ x (gapLeft w p)) := by
      refine ⟨fun stays => ?_, fun goes => by simpa [keep, rightBlock] using goes⟩
      have left : x (gapLeft w p) < line := by simpa [keep, rightBlock] using stays
      exact (chain.separated_at_leftmost_contact checked highest covered positive p other).resolve_right left.not_ge
    have atJ (p : Gap w) (inc : GapIncident p j) :
        x (gapLeft w p) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight w p) := by
      rcases incident_end inc with left | right
      · rw [← left]
        exact ⟨le_rfl, (order.gaps p).le⟩
      · rw [← right]
        exact ⟨(order.gaps p).le, le_rfl⟩
    have bounds₁ := atJ j.castSucc (Or.inl rfl)
    have bounds₂ := atJ j.succ (Or.inr rfl)
    have same : x (markerPoint j) = line := by
      cases left : keep j.castSucc <;> cases right : keep j.succ
      · exact (cross (left.trans right.symm)).elim
      · exact le_antisymm (bounds₂.2.trans ((ends _ b).1 right)) (((ends _ a).2 left).trans bounds₁.1)
      · exact le_antisymm (bounds₁.2.trans ((ends _ a).1 left)) (((ends _ b).2 right).trans bounds₂.1)
      · exact (cross (left.trans right.symm)).elim
    have rayJ : (w.get j).switchWalls = true := by
      by_contra ray
      have station := station_of_turn (Bool.eq_false_iff.mpr ray)
      have eq := stations station same
      have sameIndex : j = contact := by
        apply Fin.ext
        have index := congrArg Fin.val eq
        change j.val + 1 = contact.val + 1 at index
        omega
      exact ray (sameIndex ▸ sees.1)
    exact (RayStationStack.aligned_agree order injective (fun {_ _} => stations) checked rayJ sees.1 same).2
  exact retainedPositions_alternate_parity keep (fun j k jCross kCross =>
    (close j jCross).trans (close k kCross).symm)



include checked highest covered in
/-- The smaller cap drawing provides a nested partial wall order on the
first child's side, with exposed walls at every crossing. The clipped
highest gap is retained in this order. -/
theorem exists_leftmost_child_sideWallOrder
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (span : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    {top : Nat} (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (margin : ∀ r ∈ slice (drawWord x h) 0 (x (markerPoint (chain.ray ⟨0, positive⟩).val)),
      top + 1 + top < r.left) (first : Bool) :
    let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
    Nonempty (SideWallOrder x line h first false) := by
  let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
  let runs := drawWord x h
  let roof := gapSegment order injective g
  have prep := prepare_leftmost_child_slice chain checked covered highest span positive
  have separates (p : Gap w) (other : p ≠ g) :
      x (gapRight w p) ≤ line ∨ line ≤ x (gapLeft w p) :=
    chain.separated_at_leftmost_contact checked highest covered positive p other
  have sliceData := indexed_columnData_leftSlice_of_one_unmarked
    (line := line) order checked unmarked (by
      intro r rm different a b points
      let s : Segment runs := ⟨r, a, b, rm, points⟩
      obtain ⟨p, read⟩ := (gapSegment_bijective order injective).surjective s
      have ne : p ≠ g := fun eq => different (congrArg Segment.run (eq ▸ read)).symm
      have left : x (gapLeft w p) = a := congrArg Segment.left read
      have right : x (gapRight w p) = b := congrArg Segment.right read
      rcases separates p ne with before | after
      · exact fun hit => hit.2.not_ge (right ▸ before)
      · exact fun hit => hit.1.not_ge (left ▸ after))
  have endBounds (j : Fin w.length) (p : Gap w) (inc : GapIncident p j) :
      x (gapLeft w p) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight w p) := by
    rcases incident_end inc with left | right
    · rw [← left]
      exact ⟨le_rfl, (order.gaps p).le⟩
    · rw [← right]
      exact ⟨(order.gaps p).le, le_rfl⟩
  have before (j : Fin w.length) (keep : RetainedCut (sideColumns x line false) j) :
      x (markerPoint j) < line := by
    have still (p : Gap w) (mem : p ∈ sideColumns x line false) (ne : p ≠ g) :
        x (gapRight w p) ≤ line := (separates p ne).resolve_right (of_decide_eq_false (mem_sideColumns.mp mem))
    have le : x (markerPoint j) ≤ line := by
      by_cases atRoot : j.castSucc = g
      · have ne : j.succ ≠ g := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (atRoot.trans eq.symm)
        exact (endBounds j j.succ (Or.inr rfl)).2.trans (still j.succ keep.2 ne)
      · exact (endBounds j j.castSucc (Or.inl rfl)).2.trans (still j.castSucc keep.1 atRoot)
    apply lt_of_le_of_ne le
    intro hit
    cases ray : (w.get j).switchWalls
    · apply prep.fresh
      rw [drawWord_stations]
      exact List.mem_map.mpr ⟨markerPoint j, mem_stationIndices_iff.mpr (station_of_turn ray), hit⟩
    · have right : rightBlock x line (rightTunnelColumn w j) = true :=
        decide_eq_true ((congrArg x (adjacent_ray_gaps j ray).2).trans hit).ge
      have left : rightBlock x line (rightTunnelColumn w j) = false := by
        unfold rightTunnelColumn
        cases goingRight w j.val
        · exact mem_sideColumns.mp keep.1
        · exact mem_sideColumns.mp keep.2
      exact Bool.noConfusion (left.symm.trans right)
  have after (j : Fin w.length) (cross : joinsBlocks (rightBlock x line) j) :
      line ≤ x (markerPoint j) := by
    by_cases right : rightBlock x line j.castSucc = true
    · exact (of_decide_eq_true right : line ≤ x (gapLeft w j.castSucc)).trans
        (endBounds j j.castSucc (Or.inl rfl)).1
    · have other : rightBlock x line j.succ = true := Bool.eq_true_of_not_eq_false (fun no =>
        cross ((Bool.eq_false_iff.mpr right).trans no.symm))
      exact (of_decide_eq_true other : line ≤ x (gapLeft w j.succ)).trans
        (endBounds j j.succ (Or.inr rfl)).1
  obtain ⟨bound, capCheck, capSize, within⟩ :=
    chain.exists_checked_left_child_cap checked covered highest span positive bounded margin
  obtain ⟨xs, hs, ord, inj, capStations, draw⟩ := exists_indexed_drawing_of_check capCheck
  obtain ⟨correspondence⟩ := capLeftSlice_exists_correspondence_of_slice order injective checked
    prep.valid sliceData (chain.retainedPositions_leftmost_child_alternate checked highest covered positive
      (fun {_ _} => stations) span) before after prep.fresh prep.noLeft bounded margin prep.hasPort ord draw within
  have small : drawingSize (word (orientRight (capLeftSlice runs line top) bound)) < drawingSize w := by
    rw [← word_drawWord_of_order order]
    exact capSize
  obtain ⟨layout, nested⟩ := smaller _ small xs hs ord inj
    (fun {_ _} => capStations) (draw.symm ▸ capCheck) (correspondence.cappedFirst first)
  exact correspondence.exists_sideWallOrder first layout nested
end MapFolding.RayFaceAccounting.CoveredCeilingChain
