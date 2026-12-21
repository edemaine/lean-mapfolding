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

private theorem Run.left_shift (r : Run) (d : Nat) :
    (r.reindex (· + d) id).left = r.left + d := by
  change min (r.start + d) (r.finish + d) = min r.start r.finish + d
  omega

private theorem Run.right_shift (r : Run) (d : Nat) :
    (r.reindex (· + d) id).right = r.right + d := by
  change max (r.start + d) (r.finish + d) = max r.start r.finish + d
  omega

private theorem Run.forward_shift (r : Run) (d : Nat) :
    (r.reindex (· + d) id).forward = r.forward := by
  change decide (r.start + d < r.finish + d) = decide (r.start < r.finish)
  simp

private theorem Run.clipped_shift (r : Run) (d line : Nat) (ordered : r.wellOrdered = true) :
    (r.reindex (· + d) id).clipped 0 (line + d) = (r.clipped 0 line).reindex (· + d) id := by
  let move (p : RayMatching.Mark) := (p.1 + d, p.2)
  have marks : (r.reindex (· + d) id).marks = r.marks.map move := rfl
  have data : ((r.marks.map move).filter fun p => 0 < p.1 && p.1 < line + d) =
      (r.marks.filter fun p => 0 < p.1 && p.1 < line).map move := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro p pm
    have lo := (Nat.zero_le _).trans_lt (r.mark_inside ordered pm).1
    simp [Function.comp_apply, move, lo, lo.trans_le (Nat.le_add_right p.1 d)]
  have clip : min (line + d) (r.right + d) = min line r.right + d := by omega
  unfold Run.clipped
  rw [Run.left_shift, Run.right_shift, Run.forward_shift, marks, clip, Nat.zero_max, Nat.zero_max]
  cases r.forward <;> simp [Run.reindex, data, move] <;> intros <;> rfl

private theorem slice_shiftRight {runs : List Run} (ordered : runs.all Run.wellOrdered = true) (d line : Nat) :
    slice (runs.map (Run.reindex (· + d) id)) 0 (line + d) =
      (slice runs 0 line).map (Run.reindex (· + d) id) := by
  unfold slice
  rw [List.filter_map, List.map_map, List.map_map]
  have same : runs.filter (fun r => decide (max 0 (Run.reindex (· + d) id r).left <
      min (line + d) (Run.reindex (· + d) id r).right)) =
      runs.filter (fun r => max 0 r.left < min line r.right) := by
    apply List.filter_congr
    intro r rm
    apply Bool.eq_iff_iff.mpr
    simp only [Run.left_shift, Run.right_shift, Nat.zero_max, decide_eq_true_eq]
    omega
  change List.map _ (runs.filter (fun r => decide (max 0 (Run.reindex (· + d) id r).left <
    min (line + d) (Run.reindex (· + d) id r).right))) = _
  rw [same]
  apply List.map_congr_left
  intro r rm
  exact r.clipped_shift d line (List.all_eq_true.mp ordered r (List.mem_of_mem_filter rm))

private theorem shiftRight_coordinateOrder (runs : List Run) (d : Nat) :
    CoordinateOrder runs (· + d) id :=
  ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => Iff.rfl⟩

private theorem RunConditions.shiftRight {runs : List Run} (valid : RunConditions runs) (d : Nat) :
    RunConditions (runs.map (Run.reindex (· + d) id)) := by
  have equiv := shiftRight_coordinateOrder runs d
  refine ⟨?_, ?_, equiv.matchingRays_reindex.trans valid.matched, equiv.balancedSegments_reindex.trans valid.balanced⟩
  · rw [List.all_map]
    exact List.all_eq_true.mpr fun r rm => (equiv.wellOrdered rm).trans (List.all_eq_true.mp valid.ordered r rm)
  · simpa only [List.map_map, Function.comp_def, Run.reindex, id_eq] using valid.heights

private theorem stationAbscissas_shiftRight (runs : List Run) (d : Nat) :
    stationAbscissas (runs.map (Run.reindex (· + d) id)) = (stationAbscissas runs).map (· + d) := by
  cases runs <;> simp [stationAbscissas, Run.reindex, List.map_map, Function.comp_def]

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

private theorem PreparedLeftChildSlice.shift {runs : List Run} {line : Nat} {roof : Run}
    (prep : PreparedLeftChildSlice runs line roof) (checked : check runs = true) (room : Nat) :
    PreparedLeftChildSlice (runs.map (Run.reindex (· + room) id)) (line + room)
      (roof.reindex (· + room) id) := by
  let move := Run.reindex (· + room) id
  have eq := slice_shiftRight (ordered_of_check checked) room line
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact prep.valid.shiftRight room
  · rw [stationAbscissas_shiftRight]
    intro atStation
    obtain ⟨p, pm, same⟩ := List.mem_map.mp atStation
    exact prep.fresh (Nat.add_right_cancel same ▸ pm)
  · intro r rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.left_shift]
    exact fun same => prep.noLeft s sm (Nat.add_right_cancel same)
  · intro r rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.right_shift]
    exact fun same => prep.noRight s sm (Nat.add_right_cancel same)
  · intro r rm different cross
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.left_shift, Run.right_shift] at cross
    obtain ⟨color, mark⟩ := prep.pays s sm (fun same => different (congrArg move same))
      ⟨Nat.lt_of_add_lt_add_right cross.1, Nat.lt_of_add_lt_add_right cross.2⟩
    refine ⟨color, ?_⟩
    change (line + room, color) ∈ s.marks.map (fun p => (p.1 + room, p.2))
    exact List.mem_map.mpr ⟨(line, color), mark, rfl⟩
  · obtain ⟨r, rm, hit⟩ := prep.hasPort
    rw [eq]
    exact ⟨move r, List.mem_map_of_mem rm, (r.right_shift room).trans (congrArg (· + room) hit)⟩
  · rw [eq, List.filter_map, List.length_map]
    have filters : (fun r => decide ((move r).right = line + room)) = fun r => decide (r.right = line) := by
      funext r
      simp [move, Run.right_shift]
    change 2 ≤ ((slice runs 0 line).filter fun r => decide ((move r).right = line + room)).length
    rw [filters]
    exact prep.many

private theorem PreparedLeftChildSlice.exists_checked_cap {runs : List Run} {line top : Nat} {roof : Run}
    (prep : PreparedLeftChildSlice runs line roof) (checked : check runs = true)
    (bounded : ∀ r ∈ runs, r.height ≤ top) (margin : ∀ r ∈ slice runs 0 line, top + 1 + top < r.left) :
    ∃ bound, check (orientRight (capLeftSlice runs line top) bound) = true ∧
      drawingSize (word (orientRight (capLeftSlice runs line top) bound)) < drawingSize (word runs) ∧
      ∀ r ∈ capLeftSlice runs line top, ∀ p ∈ r.points, p ≤ bound := by
  obtain ⟨bound, capCheck, within⟩ := exists_checked_capLeftSlice_of_valid_slice checked prep.valid prep.fresh
    prep.noLeft bounded margin prep.hasPort
  refine ⟨bound, capCheck, ?_, within⟩
  rw [word_orientRight]
  have size := capLeftSlice_size_of_one_unmarked_port (top := top)
    checked prep.noRight prep.pays prep.many
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) size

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
    exact (prepare_leftmost_child_slice chain checked covered highest span positive).exists_checked_cap checked bounded margin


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
    (first : Bool) :
    let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
    Nonempty (SideWallOrder x line h first false) := by
  let line := x (markerPoint (chain.ray ⟨0, positive⟩).val)
  let runs := drawWord x h
  let roof := gapSegment order injective g
  have prep := prepare_leftmost_child_slice chain checked covered highest span positive
  have separates (p : Gap w) (other : p ≠ g) :
      x (gapRight w p) ≤ line ∨ line ≤ x (gapLeft w p) :=
    chain.separated_at_leftmost_contact checked highest covered positive p other
  let top := Finset.univ.sup h
  let room := top + 1 + top + 1
  let f (p : Nat) := p + room
  let move := Run.reindex f id
  let ys := f ∘ x
  let cut := f line
  let movedRuns := drawWord ys h
  have movedEq : movedRuns = runs.map move := drawWord_reindex x h f id
  have movedOrder : WordDrawingOrder ys h :=
    ⟨fun p => Nat.add_lt_add_right (order.gaps p) room, order.east, order.west⟩
  have movedCheck : check movedRuns = true :=
    movedEq.symm ▸ (shiftRight_coordinateOrder runs room).check_reindex.trans checked
  have shifted : PreparedLeftChildSlice movedRuns cut (move roof.run) :=
    movedEq.symm ▸ prep.shift checked room
  have roofMem : move roof.run ∈ movedRuns := by rw [movedEq]; exact List.mem_map_of_mem roof.runMem
  have sameBlock (p : Gap w) : rightBlock ys cut p = rightBlock x line p := by
    simp [rightBlock, ys, cut, f]
  have sliceData := indexed_columnData_leftSlice_of_one_unmarked
    (line := cut) movedOrder movedCheck (show (move roof.run).marks = [] by simpa [move, Run.reindex] using (show roof.run.marks = [] from unmarked)) (by
      intro r rm different a b points
      let s : Segment movedRuns := ⟨r, a, b, rm, points⟩
      obtain ⟨p, read⟩ := (gapSegment_bijective movedOrder injective).surjective s
      have ne : p ≠ g := by
        intro eq
        subst p
        have height := gapSegment_height movedOrder injective g
        have same : r.height = (move roof.run).height := by
          change r.height = roof.run.height
          rw [← congrArg (fun t : Segment movedRuns => t.run.height) read, height]
          exact (gapSegment_height order injective g).symm
        exact different (drawWord_run_eq_of_height injective rm roofMem same)
      have left : ys (gapLeft w p) = a := congrArg Segment.left read
      have right : ys (gapRight w p) = b := congrArg Segment.right read
      rcases separates p ne with before | after
      · have le : ys (gapRight w p) ≤ cut := Nat.add_le_add_right before room
        exact fun hit => hit.2.not_ge (right ▸ le)
      · have le : cut ≤ ys (gapLeft w p) := Nat.add_le_add_right after room
        exact fun hit => hit.1.not_ge (left ▸ le))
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
  have sideCols : sideColumns ys cut false = sideColumns x line false := by
    ext p
    simp only [mem_sideColumns, sameBlock]
  have rightBlocks : rightBlock ys cut = rightBlock x line := funext sameBlock
  have bounded (r : Run) (rm : r ∈ movedRuns) : r.height ≤ top := by
    obtain ⟨p, level, _, _⟩ := drawWord_run_span_of_gaps movedOrder.gaps rm
    exact level.trans_le (Finset.le_sup (Finset.mem_univ _))
  have margin (r : Run) (rm : r ∈ slice movedRuns 0 cut) : top + 1 + top < r.left := by
    rw [movedEq, slice_shiftRight (ordered_of_check checked)] at rm
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp rm
    rw [Run.left_shift]
    dsimp [room]
    omega
  obtain ⟨bound, capCheck, capSize, within⟩ := shifted.exists_checked_cap movedCheck bounded margin
  obtain ⟨zs, zsH, ord, inj, capStations, draw⟩ := exists_indexed_drawing_of_check capCheck
  obtain ⟨correspondence⟩ := capLeftSlice_exists_correspondence_of_slice movedOrder injective movedCheck shifted.valid
    sliceData (rightBlocks.symm ▸ chain.retainedPositions_leftmost_child_alternate checked highest covered positive
      (fun {_ _} => stations) span)
    (fun j keep => Nat.add_lt_add_right (before j (sideCols ▸ keep)) room)
    (fun j cross => Nat.add_le_add_right (after j (rightBlocks ▸ cross)) room)
    shifted.fresh shifted.noLeft bounded margin shifted.hasPort ord draw within
  have small : drawingSize (word (orientRight (capLeftSlice movedRuns cut top) bound)) < drawingSize w := by
    rw [← word_drawWord_of_order movedOrder]
    exact capSize
  obtain ⟨layout, nested⟩ := smaller _ small zs zsH ord inj
    (fun {_ _} => capStations) (draw.symm ▸ capCheck) (correspondence.cappedFirst first)
  obtain ⟨out⟩ := correspondence.exists_sideWallOrder first layout nested
  refine ⟨out.transfer id (fun _ pm => sideCols.symm ▸ pm) (fun _ _ _ _ eq => eq) ?_ ?_ ?_⟩
  · intro p q _ _ overlap lower
    exact ⟨⟨Nat.add_lt_add_right overlap.1 room, Nat.add_lt_add_right overlap.2 room⟩, lower⟩
  · intro j _
    exact ⟨j, rfl, rfl, rfl, rfl, rfl⟩
  · intro j cross p _ incident
    exact ⟨j, rightBlocks.symm ▸ cross, incident, rfl⟩

end MapFolding.RayFaceAccounting.CoveredCeilingChain

namespace MapFolding.RayDiagram

open DiagramSeparator ComponentAssembly GluingCandidate StackAssembly TunnelInsertion RayMatching

/-- Translate the drawing to make room for the middle caps, then
transfer their exposed order back to the original coordinates. -/
theorem exists_middle_wall_order_of_two_separators
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right top : Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (firstSep : DiagramSeparator x left) (secondSep : DiagramSeparator x right)
    (apart : left < right) (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (freshLeft : left ∉ stationAbscissas (drawWord x h)) (freshRight : right ∉ stationAbscissas (drawWord x h))
    (rightNoLeft : ∀ r ∈ drawWord x h, r.left ≠ right)
    (leftNoRight : ∀ r ∈ drawWord x h, r.right ≠ left) (rightNoRight : ∀ r ∈ drawWord x h, r.right ≠ right)
    {roof : Run} (roofMem : roof ∈ drawWord x h) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ drawWord x h, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (leftMany : 2 ≤ ((slice (drawWord x h) 0 left).filter fun r => r.right = left).length)
    (rightMany : 2 ≤ ((slice (drawWord x h) 0 right).filter fun r => r.right = right).length)
    (oldParity : (retainedPositions (fun g => rightBlock x left g && !rightBlock x right g)).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2))
    (smaller : ∀ v, drawingSize v + 10 ≤ drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : Nonempty (MiddleWallOrder x h left right first) := by
  let room := top + 1 + top + 1
  let f (p : Nat) := p + room
  let move := Run.reindex f id
  let ys := f ∘ x
  let runs := drawWord x h
  let shifted := drawWord ys h
  let a := f left
  let b := f right
  have read : shifted = runs.map move := drawWord_reindex x h f id
  have ord : WordDrawingOrder ys h :=
    ⟨fun p => Nat.add_lt_add_right (order.gaps p) room, order.east, order.west⟩
  have valid : check shifted = true :=
    read.symm ▸ (shiftRight_coordinateOrder runs room).check_reindex.trans checked
  have movedSep {line} (sep : DiagramSeparator x line) : DiagramSeparator ys (f line) :=
    ⟨ord.gaps, fun p => (sep.separated p).imp (Nat.add_le_add_right · room) (Nat.add_le_add_right · room)⟩
  have level (r : Run) (rm : r ∈ shifted) : r.height ≤ top := by
    rw [read] at rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    exact bounded s sm
  have fresh {line} (old : line ∉ stationAbscissas runs) : f line ∉ stationAbscissas shifted := by
    rw [read, stationAbscissas_shiftRight]
    intro hit
    obtain ⟨p, pm, eq⟩ := List.mem_map.mp hit
    exact old (show line ∈ stationAbscissas runs from (Nat.add_right_cancel eq) ▸ pm)
  have noLeft (r : Run) (rm : r ∈ shifted) : r.left ≠ b := by
    rw [read] at rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.left_shift, show b = right + room from rfl]
    exact fun eq => rightNoLeft s sm (Nat.add_right_cancel eq)
  have noRight {line} (old : ∀ r ∈ runs, r.right ≠ line) (r : Run) (rm : r ∈ shifted) : r.right ≠ f line := by
    rw [read] at rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.right_shift, show f line = line + room from rfl]
    exact fun eq => old s sm (Nat.add_right_cancel eq)
  have margin (r : Run) (rm : r ∈ slice shifted 0 b) : top + 1 + top < r.left := by
    rw [read, slice_shiftRight (ordered_of_check checked)] at rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    rw [Run.left_shift]
    dsimp only [room]
    omega
  have roofHere : move roof ∈ shifted := read.symm ▸ List.mem_map_of_mem roofMem
  have spans : (move roof).left < a ∧ b < (move roof).right := by
    rw [Run.left_shift, Run.right_shift]
    exact ⟨Nat.add_lt_add_right span.1 _, Nat.add_lt_add_right span.2 _⟩
  have highest' (s : Run) (sm : s ∈ shifted) (ne : s ≠ move roof) : s.height < (move roof).height := by
    rw [read] at sm
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp sm
    exact highest r rm (fun same => ne (congrArg move same))
  have clear' (m : Mark) (mm : m ∈ (move roof).marks) : ¬(a < m.1 ∧ m.1 < b) := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp mm
    intro hit
    change left + room < old.1 + room ∧ old.1 + room < right + room at hit
    exact clear old om ⟨Nat.lt_of_add_lt_add_right hit.1, Nat.lt_of_add_lt_add_right hit.2⟩
  have ports (line : Nat) :
      ((slice shifted 0 (f line)).filter fun r => r.right = f line).length =
      ((slice runs 0 line).filter fun r => r.right = line).length := by
    rw [read, slice_shiftRight (ordered_of_check checked), List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro r _
    change decide ((move r).right = f line) = decide (r.right = line)
    rw [Run.right_shift]
    simp [f]
  have block (line : Nat) (g : Gap w) : rightBlock ys (f line) g = rightBlock x line g := by
    simp [rightBlock, ys, f]
  have parity : (retainedPositions (fun g => rightBlock ys a g && !rightBlock ys b g)).IsChain
      (fun p q => p.val % 2 ≠ q.val % 2) := by
    have flags : (fun g => rightBlock ys a g && !rightBlock ys b g) =
        (fun g => rightBlock x left g && !rightBlock x right g) := by
      funext g
      rw [block left, block right]
    rw [flags]
    exact oldParity
  obtain ⟨out⟩ := exists_middle_wall_order_of_paired_separators ord injective valid (movedSep firstSep)
    (movedSep secondSep) (Nat.add_lt_add_right apart _) level (fresh freshLeft) (fresh freshRight)
    noLeft (noRight leftNoRight) (noRight rightNoRight) (by dsimp [a, f, room]; omega) margin
    roofHere spans highest' clear' ((ports left).symm ▸ leftMany) ((ports right).symm ▸ rightMany)
    parity smaller first
  have sameCols : middleColumns x left right = middleColumns ys a b := by
    ext g
    simp only [mem_middleColumns]
    change _ ↔ (rightBlock ys (f left) g && !rightBlock ys (f right) g) = true
    rw [block left, block right]
  let copy : PartialWallOrder first w.get (middleColumns x left right) :=
    ⟨out.order.coord, fun _ pm _ qm => out.order.distinct (sameCols ▸ pm) (sameCols ▸ qm),
      fun p pm => out.order.ordered p (sameCols ▸ pm),
      fun pm qm ne => out.order.laminar (sameCols ▸ pm) (sameCols ▸ qm) ne,
      fun j stay => out.order.step j (sameCols ▸ stay),
      fun j k jm km => out.order.links j k (sameCols ▸ jm) (sameCols ▸ km)⟩
  refine ⟨⟨copy, ?_, ?_⟩⟩
  · intro p q pm qm ov height
    exact out.contains (sameCols ▸ pm) (sameCols ▸ qm)
      ⟨Nat.add_lt_add_right ov.1 room, Nat.add_lt_add_right ov.2 room⟩ height
  · intro j exits p pm incident side k stay eq tag
    exact out.exposed j (sameCols ▸ exits) (sameCols ▸ pm) incident side k (sameCols ▸ stay) eq tag

end MapFolding.RayDiagram
