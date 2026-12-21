import MapFolding.CoveredCeilingBlock
import MapFolding.DiagramSlice
import MapFolding.RayExtension
import MapFolding.ValleyArrangement
import MapFolding.BoundaryCapOrders
import MapFolding.RayPairInsertion

namespace MapFolding.RayDiagram

open RayMatching GluingCandidate

private theorem joins_replace_high_last {past : List Run} {a b r s : Run}
    (after : max a.height b.height ≤ r.height) (sameHeight : s.height = r.height)
    (finish : a.finish = b.start) (opposite : a.forward ≠ b.forward)
    (clear : ∀ q ∈ past, min a.height b.height < q.height → q.height < max a.height b.height →
      q.covers a.finish = false) :
    joins (past ++ [s]) a b = true := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨finish, opposite⟩, ?_⟩
  intro q mem
  rcases List.mem_append.mp mem with earlier | final
  · by_cases low : min a.height b.height < q.height <;>
      by_cases high : q.height < max a.height b.height <;> simp [low, high, clear q earlier]
  · obtain rfl := List.mem_singleton.mp final
    have ha : a.height ≤ q.height := (le_max_left _ _).trans (after.trans_eq sameHeight.symm)
    have hb : b.height ≤ q.height := (le_max_right _ _).trans (after.trans_eq sameHeight.symm)
    simp [ha, hb]

private theorem joined_data {runs : List Run} {a b : Run} (valid : joins runs a b = true) :
    a.finish = b.start ∧ a.forward ≠ b.forward ∧
      ∀ q ∈ runs, min a.height b.height < q.height → q.height < max a.height b.height →
        q.covers a.finish = false := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at valid
  exact ⟨valid.1.1, valid.1.2, fun q mem lo hi => by simpa [lo, hi] using valid.2 q mem⟩

/-- A highest, unmarked final run can be marked at an aligned ray.
Its prefix must balance and its free end must be beyond every lower run. -/
theorem check_mark_highest_final_at_separator {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true) (highest : ∀ s ∈ past, s.height < r.height)
    (unmarked : r.marks = []) {line : Nat} {color : Ray}
    (between : if r.forward then r.start < line ∧ line < r.finish else r.finish < line ∧ line < r.start)
    (extreme : ∀ s ∈ past, if r.forward then s.right < r.finish else r.finish < s.left)
    (fresh : line ∉ stationAbscissas (past ++ [r]))
    (aligned : ∀ s ∈ past, s.covers line = true → (line, color) ∈ s.marks)
    (balanced : visibleBalance past r (min r.start line) (max r.start line) = 0) :
    let marked := {r with marks := [(line, color)]}
    check (past ++ [marked]) = true ∧ IsSeparator (past ++ [marked]) line ∧
      word (past ++ [marked]) = word (past ++ [r]) ++
        [if color = .north then Junction.north else .south] := by
  let marked := {r with marks := [(line, color)]}
  change check (past ++ [marked]) = true ∧ IsSeparator (past ++ [marked]) line ∧ _
  have markedHeading : marked.forward = r.forward := rfl
  have ord : marked.wellOrdered = true := by
    cases dir : r.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at between <;>
      simp [marked, Run.wellOrdered, Run.points, markedHeading, dir, between.1, between.2]
  have segments : marked.segments =
      [(min r.start line, max r.start line), (min r.finish line, max r.finish line)] ∨
      marked.segments =
      [(min r.finish line, max r.finish line), (min r.start line, max r.start line)] := by
    cases dir : r.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at between
    · right
      simp [Run.segments, markedHeading, dir, marked, Run.points, min_eq_left between.1.le,
        max_eq_right between.1.le, min_eq_right between.2.le, max_eq_left between.2.le]
    · left
      simp [Run.segments, markedHeading, dir, marked, Run.points, min_eq_right between.2.le,
        max_eq_left between.2.le, min_eq_left between.1.le, max_eq_right between.1.le]
  have member {a b : Nat} (gap : (a, b) ∈ marked.segments) :
      (a, b) = (min r.start line, max r.start line) ∨
        (a, b) = (min r.finish line, max r.finish line) := by
    rcases segments with order | order
    · simpa only [order, List.mem_cons, List.not_mem_nil, or_false] using gap
    · exact Or.symm (by simpa only [order, List.mem_cons, List.not_mem_nil, or_false] using gap)
  have cover : marked.covers = r.covers := rfl
  have against : ChecksAgainst marked past := by
    refine ⟨ord, ?_, ?_⟩
    · intro p atP s sm passes
      obtain rfl : p = (line, color) := List.mem_singleton.mp atP
      exact aligned s sm passes
    · intro a b gap hit
      rcases member gap with near | far
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj near
        unfold visibleBalance at balanced ⊢
        simpa only [visible, cover] using balanced
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj far
        have all := (constrained_iff ..).mp hit
        cases dir : r.forward
        · simp only [dir, Bool.false_eq_true, ↓reduceIte] at between extreme
          obtain ⟨s, sm, _, atLeft, _⟩ := all r.finish (min_le_left ..)
            (lt_of_lt_of_le between.1 (le_max_right ..))
          exact ((extreme s sm).not_ge atLeft).elim
        · simp only [dir, ↓reduceIte] at between extreme
          obtain ⟨s, sm, _, _, atRight⟩ := all (r.finish - 1) (by omega) (by omega)
          have bound := extreme s sm
          omega
  have lowValid : RunConditions past := by
    have conditions := RunConditions.of_check checked
    have drop : belowHeight (past ++ [r]) r.height = past := by
      simp [belowHeight, List.filter_append, List.filter_eq_self.mpr (fun s sm => decide_eq_true (highest s sm))]
    exact drop ▸ conditions.belowHeight r.height
  have conditions : RunConditions (past ++ [marked]) := by
    have both := (RunConditions.insert_highest_iff (top := marked) (before := past) (after := [])
      (by simpa using highest)).mpr ⟨by simpa using lowValid, by simpa using against⟩
    simpa using both
  have path := RunConnections.of_check checked
  have stations : stationAbscissas (past ++ [marked]) = stationAbscissas (past ++ [r]) := by
    cases past <;> simp [stationAbscissas, marked]
  have listHeading : ((past ++ [marked]).head?.map Run.forward).getD false = true := by
    cases past
    · have h := (geometryValid_of_check checked).1
      simp only [simpleCenterline, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.2
    · have h := (geometryValid_of_check checked).1
      simp only [simpleCenterline, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.2
  have follows : RunConnections (past ++ [marked]) := by
    refine ⟨stations.symm ▸ path.stations, ?_, ?_⟩
    · intro a b edge
      by_cases empty : past = []
      · simp [empty] at edge
      have read := zip_adjacent_snoc past marked empty
      rw [read] at edge
      rcases List.mem_append.mp edge with earlier | final
      · have orig := path.connectors a b (by
          rw [zip_adjacent_snoc past r empty]
          exact List.mem_append_left _ earlier)
        have data := joined_data orig
        have ha := (List.of_mem_zip earlier).1
        have hb := List.mem_of_mem_tail (List.of_mem_zip earlier).2
        exact joins_replace_high_last (r := r) (by have := highest a ha; have := highest b hb; omega)
          rfl data.1 data.2.1 (fun q mem => data.2.2 q (List.mem_append_left _ mem))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp final)
        let a := past.getLast empty
        have orig := path.connectors a r (by
          rw [zip_adjacent_snoc past r empty]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have data := joined_data orig
        have hi : a ∈ past := List.getLast_mem empty
        have bound : max a.height marked.height ≤ r.height := max_le (highest a hi).le le_rfl
        exact joins_replace_high_last (r := r) bound rfl data.1
          (fun same => data.2.1 (same.trans markedHeading))
          (fun q mem h₁ h₂ => data.2.2 q (List.mem_append_left _ mem) h₁ h₂)
    · intro s sm p pm
      rw [stations]
      rcases List.mem_append.mp sm with low | top
      · exact path.marks s (List.mem_append_left _ low) p pm
      · obtain rfl := List.mem_singleton.mp top
        obtain rfl : p = (line, color) := List.mem_singleton.mp pm
        exact fresh
  have new := follows.check conditions listHeading
  refine ⟨new, ?_, ?_⟩
  · intro s sm a b gap inner
    rcases List.mem_append.mp sm with low | top
    · have ordS := List.all_eq_true.mp lowValid.ordered s low
      obtain ⟨lo, hi⟩ := Run.segment_endpoints_mem gap
      have loBound := (s.point_between_edges ordS lo).1
      have hiBound := (s.point_between_edges ordS hi).2
      have hit : s.covers line = true := by
        simp [Run.covers, loBound.trans inner.1.le, inner.2.le.trans hiBound]
      exact s.no_point_inside_segment ordS gap (by
        simp [Run.points, List.mem_map.mpr ⟨(line, color), aligned s low hit, rfl⟩]) inner
    · obtain rfl := List.mem_singleton.mp top
      rcases member gap with near | far
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj near
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj far
        omega
  · by_cases empty : past = []
    · simp [empty, word, unmarked]
    · rw [← List.dropLast_append_getLast empty, word_snoc_run, word_snoc_run]
      simp [unmarked, List.append_assoc]

end MapFolding.RayDiagram

/-! Clipping a drawing to one child of its covered highest gap keeps
the checks on the horizontal runs. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem RunConditions.slice_of_balanced_shortened_segments
    {runs : List Run} (valid : RunConditions runs) {lo hi : Nat}
    (balanced : ∀ r ∈ runs, ∀ a b, (a, b) ∈ r.segments → max lo a < min hi b →
      a < lo ∨ hi < b → visibleBalance runs r (max lo a) (min hi b) = 0) :
    RunConditions (RayDiagram.slice runs lo hi) := by
  refine ⟨?_, ?_, matchingRays_slice valid.matched lo hi, ?_⟩
  · apply List.all_eq_true.mpr
    intro s mem
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp mem
    exact Run.clipped_ordered (List.all_eq_true.mp valid.ordered r rm) positive
  · simp only [RayDiagram.slice, List.map_map, Function.comp_def, Run.clipped_height]
    exact valid.heights.sublist (List.filter_sublist.map _)
  · simp only [balancedSegments, List.all_eq_true]
    intro s sm
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp sm
    rintro ⟨a, b⟩ clipped
    obtain ⟨c, d, seg, rfl, rfl, width⟩ :=
      (Run.clipped_segments_iff_intersects (List.all_eq_true.mp valid.ordered r rm) positive).mp clipped
    rw [constrained_slice (Nat.le_max_left ..) (Nat.min_le_left ..),
      visibleBalance_slice valid.ordered (Nat.le_max_left ..) (Nat.min_le_left ..) positive]
    by_cases shortened : c < lo ∨ hi < d
    · simp [balanced r rm c d seg width shortened]
    · have left : max lo c = c := max_eq_right (by omega)
      have right : min hi d = d := min_eq_right (by omega)
      rw [left, right]
      exact List.all_eq_true.mp (List.all_eq_true.mp valid.balanced r rm) (c, d) seg

private theorem visibleBalance_eq_zero_of_no_visible_marks (runs : List Run) (r : Run) {a b : Nat}
    (none : ∀ s ∈ runs, ∀ p : Mark, p ∈ s.marks → a < p.1 → p.1 < b → visible runs s r p.1 = false) :
    visibleBalance runs r a b = 0 := by
  unfold visibleBalance
  apply List.sum_eq_zero
  intro v mem
  obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
  have empty : s.marks.filter (fun (x, _) => a < x && x < b && visible runs s r x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨x, color⟩ mark selected
    simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
    exact Bool.noConfusion (selected.2.symm.trans (none s sm (x, color) mark selected.1.1 selected.1.2))
  simp [balanceWhere, balance, empty]

end MapFolding.RayDiagram

namespace MapFolding.RayFaceAccounting.CoveredCeilingChain

open GluingCandidate ComponentAssembly RayDiagram RayDiagram.Segment RayMatching

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {injective : Function.Injective h}
variable {g : Gap w} {m : Nat}
variable (chain : CoveredCeilingChain order injective g m)
variable (checked : check (drawWord x h) = true)

include checked in
private theorem child_span_pos (t : Fin (m + 1)) :
    (chain.component t).val.val.spanLeft < (chain.component t).val.val.spanRight := by
  let s := (chain.component t).val.val.ofBelowHeight
  have bounds := span_bounds (Within.refl s)
  have wide := bounds.1.trans_lt ((s.nonempty checked).trans_le bounds.2)
  simpa only [s, spans_ofBelowHeight] using wide

include checked in
private theorem child_spans_ordered {s t : Fin (m + 1)} (before : s < t) :
    (chain.component s).val.val.spanRight ≤ (chain.component t).val.val.spanLeft := by
  have different : (chain.component s).val ≠ (chain.component t).val :=
    fun eq => before.ne (chain.component.injective (Subtype.ext eq))
  have ordered := chain.ordered before
  have width := chain.child_span_pos checked t
  exact (below_top_spans_separated checked different).resolve_right (fun reverse => ordered.not_ge (width.le.trans reverse))

include checked in
/-- Every ray visible to a covered gap lies at a boundary between
two lower children. A child's open span has no such ray. -/
theorem no_visible_ray_inside_child_span (t : Fin (m + 1)) {j : Fin w.length}
    (sees : VisibleToGap x h j g) :
    ¬ ((chain.component t).val.val.spanLeft < x (markerPoint j) ∧
      x (markerPoint j) < (chain.component t).val.val.spanRight) := by
  obtain ⟨k, eq⟩ := chain.ray.surjective ⟨j, sees⟩
  have mark : (chain.ray k).val = j := congrArg Subtype.val eq
  have left := (chain.leftEnd k).trans (congrArg x (congrArg markerPoint mark))
  have right := (chain.rightStart k).trans (congrArg x (congrArg markerPoint mark))
  intro inside
  by_cases before : t ≤ k.castSucc
  · have bound : (chain.component t).val.val.spanRight ≤ x (markerPoint j) := by
      rcases lt_or_eq_of_le before with strict | rfl
      · have ordered := chain.child_spans_ordered checked strict
        have span := chain.child_span_pos checked k.castSucc
        omega
      · exact left.le
    exact inside.2.not_ge bound
  · have after : k.succ ≤ t := by
      change ¬ t.val ≤ k.val at before
      change k.val + 1 ≤ t.val
      omega
    have bound : x (markerPoint j) ≤ (chain.component t).val.val.spanLeft :=
      right.symm.le.trans (chain.ordered.monotone after)
    exact inside.1.not_ge bound

private theorem visible_mark_gives_indexed_ray {s : Run} (sm : s ∈ drawWord x h)
    {p : Mark} (mark : p ∈ s.marks)
    (lo : x (gapLeft w g) < p.1) (hi : p.1 < x (gapRight w g))
    (sees : visible (drawWord x h) s (gapSegment order injective g).run p.1 = true) :
    ∃ j, p.1 = x (markerPoint j) ∧ VisibleToGap x h j g := by
  obtain ⟨j, color, read, height, loc⟩ := drawWord_mark_origin_of_order order sm mark
  have eq : p.1 = x (markerPoint j) := congrArg Prod.fst loc
  rw [eq] at sees
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at sees
  refine ⟨j, eq, (switchWalls_eq_isRay j).trans (by simp [read]), ⟨eq ▸ lo, eq ▸ hi⟩,
    ?_, ?_⟩
  · simpa only [height, gapSegment_height] using sees.1.1
  · rintro ⟨k, lower, upper, left, right⟩
    obtain ⟨r, rm, atHeight, atLeft, atRight⟩ := drawWord_run_of_gap_of_order order.gaps injective k
    have hit : ((drawWord x h).any fun q => s.height < q.height &&
        q.height < (gapSegment order injective g).run.height && q.covers (x (markerPoint j))) = true := by
      apply List.any_eq_true.mpr
      exact ⟨r, rm, by
        simp [Run.covers, atHeight, atLeft, atRight, height, gapSegment_height, lower, upper, left, right]⟩
    exact Bool.noConfusion (hit.symm.trans sees.2)

include checked in
/-- The part of a covered gap up to its first internal contact has
zero visible balance, since all visible marks occur at contacts. -/
theorem visibleBalance_before_first_contact (covered : GapCovered x h g) (positive : 0 < m) :
    let roof := gapSegment order injective g
    visibleBalance (drawWord x h) roof.run roof.left (x (markerPoint (chain.ray ⟨0, positive⟩).val)) = 0 := by
  let roof := gapSegment order injective g
  let first : Fin m := ⟨0, positive⟩
  let line := x (markerPoint (chain.ray first).val)
  have begins := (chain.span_eq_child_ends checked covered).1
  have bounds := span_bounds (Within.refl roof)
  have ends : (chain.component 0).val.val.spanRight = line := chain.leftEnd first
  change visibleBalance (drawWord x h) roof.run roof.left line = 0
  apply visibleBalance_eq_zero_of_no_visible_marks
  intro s sm p pm lo hi
  apply Bool.eq_false_iff.mpr
  intro seen
  have inRoof := (chain.ray first).property.2.1.2
  change line < roof.right at inRoof
  obtain ⟨j, read, ray⟩ := visible_mark_gives_indexed_ray (order := order) (injective := injective)
    sm pm lo (hi.trans inRoof) seen
  exact chain.no_visible_ray_inside_child_span checked 0 ray
    ⟨by rw [← begins, ← read]; exact bounds.1.trans_lt lo, by rw [ends, ← read]; exact hi⟩

include checked in
/-- All non-ceiling segments in a child window are retained whole.
The clipped ceiling has no visible marker in the open window. -/
theorem runConditions_slice_at_child
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (t : Fin (m + 1)) :
    RunConditions (slice (drawWord x h)
      (chain.component t).val.val.spanLeft (chain.component t).val.val.spanRight) := by
  let a := (chain.component t).val.val.spanLeft
  let b := (chain.component t).val.val.spanRight
  apply (RunConditions.of_check checked).slice_of_balanced_shortened_segments
  intro r rm c d seg width shortened
  let s : Segment (drawWord x h) := ⟨r, c, d, rm, seg⟩
  obtain ⟨p, atS⟩ := (gapSegment_bijective order injective).surjective s
  have left : x (gapLeft w p) = c := congrArg Segment.left atS
  have right : x (gapRight w p) = d := congrArg Segment.right atS
  have same : p = g := by
    by_contra ne
    have own : chain.Owns t p := (chain.owns_iff_span_overlap checked).mpr
      ⟨highest p ne, by rw [right]; omega, by rw [left]; omega⟩
    have bounds := span_bounds own
    rw [spans_ofBelowHeight _ |>.1, spans_ofBelowHeight _ |>.2] at bounds
    change a ≤ x (gapLeft w p) ∧ x (gapRight w p) ≤ b at bounds
    rw [left, right] at bounds
    omega
  subst p
  have run : (gapSegment order injective g).run = r := congrArg Segment.run atS
  rw [← run]
  apply visibleBalance_eq_zero_of_no_visible_marks
  intro low lm mark mm lo hi
  apply Bool.eq_false_iff.mpr
  intro sees
  obtain ⟨j, eq, ray⟩ := visible_mark_gives_indexed_ray (order := order) (injective := injective)
    lm mm (by rw [left]; omega) (by rw [right]; omega) sees
  apply chain.no_visible_ray_inside_child_span checked t ray
  change a < x (markerPoint j) ∧ x (markerPoint j) < b
  omega

end MapFolding.RayFaceAccounting.CoveredCeilingChain

namespace MapFolding.RayFaceAccounting

open GluingCandidate ComponentAssembly RayDiagram RayMatching

/-- A visible contact fixes the ray color on every lower run at its
abscissa, including the highest run below the gap there. -/
theorem matching_below_visible_contact {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {j : Fin w.length} {g : Gap w}
    (sees : VisibleToGap x h j g) {color : Ray} (read : toRay (w.get j) = some color)
    {s : Run} (mem : s ∈ drawWord x h) (lower : s.height < h (gapRun w g))
    (covers : s.covers (x (markerPoint j)) = true) : (x (markerPoint j), color) ∈ s.marks := by
  obtain ⟨marked, present, level, mark⟩ := drawWord_mark_of_order order read
  by_cases equal : s.height = marked.height
  · exact drawWord_run_eq_of_height injective present mem equal.symm ▸ mark
  have below : s.height < marked.height := by
    by_contra! contra
    have lowerMark : h (gapRun w j.castSucc) < s.height := level ▸ (lt_of_le_of_ne contra (Ne.symm equal))
    obtain ⟨p, hP, left, right⟩ := drawWord_run_span_of_gaps order.gaps mem
    have bounds : s.left ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ s.right := by
      simpa only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] using covers
    exact sees.2.2.2 ⟨p, hP ▸ lowerMark, hP ▸ lower, left ▸ bounds.1, right ▸ bounds.2⟩
  exact match_of_matchingRays (RunConditions.of_check checked).matched present mem mark below covers

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting.CoveredCeilingChain

open GluingCandidate ComponentAssembly RayDiagram RayDiagram.Segment RayMatching

/-- Mark the first visible ray encountered along a final gap, extending
the free endpoint past the rest of the drawing.
The new mark lies on a ray separator. -/
theorem exists_separator_at_first_visible_ray_of_final_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h}
    {g : Gap w} {j : Fin w.length}
    (checked : check (drawWord x h) = true) (point : VisibleToGap x h j g)
    {past : List Run} {last : Run} (drawn : drawWord x h = past ++ [last])
    (atFinal : (gapSegment order injective g).run = last)
    (highest : ∀ low ∈ past, low.height < last.height)
    (unmarked : last.marks = []) (margin : last.forward = false → ∀ s ∈ past, 0 < s.left)
    (firstVisible : ∀ k, VisibleToGap x h k g → if last.forward then
      x (markerPoint j) ≤ x (markerPoint k) else x (markerPoint k) ≤ x (markerPoint j)) :
    let line := x (markerPoint j)
    ∃ (finish : Nat) (color : Ray),
      let updated : Run := { last with finish, marks := [(line, color)] }
      (if last.forward then last.finish ≤ finish else finish ≤ last.finish) ∧ toRay (w.get j) = some color ∧
        check (past ++ [updated]) = true ∧ IsSeparator (past ++ [updated]) line ∧
        word (past ++ [updated]) = w ++ [if color = .north then Junction.north else Junction.south] := by
  classical
  let line := x (markerPoint j)
  let roof := gapSegment order injective g
  let finish := if last.forward then max last.finish ((past.map Run.right).toFinset.sup id) + 1 else 0
  let extended := last.withFinish finish
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans point.1)
  have lastValid : last.wellOrdered = true :=
    List.all_eq_true.mp (RunConditions.of_check (drawn ▸ checked)).ordered last (by simp)
  have sz : roof.left = last.left ∧ roof.right = last.right := by
    have oldSeg := roof.segmentMem
    change (roof.left, roof.right) ∈ roof.run.segments at oldSeg
    rw [show roof.run = last from atFinal] at oldSeg
    have read : last.segments = [(last.left, last.right)] := by
      have ne := last.start_ne_finish lastValid
      cases dir : last.forward
      · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
        simp [Run.segments, dir, Run.points, unmarked, Run.left, Run.right, min_eq_right le, max_eq_left le]
      · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
        simp [Run.segments, dir, Run.points, unmarked, Run.left, Run.right, min_eq_left le, max_eq_right le]
    exact Prod.mk.inj (List.mem_singleton.mp (read ▸ oldSeg))
  have inside : last.left < line ∧ line < last.right := by
    have inside : roof.left < line ∧ line < roof.right := point.2.1
    rwa [sz.1, sz.2] at inside
  have extreme (s : Run) (sm : s ∈ past) :
      if last.forward then s.right < finish else finish < s.left := by
    cases dir : last.forward
    · simpa [finish, dir] using margin dir s sm
    · have member : s.right ∈ (past.map Run.right).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, sm, rfl⟩)
      have le : s.right ≤ (past.map Run.right).toFinset.sup id := Finset.le_sup (f := id) member
      simp only [finish, dir, ↓reduceIte]
      omega
  have outward : if last.forward then last.finish ≤ finish else finish ≤ last.finish := by
    cases dir : last.forward <;> simp [finish, dir]
    omega
  have directed :
      if last.forward then last.start < line ∧ line < last.finish else last.finish < line ∧ line < last.start := by
    cases dir : last.forward
    · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simpa [dir, Run.left, Run.right, min_eq_right le, max_eq_left le] using inside
    · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
      simpa [dir, Run.left, Run.right, min_eq_left le, max_eq_right le] using inside
  have extendDir : extended.forward = last.forward := by
    change decide (last.start < finish) = last.forward
    cases dir : last.forward <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at directed outward
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  have newInside : if extended.forward then extended.start < line ∧ line < extended.finish else
      extended.finish < line ∧ line < extended.start := by
    rw [extendDir]
    cases dir : last.forward <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at directed outward ⊢
    · exact ⟨outward.trans_lt directed.1, directed.2⟩
    · exact ⟨directed.1, directed.2.trans_le outward⟩
  have old := drawn ▸ checked
  have geometry := geometryValid_of_check old
  have balance : BalancedAwayFromFinish past last := by
    have every := (RunConditions.of_check old).balanced
    constructor
    · intro r rm a b gap cover
      exact balance_of_balancedSegments every (List.mem_append_left _ rm) gap cover
    · intro a b gap _ after cover
      exact balance_of_balancedSegments every (List.mem_append_right _ (by simp)) gap cover
  have new := check_extend_finish geometry.1 geometry.2
    (fun s sm => (highest s sm).le) outward extreme balance
  have fresh : line ∉ stationAbscissas (past ++ [extended]) := by
    obtain ⟨r, rm, _, mark⟩ := drawWord_mark_of_order order read
    have oldFresh := (RunConnections.of_check checked).marks r rm (line, color) mark
    rw [drawn] at oldFresh
    have key : ((past ++ [extended]).head?.map Run.start).toList =
        ((past ++ [last]).head?.map Run.start).toList := by cases past <;> rfl
    unfold stationAbscissas at oldFresh ⊢
    rw [key]
    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
      not_or] at oldFresh ⊢
    refine ⟨oldFresh.1, oldFresh.2.1, ?_⟩
    cases dir : extended.forward <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at newInside
    · exact newInside.1.ne.symm
    · exact newInside.2.ne
  have aligned (s : Run) (sm : s ∈ past) (sees : s.covers line = true) : (line, color) ∈ s.marks := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    have low : s.height < h (gapRun w g) := by
      rw [← gapSegment_height order injective g, atFinal]
      exact highest s sm
    exact matching_below_visible_contact order injective checked point read mem low sees
  have window : last.left ≤ min last.start line ∧ max last.start line ≤ last.right := by
    unfold Run.left Run.right
    have lo := inside.1
    have hi := inside.2
    simp only [Run.left, Run.right] at lo hi
    omega
  have before : visibleBalance past last (min last.start line) (max last.start line) = 0 := by
    have eq : belowHeight (drawWord x h) last.height = past := by
      rw [drawn]
      simp [belowHeight, List.filter_append, List.filter_eq_self.mpr (fun s sm => decide_eq_true (highest s sm))]
    rw [← eq, visibleBalance_belowHeight le_rfl, ← atFinal]
    apply visibleBalance_eq_zero_of_no_visible_marks
    intro low mem mark present left right
    apply Bool.eq_false_iff.mpr
    intro sees
    rw [atFinal] at left right
    obtain ⟨k, atMark, ray⟩ := visible_mark_gives_indexed_ray (order := order) (injective := injective)
      (g := g) mem present ((sz.1.trans_le window.1).trans_lt left)
      (right.trans_le (window.2.trans_eq sz.2.symm)) sees
    have extremal := firstVisible k ray
    cases dir : last.forward <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at directed extremal
    · rw [min_eq_right directed.2.le] at left
      exact extremal.not_gt (atMark ▸ left)
    · rw [max_eq_right directed.1.le] at right
      exact extremal.not_gt (atMark ▸ right)
  have newBalance : visibleBalance past extended (min extended.start line) (max extended.start line) = 0 := by
    change visibleBalance past extended (min last.start line) (max last.start line) = 0
    unfold visibleBalance at before ⊢
    rw [← before]
    congr 1
    apply List.map_congr_left
    intro s sm
    unfold balanceWhere
    congr 1
    congr 1
    apply List.filter_congr
    rintro ⟨p, ray⟩ _
    change (decide (min last.start line < p) && decide (p < max last.start line) &&
      visible past s extended p) =
      (decide (min last.start line < p) && decide (p < max last.start line) && visible past s last p)
    by_cases inside : min last.start line < p ∧ p < max last.start line
    · have coverOld : last.covers p = true := by
        simp [Run.covers, window.1.trans inside.1.le, inside.2.le.trans window.2]
      have coverNew : extended.covers p = true := by
        simp only [Run.covers, Run.left, Run.right, extended, Run.withFinish, Bool.and_eq_true,
          decide_eq_true_eq]
        cases dir : last.forward <;>
          simp only [dir, Bool.false_eq_true, ↓reduceIte] at directed outward
        · omega
        · omega
      simp only [visible, coverOld, coverNew, show extended.height = last.height from rfl]
    · have blocked : (min last.start line < p && p < max last.start line) = false := by
        simpa [Bool.eq_false_iff, Bool.and_eq_true, decide_eq_true_eq] using inside
      simp only [blocked, Bool.false_and]
  obtain ⟨valid, separator, tag⟩ :=
    check_mark_highest_final_at_separator (r := extended) new highest unmarked
      newInside (fun s sm => by
        change (if extended.forward then s.right < finish else finish < s.left)
        rw [extendDir]
        exact extreme s sm) fresh aligned newBalance
  refine ⟨finish, color, outward, read, valid, separator, ?_⟩
  have extWord : word (past ++ [extended]) = w := by
    rw [word_extend_finish, ← drawn, word_drawWord_of_order order]
  change word (past ++ [{extended with marks := [(line, color)]}]) = _
  rw [tag, extWord]

/-- Mark the leftmost visible ray of a rightward final
gap, extending the free endpoint past the rest of the drawing.
The new mark lies on a ray separator. -/
theorem exists_separator_at_leftmost_ray_of_final_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h}
    {g : Gap w} {j : Fin w.length}
    (checked : check (drawWord x h) = true) (point : VisibleToGap x h j g)
    (firstVisible : ∀ k, VisibleToGap x h k g → x (markerPoint j) ≤ x (markerPoint k))
    {past : List Run} {last : Run} (drawn : drawWord x h = past ++ [last])
    (atFinal : (gapSegment order injective g).run = last)
    (highest : ∀ low ∈ past, low.height < last.height)
    (unmarked : last.marks = []) (forward : last.forward = true) :
    let line := x (markerPoint j)
    ∃ (finish : Nat) (color : Ray),
      let updated : Run := { last with finish, marks := [(line, color)] }
      last.finish ≤ finish ∧ toRay (w.get j) = some color ∧
        check (past ++ [updated]) = true ∧ IsSeparator (past ++ [updated]) line ∧
        word (past ++ [updated]) = w ++ [if color = .north then Junction.north else Junction.south] := by
  obtain ⟨finish, color, outward, rest⟩ := exists_separator_at_first_visible_ray_of_final_gap checked point
    drawn atFinal highest unmarked (fun backward => (show False from Bool.noConfusion (backward.symm.trans forward)).elim)
    (fun k sees => by simpa only [forward, ↓reduceIte] using firstVisible k sees)
  exact ⟨finish, color, by simpa only [forward, ↓reduceIte] using outward, rest⟩

/-- Mark the first internal contact of a covered rightward final
gap, extending the free endpoint past the rest of the drawing.
The new mark lies on a ray separator. -/
theorem exists_separator_at_first_contact_of_final_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h}
    {g : Gap w} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x h) = true) (_covered : GapCovered x h g) (positive : 0 < m)
    {past : List Run} {last : Run} (drawn : drawWord x h = past ++ [last])
    (atFinal : (gapSegment order injective g).run = last)
    (highest : ∀ low ∈ past, low.height < last.height)
    (unmarked : last.marks = []) (forward : last.forward = true) :
    let j := (chain.ray ⟨0, positive⟩).val
    let line := x (markerPoint j)
    ∃ (finish : Nat) (color : Ray),
      let updated : Run := { last with finish, marks := [(line, color)] }
      last.finish ≤ finish ∧ toRay (w.get j) = some color ∧
        check (past ++ [updated]) = true ∧ IsSeparator (past ++ [updated]) line ∧
        word (past ++ [updated]) = w ++ [if color = .north then Junction.north else Junction.south] := by
  classical
  let first : Fin m := ⟨0, positive⟩
  apply exists_separator_at_leftmost_ray_of_final_gap checked (chain.ray first).property
    ?_ drawn atFinal highest unmarked forward
  intro k visible
  obtain ⟨p, eq⟩ := chain.ray.surjective ⟨k, visible⟩
  have mark : (chain.ray p).val = k := congrArg Subtype.val eq
  have advance : first.succ ≤ p.succ := by
    change 1 ≤ p.val + 1
    omega
  have monotone := chain.ordered.monotone advance
  simpa only [chain.rightStart, mark] using monotone

end MapFolding.RayFaceAccounting.CoveredCeilingChain

namespace MapFolding.RayFaceAccounting

open GluingCandidate ComponentAssembly RayDiagram RayDiagram.Segment RayMatching

/-- A covered highest gap with visible rays admits two aligned auxiliary
rays. Inserting them preserves the run checks and produces two ray
separators, without moving the old stations. -/
theorem exists_two_separators_at_highest_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w} (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (seen : ∃ j, VisibleToGap x h j g) :
    ∃ (j k : Fin w.length) (pair : IsolatedRayPair (drawWord x h)),
      VisibleToGap x h j g ∧ VisibleToGap x h k g ∧
      pair.run = (gapSegment order injective g).run ∧
      pair.left = x (markerPoint j) ∧ pair.right = x (markerPoint k) ∧
      check pair.diagram = true ∧ IsSeparator pair.diagram pair.left ∧ IsSeparator pair.diagram pair.right := by
  classical
  let roof := gapSegment order injective g
  let runs := drawWord x h
  have balance := (check_iff_indexed_balance order injective).mp checked
  obtain ⟨j, k, seesJ, seesK, apart, sign, first, middle, last⟩ :=
    exists_balanced_visible_cut_pair order injective (balance.2 _ covered) seen
  let left := x (markerPoint j)
  let right := x (markerPoint k)
  have atJ := seesJ.2.1
  have atK := seesK.2.1
  obtain ⟨color, readJ⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans seesJ.1)
  obtain ⟨colorK, readK⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay k).symm.trans seesK.1)
  have opposite : colorK = color.reflectRows := by
    simp only [signedRay, readJ, readK, Option.map_some, Option.getD_some] at sign
    cases color <;> cases colorK <;> simp_all [Ray.turn, Ray.reflectRows]
  rw [opposite] at readK
  let pair : IsolatedRayPair runs := ⟨roof.run, roof.runMem, [], [], unmarked, left, right, apart, color⟩
  have empty : roof.run.marks = [] := unmarked
  have ends : roof.left = roof.run.left ∧ roof.right = roof.run.right := by
    have segments : roof.run.segments = [(roof.run.left, roof.run.right)] := by
      have range := roof.run.pointsLeftToRight_eq
      change roof.run.pointsLeftToRight.zip roof.run.pointsLeftToRight.tail = _
      rw [range]
      simp [Run.marksLeftToRight, empty]
    exact Prod.mk.inj (List.mem_singleton.mp (segments ▸ roof.segmentMem))
  have below (r : Run) (rm : r ∈ runs) (notRoof : r ≠ pair.run) : r.height < pair.run.height := by
    obtain ⟨p, ph, _, _⟩ := drawWord_run_span_of_gaps order.gaps rm
    have distinct : p ≠ g := by
      intro eq
      subst p
      exact notRoof (drawWord_run_eq_of_height injective rm roof.runMem
        (ph.trans (gapSegment_height order injective g).symm))
    exact ph.trans_lt ((highest p distinct).trans_eq (gapSegment_height order injective g).symm)
  have fresh {u : Fin w.length} {c : Ray} (read : toRay (w.get u) = some c) :
      x (markerPoint u) ∉ stationAbscissas runs := by
    obtain ⟨r, rm, _, mark⟩ := drawWord_mark_of_order order read
    exact (RunConnections.of_check checked).marks r rm (x (markerPoint u), c) mark
  have align (r : Run) (rm : r ∈ runs) (notRoof : r ≠ pair.run) (mark : Mark) (mem : mark ∈ pair.marks)
      (hit : r.covers mark.1 = true) : mark ∈ r.marks := by
    have available : mark = (left, color) ∨ mark = (right, color.reflectRows) := by
      cases direction : roof.run.forward <;> simpa [IsolatedRayPair.marks, pair, direction, or_comm] using mem
    have low : r.height < h (gapRun w g) := (below r rm notRoof).trans_eq (gapSegment_height order injective g)
    rcases available with rfl | rfl
    · exact matching_below_visible_contact order injective checked seesJ readJ rm low hit
    · exact matching_below_visible_contact order injective checked seesK readK rm low hit
  have leftInside : roof.run.left < left := ends.1 ▸ atJ.1
  have rightInside : right < roof.run.right := ends.2 ▸ atK.2
  have lead : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p := by
    intro p pm
    change p ∈ [roof.run.start] at pm
    obtain rfl := List.mem_singleton.mp pm
    change (if roof.run.forward then roof.run.start < left else right < roof.run.start)
    cases direction : roof.run.forward
    · have down : roof.run.finish ≤ roof.run.start := by simpa [Run.forward] using direction
      simpa [Run.right, max_eq_left down, direction] using rightInside
    · have up : roof.run.start ≤ roof.run.finish := (of_decide_eq_true direction : roof.run.start < roof.run.finish).le
      simpa [Run.left, min_eq_left up, direction] using leftInside
  have tail : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left := by
    intro p pm
    change p ∈ [roof.run.finish] at pm
    obtain rfl := List.mem_singleton.mp pm
    change (if roof.run.forward then right < roof.run.finish else roof.run.finish < left)
    cases direction : roof.run.forward
    · have down : roof.run.finish ≤ roof.run.start := by simpa [Run.forward] using direction
      simpa [Run.left, min_eq_right down, direction] using leftInside
    · have up : roof.run.start ≤ roof.run.finish := (of_decide_eq_true direction : roof.run.start < roof.run.finish).le
      simpa [Run.right, max_eq_right up, direction] using rightInside
  have balancedLeft : visibleBalance runs roof.run roof.left left = 0 := by
    have eq := indexedVisibleBalance_window_eq order injective g (lo := roof.left) (hi := left) le_rfl atJ.2.le
    have no : (Finset.univ.filter (fun i : Fin w.length =>
        VisibleToGap x h i g ∧ roof.left < x (markerPoint i) ∧ x (markerPoint i) < left)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have ⟨vis, _, lt⟩ := (Finset.mem_filter.mp hi).2
      exact lt.not_ge (first i vis)
    rw [no, Finset.sum_empty] at eq
    exact eq.symm
  have balancedMiddle : visibleBalance runs roof.run left right = 0 :=
    (indexedVisibleBalance_window_eq order injective g atJ.1.le atK.2.le).symm.trans middle
  have balancedRight : visibleBalance runs roof.run right roof.right = 0 :=
    (indexedVisibleBalance_window_eq order injective g atK.1.le le_rfl).symm.trans last
  have segments : (pair.update pair.run).segments =
      [(roof.left, left), (left, right), (right, roof.right)] := by
    have directionEq : (pair.update pair.run).forward = roof.run.forward := rfl
    unfold Run.segments
    rw [directionEq, ends.1, ends.2]
    cases direction : roof.run.forward
    · have down : roof.run.finish ≤ roof.run.start := by simpa [Run.forward] using direction
      simp [IsolatedRayPair.update, IsolatedRayPair.marks, Run.points, pair, direction,
        Run.left, Run.right, min_eq_right down, max_eq_left down]
    · have up : roof.run.start ≤ roof.run.finish := (of_decide_eq_true direction : roof.run.start < roof.run.finish).le
      simp [IsolatedRayPair.update, IsolatedRayPair.marks, Run.points, pair, direction,
        Run.left, Run.right, min_eq_left up, max_eq_right up]
  have zero (a b : Nat) (mem : (a, b) ∈ (pair.update pair.run).segments) :
      visibleBalance runs pair.run a b = 0 := by
    rw [segments] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact balancedLeft
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact balancedMiddle
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact balancedRight
  exact ⟨j, k, pair, seesJ, seesK, rfl, rfl, rfl,
    pair.check_insert_on_highest checked below lead tail (fresh readJ) (fresh readK) align zero⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayDiagram

open RayMatching DiagramSeparator

/-- After capping the right cut of an auxiliary pair, the slice to
the right of the left cut still satisfies the horizontal run checks.
Only artificial caps are shortened there. Marks inside the window
are screened from those caps by the original highest run. -/
theorem runConditions_right_slice_of_paired_cap {runs : List Run} {left right hi top : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬ (left < m.1 ∧ m.1 < right))
    (valid : RunConditions (capLeftSlice runs right top))
    (hiBound : ∀ r ∈ capLeftSlice runs right top, r.right ≤ hi) :
    RunConditions (slice (capLeftSlice runs right top) left hi) := by
  let core := slice runs 0 right
  let ports := core.filter fun r => r.right = right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let mate := portMate pairs
  let far (r : Run) := min (boundaryCapHeight top r) (mate (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary right (boundaryPortX right top r)
  let cap (r : Run) := boundaryCap right top (far r) r
  let capped := capLeftSlice runs right top
  have perm : (core.map move ++ ports.map cap).Perm capped :=
    insertBoundaryCaps_perm right top far core
  have moved_member (r : Run) (rm : r ∈ core) : move r ∈ capped :=
    perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem rm))
  have clipped_data {r : Run} (rm : r ∈ runs) (pos : max 0 r.left < min right r.right) :
      (move (r.clipped 0 right)).left = r.left ∧
      (move (r.clipped 0 right)).height = r.height ∧
      (move (r.clipped 0 right)).right ≥ (r.clipped 0 right).right ∧
      (move (r.clipped 0 right)).marks = (r.clipped 0 right).marks := by
    let s := r.clipped 0 right
    have ord := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) r rm) pos
    obtain ⟨lo, hi, _⟩ := Run.clipped_bounds pos
    have outward : right ≤ boundaryPortX right top s := by unfold boundaryPortX; omega
    have ⟨minPoint, maxPoint, marks, _⟩ := moveRightBoundary_data ord (hi.trans_le (min_le_left _ _)) outward
    refine ⟨minPoint.trans (lo.trans (Nat.zero_max _)), Run.clipped_height _ _ _, ?_, marks⟩
    rw [maxPoint]
    by_cases touch : s.right = right
    · rw [ite_eq_left touch, touch]
      exact outward
    · rw [ite_eq_right touch]
  have rootWidth : max 0 roof.left < min right roof.right := by omega
  let screen := move (roof.clipped 0 right)
  have screenMem : screen ∈ capped :=
    moved_member _ (mem_slice.mpr ⟨roof, roofMem, rootWidth, rfl⟩)
  have ⟨screenLeft, screenHeight, screenRight, _⟩ := clipped_data roofMem rootWidth
  have cover (p : Nat) (lo : left ≤ p) (high : p ≤ right) : screen.covers p = true := by
    have endBound := (Run.clipped_bounds rootWidth).2.1.trans (min_eq_left span.2.le)
    have lo' : screen.left ≤ p := screenLeft.trans_le (span.1.le.trans lo)
    have hi' : p ≤ screen.right := (high.trans_eq endBound.symm).trans screenRight
    simp [Run.covers, lo', hi']
  have noMark (r : Run) (rm : r ∈ capped) (m : Mark) (mm : m ∈ r.marks) (lo : left < m.1) :
      m.1 < right ∧ r.height < screen.height := by
    rcases List.mem_append.mp (perm.mem_iff.mpr rm) with moved | artificial
    · obtain ⟨s, sm, rfl⟩ := List.mem_map.mp moved
      obtain ⟨old, oldMem, positive, rfl⟩ := mem_slice.mp sm
      obtain ⟨_, level, _, read⟩ := clipped_data oldMem positive
      rw [read, Run.clipped_marks] at mm
      have mark : m ∈ old.marks ∧ 0 < m.1 ∧ m.1 < right := by simpa only [List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq] using mm
      have other : old ≠ roof := fun eq => clear m (eq ▸ mark.1) ⟨lo, mark.2.2⟩
      exact ⟨mark.2.2, level.trans_lt ((highest old oldMem other).trans_eq screenHeight.symm)⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp artificial
      change m ∈ (boundaryCap right top (far s) s).marks at mm
      simp at mm
  apply valid.slice_of_balanced_shortened_segments
  intro r rm a b seg width shortened
  have ordered := List.all_eq_true.mp valid.ordered r rm
  have ends := r.segment_endpoints_mem seg
  have bBound := ((r.point_between_edges ordered ends.2).2).trans (hiBound r rm)
  have past : a < left := shortened.resolve_right bBound.not_gt
  have after : left < b := (le_max_left _ _).trans_lt (width.trans_le (min_le_right _ _))
  have high : top < r.height := Nat.lt_of_not_ge fun low =>
    capLeftSlice_low_separated checked first second apart bounded valid r rm low a b seg ⟨past, after⟩
  have screenLow : screen.height < r.height := (screenHeight.trans_le (bounded roof roofMem)).trans_lt high
  apply visibleBalance_eq_zero_of_no_visible_marks
  intro s sm m mark lo _
  obtain ⟨rightBound, below⟩ := noMark s sm m mark ((le_max_left _ _).trans_lt lo)
  have blocked : (capped.any fun q => s.height < q.height && q.height < r.height && q.covers m.1) = true :=
    List.any_eq_true.mpr ⟨screen, screenMem, by
      simp [below, screenLow, cover m.1 ((le_max_left _ _).trans_lt lo).le rightBound.le]⟩
  change visible capped s r m.1 = false
  simp [visible, blocked]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

private theorem reflect_run_left (r : Run) (bound : Nat) :
    (r.reindex (bound - ·) id).left = bound - r.right := by
  change min (bound - r.start) (bound - r.finish) = bound - max r.start r.finish
  omega

private theorem reflect_run_right (r : Run) (bound : Nat) :
    (r.reindex (bound - ·) id).right = bound - r.left := by
  change max (bound - r.start) (bound - r.finish) = bound - min r.start r.finish
  omega

private theorem reflect_run_clipped {r : Run} {bound cut : Nat}
    (within : ∀ p ∈ r.points, p ≤ bound)
    (positive : max cut r.left < min bound r.right) :
    (r.reindex (bound - ·) id).clipped 0 (bound - cut) =
      (r.clipped cut bound).reindex (bound - ·) id := by
  let f (p : Nat) := bound - p
  let move (m : Mark) := (f m.1, m.2)
  have start := within r.start (by simp [Run.points])
  have finish := within r.finish (by simp [Run.points])
  have rRight := within r.right r.edge_points.2
  have leftEq : max 0 (bound - r.right) = bound - min bound r.right := by omega
  have rightEq : min (bound - cut) (bound - r.left) = bound - max cut r.left := by omega
  have reflectMarks : (r.reindex f id).marks = r.marks.map move := rfl
  have marks : ((r.marks.map move).filter fun m => 0 < m.1 && m.1 < bound - cut) =
      (r.marks.filter fun m => cut < m.1 && m.1 < bound).map move := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro m mm
    have below := within m.1 (by simp [Run.points, List.mem_map.mpr ⟨m, mm, rfl⟩])
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, move, f, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have dir : (r.reindex f id).forward = !r.forward := by
    have width : r.start ≠ r.finish := by
      intro eq
      unfold Run.left Run.right at positive
      rw [eq, min_self, max_self] at positive
      omega
    cases heading : r.forward
    · have old : ¬r.start < r.finish := of_decide_eq_false heading
      exact decide_eq_true (show bound - r.start < bound - r.finish by omega)
    · have old : r.start < r.finish := of_decide_eq_true heading
      exact decide_eq_false (show ¬ (bound - r.start < bound - r.finish) by omega)
  unfold Run.clipped
  rw [reflect_run_left, reflect_run_right, dir, reflectMarks, leftEq, rightEq]
  cases r.forward <;> simp [Run.reindex, marks, move, f] <;> intros <;> rfl

/-- A horizontal reflection turns a right slice into a left slice,
including the clipping of all retained marked runs. -/
theorem slice_reflect_horizontal {runs : List Run} {bound cut : Nat}
    (within : ∀ r ∈ runs, ∀ p ∈ r.points, p ≤ bound) (line : cut ≤ bound) :
    slice (runs.map (Run.reindex (bound - ·) id)) 0 (bound - cut) =
      (slice runs cut bound).map (Run.reindex (bound - ·) id) := by
  let reflect := Run.reindex (bound - ·) id
  let keep (r : Run) : Bool := max cut r.left < min bound r.right
  let kept (r : Run) : Bool :=
    max 0 (reflect r).left < min (bound - cut) (reflect r).right
  have filter : runs.filter kept = runs.filter keep := by
    apply List.filter_congr
    intro r rm
    have left := within r rm r.left r.edge_points.1
    have right := within r rm r.right r.edge_points.2
    apply Bool.eq_iff_iff.mpr
    change (decide (max 0 (r.reindex (bound - ·) id).left <
      min (bound - cut) (r.reindex (bound - ·) id).right) = true) ↔
      decide (max cut r.left < min bound r.right) = true
    simp only [reflect_run_left, reflect_run_right, decide_eq_true_eq]
    omega
  unfold slice
  rw [List.filter_map, List.map_map, List.map_map]
  change List.map _ (runs.filter kept) = List.map _ (runs.filter keep)
  rw [filter]
  apply List.map_congr_left
  intro r rm
  exact reflect_run_clipped (within r (List.mem_of_mem_filter rm)) (of_decide_eq_true (List.mem_filter.mp rm).2)

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

/-- Reflection puts the second slice on the left, ready for the same
cap construction used at the first separator. -/
theorem runConditions_left_slice_of_reflected_paired_cap {runs : List Run} {left right bound top : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬ (left < m.1 ∧ m.1 < right))
    (valid : RunConditions (capLeftSlice runs right top)) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound) :
    RunConditions (slice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) 0 (bound - left)) := by
  let capped := capLeftSlice runs right top
  have hi (r : Run) (rm : r ∈ capped) : r.right ≤ bound := within r rm r.right r.edge_points.2
  have rightSlice := runConditions_right_slice_of_paired_cap checked first second apart bounded
    roofMem span highest clear valid hi
  have rightBounds (r : Run) (rm : r ∈ slice capped left bound) (p : Nat) (mem : p ∈ r.points) :
      p ≤ bound := by
    have ord := List.all_eq_true.mp rightSlice.ordered r rm
    have inside := (r.point_between_edges ord mem).2
    obtain ⟨old, _, positive, rfl⟩ := mem_slice.mp rm
    exact inside.trans ((Run.clipped_bounds positive).2.1.trans_le (min_le_left _ _))
  rw [slice_reflect_horizontal within leftBound]
  exact rightSlice.reflect_horizontal rightBounds

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching

/-- When reflection gives a rightward start, the middle piece admits
the second cap traversal. All original and artificial endpoints of
the first cap stay away from the second cut. -/
theorem exists_checked_reflected_middle_cap {runs : List Run} {left right bound top top' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (fresh : left ∉ stationAbscissas runs) (room : top + 1 + top < left)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (valid : RunConditions (capLeftSlice runs right top)) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (reflectedCheck : check ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id)) = true)
    (bound' : ∀ r ∈ capLeftSlice runs right top, r.height ≤ top')
    (space : ∀ r ∈ capLeftSlice runs right top, top' + 1 + top' < bound - r.right) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    ∃ bound', check (orientRight (capLeftSlice reflected (bound - left) top') bound') = true ∧
      ∀ r ∈ capLeftSlice reflected (bound - left) top', ∀ p ∈ r.points, p ≤ bound' := by
  let capped := capLeftSlice runs right top
  let cut := bound - left
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  have sliceValid := runConditions_left_slice_of_reflected_paired_cap checked first second apart bounded
    roofMem span highest clear valid leftBound within
  have ends (r : Run) (rm : r ∈ reflected) : r.start ≠ cut ∧ r.finish ≠ cut := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp rm
    obtain ⟨start, finish⟩ := capLeftSlice_endpoints_away checked fresh apart room old om
    have lo := within old om old.start (by simp [Run.points])
    have hi := within old om old.finish (by simp [Run.points])
    change bound - old.start ≠ bound - left ∧ bound - old.finish ≠ bound - left
    constructor <;> omega
  have fresh' : cut ∉ stationAbscissas reflected := by
    intro hit
    rw [stationAbscissas] at hit
    rcases List.mem_append.mp hit with head | rest
    · obtain ⟨r, hr, start⟩ := Option.mem_toList.mp head |> Option.mem_map.mp
      exact (ends r (List.mem_of_mem_head? hr)).1 start
    · obtain ⟨r, rm, finish⟩ := List.mem_map.mp rest
      exact (ends r rm).2 finish
  have noLeft (r : Run) (rm : r ∈ reflected) : r.left ≠ cut := by
    obtain ⟨a,b⟩ := ends r rm
    change min r.start r.finish ≠ cut
    omega
  have levels (r : Run) (rm : r ∈ reflected) : r.height ≤ top' := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp rm
    exact bound' old om
  have margin (r : Run) (rm : r ∈ slice reflected 0 cut) : top' + 1 + top' < r.left := by
    obtain ⟨s, sm, positive, rfl⟩ := mem_slice.mp rm
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp sm
    rw [(Run.clipped_bounds positive).1, Nat.zero_max, reflect_run_left]
    exact space old om
  let core := slice runs 0 right
  let ports := core.filter fun r => r.right = right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary right (boundaryPortX right top r)
  let cap (r : Run) := boundaryCap right top (far r) r
  have perm : (core.map move ++ ports.map cap).Perm capped := insertBoundaryCaps_perm right top far core
  let retained := roof.clipped 0 right
  let screen := move retained
  have positive : max 0 roof.left < min right roof.right := by omega
  have retains : retained ∈ core := mem_slice.mpr ⟨roof, roofMem, positive, rfl⟩
  have memScreen : screen ∈ capped := perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem retains))
  have ordered := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) roof roofMem) positive
  have rightAt : retained.right = right := (Run.clipped_bounds positive).2.1.trans (min_eq_left span.2.le)
  have leftAt : retained.left = roof.left := (Run.clipped_bounds positive).1.trans (Nat.zero_max _)
  have extend : right ≤ boundaryPortX right top retained := by unfold boundaryPortX; omega
  have data := moveRightBoundary_data ordered rightAt.le extend
  have minPoint : screen.left < left := data.1.trans_lt (leftAt.trans_lt span.1)
  have maxPoint : left < screen.right := by
    have rightEq := (moveRightBoundary_data ordered rightAt.le extend).2.1
    change screen.right = _ at rightEq
    rw [ite_eq_left rightAt] at rightEq
    exact rightEq ▸ apart.trans_le extend
  have inReflected : mirror screen ∈ reflected := List.mem_map_of_mem memScreen
  have rootBound := within screen memScreen screen.right screen.edge_points.2
  have mirrorsLeft : (mirror screen).left < cut := by
    change (screen.reindex (bound - ·) id).left < bound - left
    rw [reflect_run_left]
    omega
  have mirrorsRight : cut < (mirror screen).right := by
    change bound - left < (screen.reindex (bound - ·) id).right
    rw [reflect_run_right]
    omega
  have part : max 0 (mirror screen).left < min cut (mirror screen).right := by omega
  have port : ∃ r ∈ slice reflected 0 cut, r.right = cut :=
    ⟨(mirror screen).clipped 0 cut, mem_slice.mpr ⟨mirror screen, inReflected, part, rfl⟩,
      (Run.clipped_bounds part).2.1.trans (min_eq_left mirrorsRight.le)⟩
  exact exists_checked_capLeftSlice_of_valid_slice reflectedCheck sliceValid fresh' noLeft levels margin port

private structure ReflectedMiddleSlice (runs : List Run) (cut top : Nat) : Prop where
  path : RunConnections runs
  conditions : RunConditions runs
  sliceValid : RunConditions (slice runs 0 cut)
  fresh : cut ∉ stationAbscissas runs
  noLeft : ∀ r ∈ runs, r.left ≠ cut
  levels : ∀ r ∈ runs, r.height ≤ top
  margin : ∀ r ∈ slice runs 0 cut, top + 1 + top < r.left
  hasPort : ∃ r ∈ slice runs 0 cut, r.right = cut

private theorem reflectedMiddleSlice_of_connections {runs : List Run} {left right bound top top' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (fresh : left ∉ stationAbscissas runs) (room : top + 1 + top < left)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (valid : RunConditions (capLeftSlice runs right top)) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (path : RunConnections (capLeftSlice runs right top))
    (bound' : ∀ r ∈ capLeftSlice runs right top, r.height ≤ top')
    (space : ∀ r ∈ capLeftSlice runs right top, top' + 1 + top' < bound - r.right) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    ReflectedMiddleSlice reflected (bound - left) top' := by
  let capped := capLeftSlice runs right top
  let cut := bound - left
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  have sliceValid := runConditions_left_slice_of_reflected_paired_cap checked first second apart bounded
    roofMem span highest clear valid leftBound within
  have ends (r : Run) (rm : r ∈ reflected) : r.start ≠ cut ∧ r.finish ≠ cut := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp rm
    obtain ⟨start, finish⟩ := capLeftSlice_endpoints_away checked fresh apart room old om
    have lo := within old om old.start (by simp [Run.points])
    have hi := within old om old.finish (by simp [Run.points])
    change bound - old.start ≠ bound - left ∧ bound - old.finish ≠ bound - left
    constructor <;> omega
  have fresh' : cut ∉ stationAbscissas reflected := by
    intro hit
    rw [stationAbscissas] at hit
    rcases List.mem_append.mp hit with head | rest
    · obtain ⟨r, hr, start⟩ := Option.mem_toList.mp head |> Option.mem_map.mp
      exact (ends r (List.mem_of_mem_head? hr)).1 start
    · obtain ⟨r, rm, finish⟩ := List.mem_map.mp rest
      exact (ends r rm).2 finish
  have noLeft (r : Run) (rm : r ∈ reflected) : r.left ≠ cut := by
    obtain ⟨a,b⟩ := ends r rm
    change min r.start r.finish ≠ cut
    omega
  have levels (r : Run) (rm : r ∈ reflected) : r.height ≤ top' := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp rm
    exact bound' old om
  have margin (r : Run) (rm : r ∈ slice reflected 0 cut) : top' + 1 + top' < r.left := by
    obtain ⟨s, sm, positive, rfl⟩ := mem_slice.mp rm
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp sm
    rw [(Run.clipped_bounds positive).1, Nat.zero_max, reflect_run_left]
    exact space old om
  let core := slice runs 0 right
  let ports := core.filter fun r => r.right = right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary right (boundaryPortX right top r)
  let cap (r : Run) := boundaryCap right top (far r) r
  have perm : (core.map move ++ ports.map cap).Perm capped := insertBoundaryCaps_perm right top far core
  let retained := roof.clipped 0 right
  let screen := move retained
  have positive : max 0 roof.left < min right roof.right := by omega
  have retains : retained ∈ core := mem_slice.mpr ⟨roof, roofMem, positive, rfl⟩
  have memScreen : screen ∈ capped := perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem retains))
  have ordered := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) roof roofMem) positive
  have rightAt : retained.right = right := (Run.clipped_bounds positive).2.1.trans (min_eq_left span.2.le)
  have leftAt : retained.left = roof.left := (Run.clipped_bounds positive).1.trans (Nat.zero_max _)
  have extend : right ≤ boundaryPortX right top retained := by unfold boundaryPortX; omega
  have data := moveRightBoundary_data ordered rightAt.le extend
  have minPoint : screen.left < left := data.1.trans_lt (leftAt.trans_lt span.1)
  have maxPoint : left < screen.right := by
    have rightEq := (moveRightBoundary_data ordered rightAt.le extend).2.1
    change screen.right = _ at rightEq
    rw [ite_eq_left rightAt] at rightEq
    exact rightEq ▸ apart.trans_le extend
  have inReflected : mirror screen ∈ reflected := List.mem_map_of_mem memScreen
  have rootBound := within screen memScreen screen.right screen.edge_points.2
  have mirrorsLeft : (mirror screen).left < cut := by
    change (screen.reindex (bound - ·) id).left < bound - left
    rw [reflect_run_left]
    omega
  have mirrorsRight : cut < (mirror screen).right := by
    change bound - left < (screen.reindex (bound - ·) id).right
    rw [reflect_run_right]
    omega
  have part : max 0 (mirror screen).left < min cut (mirror screen).right := by omega
  have port : ∃ r ∈ slice reflected 0 cut, r.right = cut :=
    ⟨(mirror screen).clipped 0 cut, mem_slice.mpr ⟨mirror screen, inReflected, part, rfl⟩,
      (Run.clipped_bounds part).2.1.trans (min_eq_left mirrorsRight.le)⟩
  obtain ⟨reflectionPath, reflectionConditions⟩ := reflect_horizontal_conditions within path valid
  exact ⟨reflectionPath, reflectionConditions, sliceValid, fresh', noLeft, levels, margin, port⟩

/-- The middle piece admits the second cap traversal independently
of its initial direction. Every endpoint of the first capped
traversal stays away from the second cut. -/
theorem exists_checked_reflected_middle_cap_of_connections {runs : List Run} {left right bound top top' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (fresh : left ∉ stationAbscissas runs) (room : top + 1 + top < left)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (valid : RunConditions (capLeftSlice runs right top)) (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (path : RunConnections (capLeftSlice runs right top))
    (bound' : ∀ r ∈ capLeftSlice runs right top, r.height ≤ top')
    (space : ∀ r ∈ capLeftSlice runs right top, top' + 1 + top' < bound - r.right) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    ∃ bound', check (orientRight (capLeftSlice reflected (bound - left) top') bound') = true ∧
      ∀ r ∈ capLeftSlice reflected (bound - left) top', ∀ p ∈ r.points, p ≤ bound' := by
  have prep := reflectedMiddleSlice_of_connections checked first second apart bounded fresh room
    roofMem span highest clear valid leftBound within path bound' space
  exact exists_checked_capLeftSlice_of_connections prep.path prep.conditions prep.sliceValid
    prep.fresh prep.noLeft prep.levels prep.margin prep.hasPort

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open RayMatching DiagramSeparator ComponentAssembly

/-- After capping one separator, each artificial cap contributes
one unpaid port at the other separator. The original ports still
pay for their caps, so two auxiliary rays fit the induction budget. -/
theorem size_of_reflected_middle_cap {runs : List Run} {left right bound top top' : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (fresh : left ∉ stationAbscissas runs) (room : top + 1 + top < left)
    (leftNoRight : ∀ r ∈ runs, r.right ≠ left) (rightNoRight : ∀ r ∈ runs, r.right ≠ right)
    (valid : RunConditions (capLeftSlice runs right top))
    (leftBound : left ≤ bound)
    (within : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound)
    (leftMany : 2 ≤ ((slice runs 0 left).filter fun r => r.right = left).length)
    (rightMany : 2 ≤ ((slice runs 0 right).filter fun r => r.right = right).length) :
    let reflected := (capLeftSlice runs right top).map (Run.reindex (bound - ·) id)
    drawingSize (word (capLeftSlice reflected (bound - left) top')) + 10 ≤ drawingSize (word runs) := by
  let core := slice runs 0 right
  let ports := core.filter fun r => r.right = right
  let pairs := (leftSlicePortEdges runs right).map (fun (a,b) => (boundaryCapHeight top a, boundaryCapHeight top b))
  let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
  let move (r : Run) := r.moveRightBoundary right (boundaryPortX right top r)
  let cap (r : Run) := boundaryCap right top (far r) r
  let capped := capLeftSlice runs right top
  let mirror := Run.reindex (bound - ·) id
  let reflected := capped.map mirror
  let cut := bound - left
  let crosses (r : Run) : Bool := r.left < cut && cut < r.right
  let crossesOld (r : Run) : Bool := r.left < left && left < r.right
  let unpaid (r : Run) : Nat := if top < r.height then 1 else 0
  have perm : (core.map move ++ ports.map cap).Perm capped := insertBoundaryCaps_perm right top far core
  have reflectedPerm : (core.map (mirror ∘ move) ++ ports.map (mirror ∘ cap)).Perm reflected := by
    simpa only [List.map_append, List.map_map] using perm.map mirror
  have endpoints (r : Run) (rm : r ∈ capped) : r.left ≤ bound ∧ r.right ≤ bound :=
    ⟨within r rm r.left r.edge_points.1, within r rm r.right r.edge_points.2⟩
  have reflects (r : Run) (rm : r ∈ capped) :
      crosses (mirror r) = true ↔ crossesOld r = true := by
    have ⟨lo, hi⟩ := endpoints r rm
    change (decide ((r.reindex (bound - ·) id).left < cut) &&
      decide (cut < (r.reindex (bound - ·) id).right)) = true ↔
      (decide (r.left < left) && decide (left < r.right)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, reflect_run_left, reflect_run_right, cut]
    omega
  have retained (r : Run) (rm : r ∈ core) : move r ∈ capped :=
    perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem rm))
  have artificial (r : Run) (rm : r ∈ ports) : cap r ∈ capped :=
    perm.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem rm))
  have rightBeyond (r : Run) : right < boundaryPortX right top r := by unfold boundaryPortX; omega
  have moveBounds (r : Run) (rm : r ∈ runs) (pos : max 0 r.left < min right r.right) :
      (move (r.clipped 0 right)).left = r.left ∧
      ((move (r.clipped 0 right)).right > left ↔ r.right > left) ∧
      (move (r.clipped 0 right)).marks = (r.clipped 0 right).marks := by
    let s := r.clipped 0 right
    have ord := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) r rm) pos
    have ⟨lo, hi, _⟩ := Run.clipped_bounds pos
    obtain ⟨minPt, maxPt, read, _⟩ := moveRightBoundary_data ord (hi.trans_le (min_le_left _ _)) (rightBeyond s).le
    refine ⟨minPt.trans (lo.trans (Nat.zero_max _)), ?_, read⟩
    have hi' : (r.clipped 0 right).right = min right r.right := hi
    have farRight := rightBeyond s
    change left < (move s).right ↔ left < r.right
    rw [maxPt, hi']
    split <;> omega
  have capsCross (r : Run) (rm : r ∈ ports) : crosses (mirror (cap r)) = true := by
    have farLeft : far r < left := by dsimp [far, boundaryCapHeight]; omega
    have info := boundaryCap_bounds (top := top) r (farLeft.trans apart)
    apply (reflects (cap r) (artificial r rm)).mpr
    change (decide ((cap r).left < left) && decide (left < (cap r).right)) = true
    simp only [show (cap r).left = far r from info.1,
      show (cap r).right = boundaryPortX right top r from info.2.1,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨farLeft, apart.trans (rightBeyond r)⟩
  have movedCross (r : Run) (rm : r ∈ runs) (pos : max 0 r.left < min right r.right) :
      crosses (mirror (move (r.clipped 0 right))) = crossesOld r := by
    have source : r.clipped 0 right ∈ core := mem_slice.mpr ⟨r, rm, pos, rfl⟩
    have ⟨lo, hi, _⟩ := moveBounds r rm pos
    apply Bool.eq_iff_iff.mpr
    rw [reflects _ (retained _ source)]
    change (decide ((move (r.clipped 0 right)).left < left) &&
      decide (left < (move (r.clipped 0 right)).right)) = true ↔
      (decide (r.left < left) && decide (left < r.right)) = true
    simp only [lo, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right' hi
  have movedCount : ((core.map (mirror ∘ move)).filter crosses).length =
      (runs.filter crossesOld).length := by
    unfold core slice
    rw [List.map_map, List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro r rm
    by_cases pos : max 0 r.left < min right r.right
    · change (crosses (mirror (move (r.clipped 0 right))) && decide (max 0 r.left < min right r.right)) = _
      rw [movedCross r rm pos, decide_eq_true pos, Bool.and_true]
    · have outside : ¬ (r.left < left ∧ left < r.right) := by omega
      change (_ && decide (max 0 r.left < min right r.right)) = _
      rw [decide_eq_false pos, Bool.and_false]
      symm
      apply Bool.eq_false_iff.mpr
      simpa [crossesOld] using outside
  have capCount : ((ports.map (mirror ∘ cap)).filter crosses).length = ports.length := by
    rw [List.filter_eq_self.mpr _, List.length_map]
    intro r rm
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    exact capsCross s sm
  have crossed : (reflected.filter crosses).length = (runs.filter crossesOld).length + ports.length := by
    rw [← (reflectedPerm.filter crosses).length_eq, List.filter_append, List.length_append, movedCount, capCount]
  have charged : (reflected.map unpaid).sum = ports.length := by
    rw [← (reflectedPerm.map unpaid).sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
    have absent : core.map (unpaid ∘ (mirror ∘ move)) = core.map (fun _ => 0) := by
      apply List.map_congr_left
      intro r rm
      obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
      have low := bounded s sm
      change (if top < (s.clipped 0 right).height then 1 else 0) = 0
      rw [Run.clipped_height, ite_eq_right (Nat.not_lt_of_ge low)]
    have added : ports.map (unpaid ∘ (mirror ∘ cap)) = ports.map (fun _ => 1) := by
      apply List.map_congr_left
      intro r _
      have farBefore : far r < right := by dsimp [far, boundaryCapHeight]; omega
      have level := (boundaryCap_bounds (top := top) r farBefore).2.2.1
      change (if top < (cap r).height then 1 else 0) = 1
      rw [level]
      apply ite_eq_left
      unfold boundaryCapHeight
      omega
    simp [absent, added]
  have noRight (r : Run) (rm : r ∈ reflected) : r.right ≠ cut := by
    obtain ⟨old, om, rfl⟩ := List.mem_map.mp rm
    obtain ⟨lo, hi⟩ := endpoints old om
    obtain ⟨a,b⟩ := capLeftSlice_endpoints_away checked fresh apart room old om
    have no : old.left ≠ left := by unfold Run.left; omega
    change (old.reindex (bound - ·) id).right ≠ cut
    rw [reflect_run_right]
    dsimp [cut]
    omega
  have pays (r : Run) (rm : r ∈ reflected) (cross : r.left < cut ∧ cut < r.right) :
      (r.clipped 0 cut).marks.length + 1 ≤ r.marks.length + unpaid r := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    by_cases high : top < s.height
    · change ((mirror s).clipped 0 cut).marks.length + 1 ≤ (mirror s).marks.length + (if top < s.height then 1 else 0)
      simp only [high, ite_true, Run.clipped_marks]
      exact Nat.add_le_add_right (List.length_filter_le _ _) 1
    · have small : s.height ≤ top := Nat.not_lt.mp high
      have stays : IsSeparator [s] left := by
        intro r rm
        rw [List.mem_singleton.mp rm]
        exact capLeftSlice_low_separated checked first second apart bounded valid s sm small
      have oldCross : crossesOld s = true := (reflects s sm).mp (by simpa [crosses] using cross)
      obtain ⟨color, mark⟩ := markAt_of_separator_crossing (r := s) stays List.mem_cons_self
        (by simpa [crossesOld] using oldCross)
      have reflectedMark : (cut, color) ∈ (mirror s).marks :=
        List.mem_map.mpr ⟨(left, color), mark, rfl⟩
      have cut' : IsSeparator [mirror s] cut := by
        intro r rm a b seg
        obtain rfl := List.mem_singleton.mp rm
        have order := (valid.reflect_horizontal within).ordered
        have ord := List.all_eq_true.mp order (mirror s) (List.mem_map_of_mem sm)
        exact (mirror s).no_point_inside_segment ord seg (by
          simp [Run.points, List.mem_map.mpr ⟨(cut,color), reflectedMark, rfl⟩])
      simpa [unpaid, mirror, Run.reindex, high] using
        clipped_mark_count_decreases cut' List.mem_cons_self cross
  have reflectedPorts : ((slice reflected 0 cut).filter fun r => r.right = cut).length =
      ((slice runs 0 left).filter fun r => r.right = left).length + ports.length := by
    rw [leftSlice_port_count noRight, leftSlice_port_count leftNoRight]
    exact crossed
  have existsPort {rs : List Run} {line : Nat} (count : 0 < ((slice rs 0 line).filter fun r => r.right = line).length) :
      ∃ r ∈ slice rs 0 line, r.right = line := by
    obtain ⟨r, rm⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp count)
    exact ⟨r, (List.mem_filter.mp rm).1, of_decide_eq_true (List.mem_filter.mp rm).2⟩
  have firstBudget := (capLeftSlice_size (top := top) checked second rightNoRight
    (existsPort (line := right) (by omega))).2
  have secondBudget := capLeftSlice_size_with_charged_ports (top := top') (valid.reflect_horizontal within).ordered
    noRight (existsPort (by rw [reflectedPorts]; omega)) unpaid pays
  have read : word reflected = word capped := word_reflect_horizontal capped bound
  change drawingSize (word (capLeftSlice reflected cut top')) +
    3 * ((slice reflected 0 cut).filter fun r => r.right = cut).length ≤
    drawingSize (word reflected) + 4 * (reflected.map unpaid).sum at secondBudget
  rw [reflectedPorts, charged, read] at secondBudget
  change drawingSize (word (capLeftSlice reflected cut top')) + 10 ≤ drawingSize (word runs)
  change drawingSize (word capped) + 3 * ports.length ≤ drawingSize (word runs) at firstBudget
  change 2 ≤ ports.length at rightMany
  omega

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly

private structure MiddleCapPreparation (runs : List Run) (left right top : Nat)
    (bound capTop finalBound : Nat) : Prop where
  firstPath : RunConnections (capLeftSlice runs right top)
  firstValid : RunConditions (capLeftSlice runs right top)
  firstWithin : ∀ r ∈ capLeftSlice runs right top, ∀ p ∈ r.points, p ≤ bound
  capTop_ge : top ≤ capTop
  firstBound : ∀ r ∈ capLeftSlice runs right top, r.height ≤ capTop
  rightBound : right ≤ bound
  wide : capTop + 1 + capTop < bound - right
  reflected : ReflectedMiddleSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id))
    (bound - left) capTop
  checked : check (orientRight (capLeftSlice ((capLeftSlice runs right top).map
    (Run.reindex (bound - ·) id)) (bound - left) capTop) finalBound) = true
  saving : drawingSize (word (orientRight (capLeftSlice ((capLeftSlice runs right top).map
    (Run.reindex (bound - ·) id)) (bound - left) capTop) finalBound)) + 10 ≤ drawingSize (word runs)
  secondWithin : ∀ r ∈ capLeftSlice ((capLeftSlice runs right top).map (Run.reindex (bound - ·) id))
    (bound - left) capTop, ∀ p ∈ r.points, p ≤ finalBound

private theorem exists_prepared_middle_cap_of_paired_separators {runs : List Run} {left right top : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (freshLeft : left ∉ stationAbscissas runs) (freshRight : right ∉ stationAbscissas runs)
    (rightNoLeft : ∀ r ∈ runs, r.left ≠ right)
    (leftNoRight : ∀ r ∈ runs, r.right ≠ left) (rightNoRight : ∀ r ∈ runs, r.right ≠ right)
    (room : top + 1 + top < left) (margin : ∀ r ∈ slice runs 0 right, top + 1 + top < r.left)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (leftMany : 2 ≤ ((slice runs 0 left).filter fun r => r.right = left).length)
    (rightMany : 2 ≤ ((slice runs 0 right).filter fun r => r.right = right).length) :
    ∃ bound capTop finalBound, MiddleCapPreparation runs left right top bound capTop finalBound := by
  classical
  let capped := capLeftSlice runs right top
  have width : max 0 roof.left < min right roof.right := by omega
  have there : ∃ r ∈ slice runs 0 right, r.right = right :=
    ⟨roof.clipped 0 right, mem_slice.mpr ⟨roof, roofMem, width, rfl⟩,
      (Run.clipped_bounds width).2.1.trans (min_eq_left span.2.le)⟩
  obtain ⟨path, conditions⟩ := capLeftSlice_conditions checked second freshRight rightNoLeft bounded margin there
  let top' := max top ((capped.map Run.height).toFinset.sup id)
  let furthest := max right ((abscissas capped).toFinset.sup id)
  let bound := furthest + (top' + 1 + top' + 1)
  have rightBound : right ≤ bound := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have leftBound := apart.le.trans rightBound
  have wide : top' + 1 + top' < bound - right := by
    have rhs : right ≤ furthest := le_max_left _ _
    dsimp only [bound]
    omega
  have heights (r : Run) (rm : r ∈ capped) : r.height ≤ top' :=
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem rm))).trans (le_max_right _ _)
  have withinBase (r : Run) (rm : r ∈ capped) (p : Nat) (pm : p ∈ r.points) : p ≤ furthest :=
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, rm, pm⟩))).trans (le_max_right _ _)
  have within (r : Run) (rm : r ∈ capped) (p : Nat) (pm : p ∈ r.points) : p ≤ bound :=
    (withinBase r rm p pm).trans (Nat.le_add_right _ _)
  have space (r : Run) (rm : r ∈ capped) : top' + 1 + top' < bound - r.right := by
    have right := withinBase r rm r.right r.edge_points.2
    dsimp only [bound]
    omega
  have prep := reflectedMiddleSlice_of_connections checked first second apart bounded freshLeft room
    roofMem span highest clear conditions leftBound within path heights space
  obtain ⟨bound', good, inside⟩ := exists_checked_capLeftSlice_of_connections prep.path prep.conditions
    prep.sliceValid prep.fresh prep.noLeft prep.levels prep.margin prep.hasPort
  refine ⟨bound, top', bound', path, conditions, within, le_max_left _ _, heights, rightBound,
    wide, prep, good, ?_, inside⟩
  rw [word_orientRight]
  exact size_of_reflected_middle_cap checked first second apart bounded freshLeft room leftNoRight rightNoRight
    conditions leftBound within leftMany rightMany

/-- The middle piece between two auxiliary separators admits a
checked double cap whose drawing size saves at least ten units.
The auxiliary pair only costs eight. -/
theorem exists_smaller_middle_cap_of_paired_separators {runs : List Run} {left right top : Nat}
    (checked : check runs = true) (first : IsSeparator runs left) (second : IsSeparator runs right)
    (apart : left < right) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (freshLeft : left ∉ stationAbscissas runs) (freshRight : right ∉ stationAbscissas runs)
    (rightNoLeft : ∀ r ∈ runs, r.left ≠ right)
    (leftNoRight : ∀ r ∈ runs, r.right ≠ left) (rightNoRight : ∀ r ∈ runs, r.right ≠ right)
    (room : top + 1 + top < left) (margin : ∀ r ∈ slice runs 0 right, top + 1 + top < r.left)
    {roof : Run} (roofMem : roof ∈ runs) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ runs, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (leftMany : 2 ≤ ((slice runs 0 left).filter fun r => r.right = left).length)
    (rightMany : 2 ≤ ((slice runs 0 right).filter fun r => r.right = right).length) :
    ∃ (bound top' bound' : Nat),
      let capped := capLeftSlice runs right top
      let reflected := capped.map (Run.reindex (bound - ·) id)
      let middle := orientRight (capLeftSlice reflected (bound - left) top') bound'
      check middle = true ∧ drawingSize (word middle) + 10 ≤ drawingSize (word runs) ∧
        ∀ r ∈ capLeftSlice reflected (bound - left) top', ∀ p ∈ r.points, p ≤ bound' := by
  obtain ⟨bound, capTop, finalBound, prep⟩ := exists_prepared_middle_cap_of_paired_separators
    checked first second apart bounded freshLeft freshRight rightNoLeft leftNoRight rightNoRight
    room margin roofMem span highest clear leftMany rightMany
  exact ⟨bound, capTop, finalBound, prep.checked, prep.saving, prep.secondWithin⟩

end MapFolding.RayDiagram

namespace MapFolding.DiagramSeparator

open RayDiagram ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

/-- The original gaps between two separators. -/
def middleColumns {w : List Junction} (x : WordPoint w → Nat) (left right : Nat) : Finset (Gap w) :=
  Finset.univ.filter (fun g => (rightBlock x left g && !rightBlock x right g) = true)

@[simp] theorem mem_middleColumns {w : List Junction} {x : WordPoint w → Nat} {left right : Nat} {g : Gap w} :
    g ∈ middleColumns x left right ↔ (rightBlock x left g && !rightBlock x right g) = true := by
  simp [middleColumns]

/-- A wall order for the middle columns, with all junctions leaving
the window exposed on their own folded page. -/
structure MiddleWallOrder {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (left right : Nat) (first : Bool) where
  order : PartialWallOrder first w.get (middleColumns x left right)
  contains : ∀ {g k}, g ∈ middleColumns x left right → k ∈ middleColumns x left right →
    GapOverlap x g k → h (gapRun w g) < h (gapRun w k) →
    InsideTunnel (coordinateInterval order.coord g) (coordinateInterval order.coord k)
  exposed : ∀ j, ¬ RetainedCut (middleColumns x left right) j →
    ∀ {p}, p ∈ middleColumns x left right → (p = j.castSucc ∨ p = j.succ) →
    ∀ a, order.Exposed (j.val % 2) (a, p)

end MapFolding.DiagramSeparator

namespace MapFolding.RayDiagram

open DiagramSeparator ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

set_option maxHeartbeats 1500000 in
/-- The smaller double-capped drawing supplies an exposed order
on all of the original columns between the separators. -/
theorem exists_middle_wall_order_of_paired_separators
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right top : Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) (firstSep : DiagramSeparator x left) (secondSep : DiagramSeparator x right)
    (apart : left < right) (bounded : ∀ r ∈ drawWord x h, r.height ≤ top)
    (freshLeft : left ∉ stationAbscissas (drawWord x h)) (freshRight : right ∉ stationAbscissas (drawWord x h))
    (rightNoLeft : ∀ r ∈ drawWord x h, r.left ≠ right)
    (leftNoRight : ∀ r ∈ drawWord x h, r.right ≠ left) (rightNoRight : ∀ r ∈ drawWord x h, r.right ≠ right)
    (room : top + 1 + top < left) (margin : ∀ r ∈ slice (drawWord x h) 0 right, top + 1 + top < r.left)
    {roof : Run} (roofMem : roof ∈ drawWord x h) (span : roof.left < left ∧ right < roof.right)
    (highest : ∀ r ∈ drawWord x h, r ≠ roof → r.height < roof.height)
    (clear : ∀ m ∈ roof.marks, ¬(left < m.1 ∧ m.1 < right))
    (leftMany : 2 ≤ ((slice (drawWord x h) 0 left).filter fun r => r.right = left).length)
    (rightMany : 2 ≤ ((slice (drawWord x h) 0 right).filter fun r => r.right = right).length)
    (oldParity : (retainedPositions (fun g => rightBlock x left g && !rightBlock x right g)).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2))
    (smaller : ∀ v, drawingSize v + 10 ≤ drawingSize w → CompatibleDrawingOrders v)
    (first : Bool) : Nonempty (MiddleWallOrder x h left right first) := by
  classical
  let runs := drawWord x h
  have sepL := firstSep.isSeparator order injective
  have sepR := secondSep.isSeparator order injective
  obtain ⟨bound, capTop, bound', prep⟩ := exists_prepared_middle_cap_of_paired_separators
    checked sepL sepR apart bounded freshLeft freshRight rightNoLeft leftNoRight rightNoRight
    room margin roofMem span highest clear leftMany rightMany
  let capped := capLeftSlice runs right top
  let reflected := capped.map (Run.reindex (bound - ·) id)
  let cut := bound - left
  let raw := capLeftSlice reflected cut capTop
  let v := word (orientRight raw bound')
  obtain ⟨xs, hs, ord, newInjective, stations, draw⟩ := exists_indexed_drawing_of_check prep.checked
  have boundRight : right < bound := by have wide := prep.wide; omega
  have leftBound := apart.le.trans boundRight.le
  have newParity := middle_cap_retained_alternate checked sepL sepR apart bounded prep.firstPath prep.firstValid
    room leftBound prep.firstWithin prep.capTop_ge prep.firstBound freshRight rightNoLeft ord
    prep.reflected.fresh prep.reflected.noLeft prep.reflected.sliceValid.ordered draw
  obtain ⟨e, traversal, shift, _, matching⟩ := exists_middle_cap_geometricMatch order injective checked
    firstSep secondSep apart bounded prep.firstValid boundRight prep.firstWithin prep.capTop_ge prep.firstBound
    ord oldParity newParity draw prep.secondWithin
  let cols := middleColumns x left right
  let kept : Finset (Gap v) := Finset.univ.filter (fun g => hs (gapRun v g) ≤ top)
  let image (p : Gap w) : Gap v := if hp : p ∈ cols then (e ⟨p, mem_middleColumns.mp hp⟩).val else 0
  let datum (p : Gap v) := normalizeDatum raw bound' (gapDatum xs hs p)
  let coord (level : Nat) := middleCapCoordinate left right top bound capTop level
  let flip := (raw.head?.map Run.forward).getD false
  let first' := first ^^ decide (shift % 2 = 1) ^^ flip
  have atImage (p : Gap w) (hp : p ∈ cols) : image p = (e ⟨p, mem_middleColumns.mp hp⟩).val :=
    dite_eq_left hp
  have inKept (p : Gap w) (hp : p ∈ cols) : image p ∈ kept := by
    rw [atImage p hp]
    simpa [kept] using (of_decide_eq_true (e ⟨p, mem_middleColumns.mp hp⟩).property)
  have surj {q : Gap v} (hq : q ∈ kept) : ∃ p ∈ cols, image p = q := by
    have low : hs (gapRun v q) ≤ top := by simpa [kept] using hq
    obtain ⟨p, same⟩ := e.surjective ⟨q, decide_eq_true low⟩
    have pm := mem_middleColumns.mpr p.property
    exact ⟨p.val, pm, (atImage p.val pm).trans (congrArg Subtype.val same)⟩
  have compare (p q : Gap w) (pm : p ∈ cols) (qm : q ∈ cols) :
      image p < image q ↔ p < q := by rw [atImage p pm, atImage q qm]; exact traversal _ _
  have imageInj : Set.InjOn image (cols : Set (Gap w)) := by
    intro p pm q qm eq
    rcases lt_trichotomy p q with lt | same | lt
    · exact (((compare p q pm qm).mpr lt).ne eq).elim
    · exact same
    · exact (((compare q p qm pm).mpr lt).ne eq.symm).elim
  have maps (p : Gap w) (pm : p ∈ cols) :
      (p.val + shift) % 2 = (image p).val % 2 ∧
      hs (gapRun v (image p)) = h (gapRun w p) ∧
      datum (image p) = (h (gapRun w p), coord (h (gapRun w p)) (x p.castSucc),
        coord (h (gapRun w p)) (x p.succ)) ∧
      goingRight w p.val = (goingRight v (image p).val ^^ flip) := by
    rw [atImage p pm]
    obtain ⟨parity, height, geom, heading, _⟩ := matching ⟨p, mem_middleColumns.mp pm⟩
    exact ⟨parity, height, geom, heading⟩
  have phase (p : Gap w) (pm : p ∈ cols) :
      tunnelPhase first w.get p = tunnelPhase first' v.get (image p) := by
    have parity := (maps p pm).1
    have direction := (maps p pm).2.2.2
    have even : decide (p.val % 2 = 0) =
        (decide ((image p).val % 2 = 0) ^^ decide (shift % 2 = 1)) := by
      by_cases a : p.val % 2 = 0 <;> by_cases b : (image p).val % 2 = 0 <;>
        by_cases t : shift % 2 = 1 <;> simp [a,b,t] <;> omega
    calc
      _ = (first ^^ (decide (p.val % 2 = 0) ^^ goingRight w p.val)) :=
        tunnelPhase_eq_ray_direction first w p
      _ = (first' ^^ (decide ((image p).val % 2 = 0) ^^ goingRight v (image p).val)) := by
        rw [even, direction]
        dsimp only [first']
        generalize decide ((image p).val % 2 = 0) = a
        generalize decide (shift % 2 = 1) = b
        generalize goingRight v (image p).val = c
        generalize flip = d
        cases first <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl
      _ = _ := (tunnelPhase_eq_ray_direction first' v (image p)).symm
  have sameSide {line : Nat} {j : Fin w.length} (separator : DiagramSeparator x line)
      (fresh : line ∉ stationAbscissas runs) (same : rightBlock x line j.castSucc = rightBlock x line j.succ) :
      x (markerPoint j) ≠ line := by
    intro atLine
    have notStation : ¬ IsStation w (markerPoint j) := by
      intro station
      apply fresh
      rw [drawWord_stations]
      exact List.mem_map.mpr ⟨markerPoint j, mem_stationIndices_iff.mpr station, atLine⟩
    obtain ⟨k, atK, ray⟩ := RayParity.exists_ray_of_not_station notStation
    obtain rfl := markerPoint_injective atK
    exact (separator.joinsBlocks_iff.mpr ⟨ray, atLine⟩) same
  have partBounds (p : Gap w) (pm : p ∈ cols) :
      left ≤ x (gapLeft w p) ∧ x (gapRight w p) ≤ right := by
    have bits := Bool.and_eq_true_iff.mp (mem_middleColumns.mp pm)
    have out : rightBlock x right p = false := by simpa using bits.2
    exact ⟨of_decide_eq_true bits.1, (secondSep.separated p).resolve_right (of_decide_eq_false out)⟩
  have insideWindow (j : Fin w.length) (stay : RetainedCut cols j) :
      left < x (markerPoint j) ∧ x (markerPoint j) < right := by
    have ⟨before, after⟩ := partBounds j.castSucc stay.1
    have between : left ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ right := by
      rcases marker_at_end_of_incident_gap (x := x) (show GapIncident j.castSucc j from Or.inl rfl) with atLo | atHi
      · exact ⟨atLo ▸ before, atLo ▸ (order.gaps j.castSucc).le.trans after⟩
      · exact ⟨atHi ▸ before.trans (order.gaps j.castSucc).le, atHi ▸ after⟩
    have a := Bool.and_eq_true_iff.mp (mem_middleColumns.mp stay.1)
    have b := Bool.and_eq_true_iff.mp (mem_middleColumns.mp stay.2)
    have notLeft := sameSide firstSep freshLeft (a.1.trans b.1.symm)
    have aRight : rightBlock x right j.castSucc = false := by simpa using a.2
    have bRight : rightBlock x right j.succ = false := by simpa using b.2
    have notRight := sameSide secondSep freshRight (aRight.trans bRight.symm)
    omega
  have retained (j : Fin w.length) (stay : RetainedCut cols j) :
      ∃ k : Fin v.length, image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧ w.get j = v.get k ∧
        (j.val + shift) % 2 = k.val % 2 ∧ tunnelPhase first w.get j.castSucc = tunnelPhase first' v.get k.castSucc := by
    have increasing := (compare j.castSucc j.succ stay.1 stay.2).mpr Fin.castSucc_lt_succ
    let k : Fin v.length := ⟨(image j.castSucc).val, by
      have hi := (image j.succ).isLt
      change (image j.castSucc).val < (image j.succ).val at increasing
      omega⟩
    have leftEq : image j.castSucc = k.castSucc := Fin.ext rfl
    have ⟨l, r⟩ := insideWindow j stay
    have atK : (datum k.castSucc).2.2 = bound - x (markerPoint j) := by
      rw [← leftEq, (maps j.castSucc stay.1).2.2.1]
      change coord (h (gapRun w j.castSucc)) (x (markerPoint j)) = _
      simp [coord, middleCapCoordinate, l.ne.symm, r.ne]
    have neighbor := middle_cap_interior_next_is_low apart room bounded prep.firstValid boundRight.le prep.firstWithin
      prep.firstBound prep.wide ord prep.reflected.margin draw prep.secondWithin k
      (by change bound - right < (datum k.castSucc).2.2; rw [atK]; omega)
      (by change (datum k.castSucc).2.2 < cut; rw [atK]; dsimp [cut]; omega)
    have rightEq : image j.succ = k.succ := by
      by_contra ne
      have later : k.succ < image j.succ := by
        have neq := fun eq => ne (Fin.ext eq)
        change (image j.castSucc).val < (image j.succ).val at increasing
        change k.val + 1 < (image j.succ).val
        change (image j.succ).val ≠ k.val + 1 at neq
        dsimp [k] at neq ⊢
        omega
      obtain ⟨p, pm, ep⟩ := surj (q := k.succ) (by simpa [kept] using neighbor)
      have a : j.castSucc < p := (compare j.castSucc p stay.1 pm).mp
        (by rw [leftEq, ep]; exact Fin.castSucc_lt_succ)
      have b : p < j.succ := (compare p j.succ pm stay.2).mp (ep.symm ▸ later)
      change j.val < p.val at a
      change p.val < j.val + 1 at b
      omega
    have aHeight := (maps j.castSucc stay.1).2.1
    have bHeight := (maps j.succ stay.2).2.1
    rw [leftEq] at aHeight
    rw [rightEq] at bHeight
    have letters := middle_cap_matched_letter order injective checked prep.firstValid prep.firstWithin ord
      draw prep.secondWithin j k (r.le.trans boundRight.le) aHeight bHeight atK
    have page := (maps j.castSucc stay.1).1
    have phaseEq := phase j.castSucc stay.1
    rw [leftEq] at page phaseEq
    exact ⟨k, leftEq, rightEq, letters, page, phaseEq⟩
  have cutOf (j : Fin w.length) (leaves : ¬ RetainedCut cols j) (p : Gap w)
      (pm : p ∈ cols) (incident : p = j.castSucc ∨ p = j.succ) :
      x (markerPoint j) = left ∨ x (markerPoint j) = right := by
    by_contra noCut
    have leftEq : rightBlock x left j.castSucc = rightBlock x left j.succ := by
      by_contra crosses
      exact noCut (Or.inl (firstSep.joinsBlocks_iff.mp crosses).2)
    have rightEq : rightBlock x right j.castSucc = rightBlock x right j.succ := by
      by_contra crosses
      exact noCut (Or.inr (secondSep.joinsBlocks_iff.mp crosses).2)
    have iffSide : j.castSucc ∈ cols ↔ j.succ ∈ cols := by
      change j.castSucc ∈ middleColumns x left right ↔ j.succ ∈ middleColumns x left right
      simp only [mem_middleColumns, leftEq, rightEq]
    apply leaves
    rcases incident with rfl | rfl
    · exact ⟨pm, iffSide.mp pm⟩
    · exact ⟨iffSide.mpr pm, pm⟩
  have exterior (level : Nat) (j : Fin w.length)
      (atCut : x (markerPoint j) = left ∨ x (markerPoint j) = right) :
      coord level (x (markerPoint j)) < bound - right ∨ cut < coord level (x (markerPoint j)) := by
    rcases atCut with atLeft | atRight
    · right
      rw [atLeft]
      simp [coord, middleCapCoordinate, cut]
      omega
    · left
      rw [atRight]
      simp only [coord, middleCapCoordinate, apart.ne.symm, ite_false, ite_true]
      omega
  have small := prep.saving
  rw [word_drawWord_of_order order] at small
  obtain ⟨layout, nest⟩ := smaller v small xs hs ord newInjective (fun {_ _} => stations) (draw.symm ▸ prep.checked) first'
  let restricted := PartialWallOrder.restrict layout kept
  let transferred := pullbackPartialWallOrder restricted shift image inKept imageInj retained
  have encloses (q : Gap v) (high : top < hs (gapRun v q)) (g : Gap v) (gm : g ∈ kept) :
      InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank q) := by
    have low : hs (gapRun v g) ≤ top := by simpa [kept] using gm
    apply nest g q (low.trans_lt high)
    exact middle_cap_high_overlaps_low checked sepL sepR apart room bounded prep.firstValid boundRight.le
      prep.firstWithin prep.capTop_ge prep.firstBound prep.wide ord prep.reflected.margin draw prep.secondWithin
      g q low high
  refine ⟨⟨transferred, ?_, ?_⟩⟩
  · intro p q pm qm ov lower
    have pLevel := (maps p pm).2.1
    have qLevel := (maps q qm).2.1
    have cross : GapOverlap xs (image p) (image q) := by
      rw [atImage p pm, atImage q qm]
      exact (matching ⟨p, mem_middleColumns.mp pm⟩).2.2.2.2 ⟨q, mem_middleColumns.mp qm⟩ ov
    exact nest (image p) (image q) (pLevel.symm ▸ qLevel.symm ▸ lower) cross
  · intro j leaves p pm incident a
    apply pullbackPartialWallOrder_exposed restricted shift image inKept imageInj retained
    have atCut := cutOf j leaves p pm incident
    have outside := exterior (h (gapRun w p)) j atCut
    have target := inKept p pm
    have low : hs (gapRun v (image p)) ≤ top := by simpa [kept] using target
    have ports := middle_cap_exterior_ports checked sepL sepR apart room bounded prep.firstValid boundRight.le
      prep.firstWithin prep.capTop_ge prep.firstBound margin ord (fun {_ _} => stations)
      prep.reflected.margin draw prep.secondWithin (image p) low
    have page := (maps p pm).1
    have geometry := (maps p pm).2.2.1
    rcases incident with rfl | rfl
    · have beyond : (datum (image j.castSucc)).2.2 < bound - right ∨ cut < (datum (image j.castSucc)).2.2 := by
        rw [geometry]
        exact outside
      obtain ⟨k, eq, high⟩ := ports.2 beyond
      have absent : k.succ ∉ kept := by simpa [kept] using high.not_ge
      have touch : IncidentCut kept k.succ k := Or.inr ⟨rfl, eq ▸ target⟩
      have free := PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent touch (encloses _ high) a
      rw [eq] at page ⊢
      change (j.val + shift) % 2 = k.val % 2 at page
      rw [page]
      simpa [portColumn, (Fin.ne_of_lt (Fin.castSucc_lt_succ : k.castSucc < k.succ))] using free
    · have beyond : (datum (image j.succ)).2.1 < bound - right ∨ cut < (datum (image j.succ)).2.1 := by
        rw [geometry]
        exact outside
      obtain ⟨k, eq, high⟩ := ports.1 beyond
      have absent : k.castSucc ∉ kept := by simpa [kept] using high.not_ge
      have touch : IncidentCut kept k.castSucc k := Or.inl ⟨rfl, eq ▸ target⟩
      have free := PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent touch (encloses _ high) a
      rw [eq] at page ⊢
      have same : (j.val + shift) % 2 = k.val % 2 := by
        change (j.val + 1 + shift) % 2 = (k.val + 1) % 2 at page
        omega
      rw [same]
      simpa [portColumn] using free

end MapFolding.RayDiagram
