import MapFolding.CoveredCeilingBlock
import MapFolding.DiagramSlice
import MapFolding.RayExtension
import MapFolding.ValleyArrangement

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

/-- A highest, unmarked, rightward final run can be marked at an
aligned ray. Its prefix must balance and its free end must be beyond
every lower run. -/
theorem check_mark_highest_final_at_separator {past : List Run} {r : Run}
    (checked : check (past ++ [r]) = true) (highest : ∀ s ∈ past, s.height < r.height)
    (unmarked : r.marks = []) {line : Nat} {color : Ray}
    (between : r.start < line ∧ line < r.finish)
    (extreme : ∀ s ∈ past, s.right < r.finish)
    (fresh : line ∉ stationAbscissas (past ++ [r]))
    (aligned : ∀ s ∈ past, s.covers line = true → (line, color) ∈ s.marks)
    (balanced : visibleBalance past r r.start line = 0) :
    let marked := {r with marks := [(line, color)]}
    check (past ++ [marked]) = true ∧ IsSeparator (past ++ [marked]) line ∧
      word (past ++ [marked]) = word (past ++ [r]) ++
        [if color = .north then Junction.north else .south] := by
  let marked := {r with marks := [(line, color)]}
  change check (past ++ [marked]) = true ∧ IsSeparator (past ++ [marked]) line ∧ _
  have heading : r.forward = true := decide_eq_true (between.1.trans between.2)
  have markedHeading : marked.forward = r.forward := rfl
  have ord : marked.wellOrdered = true := by
    simp [marked, Run.wellOrdered, Run.points, Run.forward, between.1, between.2,
      between.1.trans between.2]
  have segments : marked.segments = [(r.start, line), (line, r.finish)] := by
    have forwardMark := markedHeading.trans heading
    unfold Run.segments
    rw [ite_eq_left forwardMark]
    rfl
  have cover : marked.covers = r.covers := rfl
  have against : ChecksAgainst marked past := by
    refine ⟨ord, ?_, ?_⟩
    · intro p atP s sm passes
      obtain rfl : p = (line, color) := List.mem_singleton.mp atP
      exact aligned s sm passes
    · intro a b gap hit
      rw [segments] at gap
      rcases List.mem_cons.mp gap with first | last
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
        unfold visibleBalance at balanced ⊢
        simpa only [visible, cover] using balanced
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
        obtain ⟨s, sm, _, _, atRight⟩ := (constrained_iff ..).mp hit (r.finish - 1) (by omega) (by omega)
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
    · exact heading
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
      rw [segments] at gap
      rcases List.mem_cons.mp gap with eq | eq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact (lt_irrefl _ inner.2)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp eq)
        exact (lt_irrefl _ inner.1)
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
  classical
  let line := x (markerPoint j)
  let roof := gapSegment order injective g
  let finish := max last.finish ((past.map Run.right).toFinset.sup id) + 1
  let extended := last.withFinish finish
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans point.1)
  have lastWide : last.start < last.finish := of_decide_eq_true forward
  have extreme (s : Run) (sm : s ∈ past) : s.right < finish := by
    have member : s.right ∈ (past.map Run.right).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, sm, rfl⟩)
    have le : s.right ≤ (past.map Run.right).toFinset.sup id := Finset.le_sup (f := id) member
    dsimp [finish]
    omega
  have outward : last.finish ≤ finish := by dsimp [finish]; omega
  have sz : roof.left = last.start ∧ roof.right = last.finish := by
    have oldSeg := roof.segmentMem
    change (roof.left, roof.right) ∈ roof.run.segments at oldSeg
    rw [show roof.run = last from atFinal] at oldSeg
    have read : last.segments = [(last.start, last.finish)] := by
      simp [Run.segments, forward, Run.points, unmarked]
    exact Prod.mk.inj (List.mem_singleton.mp (read ▸ oldSeg))
  have inside : last.start < line ∧ line < last.finish := by
    have inside : roof.left < line ∧ line < roof.right := point.2.1
    rwa [sz.1, sz.2] at inside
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
    (fun s sm => (highest s sm).le) (by simpa only [forward, ↓reduceIte] using outward)
    (fun s sm => by simpa only [forward, ↓reduceIte] using extreme s sm) balance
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
    exact ⟨oldFresh.1, oldFresh.2.1, (inside.2.trans_le outward).ne⟩
  have aligned (s : Run) (sm : s ∈ past) (sees : s.covers line = true) : (line, color) ∈ s.marks := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    have low : s.height < h (gapRun w g) := by
      rw [← gapSegment_height order injective g, atFinal]
      exact highest s sm
    exact matching_below_visible_contact order injective checked point read mem low sees
  have before : visibleBalance past last last.start line = 0 := by
    have eq : belowHeight (drawWord x h) last.height = past := by
      rw [drawn]
      simp [belowHeight, List.filter_append, List.filter_eq_self.mpr (fun s sm => decide_eq_true (highest s sm))]
    have zero : visibleBalance (drawWord x h) roof.run roof.left line = 0 := by
      apply visibleBalance_eq_zero_of_no_visible_marks
      intro low mem mark present left right
      apply Bool.eq_false_iff.mpr
      intro sees
      obtain ⟨k, atMark, ray⟩ := visible_mark_gives_indexed_ray (order := order) (injective := injective)
        (g := g) mem present left (right.trans point.2.1.2) sees
      exact (firstVisible k ray).not_gt (atMark ▸ right)
    rw [← eq, visibleBalance_belowHeight le_rfl]
    simpa only [show roof.run = last from atFinal, sz.1] using zero
  have newBalance : visibleBalance past extended extended.start line = 0 := by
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
    by_cases inside : last.start < p ∧ p < line
    · have lineBefore : line < last.finish := sz.2 ▸ (show line < roof.right from point.2.1.2)
      have old := inside.2.trans lineBefore
      have coverOld : last.covers p = true := by
        simp [Run.covers, Run.left, Run.right, min_eq_left lastWide.le, max_eq_right lastWide.le, inside.1.le, old.le]
      have coverNew : extended.covers p = true := by
        simp [extended, Run.withFinish, Run.covers, Run.left, Run.right,
          min_eq_left (lastWide.le.trans outward), max_eq_right (lastWide.le.trans outward),
          inside.1.le, old.le.trans outward]

      change (decide (last.start < p) && decide (p < line) && visible past s extended p) =
        (decide (last.start < p) && decide (p < line) && visible past s last p)
      simp only [visible, coverOld, coverNew, show extended.height = last.height from rfl]
    · have blocked : (last.start < p && p < line) = false := by
        simpa [Bool.eq_false_iff, Bool.and_eq_true, decide_eq_true_eq] using inside
      simp [extended, Run.withFinish, blocked]
  obtain ⟨valid, separator, tag⟩ :=
    check_mark_highest_final_at_separator (r := extended) new highest unmarked
      ⟨inside.1, inside.2.trans_le outward⟩ extreme fresh aligned newBalance
  refine ⟨finish, color, outward, read, valid, separator, ?_⟩
  have extWord : word (past ++ [extended]) = w := by
    rw [word_extend_finish, ← drawn, word_drawWord_of_order order]
  change word (past ++ [{extended with marks := [(line, color)]}]) = _
  rw [tag, extWord]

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
