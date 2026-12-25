import MapFolding.TerminalRayCeilingUnitParity

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- The proper lower phases determine the visible phase of an
uncovered ceiling. -/
theorem visibleGapsHaveSpanPhase_of_uncovered
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (uncovered : ¬ GapCovered x height g)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have parity child inside := (phase child inside).spanSidesOpposite checked
  apply visibleGapsHaveSpanPhase_of_edge_anchors checked
  · rcases uncovered_span_edge checked uncovered parity true with aligned | ⟨child,inside,⟨_,lo,hi⟩,atEdge⟩
    · exact Or.inl aligned
    · exact Or.inr ⟨child,inside,⟨lo,hi⟩,phase child inside,atEdge⟩
  · rcases uncovered_span_edge checked uncovered parity false with aligned | ⟨child,inside,⟨_,lo,hi⟩,atEdge⟩
    · exact Or.inl aligned
    · exact Or.inr ⟨child,inside,⟨lo,hi⟩,phase child inside,atEdge⟩

/-- A covered ceiling with contacts can be aligned with its two end
children at the first and last contacts. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_contacts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g) (positive : 0 < m)
    (phase : ∀ i, (chain.component i).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let roof := gapSegment order injective g
  let left := (chain.component 0).val
  let right := (chain.component (Fin.last m)).val
  obtain ⟨lo,hi⟩ := chain.span_eq_child_ends checked covered
  have roofBounds := span_bounds (Within.refl roof)
  let first : Fin m := ⟨0,positive⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have idx : last.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
  have left_contact : left.val.spanRight = x (markerPoint (chain.ray first).val) := chain.leftEnd first
  have right_contact : right.val.spanLeft = x (markerPoint (chain.ray last).val) := by
    change (chain.component (Fin.last m)).val.val.spanLeft = _
    rw [← idx]
    exact chain.rightStart last
  have leftInside : roof.left < left.val.spanRight ∧ left.val.spanRight < roof.right := by
    rw [left_contact]
    exact (chain.ray first).property.2.1
  have rightInside : roof.left < right.val.spanLeft ∧ right.val.spanLeft < roof.right := by
    rw [right_contact]
    exact (chain.ray last).property.2.1
  have atLeft : left.val.spanLeft ≤ roof.left := lo.symm.trans_le roofBounds.1
  have atRight : roof.right ≤ right.val.spanRight := roofBounds.2.trans_eq hi
  apply visibleGapsHaveSpanPhase_of_edge_anchors checked
  · exact Or.inr ⟨left,covered_child_within_ceiling chain checked 0,⟨atLeft,leftInside.1⟩,phase 0,
      child_side_phase_at_boundary checked left false ⟨atLeft,leftInside.1,leftInside.2.le⟩ ((phase 0).spanSidesOpposite checked)⟩
  · exact Or.inr ⟨right,covered_child_within_ceiling chain checked (Fin.last m),⟨rightInside.2,atRight⟩,
      phase (Fin.last m),
      child_side_phase_at_boundary checked right true ⟨rightInside.1.le,rightInside.2,atRight⟩ ((phase (Fin.last m)).spanSidesOpposite checked)⟩

/-- Only a covered lower gap with one child, internal rays and no
anchored edge still requires a phase proof. -/
def RemainingLowerVisiblePhases (word : List Junction) : Prop :=
  ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height),
    check (drawWord x height) = true → ∀ g : Gap word,
      ¬ (gapSegment order injective g).IsTop →
      (raysWithin order injective (gapSegment order injective g)).Nonempty →
      GapCovered x height g → CoveredCeilingChain order injective g 0 →
      (∀ b, ¬ GapEdgeHasAnchor order injective g b) →
      (∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) →
      (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective

/-- Induction over component height reduces visible phases to the
lower ceilings without sufficient edge anchors. -/
theorem visibleGapsHaveSpanPhase_of_remaining_lower
    {word : List Junction} (remaining : RemainingLowerVisiblePhases word)
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (g : Gap word) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  classical
  let seg := gapSegment order injective
  induction g using (measure (fun p : Gap word => (seg p).height)).wf.induction with
  | h g ih =>
    have phase (child : LowerComponent (seg g)) (_ : child.val.ofBelowHeight.Within (seg g)) :
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective := by
      obtain ⟨p, read⟩ := (gapSegment_bijective order injective).2 child.val.ofBelowHeight
      have low : (seg p).height < (seg g).height := by
        rw [show seg p = _ from read]
        exact (mem_belowHeight.mp child.val.runMem).2
      exact read ▸ ih p low
    by_cases withRays : (raysWithin order injective (seg g)).Nonempty
    swap
    · exact visibleGapsHaveSpanPhase_of_no_internal_rays order injective checked _
        (Finset.not_nonempty_iff_eq_empty.mp withRays)
    by_cases top : (seg g).IsTop
    · exact visibleGapsHaveSpanPhase_of_top checked top phase
    by_cases covered : GapCovered x height g
    swap
    · exact visibleGapsHaveSpanPhase_of_uncovered checked covered phase
    have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
      drawWord_stations_separate_of_check order checked
    obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have childPhase t := phase _ (covered_child_within_ceiling chain checked t)
    by_cases contacts : 0 < m
    · exact chain.visibleGapsHaveSpanPhase_of_contacts checked covered contacts childPhase
    by_cases hasAnchor : ∃ b, GapEdgeHasAnchor order injective g b
    · obtain ⟨b,anchor⟩ := hasAnchor
      exact chain.visibleGapsHaveSpanPhase_of_one_edge checked covered childPhase
        (anchor.spanEdgeAnchor checked phase)
    have zero : m = 0 := by omega
    exact remaining x height order injective checked g top withRays covered (zero ▸ chain)
      (fun b anchor => hasAnchor ⟨b,anchor⟩) phase

theorem checkedSpanSides_of_remaining_lower_visible_phases {word : List Junction}
    (remaining : RemainingLowerVisiblePhases word) : CheckedSpanSides word := by
  intro x height order injective checked g _
  exact (visibleGapsHaveSpanPhase_of_remaining_lower remaining order injective checked g).spanSidesOpposite checked

/-- Ray-ended words with no immediate east-west valley have opposite
span sides at every maximal gap. -/
theorem checkedSpanSides_of_ray_endpoints_no_east_west
    {word : List Junction} (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word) :
    CheckedSpanSides word := by
  apply checkedSpanSides_of_remaining_lower_visible_phases
  intro x height order injective checked g _ _ _ _ absent _
  obtain ⟨b, anchor⟩ := exists_gap_edge_anchor_of_no_east_west (order := order) (injective := injective)
    checked g head tail noEW
  exact (absent b anchor).elim

theorem checkedSpanSides_of_uncovered_lower_visible_phases
    {word : List Junction} (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word)
    (_remaining : ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height),
      check (drawWord x height) = true → ∀ g : Gap word,
        ¬ (gapSegment order injective g).IsTop → ¬ GapCovered x height g →
        (raysWithin order injective (gapSegment order injective g)).Nonempty →
        ¬ (∀ b, GapEdgeHasAnchor order injective g b) →
        (∀ child : LowerComponent (gapSegment order injective g),
          child.val.ofBelowHeight.Within (gapSegment order injective g) →
            child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) →
        (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective) :
    CheckedSpanSides word :=
  checkedSpanSides_of_ray_endpoints_no_east_west head tail noEW

set_option maxHeartbeats 1000000 in
/-- A known span parity can supply the phase at a missing edge
when the other edge is anchored. -/
theorem visibleGapsHaveSpanPhase_of_span_and_one_anchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word} {b : Bool}
    (anchor : SpanEdgeAnchor order injective g b)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  let roof := seg g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  obtain ⟨edge,_,atLeft⟩ := roof.spanLeft_attained
  obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 edge
  have atRoofLeft : x (gapLeft word p) = roof.spanLeft := atLeft
  obtain ⟨r,atRoofRight⟩ := span_right_word_point order injective roof
  have outerDiff := span (gapLeft word p) r atRoofLeft atRoofRight
  have rightPhase : (r.val + 1) % 2 = rightEndParity word g := by
    rcases anchor with aligned | ⟨child,inside,reaches,childPhase,atSpan⟩
    · cases b
      · have same := RayStationStack.coincident_point_parity order injective stations checked
          (atRoofRight.trans aligned)
        cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega
      · have same := RayStationStack.coincident_point_parity order injective stations checked
          (atRoofLeft.trans aligned)
        have point : (gapLeft word g).val % 2 = rightEndParity word g := by
          cases dir : goingRight word g.val <;> simp [gapLeft, rightEndParity, dir]
        have color := same.trans point
        omega
    · cases b
      · exact atSpan r (atRoofRight.trans ((span_edges_of_reaching_child checked child inside).2 reaches))
      · obtain ⟨q,right⟩ := span_right_word_point order injective child.val.ofBelowHeight
        have aligned := (span_edges_of_reaching_child checked child inside).1 reaches
        have atChild := atRoofLeft.trans (aligned.trans (spans_ofBelowHeight _).1.symm)
        have diff := childPhase.spanSidesOpposite checked (gapLeft word p) q atChild right
        have across := atSpan q (right.trans (spans_ofBelowHeight _).2)
        omega
  have leftPhase : (gapLeft word p).val % 2 = rightEndParity word g := by omega
  have inside (child : LowerComponent roof) {q : Segment (drawWord x height)}
      (own : q.Within child.val.ofBelowHeight) (within : q.Within roof) :
      child.val.ofBelowHeight.Within roof := by
    rcases own.containers_chain within with yes | above
    · exact yes
    · exact ((mem_belowHeight.mp child.val.runMem).2.not_ge above.height_le).elim
  have left : SpanEdgeAnchor order injective g true := by
    by_cases aligned : roof.spanLeft = roof.left
    · exact Or.inl aligned
    have low : roof.spanLeft < roof.left :=
      lt_of_le_of_ne (span_bounds (Within.refl roof)).1 aligned
    obtain ⟨q,within,atLeft⟩ := roof.spanLeft_attained
    have ne : q ≠ roof := fun eq => aligned (eq ▸ atLeft.symm)
    obtain ⟨child,own,meet⟩ := Segment.exists_lower_component_of_within checked within ne
    have bounds := span_bounds own
    have reaches : child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight :=
      ⟨((spans_ofBelowHeight _).1.symm.trans_le bounds.1).trans (atLeft.trans_le low.le),meet.2⟩
    have contained := inside child own within
    have childPhase := phase child contained
    refine Or.inr ⟨child,contained,reaches,childPhase,?_⟩
    intro s right
    have edge := (span_edges_of_reaching_child checked child contained).1 reaches
    have diff := childPhase.spanSidesOpposite checked (gapLeft word p) s
      (atRoofLeft.trans (edge.trans (spans_ofBelowHeight _).1.symm))
      (right.trans (spans_ofBelowHeight _).2.symm)
    omega
  have right : SpanEdgeAnchor order injective g false := by
    by_cases aligned : roof.spanRight = roof.right
    · exact Or.inl aligned
    have high : roof.right < roof.spanRight :=
      lt_of_le_of_ne (span_bounds (Within.refl roof)).2 (fun eq => aligned eq.symm)
    obtain ⟨q,within,atRight⟩ := roof.spanRight_attained
    have ne : q ≠ roof := fun eq => aligned (eq ▸ atRight.symm)
    obtain ⟨child,own,meet⟩ := Segment.exists_lower_component_of_within checked within ne
    have bounds := span_bounds own
    have reaches : child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight :=
      ⟨meet.1, (high.le.trans_eq atRight.symm).trans (bounds.2.trans_eq (spans_ofBelowHeight _).2)⟩
    have contained := inside child own within
    refine Or.inr ⟨child,contained,reaches,phase child contained,?_⟩
    intro s edge
    have atRoof := (span_edges_of_reaching_child checked child contained).2 reaches
    have same := RayStationStack.coincident_point_parity order injective stations checked
      (edge.trans (atRoof.symm.trans atRoofRight.symm))
    omega
  exact visibleGapsHaveSpanPhase_of_edge_anchors checked left right

open scoped BigOperators in
/-- A covered ceiling with known span parity determines any one missing
child parity, including an end child. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spanSidesOpposite_of_other_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    (t : Fin (m + 1))
    (others : ∀ u, u ≠ t → (chain.component u).val.val.ofBelowHeight.SpanSidesOpposite) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  classical
  let child (k : Fin (m + 1)) := (chain.component k).val.val.ofBelowHeight
  obtain ⟨edge,_,atLeft⟩ := (child 0).spanLeft_attained
  obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 edge
  let right (i : Fin (m + 1)) := (span_right_word_point order injective (child i)).choose
  have right_at (i : Fin (m + 1)) : x (right i) = (child i).spanRight :=
    (span_right_word_point order injective (child i)).choose_spec
  let point : Fin (m + 2) → WordPoint word := Fin.cases (gapLeft word p) right
  have atRight (i : Fin (m + 1)) : x (point i.succ) = (child i).spanRight := right_at i
  have left_at (i : Fin (m + 1)) : x (point i.castSucc) = (child i).spanLeft := by
    induction i using Fin.cases with
    | zero => exact atLeft
    | succ k =>
      have next : k.succ.castSucc = k.castSucc.succ := Fin.ext rfl
      rw [next,atRight]
      exact ((spans_ofBelowHeight _).2.trans (chain.leftEnd k)).trans
        ((spans_ofBelowHeight _).1.trans (chain.rightStart k)).symm
  let bit (i : Fin (m + 2)) : ZMod 2 := (point i).val
  have one_of_different {a b : WordPoint word} (ne : a.val % 2 ≠ b.val % 2) :
      (b.val : ZMod 2) - (a.val : ZMod 2) = 1 := by
    have diff : (b.val : ZMod 2) - (a.val : ZMod 2) ≠ 0 := by
      intro zero
      exact ne.symm ((ZMod.natCast_eq_natCast_iff' _ _ 2).mp (sub_eq_zero.mp zero))
    generalize ((b.val : ZMod 2) - (a.val : ZMod 2)) = c at diff ⊢
    fin_cases c
    · exact (diff rfl).elim
    · rfl
  obtain ⟨left,rightEnd⟩ := chain.span_eq_child_ends checked covered
  have whole : bit (Fin.last (m + 1)) - bit 0 = 1 := by
    have l := (left_at 0).trans ((spans_ofBelowHeight _).1.trans left.symm)
    have r := (atRight (Fin.last m)).trans ((spans_ofBelowHeight _).2.trans rightEnd.symm)
    exact one_of_different (span _ _ l r)
  let δ (i : Fin (m + 1)) := bit i.succ - bit i.castSucc
  have known (i : Fin (m + 1)) (ne : i ≠ t) : δ i = 1 :=
    one_of_different (others _ ne _ _ (left_at i) (atRight i))
  have rest : ∑ i ∈ Finset.univ.erase t, δ i = 0 := by
    rw [Finset.sum_congr rfl (fun i hi => known i (Finset.ne_of_mem_erase hi)),Finset.sum_const, nsmul_eq_mul]
    simpa using (Nat.even_iff.mpr (chain.even_contacts checked covered)).natCast_zmod_two
  have sum : ∑ i, δ i = 1 := (sum_point_differences bit).trans whole
  have unknown := Finset.sum_erase_add (s := Finset.univ) (f := δ) (Finset.mem_univ t)
  rw [rest,sum,zero_add] at unknown
  intro l r hl hr same
  have stations : ∀ {a b}, IsStation word a → x a = x b → a = b :=
    drawWord_stations_separate_of_check order checked
  have leftParity := RayStationStack.coincident_point_parity order injective stations checked
    (hl.trans (left_at t).symm)
  have rightParity := RayStationStack.coincident_point_parity order injective stations checked
    (hr.trans (atRight t).symm)
  have equal : bit t.succ = bit t.castSucc := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
    omega
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (unknown.symm.trans (sub_eq_zero.mpr equal))

/-- A missing interior child is a special case of reconstructing a
child's parity from its siblings and a covered ceiling. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spanSidesOpposite_of_one_missing_child
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (span : (gapSegment order injective g).SpanSidesOpposite)
    {t : Fin (m + 1)} (_after : 0 < t.val) (_before : t.val < m)
    (others : ∀ u, u ≠ t → (chain.component u).val.val.ofBelowHeight.SpanSidesOpposite) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite :=
  chain.spanSidesOpposite_of_other_children checked covered span t others

end MapFolding.ComponentAssembly
