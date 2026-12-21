import MapFolding.InternalRayColumns

/-! The visible rays of a ceiling are precisely the contacts between
consecutive lower overlap components under that ceiling. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayDiagram RayDiagram.Segment RayParity ComponentAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {runs : List Run}

/-- A maximal overlap component retained strictly below the ceiling. -/
abbrev LowerComponent (ceiling : Segment runs) := TopComponent (belowHeight runs ceiling.height)

/-- The span of a lower component intersects the open ceiling gap. -/
def MeetsCeiling (ceiling : Segment runs) (root : LowerComponent ceiling) : Prop :=
  root.val.spanLeft < ceiling.right ∧ ceiling.left < root.val.spanRight

private theorem lower_component_of_gap {top s : Segment runs} (checked : check runs = true)
    (low : s.height < top.height) : ∃ A : LowerComponent top, (s.toBelowHeight low).Within A.val :=
  exists_top_belowHeight checked (s.toBelowHeight low)

/-- A run covering a ray abscissa in its interior has a gap overlapping
each of the ray's incident gaps. -/
private theorem overlaps_incident_ray_gap_of_run_cover
    (order : WordDrawingOrder x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {p : Gap word} (incident : p = j.castSucc ∨ p = j.succ) (k : Gap word)
    (cover : x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val) :
    ∃ q : Gap word, gapRun word q = gapRun word k ∧ GapOverlap x p q := by
  obtain ⟨q,qRun,lo,hi⟩ := covered_run_has_ordered_gap order.gaps k cover
  by_cases strict : InGap x (markerPoint j) q
  · have endpoint : markerPoint j = p.castSucc ∨ markerPoint j = p.succ := by
      rcases incident with rfl | rfl
      · exact Or.inr (Fin.ext rfl)
      · exact Or.inl (Fin.ext rfl)
    exact ⟨q,qRun,(gap_overlap_at_end strict (order.gaps p) endpoint).symm⟩
  have atEnd : x (gapLeft word q) = x (markerPoint j) ∨ x (gapRight word q) = x (markerPoint j) := by
    change ¬ (x (gapLeft word q) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word q)) at strict
    omega
  obtain ⟨s,endpoint,atX⟩ : ∃ s : WordPoint word, (s = q.castSucc ∨ s = q.succ) ∧
      x s = x (markerPoint j) := by
    rcases atEnd with left | right
    · exact ⟨gapLeft word q, by cases dir : goingRight word q.val <;> simp [gapLeft,dir], left⟩
    · exact ⟨gapRight word q, by cases dir : goingRight word q.val <;> simp [gapRight,dir], right⟩
  have notStation : ¬ IsStation word s := by
    intro h
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray) (stations h atX ▸ h)
  obtain ⟨l,atL,lRay⟩ := RayParity.exists_ray_of_not_station notStation
  have lCoord : x (markerPoint l) = x (markerPoint j) := (congrArg x atL).trans atX
  have qIncident : q = l.castSucc ∨ q = l.succ := by
    rcases endpoint with left | right
    · have idx : q.val = l.val + 1 := congrArg (fun a : WordPoint word => a.val) (atL.trans left).symm
      exact Or.inr (Fin.ext idx)
    · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val (atL.trans right).symm)))
  have qLevel : gapRun word q = gapRun word l.castSucc := by
    rcases qIncident with eq | eq
    · rw [eq]
    · exact eq.symm ▸ (ray_same_run l lRay).symm
  obtain ⟨lLeft,lRight⟩ := adjacent_ray_gaps l lRay
  obtain ⟨jLeft,jRight⟩ := adjacent_ray_gaps j ray
  obtain ⟨levelLeft,levelRight⟩ := adjacent_ray_runs l lRay
  have isSide : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;>
      simpa only [leftTunnelColumn,rightTunnelColumn,dir,Bool.false_eq_true,ite_false,ite_true,or_comm]
        using incident
  rcases isSide with rfl | rfl
  · refine ⟨leftTunnelColumn word l,levelLeft.trans (qLevel.symm.trans qRun),?_⟩
    have eq := (congrArg x lLeft).trans (lCoord.trans (congrArg x jLeft).symm)
    exact ⟨(order.gaps _).trans_eq eq.symm,(order.gaps _).trans_eq eq⟩
  · refine ⟨rightTunnelColumn word l,levelRight.trans (qLevel.symm.trans qRun),?_⟩
    have eq := (congrArg x lRight).trans (lCoord.trans (congrArg x jRight).symm)
    exact ⟨eq.symm.trans_lt (order.gaps _),eq.trans_lt (order.gaps _)⟩

/-- A ray at the root of a lower component is visible to its ceiling
if its abscissa lies inside that ceiling. An intermediate run would
overlap the root below the ceiling at a greater height. -/
theorem visible_to_ceiling_of_ray_at_lower_root
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {p g : Gap word} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (incident : p = j.castSucc ∨ p = j.succ) (inside : InGap x (markerPoint j) g)
    (lower : LowerComponent (gapSegment order injective g))
    (root : gapSegment order injective p = lower.val.ofBelowHeight) :
    VisibleToGap x height j g := by
  let seg := gapSegment order injective
  have rayLevel : gapRun word p = gapRun word j.castSucc := by
    rcases incident with eq | eq
    · rw [eq]
    · exact eq.symm ▸ (ray_same_run j ray).symm
  have pLow : (seg p).height < (seg g).height := by
    rw [show seg p = lower.val.ofBelowHeight from root]
    exact (mem_belowHeight.mp lower.val.runMem).2
  refine ⟨ray,inside,?_,?_⟩
  · simpa only [seg,Segment.height,gapSegment_height,rayLevel] using pLow
  · rintro ⟨k,above,below,cover⟩
    obtain ⟨q,qRun,overlap⟩ := overlaps_incident_ray_gap_of_run_cover order stations ray incident k cover
    rw [← qRun,← rayLevel] at above
    rw [← qRun] at below
    have lo : (seg p).height < (seg q).height := by simpa only [seg,Segment.height,gapSegment_height] using above
    have hi : (seg q).height < (seg g).height := by simpa only [seg,Segment.height,gapSegment_height] using below
    have over : (seg p).Within (seg q) := Within.of_overlap lo.le overlap
    have path := within_ofBelowHeight_iff.mp (show lower.val.ofBelowHeight.Within ((seg q).toBelowHeight hi).ofBelowHeight from
      by rw [ofBelowHeight_toBelowHeight,← root]; exact over)
    have same := lower.property _ path
    have level : lower.val.height = (seg q).height := congrArg Segment.height same
    exact lo.ne ((congrArg (fun s : Segment (drawWord x height) => s.height) root).trans level)


private theorem components_at_visible_ray (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {j : Fin word.length} {g : Gap word} (visible : VisibleToGap x height j g) :
    ∃ A B : LowerComponent (gapSegment order injective g),
      A.val.spanRight = x (markerPoint j) ∧ B.val.spanLeft = x (markerPoint j) ∧
        (gapSegment order injective (leftTunnelColumn word j)).Within A.val.ofBelowHeight ∧
        (gapSegment order injective (rightTunnelColumn word j)).Within B.val.ofBelowHeight := by
  let seg := gapSegment order injective
  let l := seg (leftTunnelColumn word j)
  let r := seg (rightTunnelColumn word j)
  obtain ⟨endLeft, endRight⟩ := adjacent_ray_gaps j visible.1
  obtain ⟨runLeft, runRight⟩ := adjacent_ray_runs j visible.1
  have lLow : l.height < (seg g).height := by
    change (seg (leftTunnelColumn word j)).run.height < (seg g).run.height
    simpa only [seg, gapSegment_height, runLeft] using visible.2.2.1
  have rLow : r.height < (seg g).height := by
    change (seg (rightTunnelColumn word j)).run.height < (seg g).run.height
    simpa only [seg, gapSegment_height, runRight] using visible.2.2.1
  obtain ⟨A, la⟩ := lower_component_of_gap checked lLow
  obtain ⟨B, rb⟩ := lower_component_of_gap checked rLow
  have notConnected := (visible_ceiling_joins_lower_components order injective checked visible).2.2
  have ne : A ≠ B := by
    intro same
    have p := (within_ofBelowHeight_iff.mpr (same ▸ la))
    have q := within_ofBelowHeight_iff.mpr rb
    have connected : l.ConnectedBelow ((seg g).height - 1) r := by
      have low := (mem_belowHeight.mp B.val.runMem).2
      have path := ConnectedBelow.trans p q.symm
      simpa only [ofBelowHeight_toBelowHeight] using
        path.mono (show B.val.ofBelowHeight.height ≤ (seg g).height - 1 from by
          change B.val.height < (seg g).height at low
          change B.val.height ≤ (seg g).height - 1
          omega)
    exact notConnected connected
  have laOld : l.Within A.val.ofBelowHeight := by
    simpa only [ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr la
  have rbOld : r.Within B.val.ofBelowHeight := by
    simpa only [ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr rb
  have notAB : ¬ A.val.ofBelowHeight.Within B.val.ofBelowHeight :=
    fun h => ne (Subtype.ext (A.property _ (within_ofBelowHeight_iff.mp h)))
  have notBA : ¬ B.val.ofBelowHeight.Within A.val.ofBelowHeight :=
    fun h => ne (Subtype.ext (B.property _ (within_ofBelowHeight_iff.mp h)).symm)
  have ends := spans_touch checked laOld rbOld (x (markerPoint j))
    (congrArg x endLeft) (congrArg x endRight) notAB notBA
  exact ⟨A, B, (spans_ofBelowHeight A.val).2.symm.trans ends.1,
    (spans_ofBelowHeight B.val).1.symm.trans ends.2, laOld, rbOld⟩

/-- If no lower gap passes through a ray abscissa, the incident gaps lie
in the two lower components meeting there. Aligned markers on
intermediate runs do not obstruct the meeting. -/
theorem lower_components_at_unblocked_ray (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} {g : Gap word}
    (ray : (word.get j).switchWalls = true) (pass : InGap x (markerPoint j) g)
    (noThrough : ∀ p, InGap x (markerPoint j) p → height (gapRun word g) ≤ height (gapRun word p)) :
    ∃ A B : LowerComponent (gapSegment order injective g),
      A.val.spanRight = x (markerPoint j) ∧ B.val.spanLeft = x (markerPoint j) ∧
      (gapSegment order injective (leftTunnelColumn word j)).Within A.val.ofBelowHeight ∧
      (gapSegment order injective (rightTunnelColumn word j)).Within B.val.ofBelowHeight ∧
      A.val.ofBelowHeight.Within (gapSegment order injective g) ∧
      B.val.ofBelowHeight.Within (gapSegment order injective g) := by
  let seg := gapSegment order injective
  obtain ⟨k,p,atK,visible,highest,lowest⟩ :=
    RayStationStack.exists_visible_at_ray_of_through order injective stations
      (geometryValid_of_check checked).2 ray ⟨g,pass⟩
  have atP : InGap x (markerPoint j) p := by simpa only [InGap,atK] using visible.2.1
  have equal : height (gapRun word p) = height (gapRun word g) :=
    le_antisymm (lowest g pass) (noThrough p atP)
  have pg : p = g := by
    by_contra ne
    exact DiagramCut.gap_run_ne_of_overlap order.gaps ne
      ⟨atP.1.trans pass.2,pass.1.trans atP.2⟩ (injective equal)
  subst p
  obtain ⟨A,B,edgeA,edgeB,oldA,oldB⟩ := components_at_visible_ray order injective checked visible
  obtain ⟨underA,underB,_⟩ := visible_ceiling_joins_lower_components order injective checked visible
  have sideInside (C : LowerComponent (seg g)) {q : Gap word}
      (owned : (seg q).Within C.val.ofBelowHeight) (under : (seg q).Within (seg g)) :
      C.val.ofBelowHeight.Within (seg g) := by
    rcases owned.containers_chain under with h | h
    · exact h
    · exact ((mem_belowHeight.mp C.val.runMem).2.not_ge h.height_le).elim
  obtain ⟨jLeft,jRight⟩ := adjacent_ray_gaps j ray
  obtain ⟨kLeft,kRight⟩ := adjacent_ray_gaps k visible.1
  obtain ⟨jLowA,jLowB⟩ := adjacent_ray_runs j ray
  obtain ⟨kLowA,kLowB⟩ := adjacent_ray_runs k visible.1
  have sameLeft := congrArg x jLeft |>.trans (atK.symm.trans (congrArg x kLeft).symm)
  have sameRight := congrArg x jRight |>.trans (atK.symm.trans (congrArg x kRight).symm)
  have leLeft : (seg (leftTunnelColumn word j)).height ≤ (seg (leftTunnelColumn word k)).height := by
    simpa only [seg,Segment.height,gapSegment_height,jLowA,kLowA] using highest j ray rfl
  have leRight : (seg (rightTunnelColumn word j)).height ≤ (seg (rightTunnelColumn word k)).height := by
    simpa only [seg,Segment.height,gapSegment_height,jLowB,kLowB] using highest j ray rfl
  have left : (seg (leftTunnelColumn word j)).Within (seg (leftTunnelColumn word k)) :=
    Within.of_overlap leLeft ⟨(order.gaps _).trans_eq sameLeft,(order.gaps _).trans_eq sameLeft.symm⟩
  have right : (seg (rightTunnelColumn word j)).Within (seg (rightTunnelColumn word k)) :=
    Within.of_overlap leRight ⟨sameRight.trans_lt (order.gaps _),sameRight.symm.trans_lt (order.gaps _)⟩
  exact ⟨A,B,edgeA.trans atK,edgeB.trans atK,left.trans oldA,right.trans oldB,
    sideInside A oldA underA,sideInside B oldB underB⟩

private theorem no_lower_gap_through_boundary (checked : check runs = true)
    {top : Segment runs} (A : LowerComponent top) {s : Segment runs} (low : s.height < top.height) :
    ¬ (s.left < A.val.spanRight ∧ A.val.spanRight < s.right) := by
  intro crosses
  obtain ⟨B, sB⟩ := lower_component_of_gap checked low
  have bounds := span_bounds sB
  change B.val.spanLeft ≤ s.left ∧ s.right ≤ B.val.spanRight at bounds
  by_cases same : A = B
  · rw [same] at crosses
    omega
  · have sep := below_top_spans_separated checked same
    have width := A.val.ofBelowHeight.span_nonempty checked
    rw [(spans_ofBelowHeight A.val).1, (spans_ofBelowHeight A.val).2] at width
    omega

private theorem ray_of_touching_word_gaps (order : WordDrawingOrder x height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {a b : Gap word} (touch : x (gapRight word a) = x (gapLeft word b)) :
    ∃ j : Fin word.length, x (markerPoint j) = x (gapRight word a) ∧ (word.get j).switchWalls = true := by
  by_contra! noRay
  have none : ∀ j : Fin word.length, x (markerPoint j) = x (gapRight word a) →
      (word.get j).switchWalls = false :=
    fun j eq => Bool.eq_false_iff.mpr (noRay j eq)
  have station := RayStationStack.station_of_no_ray_at none rfl
  have same := stations station touch
  have aPos : (gapRight word a).val = a.val ∨ (gapRight word a).val = a.val + 1 := by
    cases travel : goingRight word a.val <;> simp [gapRight, travel]
  have bPos : (gapLeft word b).val = b.val ∨ (gapLeft word b).val = b.val + 1 := by
    cases travel : goingRight word b.val <;> simp [gapLeft, travel]
  have aNeB : a.val ≠ b.val := fun eq => (order.gaps a).ne (Fin.ext eq ▸ touch.symm)
  have atB := congrArg Fin.val same
  let j : Fin word.length := ⟨(gapRight word a).val - 1, by
    have := a.isLt
    have := b.isLt
    omega⟩
  have point : markerPoint j = gapRight word a := by
    apply Fin.ext
    change (gapRight word a).val - 1 + 1 = (gapRight word a).val
    omega
  have opposite :
      (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc) := by
    have vals : (a.val = j.val ∧ b.val = j.val + 1) ∨
        (a.val = j.val + 1 ∧ b.val = j.val) := by dsimp [j]; omega
    exact vals.imp (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩) (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩)
  have overlap := RayStationStack.incident_gaps_overlap_of_turn order (none j (congrArg x point))
  have far : ¬ GapOverlap x a b := fun h => touch.symm.not_lt h.2
  rcases opposite with ⟨left, right⟩ | ⟨left, right⟩
  · rw [left, right] at far
    exact far overlap
  · rw [left, right] at far
    exact far overlap.symm

private theorem visible_ray_at_contact (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {g : Gap word}
    (A B : LowerComponent (gapSegment order injective g)) {t : Nat}
    (atLeft : A.val.spanRight = t) (atRight : B.val.spanLeft = t)
    (inside : x (gapLeft word g) < t ∧ t < x (gapRight word g)) :
    ∃ j, x (markerPoint j) = t ∧ VisibleToGap x height j g := by
  obtain ⟨a, _, rightA⟩ := A.val.spanRight_attained
  obtain ⟨b, _, leftB⟩ := B.val.spanLeft_attained
  obtain ⟨u, atA⟩ := (gapSegment_bijective order injective).2 a.ofBelowHeight
  obtain ⟨v, atB⟩ := (gapSegment_bijective order injective).2 b.ofBelowHeight
  have edgeA : x (gapRight word u) = t :=
    (congrArg Segment.right atA).trans (rightA.trans atLeft)
  have edgeB : x (gapLeft word v) = t :=
    (congrArg Segment.left atB).trans (leftB.trans atRight)
  obtain ⟨j, atJ, ray⟩ := ray_of_touching_word_gaps order stations (edgeA.trans edgeB.symm)
  have xJ := atJ.trans edgeA
  have through : InGap x (markerPoint j) g := by simpa only [InGap, xJ] using inside
  obtain ⟨k, h, atK, visible, _, lowest⟩ :=
    RayStationStack.exists_visible_at_ray_of_through order injective stations
      (geometryValid_of_check checked).2 ray ⟨g, through⟩
  have xK := atK.trans xJ
  have low : height (gapRun word h) ≤ height (gapRun word g) := lowest g through
  have eqHeight : height (gapRun word h) = height (gapRun word g) := by
    refine le_antisymm low (le_of_not_gt fun lower => ?_)
    have lowerGap : (gapSegment order injective h).height < (gapSegment order injective g).height := by
      change (gapSegment order injective h).run.height < (gapSegment order injective g).run.height
      simpa only [gapSegment_height] using lower
    apply no_lower_gap_through_boundary checked A lowerGap
    change x (gapLeft word h) < A.val.spanRight ∧ A.val.spanRight < x (gapRight word h)
    rw [atLeft, ← xK]
    exact visible.2.1
  have same : h = g := by
    by_contra ne
    have overlap : GapOverlap x h g :=
      ⟨visible.2.1.1.trans (atK ▸ through.2), through.1.trans (atK.symm ▸ visible.2.1.2)⟩
    exact (DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap) (injective eqHeight)
  exact ⟨k, xK, same ▸ visible⟩

/-- A position strictly inside a ceiling gap contains a visible ray
exactly when the lower overlap components touch there. -/
theorem visible_ray_iff_lower_components_touch (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {g : Gap word} {t : Nat}
    (inside : x (gapLeft word g) < t ∧ t < x (gapRight word g)) :
    (∃ j, x (markerPoint j) = t ∧ VisibleToGap x height j g) ↔
      ∃ A B : LowerComponent (gapSegment order injective g), A.val.spanRight = t ∧ B.val.spanLeft = t := by
  constructor
  · rintro ⟨j, atJ, sees⟩
    rw [← atJ]
    obtain ⟨A, B, atA, atB, _, _⟩ := components_at_visible_ray order injective checked sees
    exact ⟨A, B, atA, atB⟩
  · rintro ⟨A, B, atA, atB⟩
    exact visible_ray_at_contact order injective stations checked A B atA atB inside

private theorem unit_covered_by_adjacent_points (a b t : Nat) (xs : List Nat) (lo : a ≤ t) (hi : t < b) :
    let points := a :: (xs ++ [b])
    ∃ p ∈ points.zip points.tail, p.1 ≤ t ∧ t < p.2 := by
  induction xs generalizing a with
  | nil => exact ⟨(a, b), List.mem_cons_self, lo, hi⟩
  | cons c xs ih =>
    by_cases lt : t < c
    · exact ⟨(a,c), List.mem_cons_self, lo, lt⟩
    · obtain ⟨p, mem, bounds⟩ := ih c (le_of_not_gt lt)
      exact ⟨p, List.mem_cons_of_mem _ mem, bounds⟩

private theorem lower_segment_cover {top : Segment runs}
    (covered : constrained runs top.run top.left top.right = true) {t : Nat}
    (lo : top.left ≤ t) (hi : t < top.right) :
    ∃ s : Segment runs, s.height < top.height ∧ s.left ≤ t ∧ t < s.right := by
  obtain ⟨r, mem, low, rl, rr⟩ := (constrained_iff _ _ _ _).mp covered t lo hi
  obtain ⟨p, atPair, bounds⟩ :=
    unit_covered_by_adjacent_points r.left r.right t (r.marksLeftToRight.map Prod.fst) rl rr
  have inSegments : p ∈ r.segments := by
    change p ∈ r.pointsLeftToRight.zip r.pointsLeftToRight.tail
    rw [r.pointsLeftToRight_eq]
    exact atPair
  exact ⟨⟨r, p.1, p.2, mem, inSegments⟩, low, bounds⟩

/-- Every unit of a covered gap is covered by an indexed lower gap. -/
theorem exists_lower_gap_covering (order : WordDrawingOrder x height)
    (injective : Function.Injective height) {g : Gap word} (covered : GapCovered x height g) {t : Nat}
    (lo : x (gapLeft word g) ≤ t) (hi : t < x (gapRight word g)) :
    ∃ q : Gap word, height (gapRun word q) < height (gapRun word g) ∧
      x (gapLeft word q) ≤ t ∧ t < x (gapRight word q) := by
  obtain ⟨s, low, left, right⟩ :=
    lower_segment_cover ((gapSegment_constrained_iff order injective g).mpr covered) lo hi
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 s
  refine ⟨q, ?_, left, right⟩
  change (gapSegment order injective q).run.height <
    (gapSegment order injective g).run.height at low
  simpa only [gapSegment_height] using low

private theorem lower_component_cover (checked : check runs = true) {top : Segment runs}
    (covered : constrained runs top.run top.left top.right = true) {t : Nat}
    (lo : top.left ≤ t) (hi : t < top.right) :
    ∃ A : LowerComponent top, A.val.spanLeft ≤ t ∧ t < A.val.spanRight := by
  obtain ⟨s, low, left, right⟩ := lower_segment_cover covered lo hi
  obtain ⟨A, rel⟩ := lower_component_of_gap checked low
  have about := span_bounds rel
  exact ⟨A, about.1.trans left, right.trans_le about.2⟩

private theorem same_lower_component_at (checked : check runs = true) {top : Segment runs}
    {A B : LowerComponent top} {t : Nat}
    (a : A.val.spanLeft ≤ t ∧ t < A.val.spanRight)
    (b : B.val.spanLeft ≤ t ∧ t < B.val.spanRight) : A = B := by
  by_contra ne
  have sep := below_top_spans_separated checked ne
  omega

private theorem preceding_component (checked : check runs = true) {top : Segment runs}
    (covered : constrained runs top.run top.left top.right = true) (B : LowerComponent top)
    (start : top.left < B.val.spanLeft ∧ B.val.spanLeft < top.right) :
    ∃ A : LowerComponent top, A.val.spanRight = B.val.spanLeft := by
  obtain ⟨A, lo, hi⟩ := lower_component_cover checked covered
    (t := B.val.spanLeft - 1) (by omega) (by omega)
  have ne : A ≠ B := by intro eq; subst A; omega
  have sep := below_top_spans_separated checked ne
  have width := B.val.ofBelowHeight.span_nonempty checked
  rw [(spans_ofBelowHeight B.val).1, (spans_ofBelowHeight B.val).2] at width
  exact ⟨A, by omega⟩


private theorem lower_span_nonempty (checked : check runs = true) {top : Segment runs} (A : LowerComponent top) :
    A.val.spanLeft < A.val.spanRight := by
  have width := A.val.ofBelowHeight.span_nonempty checked
  simpa only [(spans_ofBelowHeight A.val).1, (spans_ofBelowHeight A.val).2] using width

/-- At the lower height cut, a gap that overlaps a component's open
span belongs to that component. Every point in the span is covered. -/
theorem LowerComponent.contains_iff_span_overlap (checked : check runs = true) {top s : Segment runs}
    (A : LowerComponent top) (low : s.height < top.height) :
    s.Within A.val.ofBelowHeight ↔ A.val.spanLeft < s.right ∧ s.left < A.val.spanRight := by
  have width := s.nonempty checked
  constructor
  · intro rel
    have bounds := span_bounds ((within_ofBelowHeight_iff (a := s.toBelowHeight low)).mp
      (by simpa only [ofBelowHeight_toBelowHeight] using rel))
    exact ⟨bounds.1.trans_lt width, width.trans_le bounds.2⟩
  · rintro ⟨before, after⟩
    let t := max A.val.spanLeft s.left
    have inSpan : t < A.val.spanRight := max_lt (lower_span_nonempty checked A) after
    have inGap : t < s.right := max_lt before width
    obtain ⟨b, h, lo, hi⟩ := A.val.spans_are_covered (le_max_left A.val.spanLeft s.left) inSpan
    let old := s.toBelowHeight low
    have overlap : b.Overlaps old := ⟨lo.trans_lt inGap, (le_max_right A.val.spanLeft s.left).trans_lt hi⟩
    have reaches : A.val.ConnectedBelow (max A.val.height old.height) old :=
      (h.symm.mono (le_max_left ..)).trans
        (.of_overlap (h.height_le.trans (le_max_left ..)) (le_max_right ..) overlap)
    simpa only [old, ofBelowHeight_toBelowHeight] using
      within_ofBelowHeight_iff.mpr (A.property.contains_connected reaches)

/-- A lower gap belongs to a maximal lower component exactly when the
gap lies in its span. -/
theorem LowerComponent.contains_iff_span (checked : check runs = true) {top s : Segment runs}
    (A : LowerComponent top) (low : s.height < top.height) :
    s.Within A.val.ofBelowHeight ↔ A.val.spanLeft ≤ s.left ∧ s.right ≤ A.val.spanRight := by
  constructor
  · intro rel
    have bounds := span_bounds ((within_ofBelowHeight_iff (a := s.toBelowHeight low)).mp
      (by simpa only [ofBelowHeight_toBelowHeight] using rel))
    exact bounds
  · rintro ⟨lo, hi⟩
    have width := s.nonempty checked
    exact (A.contains_iff_span_overlap checked low).mpr ⟨lo.trans_lt width, width.trans_le hi⟩

/-- The three components incident to two consecutive visible contacts,
including the four incident gaps of the ray junctions. -/
structure ConsecutiveCeilingContacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) (j k : Fin word.length) where
  left : LowerComponent (gapSegment order injective g)
  middle : LowerComponent (gapSegment order injective g)
  right : LowerComponent (gapSegment order injective g)
  leftEnd : left.val.spanRight = x (markerPoint j)
  middleStart : middle.val.spanLeft = x (markerPoint j)
  middleEnd : middle.val.spanRight = x (markerPoint k)
  rightStart : right.val.spanLeft = x (markerPoint k)
  leftPort : (gapSegment order injective (leftTunnelColumn word j)).Within left.val.ofBelowHeight
  middleLeftPort : (gapSegment order injective (rightTunnelColumn word j)).Within middle.val.ofBelowHeight
  middleRightPort : (gapSegment order injective (leftTunnelColumn word k)).Within middle.val.ofBelowHeight
  rightPort : (gapSegment order injective (rightTunnelColumn word k)).Within right.val.ofBelowHeight

/-- The interval between consecutive visible rays determines the
entire middle component below their ceiling. -/
theorem ConsecutiveCeilingContacts.middle_iff_between {order : WordDrawingOrder x height}
    {injective : Function.Injective height} {g : Gap word} {j k : Fin word.length}
    (contacts : ConsecutiveCeilingContacts order injective g j k)
    (checked : check (drawWord x height) = true) {s : Segment (drawWord x height)}
    (low : s.height < (gapSegment order injective g).height) :
    s.Within contacts.middle.val.ofBelowHeight ↔
      x (markerPoint j) ≤ s.left ∧ s.right ≤ x (markerPoint k) := by
  rw [contacts.middle.contains_iff_span checked low, contacts.middleStart, contacts.middleEnd]

/-- Consecutive visible rays of a covered ceiling share one lower
component. The span of that component is exactly the interval between
the two ray abscissas. -/
theorem exists_consecutive_ceiling_contacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word}
    (covered : GapCovered x height g) {j k : Fin word.length}
    (seesJ : VisibleToGap x height j g) (seesK : VisibleToGap x height k g)
    (before : x (markerPoint j) < x (markerPoint k))
    (adjacent : ∀ l, VisibleToGap x height l g →
      ¬ (x (markerPoint j) < x (markerPoint l) ∧ x (markerPoint l) < x (markerPoint k))) :
    Nonempty (ConsecutiveCeilingContacts order injective g j k) := by
  let top := gapSegment order injective g
  obtain ⟨A, B, atA, atB, leftJ, rightJ⟩ := components_at_visible_ray order injective checked seesJ
  obtain ⟨C, D, atC, atD, leftK, rightK⟩ := components_at_visible_ray order injective checked seesK
  have neBD : B ≠ D := fun eq => before.ne (atB.symm.trans ((congrArg (fun E => E.val.spanLeft) eq).trans atD))
  have apart := below_top_spans_separated checked neBD
  have near : B.val.spanRight ≤ x (markerPoint k) := by
    have width := lower_span_nonempty checked D
    omega
  have atEnd : B.val.spanRight = x (markerPoint k) := by
    apply le_antisymm near
    by_contra! short
    let t := B.val.spanRight
    have inside : x (gapLeft word g) < t ∧ t < x (gapRight word g) := by
      have lo := seesJ.2.1.1
      have hi := seesK.2.1.2
      have width := lower_span_nonempty checked B
      dsimp only [t]
      omega
    have cover : constrained (drawWord x height) top.run top.left top.right = true :=
      (gapSegment_constrained_iff order injective g).mpr covered
    obtain ⟨E, lo, hi⟩ := lower_component_cover checked cover (t := t) inside.1.le inside.2
    have ne : B ≠ E := by
      intro eq
      dsimp only [t] at hi
      rw [eq] at hi
      exact lt_irrefl _ hi
    have atE : E.val.spanLeft = t :=
      le_antisymm lo ((below_top_spans_separated checked ne).resolve_right (by
        have width := lower_span_nonempty checked B
        dsimp only [t] at hi
        omega))
    obtain ⟨l, atL, seesL⟩ := visible_ray_at_contact order injective stations checked B E rfl atE inside
    have width := lower_span_nonempty checked B
    exact adjacent l seesL (by omega)
  have same : B = C := by
    by_contra ne
    have apart := below_top_spans_separated checked ne
    have widthB := lower_span_nonempty checked B
    have widthC := lower_span_nonempty checked C
    omega
  exact ⟨⟨A, B, D, atA, atB, atEnd, atD, leftJ, rightJ, same.symm ▸ leftK, rightK⟩⟩

/-- A covered ceiling with any visible ray has a pair of opposite
consecutive contacts and the three lower components at those contacts. -/
theorem exists_opposite_consecutive_ceiling_contacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word} (covered : GapCovered x height g)
    (nonempty : ∃ j, VisibleToGap x height j g) :
    ∃ j k, VisibleToGap x height j g ∧ VisibleToGap x height k g ∧
      x (markerPoint j) < x (markerPoint k) ∧ word.get j ≠ word.get k ∧
      Nonempty (ConsecutiveCeilingContacts order injective g j k) := by
  have balance := ((check_iff_indexed_balance order injective).mp checked).2 g covered
  obtain ⟨j, k, seesJ, seesK, before, opposite, adjacent⟩ :=
    exists_adjacent_visible_opposite_rays order injective balance nonempty
  exact ⟨j, k, seesJ, seesK, before, opposite,
    exists_consecutive_ceiling_contacts order injective stations checked covered seesJ seesK before adjacent⟩

/-- The lower components with span intersecting the ceiling gap. -/
abbrev CeilingContact (top : Segment runs) := {A : LowerComponent top // MeetsCeiling top A}

/-- Under a covered ceiling, the visible rays index all lower
components meeting it except the leftmost one. The component indexed by
a ray begins at the abscissa of that ray. -/
noncomputable def visibleToCeilingContacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (g : Gap word) (covered : GapCovered x height g) :
    {e : Option {j : Fin word.length // VisibleToGap x height j g} ≃
        CeilingContact (gapSegment order injective g) //
      (e none).val.val.spanLeft ≤ x (gapLeft word g) ∧
        ∀ j, (e (some j)).val.val.spanLeft = x (markerPoint j.val)} := by
  classical
  let top := gapSegment order injective g
  let Marks := {j : Fin word.length // VisibleToGap x height j g}
  have topWidth : top.left < top.right := order.gaps g
  have covers : constrained (drawWord x height) top.run top.left top.right = true :=
    (gapSegment_constrained_iff order injective g).mpr covered
  have first := lower_component_cover checked covers (t := top.left) le_rfl topWidth
  let A := Classical.choose first
  have ALeft : A.val.spanLeft ≤ top.left ∧ top.left < A.val.spanRight := Classical.choose_spec first
  let leftmost : CeilingContact top := ⟨A, ALeft.1.trans_lt topWidth, ALeft.2⟩
  have rightOf (j : Marks) : ∃ B : CeilingContact top, B.val.val.spanLeft = x (markerPoint j.val) := by
    obtain ⟨_, B, _, atB, _, _⟩ := components_at_visible_ray order injective checked j.property
    have starts : top.left < x (markerPoint j.val) ∧ x (markerPoint j.val) < top.right := j.property.2.1
    exact ⟨⟨B, atB ▸ starts.2, starts.1.trans (atB ▸ lower_span_nonempty checked B)⟩, atB⟩
  let contact : Option Marks → CeilingContact top :=
    fun j => j.elim leftmost fun k => Classical.choose (rightOf k)
  have atRay (j : Marks) : (contact (some j)).val.val.spanLeft = x (markerPoint j.val) :=
    Classical.choose_spec (rightOf j)
  have beyond (j : Marks) : top.left < (contact (some j)).val.val.spanLeft := by
    rw [atRay]
    exact j.property.2.1.1
  refine ⟨Equiv.ofBijective contact ⟨?_, ?_⟩, ⟨ALeft.1, atRay⟩⟩
  · intro i j eq
    have leftEq := congrArg (fun B : CeilingContact top => B.val.val.spanLeft) eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change A.val.spanLeft = (contact (some j)).val.val.spanLeft at leftEq
        exact ((beyond j).not_ge (leftEq ▸ ALeft.1)).elim
    | some i =>
      cases j with
      | none =>
        change (contact (some i)).val.val.spanLeft = A.val.spanLeft at leftEq
        exact ((beyond i).not_ge (leftEq.symm ▸ ALeft.1)).elim
      | some j =>
        rw [atRay, atRay] at leftEq
        exact congrArg some (Subtype.ext (VisibleToGap.eq_of_same_x order injective i.property j.property leftEq))
  · intro B
    by_cases le : B.val.val.spanLeft ≤ top.left
    · exact ⟨none, Subtype.ext (same_lower_component_at checked ALeft ⟨le, B.property.2⟩)⟩
    · let t := B.val.val.spanLeft
      have start : top.left < t ∧ t < top.right := ⟨lt_of_not_ge le, B.property.1⟩
      obtain ⟨prev, atPrev⟩ := preceding_component checked covers B.val start
      obtain ⟨j, atJ, visible⟩ := visible_ray_at_contact order injective stations checked prev B.val atPrev rfl start
      let mark : Marks := ⟨j, visible⟩
      have same : (contact (some mark)).val.val.spanLeft = t := (atRay mark).trans atJ
      exact ⟨some mark, Subtype.ext (same_lower_component_at checked
        ⟨same.le, same ▸ lower_span_nonempty checked (contact (some mark)).val⟩
        ⟨le_rfl, lower_span_nonempty checked B.val⟩)⟩

/-- A touching strip of lower components under a ceiling. It can
contain only part of the ceiling's lower components. -/
structure CeilingContactStrip (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (n : Nat) where
  component : Fin (n + 1) → CeilingContact (gapSegment order injective g)
  ray : Fin n → {j : Fin word.length // VisibleToGap x height j g}
  ordered : StrictMono fun i => (component i).val.val.spanLeft
  leftEnd : ∀ i : Fin n, (component i.castSucc).val.val.spanRight = x (markerPoint (ray i).val)
  rightStart : ∀ i : Fin n, (component i.succ).val.val.spanLeft = x (markerPoint (ray i).val)
  leftPort : ∀ i : Fin n, (gapSegment order injective (leftTunnelColumn word (ray i).val)).Within
    (component i.castSucc).val.val.ofBelowHeight
  rightPort : ∀ i : Fin n, (gapSegment order injective (rightTunnelColumn word (ray i).val)).Within
    (component i.succ).val.val.ofBelowHeight

/-- Visible contacts of consecutive touching components in a strip. -/
noncomputable def CeilingContactStrip.of_touching_contacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word} {m : Nat}
    (component : Fin (m + 1) → CeilingContact (gapSegment order injective g))
    (ordered : StrictMono fun i => (component i).val.val.spanLeft)
    (touch : ∀ i : Fin m, (component i.castSucc).val.val.spanRight = (component i.succ).val.val.spanLeft) :
    CeilingContactStrip order injective g m := by
  classical
  let top := gapSegment order injective g
  have atContact (i : Fin m) : ∃ j, x (markerPoint j) = (component i.succ).val.val.spanLeft ∧
      VisibleToGap x height j g := by
    let A := component i.castSucc
    let B := component i.succ
    exact visible_ray_at_contact order injective stations checked A.val B.val (touch i) rfl
      ⟨(touch i) ▸ A.property.2, B.property.1⟩
  let mark (i) := Classical.choose (atContact i)
  have leftX (i) := (Classical.choose_spec (atContact i)).1
  have sees (i) := (Classical.choose_spec (atContact i)).2
  let ray (i : Fin m) : {j : Fin word.length // VisibleToGap x height j g} := ⟨mark i, sees i⟩
  have ports (i : Fin m) :
      (gapSegment order injective (leftTunnelColumn word (mark i))).Within (component i.castSucc).val.val.ofBelowHeight ∧
      (gapSegment order injective (rightTunnelColumn word (mark i))).Within (component i.succ).val.val.ofBelowHeight := by
    obtain ⟨A, B, atA, atB, pA, pB⟩ := components_at_visible_ray order injective checked (sees i)
    let C := (component i.castSucc).val
    let D := (component i.succ).val
    have cEnd : C.val.spanRight = x (markerPoint (mark i)) := (touch i).trans (leftX i).symm
    have dStart : D.val.spanLeft = x (markerPoint (mark i)) := (leftX i).symm
    have sameEnd : A.val.spanRight = C.val.spanRight := atA.trans cEnd.symm
    have sameA : A = C := by
      by_contra ne
      have split := below_top_spans_separated checked ne
      have aWidth := lower_span_nonempty checked A
      have cWidth := lower_span_nonempty checked C
      omega
    have sameB : B = D := same_lower_component_at checked
      ⟨atB.le, atB ▸ lower_span_nonempty checked B⟩
      ⟨dStart.le, dStart ▸ lower_span_nonempty checked D⟩
    change (gapSegment order injective (leftTunnelColumn word (mark i))).Within C.val.ofBelowHeight ∧
      (gapSegment order injective (rightTunnelColumn word (mark i))).Within D.val.ofBelowHeight
    exact ⟨sameA ▸ pA, sameB ▸ pB⟩
  exact ⟨component, ray, ordered, fun i => (touch i).trans (leftX i).symm,
    fun i => (leftX i).symm, fun i => (ports i).1, fun i => (ports i).2⟩

/-- A covered ceiling's lower components in geometric order, with one
visible ray joining each consecutive pair. -/
structure CoveredCeilingChain (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (n : Nat) where
  component : Fin (n + 1) ≃ CeilingContact (gapSegment order injective g)
  ray : Fin n ≃ {j : Fin word.length // VisibleToGap x height j g}
  ordered : StrictMono fun i => (component i).val.val.spanLeft
  leftEnd : ∀ i : Fin n, (component i.castSucc).val.val.spanRight = x (markerPoint (ray i).val)
  rightStart : ∀ i : Fin n, (component i.succ).val.val.spanLeft = x (markerPoint (ray i).val)
  leftPort : ∀ i : Fin n, (gapSegment order injective (leftTunnelColumn word (ray i).val)).Within
    (component i.castSucc).val.val.ofBelowHeight
  rightPort : ∀ i : Fin n, (gapSegment order injective (rightTunnelColumn word (ray i).val)).Within
    (component i.succ).val.val.ofBelowHeight

/-- A ceiling whose lower components form one chain has a strip
containing every lower contact. -/
def CoveredCeilingChain.toStrip {g : Gap word} {m : Nat} {order : WordDrawingOrder x height}
    {injective : Function.Injective height} (chain : CoveredCeilingChain order injective g m) :
    CeilingContactStrip order injective g m :=
  ⟨chain.component, chain.ray, chain.ordered, chain.leftEnd, chain.rightStart, chain.leftPort, chain.rightPort⟩

/-- Consecutive touching contacts form a chain even when the ceiling
extends past the children on one side. -/
theorem CoveredCeilingChain.of_touching_contacts (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word} {m : Nat}
    (component : Fin (m + 1) ≃ CeilingContact (gapSegment order injective g))
    (ordered : StrictMono fun i => (component i).val.val.spanLeft)
    (touch : ∀ i : Fin m, (component i.castSucc).val.val.spanRight = (component i.succ).val.val.spanLeft) :
    Nonempty (CoveredCeilingChain order injective g m) := by
  classical
  let top := gapSegment order injective g
  let strip := CeilingContactStrip.of_touching_contacts order injective stations checked component ordered touch
  let ray := strip.ray
  have leftX (i) : x (markerPoint (ray i).val) = (component i.succ).val.val.spanLeft :=
    (strip.rightStart i).symm
  have rayInj : Function.Injective ray := by
    intro i j eq
    have same := congrArg (fun k => x (markerPoint k.val)) eq
    change x (markerPoint (ray i).val) = x (markerPoint (ray j).val) at same
    rw [leftX, leftX] at same
    exact Fin.succ_injective _ (ordered.injective same)
  have onto : Function.Surjective ray := by
    intro j
    obtain ⟨A, B, atA, atB, _, _⟩ := components_at_visible_ray order injective checked j.property
    have near := j.property.2.1
    have aWidth := lower_span_nonempty checked A
    have bWidth := lower_span_nonempty checked B
    let C : CeilingContact top := ⟨A, aWidth.trans (atA.symm ▸ near.2), atA.symm ▸ near.1⟩
    let D : CeilingContact top := ⟨B, atB.symm ▸ near.2, near.1.trans (atB ▸ bWidth)⟩
    let a := component.symm C
    let b := component.symm D
    have earlier : a < b := by
      apply ordered.lt_iff_lt.mp
      change (component (component.symm C)).val.val.spanLeft <
        (component (component.symm D)).val.val.spanLeft
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change A.val.spanLeft < B.val.spanLeft
      omega
    have positive : 0 < b.val := by change a.val < b.val at earlier; omega
    let i : Fin m := ⟨b.val - 1, by have := b.isLt; omega⟩
    have index : i.succ = b := Fin.ext (by change b.val - 1 + 1 = b.val; omega)
    refine ⟨i, Subtype.ext (VisibleToGap.eq_of_same_x order injective (ray i).property j.property ?_)⟩
    rw [leftX, index]
    change (component (component.symm D)).val.val.spanLeft = _
    rw [Equiv.apply_symm_apply]
    exact atB
  exact ⟨⟨component, Equiv.ofBijective ray ⟨rayInj, onto⟩, ordered,
    strip.leftEnd, strip.rightStart, strip.leftPort, strip.rightPort⟩⟩

/-- A nonempty collection of lower contacts with no gaps between
consecutive spans has a chain enumeration. -/
theorem exists_ceiling_chain_of_consecutive_contacts_touch (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word}
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
    (touch : ∀ (A B : CeilingContact (gapSegment order injective g)),
      A.val.val.spanLeft < B.val.val.spanLeft →
      (∀ C : CeilingContact (gapSegment order injective g),
        ¬ (A.val.val.spanLeft < C.val.val.spanLeft ∧ C.val.val.spanLeft < B.val.val.spanLeft)) →
      A.val.val.spanRight = B.val.val.spanLeft) :
    ∃ m, Nonempty (CoveredCeilingChain order injective g m) := by
  classical
  let Contact := CeilingContact (gapSegment order injective g)
  let seg := Equiv.ofBijective (gapSegment order injective) (gapSegment_bijective order injective)
  let index (A : Contact) : Gap word := seg.symm A.val.val.ofBelowHeight
  let : Fintype Contact := Fintype.ofInjective index fun _ _ eq =>
    Subtype.ext (Subtype.ext (ofBelowHeight_injective (seg.symm.injective eq)))
  have keyInj : Function.Injective (fun A : Contact => A.val.val.spanLeft) := by
    intro A B same
    change A.val.val.spanLeft = B.val.val.spanLeft at same
    by_contra ne
    have apart := below_top_spans_separated checked (fun eq => ne (Subtype.ext eq))
    have aWidth := lower_span_nonempty checked A.val
    have bWidth := lower_span_nonempty checked B.val
    omega
  obtain ⟨rank, inj, cmp⟩ := exists_rank_of_coordinates rfl keyInj
  let e := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Fintype.card_fin _).symm⟩)
  obtain ⟨m, count⟩ := Nat.exists_eq_succ_of_ne_zero ((Fintype.card_pos_iff.mpr nonempty).ne')
  let component : Fin (m + 1) ≃ Contact := (Fin.castOrderIso count.symm).toEquiv.trans e.symm
  have ordered : StrictMono fun i => (component i).val.val.spanLeft := by
    intro i j before
    apply (cmp _ _).mp
    change e (e.symm (Fin.cast count.symm i)) < e (e.symm (Fin.cast count.symm j))
    simpa only [Equiv.apply_symm_apply, Fin.lt_def, Fin.val_cast] using before
  refine ⟨m, CoveredCeilingChain.of_touching_contacts order injective stations checked component ordered ?_⟩
  intro i
  apply touch _ _ (ordered i.castSucc_lt_succ)
  intro C between
  obtain ⟨k, rfl⟩ := component.surjective C
  have left := ordered.lt_iff_lt.mp between.1
  have right := ordered.lt_iff_lt.mp between.2
  change i.val < k.val at left
  change k.val < i.val + 1 at right
  omega

/-- Sorting the contacting lower components places the two components
at each visible ray at consecutive indices. -/
theorem exists_covered_ceiling_chain (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {g : Gap word} (covered : GapCovered x height g) :
    ∃ n, Nonempty (CoveredCeilingChain order injective g n) := by
  classical
  let top := gapSegment order injective g
  let Visible := {j : Fin word.length // VisibleToGap x height j g}
  let n := Fintype.card Visible
  obtain ⟨contact, first, atRay⟩ := visibleToCeilingContacts order injective stations checked g covered
  let : Fintype (CeilingContact top) := Fintype.ofEquiv (Option Visible) contact
  have size : Fintype.card (CeilingContact top) = n + 1 :=
    (Fintype.card_congr contact.symm).trans (Fintype.card_option)
  have keyInj : Function.Injective (fun A : CeilingContact top => A.val.val.spanLeft) := by
    intro A B eq
    by_contra ne
    have apart := below_top_spans_separated checked (show A.val ≠ B.val from fun h => ne (Subtype.ext h))
    have aWidth := lower_span_nonempty checked A.val
    have bWidth := lower_span_nonempty checked B.val
    change A.val.val.spanLeft = B.val.val.spanLeft at eq
    omega
  obtain ⟨rank, rankInj, rankCmp⟩ := exists_rank_of_coordinates size keyInj
  let groupRank := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankInj, size.trans (Fintype.card_fin _).symm⟩)
  let group := groupRank.symm
  have orderOf (i j : Fin (n + 1)) : i < j ↔ (group i).val.val.spanLeft < (group j).val.val.spanLeft := by
    have cmp := rankCmp (group i) (group j)
    change groupRank (group i) < groupRank (group j) ↔ _ at cmp
    simpa [group] using cmp
  have afterFirst (j : Visible) : (rank (contact (some j))).val ≠ 0 := by
    have before : rank (contact none) < rank (contact (some j)) := by
      apply (rankCmp _ _).mpr
      exact first.trans_lt ((atRay j).symm ▸ j.property.2.1.1)
    exact Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt before)
  let locate (j : Visible) : Fin n :=
    ⟨(rank (contact (some j))).val - 1, by
      have b := (rank (contact (some j))).isLt
      have nz := afterFirst j
      omega⟩
  have locateInj : Function.Injective locate := by
    intro a b same
    have eq := congrArg Fin.val same
    have posA := afterFirst a
    have posB := afterFirst b
    apply Option.some.inj
    apply contact.injective
    apply rankInj
    apply Fin.ext
    change (rank (contact (some a))).val - 1 = (rank (contact (some b))).val - 1 at eq
    omega
  let rayRank := Equiv.ofBijective locate ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨locateInj, (Fintype.card_fin _).symm⟩)
  let ray := rayRank.symm
  have each (k : Fin n) :
      (group k.castSucc).val.val.spanRight = x (markerPoint (ray k).val) ∧
      (group k.succ).val.val.spanLeft = x (markerPoint (ray k).val) ∧
      (gapSegment order injective (leftTunnelColumn word (ray k).val)).Within
        (group k.castSucc).val.val.ofBelowHeight ∧
      (gapSegment order injective (rightTunnelColumn word (ray k).val)).Within
        (group k.succ).val.val.ofBelowHeight := by
    let j := ray k
    have atJ := atRay j
    have atK : locate j = k := rayRank.apply_symm_apply k
    have after : rank (contact (some j)) = k.succ := by
      have z := afterFirst j
      have e := congrArg Fin.val atK
      change (rank (contact (some j))).val - 1 = k.val at e
      exact Fin.ext (by change (rank (contact (some j))).val = k.val + 1; omega)
    have rightGroup : contact (some j) = group k.succ :=
      groupRank.injective (after.trans (groupRank.apply_symm_apply _).symm)
    obtain ⟨A, B, endA, startB, portA, portB⟩ :=
      components_at_visible_ray order injective checked j.property
    have bEq : B = (contact (some j)).val := same_lower_component_at checked
      ⟨startB.le, startB ▸ lower_span_nonempty checked B⟩
      ⟨atJ.le, atJ ▸ lower_span_nonempty checked (contact (some j)).val⟩
    have aWidth := lower_span_nonempty checked A
    have aMeet : MeetsCeiling top A := by
      exact ⟨aWidth.trans (endA.symm ▸ j.property.2.1.2), endA.symm ▸ j.property.2.1.1⟩
    let left : CeilingContact top := ⟨A, aMeet⟩
    have leftBefore : rank left < k.succ := by
      rw [← after]
      exact (rankCmp _ _).mpr (by change A.val.spanLeft < _; omega)
    have noBetween : (rank left).val + 1 = k.val + 1 := by
      by_contra different
      have before : (rank left).val < k.val + 1 := leftBefore
      let i : Fin (n + 1) := ⟨(rank left).val + 1, by have := k.isLt; omega⟩
      have iBefore : i < k.succ := by change (rank left).val + 1 < k.val + 1; omega
      have beforeI : rank left < i := Nat.lt_succ_self _
      have leftGroup : group (rank left) = left := groupRank.symm_apply_apply left
      have fromLeft := (orderOf _ _).mp beforeI
      have fromRight := (orderOf _ _).mp iBefore
      rw [leftGroup] at fromLeft
      rw [← rightGroup, atJ] at fromRight
      have apart := below_top_spans_separated checked
        (show A ≠ (group i).val from fun eq =>
          fromLeft.ne (congrArg (fun C => C.val.spanLeft) eq))
      have iWidth := lower_span_nonempty checked (group i).val
      change A.val.spanLeft < (group i).val.val.spanLeft at fromLeft
      omega
    have leftGroup : left = group k.castSucc :=
      groupRank.injective ((Fin.ext (by change (rank left).val = k.val; omega)).trans
        (groupRank.apply_symm_apply _).symm)
    have sameA : A = (group k.castSucc).val := congrArg Subtype.val leftGroup
    have sameB : B = (group k.succ).val := bEq.trans (congrArg Subtype.val rightGroup)
    exact ⟨sameA ▸ endA, sameB ▸ startB, sameA ▸ portA, sameB ▸ portB⟩
  exact ⟨n, ⟨⟨group, ray, fun _ _ h => (orderOf _ _).mp h,
    fun k => (each k).1, fun k => (each k).2.1, fun k => (each k).2.2.1, fun k => (each k).2.2.2⟩⟩⟩

private def forgetRayColor {g : Gap word} {color : RayMatching.Ray} (j : VisibleRays x height g color) :
    {j : Fin word.length // VisibleToGap x height j g} := ⟨j.val, j.property.1⟩

private noncomputable def visibleColorEquiv (g : Gap word) :
    (VisibleRays x height g .north ⊕ VisibleRays x height g .south) ≃
      {j : Fin word.length // VisibleToGap x height j g} := by
  refine Equiv.ofBijective (Sum.elim forgetRayColor forgetRayColor) ⟨?_, ?_⟩
  · intro a b eq
    have same := congrArg Subtype.val eq
    cases a <;> cases b
    case inl.inl i j => exact congrArg Sum.inl (Subtype.ext same)
    case inr.inr i j => exact congrArg Sum.inr (Subtype.ext same)
    case inl.inr i j =>
      change i.val = j.val at same
      have h := i.property.2.symm.trans (same.symm ▸ j.property.2)
      cases h
    case inr.inl i j =>
      change i.val = j.val at same
      have h := i.property.2.symm.trans (same.symm ▸ j.property.2)
      cases h
  · intro j
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j.val).symm.trans j.property.1)
    cases color
    · exact ⟨Sum.inl ⟨j.val, j.property, read⟩, rfl⟩
    · exact ⟨Sum.inr ⟨j.val, j.property, read⟩, rfl⟩

/-- A covered gap meets an odd number of lower overlap components.
Balance pairs its visible contacts, and the leftmost component has no
visible contact on its left. -/
theorem covered_ceiling_contacts_odd (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (g : Gap word) (covered : GapCovered x height g) :
    ∃ k, Nonempty (CeilingContact (gapSegment order injective g) ≃ Fin (2 * k + 1)) := by
  classical
  have balance := ((check_iff_indexed_balance order injective).mp checked).2 g covered
  obtain ⟨paired⟩ := (indexedVisibleBalance_eq_zero_iff_pairing g).mp balance
  let k := Fintype.card (VisibleRays x height g .north)
  have card := Fintype.card_congr paired
  have size : Fintype.card (Option {j : Fin word.length // VisibleToGap x height j g}) = 2 * k + 1 := by
    rw [Fintype.card_option, ← Fintype.card_congr (visibleColorEquiv g), Fintype.card_sum]
    dsimp [k]
    omega
  exact ⟨k, ⟨(visibleToCeilingContacts order injective stations checked g covered).val.symm.trans
    ((Fintype.equivFin _).trans (finCongr size))⟩⟩

end MapFolding.RayFaceAccounting
