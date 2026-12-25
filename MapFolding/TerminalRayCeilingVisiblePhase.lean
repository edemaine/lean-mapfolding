import MapFolding.TerminalRayCeilingTurnSides

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- A gap exposed on the upper boundary of a component has the same
right-end parity as that component's span. Exposure is tested at a
point of the gap, including either of its endpoints. -/
def _root_.MapFolding.RayDiagram.Segment.VisibleGapsHaveSpanPhase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (root : Segment (drawWord x height)) : Prop :=
  ∀ (p : Gap word), (gapSegment order injective p).Within root →
    ∀ a : Nat, x (gapLeft word p) ≤ a → a ≤ x (gapRight word p) →
      (∀ q : Gap word, (gapSegment order injective q).Within root →
        x (gapLeft word q) ≤ a → a ≤ x (gapRight word q) →
          height (gapRun word q) ≤ height (gapRun word p)) →
      ∀ s : WordPoint word, x s = root.spanRight → (s.val + 1) % 2 = rightEndParity word p

/-- A turn below a ceiling exposes its lower incident gap from above
in the child it attaches to. A taller gap through the turn would
block the connector, and no other gap can end at the turn station. -/
theorem TerminalRayCeilingInternal.visible_lower_port_of_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {p g : Gap word}
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    {root : Segment (drawWord x height)}
    (below : root.height < height (gapRun word g))
    (q : Gap word) (owned : (gapSegment order injective q).Within root)
    (left : x (gapLeft word q) ≤ x (markerPoint j))
    (right : x (markerPoint j) ≤ x (gapRight word q)) :
    height (gapRun word q) ≤ height (gapRun word p) := by
  have low : height (gapRun word q) < height (gapRun word g) := by
    have level := owned.height_le.trans_lt below
    simpa only [Segment.height, gapSegment_height] using level
  have station : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at turn
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at turn <;> simp [IsStation, markerPoint, read]
  by_cases endpoint : x (gapLeft word q) = x (markerPoint j) ∨ x (gapRight word q) = x (markerPoint j)
  · have ends : markerPoint j = gapLeft word q ∨ markerPoint j = gapRight word q :=
      endpoint.imp (fun eq => stations station eq.symm) (fun eq => stations station eq.symm)
    have step : markerPoint j = q.castSucc ∨ markerPoint j = q.succ := by
      cases travel : goingRight word q.val <;> simpa [gapLeft, gapRight, travel, or_comm] using ends
    have incident : GapIncident q j := by
      rcases step with prev | next
      · have index : q.val = j.val + 1 := congrArg Fin.val prev.symm
        exact Or.inr (Fin.ext index)
      · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val next.symm)))
    have same : q = p ∨ q = g := by
      rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact incident
      · exact incident.symm
    rcases same with rfl | rfl
    · exact le_rfl
    · exact (lt_irrefl _ low).elim
  · have inside : InGap x (markerPoint j) q := by
      exact ⟨lt_of_le_of_ne left (fun eq => endpoint (Or.inl eq)),
        lt_of_le_of_ne right (fun eq => endpoint (Or.inr eq.symm))⟩
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
    rcases RayDiagram.height_outside_turn_of_through order injective stations clear turn inside with high | low'
    · exact (low.not_gt (across.elim (fun h => h.2.symm ▸ high.2) (fun h => h.2.symm ▸ high.1))).elim
    · exact across.elim (fun h => h.1.symm ▸ low'.1.le) (fun h => h.1.symm ▸ low'.2.le)

/-- The visible lower port transfers the folded side of a turn to the
right end of its attaching child's span. -/
theorem Segment.span_phase_at_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    {p g : Gap word}
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    {root : Segment (drawWord x height)}
    (below : root.height < height (gapRun word g))
    (owned : (gapSegment order injective p).Within root)
    (phase : root.VisibleGapsHaveSpanPhase order injective)
    {s : WordPoint word} (atRight : x s = root.spanRight) :
    (s.val + 1) % 2 = rightEndParity word g := by
  have incident : GapIncident p j := across.imp And.left And.left
  have atTurn := incident_end incident
  have width := order.gaps p
  have left : x (gapLeft word p) ≤ x (markerPoint j) := by
    rcases atTurn with eq | eq
    · rw [eq]
    · exact width.le.trans_eq (congrArg x eq)
  have right : x (markerPoint j) ≤ x (gapRight word p) := by
    rcases atTurn with eq | eq
    · exact (congrArg x eq).symm.trans_le width.le
    · rw [eq]
  have sameEnd : rightEndParity word p = rightEndParity word g := by
    rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rightEndParity_eq_of_turn turn
    · exact (rightEndParity_eq_of_turn turn).symm
  exact (phase p owned (x (markerPoint j)) left right
    (visible_lower_port_of_turn stations checked turn across below) s atRight).trans sameEnd

theorem TerminalRayCeilingInternal.span_right_word_point
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (root : Segment (drawWord x height)) :
    ∃ s : WordPoint word, x s = root.spanRight := by
  obtain ⟨edge, _, atRight⟩ := root.spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  exact ⟨gapRight word q, atRight⟩

/-- For a component with only retained turns, every gap has the
right-end parity of the component's span. -/
theorem Blocks.visibleGapsHaveSpanPhase_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i) (maximal : (gapSegment order injective g).IsTop)
    (turns : blocks.InternalTurns i) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let roof : Segment.TopComponent (drawWord x height) := ⟨gapSegment order injective g, maximal⟩
  have member (q : Gap word) (under : (gapSegment order injective q).Within roof.val) :
      q ∈ blocks.columns i := by
    have same : topComponent checked (gapSegment order injective q) = roof :=
      topComponent_eq_of_within checked under
    have peak : topComponent checked (gapSegment order injective g) = roof :=
      topComponent_eq_of_within checked (Within.refl roof.val)
    exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top q g).mpr (same.trans peak.symm)).symm)
  obtain ⟨v, parity⟩ := blocks.exists_right_end_parity turns order injective stations checked
  obtain ⟨edge, under, atRight⟩ := (gapSegment order injective g).spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  intro p pm a _ _ _ s edge
  have same := RayStationStack.coincident_point_parity order injective stations checked (edge.trans atRight.symm)
  rw [show (s.val + 1) % 2 = rightEndParity word q by
    cases dir : goingRight word q.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega]
  exact (parity q (member q under)).trans (parity p (member p pm)).symm

/-- An end child fixes the phase of a covered ceiling once all its
children have span parity. Any other visible gap is in an end child,
since visibility below the ceiling requires it to be outside the
ceiling's own span. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_end_anchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    {u : Fin (m + 1)} (outer : u = 0 ∨ u = Fin.last m)
    (anchor : ∀ s : WordPoint word, x s = (chain.component u).val.val.spanRight →
      (s.val + 1) % 2 = rightEndParity word g) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let root := gapSegment order injective g
  let child (t : Fin (m + 1)) := (chain.component t).val.val.ofBelowHeight
  obtain ⟨r₀, atR₀⟩ := span_right_word_point order injective (child 0)
  obtain ⟨rₘ, atRₘ⟩ := span_right_word_point order injective (child (Fin.last m))
  obtain ⟨edge, _, atLeft⟩ := (child 0).spanLeft_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 edge
  obtain ⟨left, right⟩ := chain.span_eq_child_ends checked covered
  have roofLeft : x (gapLeft word q) = root.spanLeft :=
    atLeft.trans ((spans_ofBelowHeight _).1.trans left.symm)
  have roofRight : x rₘ = root.spanRight :=
    atRₘ.trans ((spans_ofBelowHeight _).2.trans right.symm)
  have leftDiff := parity 0 (gapLeft word q) r₀ atLeft atR₀
  have rightDiff := chain.spanSidesOpposite_of_children checked covered parity _ _ roofLeft roofRight
  have samePhase : (r₀.val + 1) % 2 = (rₘ.val + 1) % 2 := by omega
  have anchorRight : (rₘ.val + 1) % 2 = rightEndParity word g := by
    rcases outer with rfl | rfl
    · exact samePhase.symm.trans (anchor r₀ (atR₀.trans (spans_ofBelowHeight _).2))
    · exact anchor rₘ (atRₘ.trans (spans_ofBelowHeight _).2)
  have childUnder (t : Fin (m + 1)) {p : Gap word} (owned : (gapSegment order injective p).Within (child t)) :
      (gapSegment order injective p).Within root :=
    ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨t, owned⟩)).2
  intro p under a lo hi visible s atS
  have agree := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atS.trans roofRight.symm)
  have sameRight : (s.val + 1) % 2 = (rₘ.val + 1) % 2 := by omega
  rw [sameRight]
  by_cases eq : p = g
  · subst p
    exact anchorRight
  have low : (gapSegment order injective p).height < root.height :=
    lt_of_le_of_ne under.height_le
      (fun same => eq (gapSegment_injective order injective (under.eq_of_height_eq checked same)))
  obtain ⟨t, own⟩ := chain.mem_lowerColumns.mp ((chain.mem_lowerColumns_iff_within checked).mpr ⟨low, under⟩)
  have seesRoof : ¬ (x (gapLeft word g) ≤ a ∧ a ≤ x (gapRight word g)) := by
    intro ⟨left, right⟩
    have high := visible g (Within.refl _) left right
    have lt : height (gapRun word p) < height (gapRun word g) := by
      simpa only [root, Segment.height, gapSegment_height] using low
    exact lt.not_ge high
  have visibleInChild (q : Gap word) (qm : (gapSegment order injective q).Within (child t))
      (left : x (gapLeft word q) ≤ a) (right : a ≤ x (gapRight word q)) :=
    visible q (childUnder t qm) left right
  by_cases aLeft : a < x (gapLeft word g)
  · have first := (chain.owner_at_ceiling_end checked own).1 (lo.trans aLeft.le)
    subst t
    exact samePhase.symm.trans (phase 0 p own a lo hi visibleInChild r₀ atR₀)
  · have aRight : x (gapRight word g) < a := by omega
    have last := (chain.owner_at_ceiling_end checked own).2 (aRight.le.trans hi)
    subst t
    exact phase (Fin.last m) p own a lo hi visibleInChild rₘ atRₘ

/-- The leftmost visible gap gives opposite folded sides at the two
extremes of a component with a consistent upper-boundary phase. -/
theorem _root_.MapFolding.RayDiagram.Segment.VisibleGapsHaveSpanPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {root : Segment (drawWord x height)}
    (phase : root.VisibleGapsHaveSpanPhase order injective)
    (checked : check (drawWord x height) = true) : root.SpanSidesOpposite := by
  classical
  let gaps := Finset.univ.filter fun p : Gap word =>
    (gapSegment order injective p).Within root ∧ x (gapLeft word p) = root.spanLeft
  obtain ⟨edge, under, atLeft⟩ := root.spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
  have present : p ∈ gaps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, under, atLeft⟩
  obtain ⟨g, gm, highest⟩ := Finset.exists_max_image gaps (fun q => height (gapRun word q)) ⟨p,present⟩
  obtain ⟨owned, aligned⟩ := (Finset.mem_filter.mp gm).2
  have visible (q : Gap word) (under : (gapSegment order injective q).Within root)
      (left : x (gapLeft word q) ≤ root.spanLeft) (_ : root.spanLeft ≤ x (gapRight word q)) :
      height (gapRun word q) ≤ height (gapRun word g) :=
    highest q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, under, le_antisymm left (span_bounds under).1⟩)
  intro a b atA atB
  have hi := phase g owned root.spanLeft aligned.le (aligned.symm.trans_le (order.gaps g).le) visible b atB
  have lo := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atA.trans aligned.symm)
  cases dir : goingRight word g.val <;>
    simp [gapLeft, rightEndParity, dir] at lo hi <;> omega

/-- A covered ceiling with a retained turn inherits the phase of the
lower child at that turn. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_turn_port
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (incident : IncidentCut chain.lowerColumns g j)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have across : (portColumn g j = j.castSucc ∧ g = j.succ) ∨
      (portColumn g j = j.succ ∧ g = j.castSucc) := by
    rcases incident with ⟨same,_⟩ | ⟨same,_⟩
    · exact Or.inr ⟨ite_eq_left same, same.symm⟩
    · have ne : j.castSucc ≠ g := fun eq => Fin.castSucc_lt_succ.ne (eq.trans same.symm)
      exact Or.inl ⟨ite_eq_right ne, same.symm⟩
  have build (t : Fin (m + 1)) (outer : t = 0 ∨ t = Fin.last m) (own : chain.Owns t (portColumn g j)) :
      (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
    apply chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered
      (fun t => (phase t).spanSidesOpposite checked) phase outer
    intro s atRight
    have below : (chain.component t).val.val.ofBelowHeight.height < height (gapRun word g) := by
      have cut := (mem_belowHeight.mp (chain.component t).val.val.runMem).2
      change (chain.component t).val.val.ofBelowHeight.height < (gapSegment order injective g).height at cut
      simpa only [Segment.height, gapSegment_height] using cut
    exact Segment.span_phase_at_turn stations checked turn across below own (phase t)
      (atRight.trans (spans_ofBelowHeight _).2.symm)
  rcases chain.incident_turn_port_at_end stations checked incident with ⟨left, _, _⟩ | ⟨right, _, _⟩
  · exact build 0 (Or.inl rfl) left
  · exact build (Fin.last m) (Or.inr rfl) right

/-- If one span edge is the ceiling's own endpoint, it anchors the
phase of the visible boundary through the children's span parities. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_aligned_edge
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    (aligned : (gapSegment order injective g).spanLeft = x (gapLeft word g) ∨
      (gapSegment order injective g).spanRight = x (gapRight word g)) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have parity t := (phase t).spanSidesOpposite checked
  have edges := chain.span_eq_child_ends checked covered
  apply chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered parity phase (Or.inr rfl)
  intro s atRight
  have onRight := atRight.trans edges.2.symm
  rcases aligned with left | right
  · have diff := chain.spanSidesOpposite_of_children checked covered parity
      (gapLeft word g) s left.symm onRight
    cases dir : goingRight word g.val <;>
      simp [gapLeft, rightEndParity, dir] at diff ⊢ <;> omega
  · have same := RayStationStack.coincident_point_parity order injective stations checked (onRight.trans right)
    cases dir : goingRight word g.val <;>
      simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega

/-- A span edge is anchored by the ceiling itself or by the phase of
a lower component that reaches beyond that end of the ceiling. -/
def SpanEdgeAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (left : Bool) : Prop :=
  let roof := gapSegment order injective g
  (if left then roof.spanLeft = roof.left else roof.spanRight = roof.right) ∨
    ∃ child : LowerComponent roof, child.val.ofBelowHeight.Within roof ∧
      (if left then child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight
        else child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight) ∧
      child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective ∧
      ∀ s : WordPoint word, x s = child.val.spanRight → (s.val + 1) % 2 = rightEndParity word g

/-- Once both edges are anchored, every visible gap has the ceiling's
right-end phase. A gap visible beyond the ceiling belongs to the
anchoring child at that edge. -/
theorem visibleGapsHaveSpanPhase_of_edge_anchors
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (left : SpanEdgeAnchor order injective g true)
    (right : SpanEdgeAnchor order injective g false) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  let roof := seg g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have rootPhase (s : WordPoint word) (atRight : x s = roof.spanRight) :
      (s.val + 1) % 2 = rightEndParity word g := by
    rcases right with aligned | ⟨child,under,reaches,_,phase⟩
    · have same := RayStationStack.coincident_point_parity order injective stations checked (atRight.trans aligned)
      cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at same ⊢ <;> omega
    · exact phase s (atRight.trans ((span_edges_of_reaching_child checked child under).2 reaches))
  intro p under a lo hi visible s atRight
  have rightSide := rootPhase s atRight
  rw [rightSide]
  by_cases eq : p = g
  · exact congrArg (rightEndParity word) eq.symm
  have noRoof : ¬ (roof.left ≤ a ∧ a ≤ roof.right) := by
    rintro ⟨left, right⟩
    have high := visible g (Within.refl _) left right
    have same : (seg p).height = roof.height := le_antisymm under.height_le
      (by simpa only [roof, seg, Segment.height, gapSegment_height] using high)
    exact eq (gapSegment_injective order injective (under.eq_of_height_eq checked same))
  obtain ⟨child, own, near⟩ := Segment.exists_lower_component_of_within checked under
    (fun same => eq (gapSegment_injective order injective same))
  have span := span_bounds own
  have there (anchor : LowerComponent roof) (inside : anchor.val.ofBelowHeight.Within roof)
      (eq : child = anchor) (phase : anchor.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
      (anchorPhase : ∀ s : WordPoint word, x s = anchor.val.spanRight → (s.val + 1) % 2 = rightEndParity word g) :
      rightEndParity word g = rightEndParity word p := by
    have owned : (seg p).Within anchor.val.ofBelowHeight := eq ▸ own
    obtain ⟨right,edge⟩ := span_right_word_point order injective anchor.val.ofBelowHeight
    have point := anchorPhase right (edge.trans (spans_ofBelowHeight _).2)
    have within (q : Gap word) (qm : (seg q).Within anchor.val.ofBelowHeight)
        (lo' : x (gapLeft word q) ≤ a) (hi' : a ≤ x (gapRight word q)) :=
      visible q (qm.trans inside) lo' hi'
    exact point.symm.trans (phase p owned a lo hi within right edge)
  by_cases aLeft : a < roof.left
  · rcases left with aligned | ⟨anchor,inside,reaches,phase,anchorPhase⟩
    · have reaches := (span_bounds under).1
      rw [aligned] at reaches
      exact (aLeft.not_ge (reaches.trans lo)).elim
    · have eq : child = anchor := by
        by_contra ne
        have separated := below_top_spans_separated checked ne
        have onLeft : child.val.spanLeft < roof.left :=
          ((spans_ofBelowHeight _).1.symm.trans_le span.1).trans_lt (lo.trans_lt aLeft)
        change anchor.val.spanLeft ≤ roof.left ∧ roof.left < anchor.val.spanRight at reaches
        exact separated.elim (fun h => near.2.not_ge (h.trans reaches.1))
          (fun h => onLeft.not_ge (reaches.2.le.trans h))
      exact there anchor inside eq phase anchorPhase
  · have aRight : roof.right < a := by omega
    rcases right with aligned | ⟨anchor,inside,reaches,phase,anchorPhase⟩
    · have reaches := (span_bounds under).2
      rw [aligned] at reaches
      exact (aRight.not_ge (hi.trans reaches)).elim
    · have eq : child = anchor := by
        by_contra ne
        have separated := below_top_spans_separated checked ne
        have onRight : roof.right < child.val.spanRight :=
          (aRight.trans_le (hi.trans span.2)).trans_eq (spans_ofBelowHeight _).2
        change anchor.val.spanLeft < roof.right ∧ roof.right ≤ anchor.val.spanRight at reaches
        exact separated.elim (fun h => onRight.not_ge (h.trans reaches.1.le))
          (fun h => near.1.not_ge (reaches.2.trans h))
      exact there anchor inside eq phase anchorPhase

/-- A lower turn port anchors the edge of its ceiling on the visible
boundary of the attaching child. -/
theorem SpanEdgeAnchor.of_lower_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g p : Gap word} {b : Bool}
    {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (across : (p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc))
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g))
    (low : height (gapRun word p) < height (gapRun word g))
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    SpanEdgeAnchor order injective g b := by
  let seg := gapSegment order injective
  have ov : GapOverlap x p g := by
    rcases across with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact RayStationStack.incident_gaps_overlap_of_turn order turn
    · exact (RayStationStack.incident_gaps_overlap_of_turn order turn).symm
  have lowSegment : (seg p).height < (seg g).height := by
    simpa only [seg, Segment.height, gapSegment_height] using low
  have under := Within.of_overlap lowSegment.le ov
  obtain ⟨child, owned, _⟩ := Segment.exists_lower_component_of_within checked under
    (fun eq => lowSegment.ne (congrArg Segment.height eq))
  have childLow := (mem_belowHeight.mp child.val.runMem).2
  have inside : child.val.ofBelowHeight.Within (seg g) := by
    rcases owned.containers_chain under with yes | tooHigh
    · exact yes
    · exact (childLow.not_ge tooHigh.height_le).elim
  have bounds := span_bounds owned
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  have atPort := (marker_at_end_of_incident_gap (x := x) (across.imp And.left And.left)).imp Eq.symm Eq.symm
  have reaching : (if b then child.val.spanLeft ≤ (seg g).left ∧ (seg g).left < child.val.spanRight
      else child.val.spanLeft < (seg g).right ∧ (seg g).right ≤ child.val.spanRight) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false] at marker ⊢
      have atRight : x (gapRight word p) = x (gapRight word g) :=
        (atPort.resolve_left (fun eq => (show x (gapLeft word p) < x (gapRight word g) from ov.1).ne
          (eq.trans marker))).trans marker
      exact ⟨bounds.1.trans_lt ov.1, atRight.symm.trans_le bounds.2⟩
    · simp only [ite_true] at marker ⊢
      have atLeft : x (gapLeft word p) = x (gapLeft word g) :=
        (atPort.resolve_right (fun eq => (show x (gapLeft word g) < x (gapRight word p) from ov.2).ne
          (eq.trans marker).symm)).trans marker
      exact ⟨bounds.1.trans_eq atLeft, ov.2.trans_le bounds.2⟩
  refine Or.inr ⟨child,inside,reaching,phase child inside,?_⟩
  intro s edge
  change child.val.ofBelowHeight.height < (seg g).height at childLow
  exact Segment.span_phase_at_turn (drawWord_stations_separate_of_check order checked)
    checked turn across (by simpa only [seg, Segment.height, gapSegment_height] using childLow)
    owned (phase child inside) (edge.trans (spans_ofBelowHeight _).2.symm)

/-- An edge is aligned with the ceiling or is incident to a turn
that attaches to a lower gap. -/
def GapEdgeHasAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (b : Bool) : Prop :=
  let roof := gapSegment order injective g
  (if b then roof.spanLeft = roof.left else roof.spanRight = roof.right) ∨
    ∃ (j : Fin word.length) (p : Gap word), (word.get j).switchWalls = false ∧
      ((p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc)) ∧
      x (markerPoint j) = (if b then roof.left else roof.right) ∧
      height (gapRun word p) < height (gapRun word g)

theorem GapEdgeHasAnchor.spanEdgeAnchor
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {b : Bool} (anchor : GapEdgeHasAnchor order injective g b)
    (checked : check (drawWord x height) = true)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    SpanEdgeAnchor order injective g b := by
  rcases anchor with aligned | ⟨j,p,turn,across,marker,low⟩
  · exact Or.inl aligned
  · exact SpanEdgeAnchor.of_lower_turn checked turn across marker low phase

/-- An incident ray anchors the edge that contains its marker, even
when the ceiling is a proper lower component. -/
theorem GapEdgeHasAnchor.of_incident_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    {j : Fin word.length} (incident : GapIncident g j) {b : Bool}
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g))
    (ray : (word.get j).switchWalls = true) :
    GapEdgeHasAnchor order injective g b := by
  have level : height (gapRun word g) ≤ height (gapRun word j.castSucc) := by
    rcases incident with rfl | rfl
    · exact le_rfl
    · rw [ray_same_run j ray]
  have aligned := Segment.span_edges_of_endpoint_ray (order := order) (injective := injective) checked ray level
  apply Or.inl
  cases b
  · exact aligned.2 (by simpa using marker.symm)
  · exact aligned.1 (by simpa using marker.symm)

/-- With ray endpoints and no immediate east-west valley, each gap
has at least one anchored edge at any height. -/
theorem exists_gap_edge_anchor_of_no_east_west
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) (g : Gap word)
    (head : word.head?.any Junction.switchWalls = true)
    (tail : word.getLast?.any Junction.switchWalls = true)
    (noEW : ¬ [Junction.east, Junction.west] <:+: word) :
    ∃ b, GapEdgeHasAnchor order injective g b := by
  have previous (j : Fin word.length) (left : j.succ = g) :
      x (markerPoint j) = if goingRight word g.val then x (gapLeft word g) else x (gapRight word g) := by
    have idx : j.val + 1 = g.val := congrArg Fin.val left
    have point : markerPoint j = g.castSucc := Fin.ext idx
    rw [point]
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir]
  have following (k : Fin word.length) (right : k.castSucc = g) :
      x (markerPoint k) = if !goingRight word g.val then x (gapLeft word g) else x (gapRight word g) := by
    have idx : k.val = g.val := congrArg Fin.val right
    have point : markerPoint k = g.succ := Fin.ext (congrArg (· + 1) idx)
    rw [point]
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir]
  have nonempty : word ≠ [] := by rintro rfl; simp at head
  have length := List.length_pos_of_ne_nil nonempty
  by_cases initial : g = 0
  · let k : Fin word.length := ⟨0,length⟩
    have ray : (word.get k).switchWalls = true := by
      simpa [k, List.head?_eq_getElem?, List.getElem?_eq_getElem length] using head
    have before : k.castSucc = g := initial.symm
    exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl before.symm) (following k before) ray⟩
  by_cases final : g = Fin.last word.length
  · let j : Fin word.length := ⟨word.length-1,by omega⟩
    have ray : (word.get j).switchWalls = true := by
      simpa [j, List.getLast?_eq_some_getLast nonempty, List.getLast_eq_getElem] using tail
    have before : j.succ = g := (Fin.ext (by change word.length-1+1=word.length; omega)).trans final.symm
    exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr before.symm) (previous j before) ray⟩
  have positive : 0 < g.val := Nat.pos_of_ne_zero (fun eq => initial (Fin.ext eq))
  have bounded : g.val < word.length :=
    lt_of_le_of_ne (Nat.le_of_lt_succ g.isLt) (fun eq => final (Fin.ext eq))
  let j : Fin word.length := ⟨g.val-1,by omega⟩
  let k : Fin word.length := ⟨g.val,bounded⟩
  have left : j.succ = g := Fin.ext (by change g.val-1+1=g.val; omega)
  have right : k.castSucc = g := rfl
  have west (label : word.get j = .west) :
      GapEdgeHasAnchor order injective g (goingRight word g.val) := by
    refine Or.inr ⟨j,j.castSucc,by rw [label]; rfl,Or.inl ⟨rfl,left.symm⟩,previous j left,?_⟩
    exact left ▸ order.west j label
  have east (label : word.get k = .east) :
      GapEdgeHasAnchor order injective g (!goingRight word g.val) := by
    refine Or.inr ⟨k,k.succ,by rw [label]; rfl,Or.inr ⟨rfl,right.symm⟩,following k right,?_⟩
    exact right ▸ order.east k label
  cases labelJ : word.get j
  · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr left.symm) (previous j left) (labelJ ▸ rfl)⟩
  · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inr left.symm) (previous j left) (labelJ ▸ rfl)⟩
  · cases labelK : word.get k
    · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl right.symm) (following k right) (labelK ▸ rfl)⟩
    · exact ⟨_, GapEdgeHasAnchor.of_incident_ray checked (Or.inl right.symm) (following k right) (labelK ▸ rfl)⟩
    · exact ⟨_,east labelK⟩
    · have adjacent : j.val + 1 = k.val := congrArg Fin.val (left.trans right.symm)
      apply (noEW (List.infix_iff_getElem?.mpr ⟨j.val, by simp; have := k.isLt; omega,?_⟩)).elim
      intro i hi
      have small : i < 2 := hi
      interval_cases i
      · simp [← List.get_eq_getElem, labelJ]
      · rw [Nat.add_comm 1 j.val,adjacent,List.getElem?_eq_getElem k.isLt,← List.get_eq_getElem,labelK]
        rfl
  · exact ⟨_,west labelJ⟩

/-- A ray or a turn incident to a maximal gap anchors the
corresponding edge. -/
theorem GapEdgeHasAnchor.of_incident_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (top : (gapSegment order injective g).IsTop) {b : Bool} {j : Fin word.length}
    (incident : GapIncident g j)
    (marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g)) :
    GapEdgeHasAnchor order injective g b := by
  let seg := gapSegment order injective
  cases kind : (word.get j).switchWalls
  · obtain ⟨p, across, ne, overlaps⟩ : ∃ p,
      ((p = j.castSucc ∧ g = j.succ) ∨ (p = j.succ ∧ g = j.castSucc)) ∧ p ≠ g ∧ GapOverlap x p g := by
      have both := RayStationStack.incident_gaps_overlap_of_turn order kind
      rcases incident with rfl | rfl
      · exact ⟨j.succ, Or.inr ⟨rfl,rfl⟩, Fin.castSucc_lt_succ.ne', both.symm⟩
      · exact ⟨j.castSucc, Or.inl ⟨rfl,rfl⟩, Fin.castSucc_lt_succ.ne, both⟩
    have low : (seg p).height < (seg g).height := by
      by_contra! high
      exact ne (gapSegment_injective order injective
        (top _ (Within.of_overlap high overlaps.symm)).symm)
    exact Or.inr ⟨j,p,kind,across,marker,
      by simpa only [seg, Segment.height, gapSegment_height] using low⟩
  · exact GapEdgeHasAnchor.of_incident_ray checked incident marker kind

/-- At a nonterminal maximal gap each endpoint is a ray or a turn.
A ray bounds the span at that endpoint, while an incident turn must
attach to a lower child. -/
theorem GapEdgeHasAnchor.of_nonterminal_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (head : g ≠ 0) (tail : g ≠ Fin.last word.length)
    (top : (gapSegment order injective g).IsTop) (b : Bool) : GapEdgeHasAnchor order injective g b := by
  let point := if b then gapLeft word g else gapRight word g
  have endpoint : point = g.castSucc ∨ point = g.succ := by
    cases b <;> cases travel : goingRight word g.val <;> simp [point, gapLeft, gapRight, travel]
  obtain ⟨j, incident, atPoint⟩ := CoveredCeilingChain.exists_cut_at_gap_endpoint head tail endpoint
  have marker : x (markerPoint j) = if b then x (gapLeft word g) else x (gapRight word g) := by
    rw [atPoint]
    cases b <;> rfl
  exact GapEdgeHasAnchor.of_incident_top checked top incident marker

/-- A nonterminal maximal ceiling gets its upper-boundary phase from
the phases of its lower children. -/
theorem visibleGapsHaveSpanPhase_of_nonterminal_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (head : g ≠ 0) (tail : g ≠ Fin.last word.length)
    (top : (gapSegment order injective g).IsTop)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  have anchor (b : Bool) := GapEdgeHasAnchor.of_nonterminal_top checked head tail top b
  exact visibleGapsHaveSpanPhase_of_edge_anchors checked
    ((anchor true).spanEdgeAnchor checked phase) ((anchor false).spanEdgeAnchor checked phase)

/-- A spanning gap supplies its phase to the visible boundary of its
component, since any visible point of the component also meets the
component's highest gap. -/
theorem Segment.visibleGapsHaveSpanPhase_of_endpoint_span
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word}
    (checked : check (drawWord x height) = true)
    (left : (gapSegment order injective g).spanLeft = x (gapLeft word g))
    (right : (gapSegment order injective g).spanRight = x (gapRight word g)) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  intro p under a lo hi visible s atRight
  have edges := span_bounds under
  have ge := visible g (Within.refl _) ((left.symm.trans_le edges.1).trans lo) (hi.trans (edges.2.trans_eq right))
  have le := under.height_le
  have same : (gapSegment order injective p).height = (gapSegment order injective g).height :=
    le_antisymm le (by simpa only [Segment.height, gapSegment_height] using ge)
  have eq := gapSegment_injective order injective (under.eq_of_height_eq checked same)
  subst p
  have parity := RayStationStack.coincident_point_parity order injective
    (drawWord_stations_separate_of_check order checked) checked (atRight.trans right)
  cases dir : goingRight word g.val <;> simp [gapRight, rightEndParity, dir] at parity ⊢ <;> omega

/-- Coverage makes a single anchored edge sufficient once the lower
components have visible phases. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.visibleGapsHaveSpanPhase_of_one_edge
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (phase : ∀ t, (chain.component t).val.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective)
    {b : Bool} (anchor : SpanEdgeAnchor order injective g b) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  rcases anchor with aligned | ⟨child,_,reaches,_,atSpan⟩
  · exact chain.visibleGapsHaveSpanPhase_of_aligned_edge
      (drawWord_stations_separate_of_check order checked) checked covered phase
      (by cases b; exact Or.inr aligned; exact Or.inl aligned)
  let roof := gapSegment order injective g
  have meet : MeetsCeiling roof child := by
    have width := roof.nonempty checked
    cases b
    · change child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight at reaches
      exact ⟨reaches.1, width.trans_le reaches.2⟩
    · change child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight at reaches
      exact ⟨reaches.1.trans_lt width,reaches.2⟩
  obtain ⟨t, atT⟩ := chain.component.surjective ⟨child,meet⟩
  have childAt : (chain.component t).val = child := congrArg Subtype.val atT
  have outer : t = 0 ∨ t = Fin.last m := by
    cases b
    · change child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight at reaches
      obtain ⟨s, below, atRight⟩ := child.val.ofBelowHeight.spanRight_attained
      obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
      have own : chain.Owns t p := by
        change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
        rw [childAt]
        exact below
      have finish : x (gapRight word p) = child.val.spanRight := atRight.trans (spans_ofBelowHeight _).2
      exact Or.inr ((chain.owner_at_ceiling_end checked own).2 (reaches.2.trans_eq finish.symm))
    · change child.val.spanLeft ≤ roof.left ∧ roof.left < child.val.spanRight at reaches
      obtain ⟨s, below, atLeft⟩ := child.val.ofBelowHeight.spanLeft_attained
      obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
      have own : chain.Owns t p := by
        change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
        rw [childAt]
        exact below
      have start : x (gapLeft word p) = child.val.spanLeft := atLeft.trans (spans_ofBelowHeight _).1
      exact Or.inl ((chain.owner_at_ceiling_end checked own).1 (start.trans_le reaches.1))
  exact chain.visibleGapsHaveSpanPhase_of_end_anchor checked covered
    (fun t => (phase t).spanSidesOpposite checked) phase outer
    (fun s edge => atSpan s (childAt ▸ edge))

/-- Only the initial gap lies on the word-start side of its empty cut. -/
theorem CeilingCut.span_edge_at_initial_endpoint
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (cut : CeilingCut x (0 : Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    (gapSegment order injective (0 : Gap word)).spanLeft = x (0 : WordPoint word) := by
  let g : Gap word := 0
  let roof := gapSegment order injective g
  have heading : goingRight word 0 = true := rfl
  have front : gapLeft word g = 0 := by simp [gapLeft, heading, g]
  have left : roof.spanLeft = x (0 : WordPoint word) := by
    rw [← front]
    apply le_antisymm (span_bounds (Within.refl roof)).1
    obtain ⟨edge, _, atEdge⟩ := roof.spanLeft_attained
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
    rw [← atEdge]
    by_cases same : p = g
    · exact same.symm ▸ le_rfl
    have after : 0 < (gapLeft word p).val := by
      have positive := Nat.pos_of_ne_zero (fun eq => same (Fin.ext eq))
      cases travel : goingRight word p.val <;> simp [gapLeft, travel, positive]
    have side := cut.word_point_le_iff order (gapLeft word p)
    have outside : cut.left < x (gapLeft word p) := by
      apply lt_of_not_ge
      intro near
      have idx := side.mp near
      have before : (gapLeft word p).val ≤ 0 := by
        simpa only [Fin.val_zero, heading, ite_true] using idx
      exact after.not_ge before
    exact cut.inside.1.trans outside.le
  exact left

theorem TerminalRayCeilingInternal.covered_child_within_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1)) :
    (chain.component t).val.val.ofBelowHeight.Within (gapSegment order injective g) := by
  obtain ⟨p,read⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
  have own : chain.Owns t p := by
    change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
    rw [show gapSegment order injective p = _ from read]
    exact Within.refl _
  exact read ▸ ((chain.mem_lowerColumns_iff_within checked).mp
    (chain.mem_lowerColumns.mpr ⟨t,own⟩)).2

/-- Once the lower components have visible phases, a maximal gap
inherits a visible phase at both terminal and internal positions. -/
theorem visibleGapsHaveSpanPhase_of_top
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (checked : check (drawWord x height) = true) {g : Gap word}
    (top : (gapSegment order injective g).IsTop)
    (phase : ∀ child : LowerComponent (gapSegment order injective g),
      child.val.ofBelowHeight.Within (gapSegment order injective g) →
        child.val.ofBelowHeight.VisibleGapsHaveSpanPhase order injective) :
    (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective := by
  let seg := gapSegment order injective
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have fromEnd {b : Bool} (inside : SpanEdgeAnchor order injective g b)
      (outside : ¬ GapCovered x height g → SpanEdgeAnchor order injective g (!b)) :
      (seg g).VisibleGapsHaveSpanPhase order injective := by
    by_cases cover : GapCovered x height g
    · obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked cover
      apply chain.visibleGapsHaveSpanPhase_of_one_edge checked cover _ inside
      intro t
      exact phase _ (covered_child_within_ceiling chain checked t)
    · have other := outside cover
      cases b
      · exact visibleGapsHaveSpanPhase_of_edge_anchors checked other inside
      · exact visibleGapsHaveSpanPhase_of_edge_anchors checked inside other
  have cutOfUncovered (cover : ¬ GapCovered x height g) : Nonempty (CeilingCut x g) := by
    obtain ⟨blocks, topBlock⟩ := exists_blocks false order injective stations checked
    let i := blocks.index g
    have gm : g ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have rootEq : (topComponent checked (seg g)).val = seg g := (top _ (within_topComponent checked _)).symm
    have highest (p : Gap word) (mem : p ∈ blocks.columns i) (ne : p ≠ g) :
        height (gapRun word p) < height (gapRun word g) := by
      have same := (topBlock p g).mp (blocks.mem_columns.mp mem).symm
      have under := within_topComponent checked (seg p)
      rw [same,rootEq] at under
      have low := lt_of_le_of_ne under.height_le
        (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
      simpa only [seg,Segment.height,gapSegment_height] using low
    exact blocks.exists_ceiling_cut_of_uncovered order gm cover highest
  by_cases empty : word = []
  · subst word
    obtain ⟨l,_,atL⟩ := (seg g).spanLeft_attained
    obtain ⟨r,_,atR⟩ := (seg g).spanRight_attained
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 l
    obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 r
    have only (p : Gap ([] : List Junction)) : p = g := by
      apply Fin.ext
      have hp := p.isLt
      have hg := g.isLt
      simp only [List.length_nil] at hp hg
      omega
    have sameP := only p
    have sameQ := only q
    exact Segment.visibleGapsHaveSpanPhase_of_endpoint_span checked
      (sameP ▸ atL.symm) (sameQ ▸ atR.symm)
  have length := List.length_pos_of_ne_nil empty
  by_cases initial : g = 0
  · subst g
    let j : Fin word.length := ⟨0,length⟩
    have right := GapEdgeHasAnchor.of_incident_top checked top (b := false)
      (j := j) (Or.inl rfl) (by rfl)
    apply fromEnd (right.spanEdgeAnchor checked phase)
    intro cover
    obtain ⟨cut⟩ := cutOfUncovered cover
    exact Or.inl (cut.span_edge_at_initial_endpoint order injective)
  by_cases final : g = Fin.last word.length
  · subst g
    let j : Fin word.length := ⟨word.length-1,by omega⟩
    have last : j.succ = Fin.last word.length := Fin.ext (by change word.length-1+1=word.length; omega)
    have index : j.val + 1 = word.length := congrArg Fin.val last
    have atStart : markerPoint j = (Fin.last word.length).castSucc := Fin.ext index
    let b := goingRight word word.length
    have marker : x (markerPoint j) =
        if b then x (gapLeft word (Fin.last word.length)) else x (gapRight word (Fin.last word.length)) := by
      rw [atStart]
      let g := Fin.last word.length
      change x g.castSucc = if b then x (if b then g.castSucc else g.succ)
        else x (if b then g.succ else g.castSucc)
      cases b <;> rfl
    have inside := (GapEdgeHasAnchor.of_incident_top checked top (Or.inr last.symm) marker).spanEdgeAnchor checked phase
    apply fromEnd inside
    intro cover
    obtain ⟨cut⟩ := cutOfUncovered cover
    have outside := cut.span_edge_at_final_endpoint order injective
    change (if b then (seg (Fin.last word.length)).spanRight = x (Fin.last word.length).succ
      else (seg (Fin.last word.length)).spanLeft = x (Fin.last word.length).succ) at outside
    apply Or.inl
    let g := Fin.last word.length
    change if !b then (seg g).spanLeft = x (if b then g.castSucc else g.succ)
      else (seg g).spanRight = x (if b then g.succ else g.castSucc)
    cases dir : b <;> simpa [dir,g] using outside
  exact visibleGapsHaveSpanPhase_of_nonterminal_top checked initial final top phase

/-- Span parity of all maximal gaps follows from visible phases for
the proper lower components. -/
theorem checkedSpanSides_of_lower_visible_phases (word : List Junction)
    (lower : ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height),
      check (drawWord x height) = true → ∀ s : Segment (drawWord x height),
        ¬ s.IsTop → s.VisibleGapsHaveSpanPhase order injective) :
    CheckedSpanSides word := by
  intro x height order injective checked g top
  apply (visibleGapsHaveSpanPhase_of_top checked top ?_).spanSidesOpposite checked
  intro child inside
  apply lower x height order injective checked
  intro isTop
  have same := isTop _ inside
  have low := (mem_belowHeight.mp child.val.runMem).2
  exact low.ne (congrArg Segment.height same)


end MapFolding.ComponentAssembly
