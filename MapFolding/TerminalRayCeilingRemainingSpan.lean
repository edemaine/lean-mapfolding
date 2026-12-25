import MapFolding.TerminalRayCeilingPhaseCerts

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- A spanning gap or an anchored covered ceiling with certified
lower components supplies a phase for the upper boundary. -/
inductive SpanPhaseCertificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Segment (drawWord x height) → Prop
  | noInternalRays (root : Segment (drawWord x height))
      (empty : raysWithin order injective root = ∅) :
      SpanPhaseCertificate order injective root
  | spanning (g : Gap word)
      (left : (gapSegment order injective g).spanLeft = x (gapLeft word g))
      (right : (gapSegment order injective g).spanRight = x (gapRight word g)) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | coveredTurn {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (covered : GapCovered x height g) {j : Fin word.length}
      (turn : (word.get j).switchWalls = false) (incident : IncidentCut chain.lowerColumns g j)
      (children : ∀ t, SpanPhaseCertificate order injective (chain.component t).val.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | coveredEdge {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (covered : GapCovered x height g)
      (aligned : (gapSegment order injective g).spanLeft = x (gapLeft word g) ∨
        (gapSegment order injective g).spanRight = x (gapRight word g))
      (children : ∀ t, SpanPhaseCertificate order injective (chain.component t).val.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)

  | anchoredEdges (g : Gap word) (anchors : ∀ b, GapEdgeHasAnchor order injective g b)
      (children : ∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          SpanPhaseCertificate order injective child.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)
  | spanAndAnchor (g : Gap word) (b : Bool) (anchor : GapEdgeHasAnchor order injective g b)
      (span : (gapSegment order injective g).SpanSidesOpposite)
      (children : ∀ child : LowerComponent (gapSegment order injective g),
        child.val.ofBelowHeight.Within (gapSegment order injective g) →
          SpanPhaseCertificate order injective child.val.ofBelowHeight) :
      SpanPhaseCertificate order injective (gapSegment order injective g)


theorem SpanPhaseCertificate.visibleGapsHaveSpanPhase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {root : Segment (drawWord x height)} (cert : SpanPhaseCertificate order injective root)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    root.VisibleGapsHaveSpanPhase order injective := by
  induction cert with
  | noInternalRays root empty =>
    exact visibleGapsHaveSpanPhase_of_no_internal_rays order injective checked root empty
  | spanning _ left right => exact Segment.visibleGapsHaveSpanPhase_of_endpoint_span checked left right
  | coveredTurn chain covered turn incident _ ih =>
    exact chain.visibleGapsHaveSpanPhase_of_turn_port stations checked covered turn incident ih
  | coveredEdge chain covered aligned _ ih =>
    exact chain.visibleGapsHaveSpanPhase_of_aligned_edge stations checked covered ih aligned
  | anchoredEdges _ anchors _ ih =>
    exact visibleGapsHaveSpanPhase_of_edge_anchors checked
      ((anchors true).spanEdgeAnchor checked ih) ((anchors false).spanEdgeAnchor checked ih)
  | spanAndAnchor _ _ anchor span _ ih =>
    exact visibleGapsHaveSpanPhase_of_span_and_one_anchor checked (anchor.spanEdgeAnchor checked ih) span ih

/-- A final turn can use the attaching child's visible phase even
when the incident gap lies below the child root. -/
structure UncoveredFinalTurnWithChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  cut : CeilingCut x (Fin.last word.length)
  turn : Fin word.length
  last : turn.succ = Fin.last word.length
  noRay : (word.get turn).switchWalls = false
  child : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : child.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : (gapSegment order injective turn.castSucc).Within child.val.ofBelowHeight

/-- An uncovered final turn may inherit a visible phase from a
certificate for its attaching child. -/
structure FinalTurnWithChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) extends UncoveredFinalTurnWithChild order injective where
  phase : SpanPhaseCertificate order injective child.val.ofBelowHeight

theorem FinalTurnWithChildPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnWithChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    (gapSegment order injective (Fin.last word.length)).SpanSidesOpposite := by
  obtain ⟨⟨cut,j,last,turn,child,inside,attaches⟩,cert⟩ := shape
  let root := child.val.ofBelowHeight
  have phase := cert.visibleGapsHaveSpanPhase stations checked
  have lower : root.height < height (gapRun word j.succ) := by
    have below := (mem_belowHeight.mp child.val.runMem).2
    change root.height < (gapSegment order injective (Fin.last word.length)).height at below
    rw [← last] at below
    simpa only [Segment.height, gapSegment_height] using below
  have orient (s : WordPoint word) (edge : x s = root.spanRight) :
      (s.val + 1) % 2 = rightEndParity word (Fin.last word.length) := by
    rw [← last]
    exact Segment.span_phase_at_turn stations checked turn (Or.inl ⟨rfl, rfl⟩) lower attaches phase edge
  apply cut.spanSidesOpposite_of_final_turn order injective stations checked last turn child inside attaches
  intro p atP
  have index : j.val + 1 = word.length := congrArg Fin.val last
  change p.val % 2 = (j.val + 1) % 2
  cases dir : goingRight word word.length
  · have right : x p = root.spanRight := by
      simpa only [dir, Bool.false_eq_true, ite_false, root, spans_ofBelowHeight] using atP
    have side := orient p right
    simp [rightEndParity, dir] at side
    omega
  · have left : x p = root.spanLeft := by
      simpa only [dir, ite_true, root, spans_ofBelowHeight] using atP
    obtain ⟨s,right⟩ := span_right_word_point order injective root
    have side := orient s right
    have distinct := phase.spanSidesOpposite checked p s left right
    simp [rightEndParity, dir] at side
    omega

/-- An uncovered initial turn can use a certified attaching child
without requiring its incident gap to be the child's root. -/
structure InitialTurnWithChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  cut : CeilingCut x (0 : Gap word)
  turn : Fin word.length
  first : turn.castSucc = 0
  noRay : (word.get turn).switchWalls = false
  child : LowerComponent (gapSegment order injective (0 : Gap word))
  inside : child.val.ofBelowHeight.Within (gapSegment order injective (0 : Gap word))
  attaches : (gapSegment order injective turn.succ).Within child.val.ofBelowHeight
  phase : SpanPhaseCertificate order injective child.val.ofBelowHeight

theorem InitialTurnWithChildPhase.spanSidesOpposite
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : InitialTurnWithChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    (gapSegment order injective (0 : Gap word)).SpanSidesOpposite := by
  obtain ⟨cut,j,first,turn,child,inside,attaches,cert⟩ := shape
  let g : Gap word := 0
  let roof := gapSegment order injective g
  have heading : goingRight word 0 = true := rfl
  have left := cut.span_edge_at_initial_endpoint order injective
  have turning : goingRight word j.succ.val = false := by
    have opposite := travel_reverses_at_turn turn
    change goingRight word j.succ.val = !goingRight word j.castSucc.val at opposite
    simpa [first, show goingRight word 0 = true from heading] using opposite
  have theTurn : gapRight word g = markerPoint j := by
    have index : j.val = 0 := congrArg Fin.val first
    apply Fin.ext
    simp [gapRight, heading, markerPoint, g, index]
  have lowerTurn : gapRight word j.succ = markerPoint j := by
    unfold gapRight
    rw [turning]
    rfl
  have width := order.gaps j.succ
  have bound := span_bounds attaches
  have meets : child.val.spanLeft < roof.right ∧ roof.right ≤ child.val.spanRight := by
    rw [(spans_ofBelowHeight child.val).1, (spans_ofBelowHeight child.val).2] at bound
    change child.val.spanLeft < x (gapRight word g) ∧ x (gapRight word g) ≤ child.val.spanRight
    rw [theTurn, ← lowerTurn]
    exact ⟨bound.1.trans_lt width, bound.2⟩
  have right := (span_edges_of_reaching_child checked child inside).2 meets
  have below : child.val.ofBelowHeight.height < height (gapRun word g) := by
    have low := (mem_belowHeight.mp child.val.runMem).2
    change child.val.ofBelowHeight.height < roof.height at low
    simpa only [roof, Segment.height, gapSegment_height] using low
  intro a b atA atB
  have lo := RayStationStack.coincident_point_parity order injective stations checked (atA.trans left)
  have hi := Segment.span_phase_at_turn stations checked turn (Or.inr ⟨rfl,first.symm⟩) below attaches
    (cert.visibleGapsHaveSpanPhase stations checked) (atB.trans (right.trans (spans_ofBelowHeight _).2.symm))
  have high : (b.val + 1) % 2 = 0 := by
    simpa only [rightEndParity, Fin.val_zero, heading, ite_true, Nat.zero_mod] using hi
  change a.val % 2 = 0 at lo
  omega

/-- The span parity cases left after the endpoint, empty-cut, turn-only
and straddling-component arguments. -/
def RemainingSpanSides (word : List Junction) : Prop :=
  ∀ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (_checked : check (drawWord x height) = true) (g : Gap word),
    (gapSegment order injective g).IsTop →
    ¬ SpanPhaseCertificate order injective (gapSegment order injective g) →
    (∀ (first : Bool) (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent _checked (gapSegment order injective a) = topComponent _checked (gapSegment order injective b)) →
      g ∈ blocks.columns i → ¬ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i))))) →
    (IsStation word (gapLeft word g) ∨ IsStation word (gapRight word g)) →
    (∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] → g ≠ Fin.last _) →
    (∀ pre r, drawWord x height = pre ++ [r] → pre ≠ [] → r.marks = [] →
      GapCovered x height g → g ≠ Fin.last word.length) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterRay order injective)) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnAfterUnblockedRay x height)) →
    (g = Fin.last word.length → ¬ Nonempty (FinalTurnWithChildPhase order injective)) →
    (g = 0 → ¬ Nonempty (InitialTurnBeforeRay order injective)) →
    (g = 0 → ¬ Nonempty (InitialTurnBeforeUnblockedRay x height)) →
    (g = 0 → ¬ Nonempty (InitialTurnWithChildPhase order injective)) →
    (∀ head tail, drawWord x height = head :: tail →
      (GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) → g ≠ 0) →
    (¬ GapCovered x height g → (g = 0 ∨ g = Fin.last word.length)) →
    (¬ GapCovered x height g → g = 0 →
      ∀ j : Fin word.length, j.castSucc = 0 → (word.get j).switchWalls = false) →
    (∀ s : List Junction, s.length < word.length → CheckedSpanSides s) →
    (gapSegment order injective g).SpanSidesOpposite

theorem checkedSpanSides_of_remaining_step
    {word : List Junction} (remaining : RemainingSpanSides word)
    (shorter : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    CheckedSpanSides word := by
  intro x height order injective checked g maximal
  let roof := gapSegment order injective g
  have stations : ∀ {s t}, IsStation word s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  by_cases anchored : SpanPhaseCertificate order injective roof
  · exact (anchored.visibleGapsHaveSpanPhase stations checked).spanSidesOpposite checked
  by_cases blockCase : ∃ (first : Bool) (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) ∧
      g ∈ blocks.columns i ∧ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i))))
  · obtain ⟨first,blocks,i,top,gm,reason⟩ := blockCase
    rcases reason with turns | straddles | certificate | ⟨shape,ends⟩
    · have visible := Blocks.visibleGapsHaveSpanPhase_of_internal_turns stations checked top gm maximal turns
      exact visible.spanSidesOpposite checked
    · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal straddles
    · exact Blocks.HasCoveredCeilingSpanCertificate.spanSidesOpposite blocks certificate stations checked
    · exact blocks.spanSidesOpposite_of_covered_ceiling_end_parities stations checked top gm maximal shape ends
  have remainingBlock first (blocks : Blocks first x) i
      (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
      (gm : g ∈ blocks.columns i) :
      ¬ (blocks.InternalTurns i ∨ blocks.WordEndsStraddle i ∨
        blocks.HasCoveredCeilingSpanCertificate i order injective g ∨
        (blocks.HasCoveredCeilingWithEndParities i order injective g ∧
          (WordEndsToOneSide x g ∨ (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i)))) :=
    fun reason => blockCase ⟨first,blocks,i,top,gm,reason⟩
  by_cases station : IsStation word (gapLeft word g) ∨ IsStation word (gapRight word g)
  swap
  · have lStation : ¬ IsStation word (gapLeft word g) := fun h => station (Or.inl h)
    have rStation : ¬ IsStation word (gapRight word g) := fun h => station (Or.inr h)
    obtain ⟨j,left,jRay⟩ := RayParity.exists_ray_of_not_station lStation
    obtain ⟨k,right,kRay⟩ := RayParity.exists_ray_of_not_station rStation
    have jEnd : markerPoint j = g.castSucc ∨ markerPoint j = g.succ := by
      cases travel : goingRight word g.val
      · exact Or.inr (by simpa [gapLeft,travel] using left)
      · exact Or.inl (by simpa [gapLeft,travel] using left)
    have kEnd : markerPoint k = g.castSucc ∨ markerPoint k = g.succ := by
      cases travel : goingRight word g.val
      · exact Or.inl (by simpa [gapRight,travel] using right)
      · exact Or.inr (by simpa [gapRight,travel] using right)
    exact Segment.spanSidesOpposite_of_ray_endpoints stations checked jRay kRay
      (height_eq_of_endpoint_marker jRay jEnd).le (height_eq_of_endpoint_marker kRay kEnd).le
      (congrArg x left.symm) (congrArg x right.symm)
  by_cases final : ∃ pre r keep m, drawWord x height = pre ++ [r] ∧ r.marks = keep ++ [m] ∧
      g = Fin.last word.length
  · obtain ⟨pre,r,keep,m,drawn,marks,rfl⟩ := final
    have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
    subst word
    obtain ⟨blocks,top⟩ := exists_blocks false order injective stations checked
    let i := blocks.index (Fin.last (RayDiagram.word (pre ++ [r])).length)
    have gm : Fin.last _ ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have highest {p : Gap (RayDiagram.word (pre ++ [r]))} (pm : p ∈ blocks.columns i) (ne : p ≠ Fin.last _) :
        height (gapRun _ p) < height (gapRun _ (Fin.last _)) := by
      have same := (top p (Fin.last _)).mp (blocks.mem_columns.mp pm).symm
      have inside := within_topComponent checked (gapSegment order injective p)
      rw [same, ← maximal _ (within_topComponent checked _)] at inside
      have low := lt_of_le_of_ne inside.height_le
        (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
      simpa only [Segment.height,gapSegment_height] using low
    exact blocks.spanSidesOpposite_of_marked_final_gap stations checked top drawn marks gm highest shorter
  have notMarked : ∀ pre r keep m, drawWord x height = pre ++ [r] → r.marks = keep ++ [m] →
      g ≠ Fin.last word.length := fun pre r keep m drawn marks atEnd => final ⟨pre,r,keep,m,drawn,marks,atEnd⟩
  by_cases finalTurn : ∃ pre r, drawWord x height = pre ++ [r] ∧ pre ≠ [] ∧ r.marks = [] ∧
      GapCovered x height g ∧ g = Fin.last word.length
  · obtain ⟨pre,r,drawn,nonempty,unmarked,covered,rfl⟩ := finalTurn
    have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
    subst word
    exact spanSidesOpposite_of_covered_unmarked_final stations checked drawn nonempty unmarked maximal covered shorter
  have notFinalTurn pre r (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ [])
      (unmarked : r.marks = []) (covered : GapCovered x height g) (eq : g = Fin.last word.length) : False :=
    finalTurn ⟨pre,r,drawn,nonempty,unmarked,covered,eq⟩

  by_cases rayAnchored : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterRay order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := rayAnchored
    exact shape.spanSidesOpposite stations checked maximal shorter
  have notRayAnchored (atEnd : g = Fin.last word.length) (shape : Nonempty (FinalTurnAfterRay order injective)) :
      False := rayAnchored ⟨atEnd,shape⟩
  by_cases unblockedAnchor : g = Fin.last word.length ∧ Nonempty (FinalTurnAfterUnblockedRay x height)
  · obtain ⟨rfl,⟨shape⟩⟩ := unblockedAnchor
    exact shape.spanSidesOpposite stations checked maximal shorter
  have notUnblockedAnchor (atEnd : g = Fin.last word.length)
      (shape : Nonempty (FinalTurnAfterUnblockedRay x height)) : False := unblockedAnchor ⟨atEnd,shape⟩
  by_cases childAnchored : g = Fin.last word.length ∧ Nonempty (FinalTurnWithChildPhase order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := childAnchored
    exact shape.spanSidesOpposite stations checked
  have noChildAnchor (atEnd : g = Fin.last word.length)
      (shape : Nonempty (FinalTurnWithChildPhase order injective)) : False :=
    childAnchored ⟨atEnd,shape⟩
  by_cases initialRayAnchored : g = 0 ∧ Nonempty (InitialTurnBeforeRay order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialRayAnchored
    exact shape.spanSidesOpposite checked maximal shorter
  have notInitialRayAnchored (atStart : g = 0)
      (shape : Nonempty (InitialTurnBeforeRay order injective)) : False :=
    initialRayAnchored ⟨atStart,shape⟩
  by_cases initialUnblockedAnchor : g = 0 ∧ Nonempty (InitialTurnBeforeUnblockedRay x height)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialUnblockedAnchor
    exact shape.spanSidesOpposite checked maximal shorter
  have notInitialUnblockedAnchor (atStart : g = 0)
      (shape : Nonempty (InitialTurnBeforeUnblockedRay x height)) : False := initialUnblockedAnchor ⟨atStart,shape⟩
  by_cases initialChildAnchored : g = 0 ∧ Nonempty (InitialTurnWithChildPhase order injective)
  · obtain ⟨rfl,⟨shape⟩⟩ := initialChildAnchored
    exact shape.spanSidesOpposite stations checked
  have noInitialChildAnchor (atStart : g = 0)
      (shape : Nonempty (InitialTurnWithChildPhase order injective)) : False :=
    initialChildAnchored ⟨atStart,shape⟩
  by_cases initialCoveredOrMarked : ∃ head tail, drawWord x height = head :: tail ∧
      (GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) ∧ g = 0
  · obtain ⟨head,tail,drawn,initial,rfl⟩ := initialCoveredOrMarked
    exact spanSidesOpposite_of_initial_covered_or_marked order injective checked drawn maximal initial shorter
  have notInitialCoveredOrMarked head tail (drawn : drawWord x height = head :: tail)
      (initial : GapCovered x height (0 : Gap word) ∨ head.marks ≠ []) (atStart : g = 0) : False :=
    initialCoveredOrMarked ⟨head,tail,drawn,initial,atStart⟩
  by_cases endGap : g = 0 ∨ g = Fin.last word.length
  swap
  · by_cases covered : GapCovered x height g
    · exact remaining x height order injective stations checked g maximal anchored remainingBlock station notMarked notFinalTurn notRayAnchored notUnblockedAnchor noChildAnchor notInitialRayAnchored notInitialUnblockedAnchor noInitialChildAnchor
        notInitialCoveredOrMarked
        (fun uncovered => (uncovered covered).elim) (fun uncovered => (uncovered covered).elim) shorter
    · exact spanSidesOpposite_of_uncovered_nonterminal order injective stations checked maximal
        covered (fun eq => endGap (Or.inl eq)) (fun eq => endGap (Or.inr eq)) shorter
  by_cases initial : ∃ j : Fin word.length, j.castSucc = 0 ∧ (word.get j).switchWalls = true ∧
      g = 0 ∧ ¬ GapCovered x height g
  · obtain ⟨j,jZero,jRay,rfl,uncovered⟩ := initial
    obtain ⟨blocks,top⟩ := exists_blocks false order injective stations checked
    let i := blocks.index (0 : Gap word)
    have gm : (0 : Gap word) ∈ blocks.columns i := blocks.mem_columns.mpr rfl
    have highest (p : Gap word) (pm : p ∈ blocks.columns i) (ne : p ≠ 0) :
        height (gapRun word p) < height (gapRun word (0 : Gap word)) := by
      have same := (top p (0 : Gap word)).mp (blocks.mem_columns.mp pm).symm
      have inside := within_topComponent checked (gapSegment order injective p)
      rw [same, ← maximal _ (within_topComponent checked _)] at inside
      have low := lt_of_le_of_ne inside.height_le
        (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
      simpa only [Segment.height,gapSegment_height] using low
    obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered highest
    exact cut.spanSidesOpposite_of_initial_ray order injective stations checked jZero jRay
  exact remaining x height order injective stations checked g maximal anchored remainingBlock station notMarked notFinalTurn notRayAnchored notUnblockedAnchor noChildAnchor notInitialRayAnchored notInitialUnblockedAnchor noInitialChildAnchor
    notInitialCoveredOrMarked (fun _ => endGap) (fun openGap zero j start => Bool.eq_false_iff.mpr
      (fun ray => initial ⟨j,start,ray,zero,openGap⟩)) shorter

theorem checkedSpanSides_iff_remaining :
    (∀ word, CheckedSpanSides word) ↔ ∀ word, RemainingSpanSides word := by
  constructor
  · intro all word x height order injective _ checked g maximal
    intros
    exact all word x height order injective checked g maximal
  · intro remaining word
    induction word using (measure (fun w : List Junction => w.length)).wf.induction with
    | h word ih => exact checkedSpanSides_of_remaining_step (remaining word) ih

/-- For a covered maximal final gap, orders and span parities for
shorter words give both induction properties for this component. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_of_smaller_span_parities
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short)
    (smallerParity : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides short) :
    blocks.HasCheckedComponentOrder order injective i ∧ (gapSegment order injective (Fin.last _)).SpanSidesOpposite := by
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have gm : ceiling ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have lower (p : Gap long) (pm : p ∈ chain.lowerColumns) :
      height (gapRun long p) < height (gapRun long ceiling) := by
    simpa only [Segment.height, gapSegment_height] using
      ((chain.mem_lowerColumns_iff_within checked).mp pm).1
  have highest {q : Gap long} (qm : q ∈ blocks.columns i) (ne : q ≠ ceiling) :
      height (gapRun long q) < height (gapRun long ceiling) :=
    lower q ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have parity := chain.child_span_parity_of_top_final_ray stations checked drawn whole marks maximal smallerParity
  exact ⟨blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_span_parity stations checked top
    drawn marks chain columns covered parity smaller, chain.spanSidesOpposite_of_children checked covered parity⟩

/-- Reassemble a covered terminal gap whose lower exterior
ports enter from the left. The clipped prefix supplies the child
orders, including comparisons at contacts on the same folded side. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    (noLowerExit : ∀ {j : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → leftTunnelColumn _ j ∉ chain.lowerColumns)
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have gm : ceiling ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have lower (p : Gap long) (pm : p ∈ chain.lowerColumns) :
      height (gapRun long p) < height (gapRun long ceiling) := by
    simpa only [Segment.height, gapSegment_height] using
      ((chain.mem_lowerColumns_iff_within checked).mp pm).1
  have highest {q : Gap long} (qm : q ∈ blocks.columns i) (ne : q ≠ ceiling) :
      height (gapRun long q) < height (gapRun long ceiling) :=
    lower q ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨children, facing⟩ := chain.exists_facing_child_orders_of_top_final_ray
    stations checked drawn whole marks maximal smaller
  let sections := chain.sections first stations checked
  let ports : Set (Fin long.length) := {j | blocks.index j.castSucc ≠ blocks.index j.succ ∧
    blocks.index (rightTunnelColumn long j) = i ∧ rightTunnelColumn long j ≠ ceiling}
  have atStart (j : Fin long.length) (requested : j ∈ ports) :
      rightTunnelColumn long j ∈ sections.part 0 ∧ ¬ RetainedCut (sections.part 0) j := by
    obtain ⟨cross, enters, different⟩ := requested
    have member := blocks.mem_columns.mpr enters.symm
    have low := (Finset.mem_insert.mp (columns ▸ member)).resolve_left different
    let child := sections.index (rightTunnelColumn long j)
    have owned : chain.Owns child (rightTunnelColumn long j) :=
      (chain.mem_sections_part (first := first) stations checked).mp (sections.mem_part.mpr ⟨low,rfl⟩)
    obtain ⟨ray, _, t, left, right, _⟩ := blocks.atBoundary j cross
    obtain ⟨lastLeft, firstRight⟩ := adjacent_ray_gaps j ray
    have before : blocks.index (leftTunnelColumn long j) < blocks.index ceiling := by
      rw [← (blocks.mem_columns.mp gm), ← enters, left, right]
      exact Nat.lt_succ_self _
    have reaches : x (gapLeft long (rightTunnelColumn long j)) ≤ x (gapLeft long ceiling) := by
      rw [firstRight, ← lastLeft]
      exact blocks.geometricOrder before
    have atFirst := (chain.owner_at_ceiling_end checked owned).1 reaches
    refine ⟨sections.mem_part.mpr ⟨low,atFirst⟩, ?_⟩
    intro both
    have leftMem : j.castSucc ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (sections.mem_part.mp both.1).1
    have rightMem : j.succ ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (sections.mem_part.mp both.2).1
    exact cross ((blocks.mem_columns.mp leftMem).symm.trans (blocks.mem_columns.mp rightMem))
  obtain ⟨walls, nesting, enclosed, free⟩ := chain.exists_outermost_order_with_left_ports stations checked
    children facing (no_lower_cut_at_final_ray (pre := pre) marks height chain.lowerColumns lower)
    ports atStart
  let castWalls : PartialWallOrder first long.get (blocks.columns i) := columns.symm ▸ walls
  have coords : castWalls.coord = walls.coord := by
    generalize blocks.columns i = cols at columns castWalls
    subst cols
    rfl
  have exposedCast (side : Nat) (p : Wall long.length) :
      castWalls.Exposed side p ↔ walls.Exposed side p := by
    generalize blocks.columns i = cols at columns castWalls
    subst cols
    rfl
  have encloses (p : Gap long) (pm : p ∈ blocks.columns i) (ne : p ≠ ceiling) :
      InsideTunnel (coordinateInterval castWalls.coord p) (coordinateInterval castWalls.coord ceiling) := by
    rw [coords]
    exact enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  have noExit {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn long j) = i) : False := by
    have pm := blocks.mem_columns.mpr exit.symm
    rcases Finset.mem_insert.mp (columns ▸ pm) with roof | low
    · obtain ⟨k, crosses, lower⟩ := blocks.exists_lower_exit_at_covered_ceiling chain stations checked
        top covered cross roof
      exact noLowerExit crosses lower
    · exact noLowerExit cross low
  let result : blocks.LocalWallOrder height i :=
    ⟨castWalls, by
      intro p q pm qm ov low
      rw [coords]
      exact nesting (columns ▸ pm) (columns ▸ qm) ov low, by
      intro j cross p incident pm a
      by_cases roof : p = ceiling
      · subst p
        exact castWalls.exposed_of_enclosing gm encloses _ a
      · have port : p = leftTunnelColumn long j ∨ p = rightTunnelColumn long j := by
          cases travel : goingRight long j.val <;>
            simpa [GapIncident,leftTunnelColumn,rightTunnelColumn,travel,or_comm] using incident
        have right := port.resolve_left (fun eq => noExit cross (eq ▸ (blocks.mem_columns.mp pm).symm))
        subst p
        exact (exposedCast _ _).mpr (free j ⟨cross,(blocks.mem_columns.mp pm).symm,roof⟩ a)⟩
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest) result encloses
    (fun _ cross _ exit => (noExit cross exit).elim)

/-- If every exterior port is on the terminal gap itself, they
cannot form a facing pair. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_ceiling_ports
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) n)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    (ceilingPorts : ∀ {j : Fin (RayDiagram.word (pre ++ [r])).length} {p},
      blocks.index j.castSucc ≠ blocks.index j.succ →
      GapIncident p j → p ∈ blocks.columns i → p = Fin.last _)
    (smaller : ∀ short : List Junction, short.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports stations checked top
    drawn marks chain columns covered _ smaller
  intro j cross low
  have member := columns.symm ▸ Finset.mem_insert_of_mem low
  have incident : GapIncident (leftTunnelColumn _ j) j := by
    cases travel : goingRight (RayDiagram.word (pre ++ [r])) j.val <;>
      simp [leftTunnelColumn, GapIncident, travel]
  have port := ceilingPorts cross incident member
  have below := (chain.mem_lowerColumns_iff_within checked).mp low
  rw [port] at below
  exact (lt_irrefl _) below.1


end MapFolding.ComponentAssembly
