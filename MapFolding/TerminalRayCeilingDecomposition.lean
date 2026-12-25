import MapFolding.TerminalRayCeilingSublevel

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {m : Nat}


section

open TunnelWallOrder

variable {b a : Gap word}

/-- At an attaching turn, an exterior port reaching the roof also
reaches the inner tunnel when it starts on the outside of the turn. -/
private theorem exterior_ports_fit_of_rising_to_ceiling
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (clear : ConnectorsClear (drawWord x height))
    (lower : (gapSegment order injective b).height < (gapSegment order injective g).height) :
    let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)
    (∀ {j k p}, (word.get j).switchWalls = false → IncidentCut cols g j → ¬ RetainedCut (insert g cols) k →
      GapIncident p k → p ∈ cols → j.val % 2 = k.val % 2 →
      p = portColumn g j ∨ Rising x height p g ∧
        ((x (gapLeft word p) < x (markerPoint j) ∧ gapLeft word g = markerPoint j) ∨
          (x (markerPoint j) < x (gapRight word p) ∧ gapRight word g = markerPoint j))) →
    ExteriorPortsFit cols g (FitsInBase order injective b a) := by
  dsimp only
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)
  intro ports j k p cut leaves inc pm page
  have low {q : Gap word} (mem : q ∈ cols) : height (gapRun word q) < height (gapRun word g) := by
    simpa only [Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le.trans_lt lower
  have absent : g ∉ cols := fun mem => (lt_irrefl _) (low mem)
  have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => low) j cut
  have ends : (word.get j).switchWalls = false ∧
      turnOuter word.get j = g ∧ turnInner word.get j = portColumn g j := by
    by_cases left : j.castSucc = g
    · rw [ite_eq_left left] at kind
      change word[j.val] = .east at kind
      simp [kind, Junction.switchWalls, turnOuter, turnInner, portColumn, left]
    · rw [ite_eq_right left] at kind
      change word[j.val] = .west at kind
      have right : j.succ = g := (cut.resolve_left fun atRoof => left atRoof.1).1
      simp [kind, Junction.switchWalls, turnOuter, turnInner, portColumn, left, right]
  rcases ports ends.1 cut leaves inc pm page with same | ⟨rises, outside⟩
  · exact Or.inl same
  have path := rising_to_inner_of_outside order injective (fun {_ _} => stations) clear ends.1
    (ends.2.1.symm ▸ rises) (ends.2.1.symm ▸ outside)
  exact Or.inr ⟨mem_sublevelColumns.mp pm, Or.inl (ends.2.2 ▸ path)⟩

/-- At the visible end of the first gap, a rising path can stay on
one side of the station as long as no gap of the path crosses it. -/
private theorem rising_stays_at_visible_end {p q : Gap word} {line : Nat}
    (path : Rising x height p q)
    (clear : ∀ {r}, Rising x height p r → Relation.ReflTransGen (RisingOverlap x height) r q →
      ¬ (x (gapLeft word r) < line ∧ line < x (gapRight word r))) :
    (line ≤ x (gapLeft word p) → line ≤ x (gapLeft word q)) ∧
      (x (gapRight word p) ≤ line → x (gapRight word q) ≤ line) := by
  have advance {i r : Gap word} (overlap : GapOverlap x i r)
      (noCross : ¬ (x (gapLeft word r) < line ∧ line < x (gapRight word r))) :
      (line ≤ x (gapLeft word i) → line ≤ x (gapLeft word r)) ∧
        (x (gapRight word i) ≤ line → x (gapRight word r) ≤ line) := by
    constructor
    · exact fun before => le_of_not_gt fun after => noCross ⟨after, before.trans_lt overlap.1⟩
    · exact fun before => le_of_not_gt fun after => noCross ⟨overlap.2.trans_le before, after⟩
  induction path with
  | single edge => exact advance edge.1 (clear (.single edge) .refl)
  | tail earlier edge ih =>
    have step := advance edge.1 (clear (.tail earlier edge) .refl)
    have prev := ih (fun {_} walk suffix => clear walk (.tail suffix edge))
    exact ⟨fun before => step.1 (prev.1 before), fun before => step.2 (prev.2 before)⟩

private theorem outside_of_visible_rising_port
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j k : Fin word.length} {p : Gap word} (atG : GapIncident g j) (atP : GapIncident p k)
    (jTurn : (word.get j).switchWalls = false)
    (aligned : rightEndParity word p = rightEndParity word g)
    (different : j ≠ k) (page : j.val % 2 = k.val % 2) (path : Rising x height p g)
    (visible : ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      x (gapLeft word q) ≤ x (markerPoint k) → x (markerPoint k) ≤ x (gapRight word q) →
      height (gapRun word q) ≤ height (gapRun word p)) :
    (x (gapLeft word p) < x (markerPoint j) ∧ gapLeft word g = markerPoint j) ∨
      (x (markerPoint j) < x (gapRight word p) ∧ gapRight word g = markerPoint j) := by
  let seg := gapSegment order injective
  have atRight : gapRight word g = markerPoint j ↔ gapRight word p = markerPoint k := by
    rw [right_end_iff_parity atG, right_end_iff_parity atP, aligned, page]
  have noCross {q : Gap word} (rises : Rising x height p q)
      (suffix : Relation.ReflTransGen (RisingOverlap x height) q g) :
      ¬ (x (gapLeft word q) < x (markerPoint k) ∧ x (markerPoint k) < x (gapRight word q)) := by
    rintro ⟨left, right⟩
    have own : (seg q).Within (seg g) := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp suffix with eq | rest
      · exact eq ▸ Within.refl _
      · exact Rising.within order injective rest
    exact rises.height_lt.not_ge (visible q own left.le right.le)
  have stays := rising_stays_at_visible_end path (fun {_} => noCross)
  have distinct : x (markerPoint j) ≠ x (markerPoint k) :=
    fun eq => different (markerPoint_injective (stations (station_of_turn jTurn) eq))
  rcases incident_end atG with gLeft | gRight
  · have pLeft : gapLeft word p = markerPoint k := (incident_end atP).resolve_right fun pRight => by
      have same := gLeft.trans (atRight.mpr pRight).symm
      exact (order.gaps g).ne (congrArg x same)
    have le := stays.1 (congrArg x pLeft).ge
    rw [gLeft] at le
    refine Or.inl ⟨?_, gLeft⟩
    rw [pLeft]
    exact lt_of_le_of_ne le (Ne.symm distinct)
  · have pRight := atRight.mp gRight
    have le := stays.2 (congrArg x pRight).le
    rw [gRight] at le
    refine Or.inr ⟨?_, gRight⟩
    rw [pRight]
    exact lt_of_le_of_ne le distinct

/-- All turns that leave a sublevel have the indicated right-end
parity on their retained gap. -/
def ExteriorTurnsHavePhase (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g : Gap word) (phase : Nat) : Prop :=
  ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k → GapIncident p k →
    (gapSegment order injective p).Within (gapSegment order injective g) →
    (word.get k).switchWalls = false → rightEndParity word p = phase

private theorem visible_exterior_turn
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {k : Fin word.length} {p : Gap word}
    (outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k) (inc : GapIncident p k)
    (own : (gapSegment order injective p).Within (gapSegment order injective g))
    (turn : (word.get k).switchWalls = false) :
    ∀ q : Gap word, (gapSegment order injective q).Within (gapSegment order injective g) →
      x (gapLeft word q) ≤ x (markerPoint k) → x (markerPoint k) ≤ x (gapRight word q) →
      height (gapRun word q) ≤ height (gapRun word p) := by
  let seg := gapSegment order injective
  have above {r : Gap word} (rm : ¬ (seg r).Within (seg g)) (overlap : GapOverlap x r p) :
      (seg g).height < height (gapRun word r) := by
    by_contra! le
    have connected : ConnectedBelow (seg g).height (seg r) (seg p) :=
      ConnectedBelow.of_overlap (by simpa only [seg, Segment.height, gapSegment_height] using le)
        own.height_le overlap
    exact rm (connected.trans own)
  have geom := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases inc with rfl | rfl
  · have low := above (r := k.succ) (fun ownR => outside
        ⟨mem_sublevelColumns.mpr own, mem_sublevelColumns.mpr ownR⟩) geom.symm
    exact visible_lower_port_of_turn (fun {_ _} => stations) checked turn (Or.inl ⟨rfl, rfl⟩) low
  · have low := above (r := k.castSucc) (fun ownR => outside
        ⟨mem_sublevelColumns.mpr ownR, mem_sublevelColumns.mpr own⟩) geom
    exact visible_lower_port_of_turn (fun {_ _} => stations) checked turn (Or.inr ⟨rfl, rfl⟩) low

theorem ExteriorTurnsHavePhase.of_visible_phase
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (phase : (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective) :
    ExteriorTurnsHavePhase order injective g (rightEndParity word g) := by
  intro k p outside atP own turn
  let seg := gapSegment order injective
  have visible := visible_exterior_turn (fun {_ _} => stations) checked outside atP own turn
  obtain ⟨s, atSpan⟩ := span_right_word_point order injective (seg g)
  have top (q : Gap word) (own : (seg q).Within (seg g)) : height (gapRun word q) ≤ height (gapRun word g) := by
    simpa only [seg, Segment.height, gapSegment_height] using own.height_le
  have gPhase := phase g (Within.refl _) _ le_rfl (order.gaps g).le
    (fun q own _ _ => top q own) s atSpan
  have bounds : x (gapLeft word p) ≤ x (markerPoint k) ∧ x (markerPoint k) ≤ x (gapRight word p) := by
    rcases incident_end atP with l | r
    · rw [← l]
      exact ⟨le_rfl, (order.gaps p).le⟩
    · rw [← r]
      exact ⟨(order.gaps p).le, le_rfl⟩
  have pPhase := phase p own _ bounds.1 bounds.2 visible s atSpan
  exact pPhase.symm.trans gPhase

/-- Exterior turns reaching the ceiling by rising overlaps fit the
attaching tunnel when their folded sides agree with the ceiling. -/
theorem CeilingOverSingleBase.of_rising_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (checked : check (drawWord x height) = true)
    (below : (gapSegment order injective b).height < (gapSegment order injective g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (phase : ExteriorTurnsHavePhase order injective g (rightEndParity word g))
    (exterior : ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) k → GapIncident p k →
      (gapSegment order injective p).Within (gapSegment order injective b) →
      (word.get k).switchWalls = false ∧ Rising x height p g) :
    CeilingOverSingleBase order injective g b a := by
  refine ⟨below, columns, ?_⟩
  have clear := (simpleCenterline_drawWord_iff_of_order order injective (fun {_ _} => stations)).mp
    (geometryValid_of_check checked).1
  apply exterior_ports_fit_of_rising_to_ceiling (fun {_ _} => stations) clear below
  intro j k p jTurn cut leaves inc pm side
  have outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective g)) k := columns ▸ leaves
  obtain ⟨turn, path⟩ := exterior outside inc (mem_sublevelColumns.mp pm)
  let seg := gapSegment order injective
  have own : (seg p).Within (seg g) := mem_sublevelColumns.mp (columns ▸ Finset.mem_insert_of_mem pm)
  have kept : RetainedCut (insert g (sublevelColumns (order := order) (injective := injective) (seg b))) j := by
    rcases cut with ⟨eq, mem⟩ | ⟨eq, mem⟩
    · exact ⟨eq.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem⟩
    · exact ⟨Finset.mem_insert_of_mem mem, eq.symm ▸ Finset.mem_insert_self _ _⟩
  have distinct : j ≠ k := fun eq => leaves (eq ▸ kept)
  have atG : GapIncident g j := (cut.imp And.left And.left).imp Eq.symm Eq.symm
  exact Or.inr ⟨path, outside_of_visible_rising_port (fun {_ _} => stations)
    atG inc jTurn (phase outside inc own turn) distinct side path
    (visible_exterior_turn (fun {_ _} => stations) checked outside inc own turn)⟩

/-- A sole lower component accepts an enclosing ceiling if each
remaining exterior port is a turn that reaches the ceiling by rising
overlaps. The visible phase aligns each such port with the new turn
on its page. -/
theorem CeilingOverSingleBase.of_visible_rising_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (checked : check (drawWord x height) = true)
    (below : (gapSegment order injective b).height < (gapSegment order injective g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (phase : (gapSegment order injective g).VisibleGapsHaveSpanPhase order injective)
    (exterior : ∀ {k p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) k → GapIncident p k →
      (gapSegment order injective p).Within (gapSegment order injective b) →
      (word.get k).switchWalls = false ∧ Rising x height p g) :
    CeilingOverSingleBase order injective g b a :=
  .of_rising_turns (fun {_ _} => stations) checked below columns
    (ExteriorTurnsHavePhase.of_visible_phase (fun {_ _} => stations) checked phase) (fun {_ _} => exterior)

end

/-- A sequence of single-ceiling insertions preserves the exposure
supplied by each insertion for the next one. -/
inductive CeilingsOverSingleBase (order : WordDrawingOrder x height)
    (injective : Function.Injective height) : Gap word → Gap word → Gap word → Prop where
  | single {g b a : Gap word} (shape : CeilingOverSingleBase order injective g b a) :
      CeilingsOverSingleBase order injective g b a
  | extend {g c b a : Gap word} (shape : CeilingOverSingleBase order injective g c c)
      (lower : CeilingsOverSingleBase order injective c b a) :
      CeilingsOverSingleBase order injective g b a

theorem CeilingsOverSingleBase.base_below {b a : Gap word}
    (shape : CeilingsOverSingleBase order injective g b a) :
    (gapSegment order injective b).height < (gapSegment order injective g).height := by
  induction shape with
  | single shape => exact shape.below
  | extend shape _ low => exact low.trans shape.below

theorem CeilingsOverSingleBase.assemble {b a : Gap word}
    (shape : CeilingsOverSingleBase order injective g b a)
    (base : SublevelWallOrder order injective first (gapSegment order injective b))
    (anchor : base.Encloses a) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  induction shape with
  | single shape => exact base.enclose_single_child anchor shape.below shape.columns shape.portsFit
  | extend shape _ ih =>
    obtain ⟨child, encloses⟩ := ih base anchor
    exact child.enclose_single_child encloses shape.below shape.columns shape.portsFit

/-- A geometric sublevel is indexed by its highest gap and by the
gap that encloses its wall order. In the disjoint-ceiling case those
indices can differ. -/
inductive CeilingDecomposition (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Gap word → Gap word → Prop where
  | turns {g : Gap word}
      (retained : ∀ j : Fin word.length,
        (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) →
        (word.get j).switchWalls = false) :
      CeilingDecomposition order injective g g
  | cutFree {g : Gap word}
      (noCut : ∀ j : Fin word.length, (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) → False) :
      CeilingDecomposition order injective g g
  | ceiling {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (enclosing : Fin (m + 1) → Gap word)
      (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
        (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
      (children : ∀ (t : Fin (m + 1)) (q : Gap word),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight →
        CeilingDecomposition order injective q (enclosing t)) :
      CeilingDecomposition order injective g g
  | separated {g : Gap word}
      (uncovered : ¬ GapCovered x height g)
      (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
      (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
      (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
        (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
      (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
        gapSegment order injective q = A.val.val.ofBelowHeight →
        CeilingDecomposition order injective q (enclosing A)) :
      CeilingDecomposition order injective g g
  | singleBase {g base enclosing : Gap word}
      (shape : CeilingsOverSingleBase order injective g base enclosing)
      (basePorts : ∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective base)) j →
        GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective base) →
        UsesPage (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective base)) (j.val % 2) →
        (x (markerPoint j) = (gapSegment order injective base).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective base).spanRight) ∨ enclosing = p)
      (lower : CeilingDecomposition order injective base enclosing) :
      CeilingDecomposition order injective g g
  | pair {g c base enclosing : Gap word}
      (shape : CeilingsWithCommonBase order injective g c base enclosing)
      (lower : CeilingDecomposition order injective base enclosing) :
      CeilingDecomposition order injective g c

/-- Attach a ceiling to its sole child at a span endpoint or at
the child's enclosing tunnel. -/
theorem CeilingDecomposition.of_single_lower_component
    (checked : check (drawWord x height) = true) {q enclosing : Gap word}
    (low : (gapSegment order injective q).height < (gapSegment order injective g).height)
    (under : (gapSegment order injective q).Within (gapSegment order injective g))
    (only : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      (gapSegment order injective p).height < (gapSegment order injective g).height →
      (gapSegment order injective p).Within (gapSegment order injective q))
    (attaching : ∀ {j}, GapIncident g j →
      (gapSegment order injective (portColumn g j)).Within (gapSegment order injective q) →
      (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
      enclosing = portColumn g j)
    (child : CeilingDecomposition order injective q enclosing) :
    CeilingDecomposition order injective g g := by
  obtain ⟨chain, childRoot⟩ := exists_ceiling_chain_of_single_lower_component checked low under only
  refine .ceiling chain (fun _ => enclosing) ?_ ?_
  · intro j incident
    have below := (chain.mem_lowerColumns_iff_within checked).mp (port_mem incident)
    have atRoof : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
    have own := only _ below.2 below.1
    rcases attaching atRoof own with boundary | atPort
    · exact Or.inl boundary
    · refine Or.inr (Or.inl ⟨0, atPort, ?_⟩)
      change (gapSegment order injective (portColumn g j)).Within (chain.component 0).val.val.ofBelowHeight
      rw [← childRoot]
      exact own
  · intro t p root
    have zero : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst t
    have equal := gapSegment_injective order injective (root.trans childRoot.symm)
    subst p
    exact child

/-- Recursively assemble one chain of touching lower components using
only the exposed pages at the ends the ceiling reaches. -/
theorem CeilingDecomposition.of_touching_lower_contacts
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
    (touch : ∀ (A B : CeilingContact (gapSegment order injective g)),
      A.val.val.spanLeft < B.val.val.spanLeft →
      (∀ C : CeilingContact (gapSegment order injective g),
        ¬ (A.val.val.spanLeft < C.val.val.spanLeft ∧ C.val.val.spanLeft < B.val.val.spanLeft)) →
      A.val.val.spanRight = B.val.val.spanLeft)
    (enclosing : CeilingContact (gapSegment order injective g) → Gap word)
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (children : ∀ (A : CeilingContact (gapSegment order injective g)) (q : Gap word),
      gapSegment order injective q = A.val.val.ofBelowHeight →
      CeilingDecomposition order injective q (enclosing A)) :
    CeilingDecomposition order injective g g := by
  obtain ⟨m, ⟨chain⟩⟩ := exists_ceiling_chain_of_consecutive_contacts_touch order injective
    stations checked nonempty touch
  have same : chain.lowerColumns = strictLowerColumns order injective g :=
    Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm
  refine .ceiling chain (fun t => enclosing (chain.component t)) ?_
    (fun t q root => children (chain.component t) q root)
  intro j incident
  rcases attaching (same ▸ incident) with boundary | ⟨A, atPort, own⟩ | ⟨A, own, unused, fit⟩
  · exact Or.inl boundary
  · obtain ⟨t, rfl⟩ := chain.component.surjective A
    exact Or.inr (Or.inl ⟨t, atPort, own⟩)
  · obtain ⟨t, rfl⟩ := chain.component.surjective A
    exact Or.inr (Or.inr ⟨t, own, unused, same.symm ▸ fit⟩)

private theorem sublevelColumns_eq_insert_chain (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) :
    insert g chain.lowerColumns =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) := by
  rw [← sublevelColumns_eq_insert_strictLowerColumns checked]
  congr 1
  exact Finset.ext fun _ => (chain.mem_lowerColumns_iff_within checked).trans mem_strictLowerColumns.symm

theorem CeilingDecomposition.sublevelOrder
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (g : Gap word) :
    ∀ {enclosing : Gap word}, CeilingDecomposition order injective g enclosing →
      (∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective g)) j →
        GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective g) →
        UsesPage (sublevelColumns (order := order) (injective := injective)
          (gapSegment order injective g)) (j.val % 2) →
        (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective g).spanRight) ∨ enclosing = p) →
      ∃ out : SublevelWallOrder order injective first (gapSegment order injective g),
        out.Encloses enclosing := by
  induction g using (measure fun g : Gap word => (gapSegment order injective g).height).wf.induction with
  | h g ih =>
    intro enclosing shape ports
    cases shape with
    | turns onlyTurns =>
      obtain ⟨out, inside⟩ :=
        SublevelWallOrder.exists_of_internal_turns_enclosing_root (first := first) stations checked
          (fun j kept => onlyTurns j (mem_sublevelColumns.mp kept.1) (mem_sublevelColumns.mp kept.2))
          (fun outside inc own ne used => (ports outside inc own used).resolve_right (fun eq => ne eq.symm))
      exact ⟨out, inside.encloses⟩
    | cutFree noCut =>
      obtain ⟨out, inside⟩ := SublevelWallOrder.exists_of_no_retained_cuts (first := first) checked
        (fun j kept => noCut j (mem_sublevelColumns.mp kept.1) (mem_sublevelColumns.mp kept.2))
      exact ⟨out, inside.encloses⟩
    | ceiling chain enclosing attaching lower =>
      let opposite := chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked)
      let partition := chain.partition first stations checked opposite
      have same := sublevelColumns_eq_insert_chain chain checked
      have boundary : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
          (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight := by
        intro j p leaves inc mem ne used
        exact (ports (same ▸ leaves) inc (mem_sublevelColumns.mp (same ▸ mem)) (same ▸ used)).resolve_right
          (fun eq => ne eq.symm)
      have children (t) : ∃ out : partition.ChildOrder height t,
          ∀ {p}, p ∈ partition.part t → p ≠ enclosing t →
            InsideTunnel (coordinateInterval out.order.coord p) (coordinateInterval out.order.coord (enclosing t)) := by
        obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
        have low : (gapSegment order injective q).height < (gapSegment order injective g).height := by
          rw [atQ]
          exact (mem_belowHeight.mp (chain.component t).val.val.runMem).2
        obtain ⟨out, enclosesRoot⟩ := ih q low (lower t q atQ) (by
          intro j p leaves inc own used
          have own' : chain.Owns t p := by
            change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
            rw [← atQ]
            exact own
          have leaves' := chain.leaves_of_incident_no_cut own' inc
            (fun both => leaves ⟨mem_sublevelColumns.mpr (atQ.symm ▸ both.1),
              mem_sublevelColumns.mpr (atQ.symm ▸ both.2)⟩)
          rcases child_ports_at_span_ends_or_enclosure chain checked attaching boundary own' inc leaves' (atQ ▸ used) with edge | eq
          · exact Or.inl (by simpa only [atQ, spans_ofBelowHeight] using edge)
          · exact Or.inr eq)
        obtain ⟨child, coords⟩ := out.toChildOrder partition t (fun p =>
          (chain.mem_partition_part stations checked opposite).trans (atQ ▸ Iff.rfl))
        refine ⟨child, ?_⟩
        intro p mem distinct
        rw [coords]
        exact enclosesRoot.inside (atQ.symm ▸ (chain.mem_partition_part stations checked opposite).mp mem) distinct
      choose child childRoot using children
      obtain ⟨layout, inside, exposed, enclosed⟩ :=
        covered_order_with_compatible_attaching_ports chain stations checked attaching boundary child childRoot
      obtain ⟨out, coords⟩ := SublevelWallOrder.of_columns_eq same layout inside exposed
      refine ⟨out, ⟨Within.refl _, ?_⟩⟩
      intro p own ne
      rw [coords]
      exact enclosed p ((Finset.mem_insert.mp (same.symm ▸ mem_sublevelColumns.mpr own)).resolve_left ne)
    | separated uncovered nonempty enclosing attaching lower =>
      have same := sublevelColumns_eq_insert_strictLowerColumns (order := order) (injective := injective) (g := g) checked
      have boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
          (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight := by
        intro j p leaves inc mem ne used
        exact (ports (same ▸ leaves) inc (mem_sublevelColumns.mp (same ▸ mem)) (same ▸ used)).resolve_right
          (fun eq => ne eq.symm)
      have children (A : CeilingContact (gapSegment order injective g)) :
          ∃ out : SublevelWallOrder order injective first A.val.val.ofBelowHeight,
            out.Encloses (enclosing A) := by
        obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 A.val.val.ofBelowHeight
        have low : (gapSegment order injective q).height < (gapSegment order injective g).height := by
          rw [atQ]
          exact (mem_belowHeight.mp A.val.val.runMem).2
        rw [← atQ]
        apply ih q low (lower A q atQ)
        intro j p leaves inc own used
        rcases separated_child_ports_at_span_or_enclosure checked attaching boundary (atQ ▸ own) inc (atQ ▸ leaves) (atQ ▸ used)
          with edge | eq
        · exact Or.inl (by simpa only [atQ] using edge)
        · exact Or.inr eq
      exact uncovered_order_with_separated_strips stations checked uncovered nonempty attaching boundary children
    | @singleBase _ base anchor shape basePorts child =>
      obtain ⟨out, enclosing⟩ := ih base shape.base_below child (fun {_ _} => basePorts)
      exact shape.assemble out enclosing
    | @pair _ _ base anchor shape child =>
      have low : (gapSegment order injective base).height < (gapSegment order injective g).height := by
        have low := (shape.lowerBase base (Within.refl _)).trans shape.lowerCeiling
        simpa only [Segment.height, gapSegment_height] using low
      obtain ⟨out, enclosing⟩ := ih base low child (fun {_ _} => shape.basePorts)
      exact shape.assemble out enclosing

theorem Blocks.columns_eq_sublevel
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) = blocks.columns i := by
  have root := blocks.highest_gap_eq_top_root checked top gm highest
  ext p
  rw [mem_sublevelColumns]
  constructor
  · intro own
    have eq := (top p g).mpr (topComponent_eq_of_within checked (root ▸ own))
    exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans eq.symm)
  · intro pm
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have inner := within_topComponent checked (gapSegment order injective p)
    change (gapSegment order injective p).Within (topComponent checked (gapSegment order injective p)).val at inner
    rw [same, ← root] at inner
    exact inner

theorem Blocks.opposite_pages_at_span_ends
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i) : blocks.ExteriorPortOrder result := by
  intro j k h cj ck enters exits
  exfalso
  have span := spanSidesOpposite_of_check order injective checked g (markerPoint j) (markerPoint k)
    (((blocks.span_edges_at_interfaces checked top gm highest cj).1 enters).symm)
    (((blocks.span_edges_at_interfaces checked top gm highest ck).2 exits).symm)
  change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at span
  omega

/-- The comparisons and exposed ports of a maximal sublevel give the
local order of its separator block. -/
theorem SublevelWallOrder.to_block_order
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (out : SublevelWallOrder order injective first (gapSegment order injective g))
    (same : sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) =
      blocks.columns i) :
    ∃ result : blocks.LocalWallOrder height i, result.order.coord = out.walls.coord := by
  have included {p} (hp : p ∈ blocks.columns i) : (gapSegment order injective p).Within (gapSegment order injective g) :=
    mem_sublevelColumns.mp (same.symm ▸ hp)
  let walls : PartialWallOrder first word.get (blocks.columns i) := same ▸ out.walls
  have coords : walls.coord = out.walls.coord := by
    generalize blocks.columns i = target at same walls
    subst target
    rfl
  have free (side : Nat) (p : Wall word.length) : walls.Exposed side p ↔ out.walls.Exposed side p := by
    generalize blocks.columns i = target at same walls
    subst target
    rfl
  let result : blocks.LocalWallOrder height i := ⟨walls, by
    intro p q pm qm ov low
    rw [coords]
    exact out.nested (included pm) (included qm) ov low, by
    intro j cross p inc pm a
    have leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j := fun kept =>
      cross ((blocks.mem_columns.mp (same ▸ kept.1)).symm.trans (blocks.mem_columns.mp (same ▸ kept.2)))
    exact (free _ _).mpr (out.exposed leaves inc (included pm) a)⟩
  exact ⟨result, coords⟩

/-- A maximal component can supply a local wall order with any
certified enclosing tunnel. Its geometric span determines the folded
pages of its exterior ports. -/
theorem CeilingDecomposition.assembleWithAnchor {enclosingGap : Gap word}
    (shape : CeilingDecomposition order injective g enclosingGap)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    ∃ result : blocks.LocalWallOrder height i,
      enclosingGap ∈ blocks.columns i ∧
      (∀ p ∈ blocks.columns i, p ≠ enclosingGap →
        InsideTunnel (coordinateInterval result.order.coord p)
          (coordinateInterval result.order.coord enclosingGap)) ∧ blocks.ExteriorPortOrder result := by
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)
  have same : cols = blocks.columns i := blocks.columns_eq_sublevel checked top gm highest
  have ends {j p} (leaves : ¬ RetainedCut cols j) (inc : GapIncident p j)
      (own : (gapSegment order injective p).Within (gapSegment order injective g)) :
      x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
    have pm : p ∈ cols := mem_sublevelColumns.mpr own
    have cross : blocks.index j.castSucc ≠ blocks.index j.succ := by
      intro eq
      apply leaves
      have mem := blocks.mem_columns.mp (same ▸ pm)
      rcases inc with rfl | rfl
      · exact ⟨pm, same.symm ▸ blocks.mem_columns.mpr (mem.trans eq)⟩
      · exact ⟨same.symm ▸ blocks.mem_columns.mpr (mem.trans eq.symm), pm⟩
    have sides : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
      cases dir : goingRight word j.val <;>
        simpa [GapIncident, rightTunnelColumn, leftTunnelColumn, dir, or_comm] using inc
    obtain ⟨left, right⟩ := blocks.span_edges_at_interfaces checked top gm highest cross
    have iMem := blocks.mem_columns.mp (same ▸ pm)
    rcases sides with rfl | rfl
    · exact Or.inl (left iMem.symm).symm
    · exact Or.inr (right iMem.symm).symm
  obtain ⟨out, enclosing⟩ := CeilingDecomposition.sublevelOrder (first := first) stations checked g
    shape (fun {_ _} leaves inc own _ => Or.inl (ends leaves inc own))
  obtain ⟨result, coords⟩ := out.to_block_order same
  refine ⟨result, same ▸ mem_sublevelColumns.mpr enclosing.owned, ?_,
    blocks.opposite_pages_at_span_ends checked top gm highest result⟩
  intro p pm ne
  rw [coords]
  exact enclosing.inside (mem_sublevelColumns.mp (show p ∈ cols from same.symm ▸ pm)) ne

/-- Assemble a maximal component whose highest gap supplies the enclosing tunnel. -/
theorem CeilingDecomposition.assemble
    (shape : CeilingDecomposition order injective g g)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, _, inside, ports⟩ := shape.assembleWithAnchor stations checked top gm highest
  exact blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm highest result inside ports

/-- A decomposition with span-aligned attaching turns is an enclosing
ceiling decomposition. -/
theorem CoveredDecompositionWithBoundaryTurns.toCeilingDecomposition
    (shape : CoveredDecompositionWithBoundaryTurns order injective g) :
    CeilingDecomposition order injective g g := by
  induction shape with
  | turns onlyTurns => exact .turns onlyTurns
  | covered chain _ attaching _ ih =>
    let root (t) := Classical.choose ((gapSegment_bijective order injective).2
      (chain.component t).val.val.ofBelowHeight)
    have atRoot (t) := Classical.choose_spec ((gapSegment_bijective order injective).2
      (chain.component t).val.val.ofBelowHeight)
    refine .ceiling chain root (fun incident => Or.inl (attaching incident)) ?_
    intro t q atQ
    have eq := gapSegment_injective order injective (atQ.trans (atRoot t).symm)
    subst q
    exact ih t _ (atRoot t)

/-- Assemble a maximal component whose attaching turns meet its span
boundaries at every recursive level. -/
theorem CoveredDecompositionWithBoundaryTurns.assemble
    (shape : CoveredDecompositionWithBoundaryTurns order injective g)
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  exact shape.toCeilingDecomposition.assemble stations checked top gm highest

end

end MapFolding.ComponentAssembly
