import MapFolding.TerminalRayCeilingCoveredTurns

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

set_option maxHeartbeats 1000000 in
/-- A covered final turn with a single lower child can enclose that
child without losing its exterior ports if it attaches at the child root. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_with_one_child
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (chain : CoveredCeilingChain order injective (Fin.last _) 0)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (attaches : ∀ p, p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns 0 q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (orders : CheckedComponentOrders (RayDiagram.word pre))
    (parity : (gapSegment order injective (Fin.last _)).SpanSidesOpposite) :
    blocks.HasCheckedComponentOrder order injective i := by
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [wordRead,List.length_append,List.length_singleton]
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have opposite (j k : Fin 0) (_ : j.val + 1 = k.val) :
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := j.elim0
  let partition := chain.partition first stations checked opposite
  let child := (chain.component 0).val
  have own (p : Gap word) : p ∈ partition.part 0 ↔ chain.Owns 0 p :=
    chain.mem_partition_part stations checked opposite
  have lowerPart : partition.part 0 = chain.lowerColumns := by
    ext p
    rw [own,chain.mem_lowerColumns]
    refine ⟨fun h => ⟨0,h⟩,fun ⟨t,h⟩ => ?_⟩
    have eq : t = 0 := Fin.ext (by have := t.isLt; omega)
    exact eq ▸ h
  have under : child.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨p,atP⟩ := (gapSegment_bijective order injective).2 child.val.ofBelowHeight
    have owns : chain.Owns 0 p := by
      change (seg p).Within child.val.ofBelowHeight
      rw [show seg p = child.val.ofBelowHeight from atP]
      exact Within.refl _
    exact atP ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨0,owns⟩)).2
  obtain ⟨p,underP,low,component⟩ :=
    partition.lower_component_columns 0 drawn whole child under (fun p => own p)
  have attachesInPart (p : Gap word) (pm : p ∈ partition.part 0)
      (last : p.val = (RayDiagram.word pre).length) :
      ∀ q ∈ partition.part 0, q ≠ p → height (gapRun word q) < height (gapRun word p) :=
    fun q qm ne => attaches p ((congrArg (· + 1) last).trans length.symm) q ((own q).mp qm) ne
  obtain ⟨childOrder,enclosure⟩ := partition.exists_child_order_of_maximal_final_run_with_enclosure
    order injective drawn whole nonempty _ run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) p underP low component
    (fun p pm last => Or.inl (attachesInPart p pm last)) orders
  have carryCoord {a b : Finset (Gap word)} (eq : a = b) (o : PartialWallOrder first word.get a) :
      (eq ▸ o : PartialWallOrder first word.get b).coord = o.coord := by cases eq; rfl
  have carryFree {a b : Finset (Gap word)} (eq : a = b) (o : PartialWallOrder first word.get a)
      (side : Nat) (p : Wall word.length) :
      (eq ▸ o : PartialWallOrder first word.get b).Exposed side p ↔ o.Exposed side p := by cases eq; rfl
  let lower : PartialWallOrder first word.get chain.lowerColumns := lowerPart ▸ childOrder.order
  have coord : lower.coord = childOrder.order.coord := carryCoord lowerPart childOrder.order
  have free (side : Nat) (p : Wall word.length) :
      lower.Exposed side p ↔ childOrder.order.Exposed side p := carryFree lowerPart childOrder.order side p
  have lowerHeight {p : Gap word} (mem : p ∈ chain.lowerColumns) :
      height (gapRun word p) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp mem
    simpa only [Segment.height,gapSegment_height] using low.1
  have absent : g ∉ chain.lowerColumns := fun mem => (lt_irrefl _) (lowerHeight mem)
  have turns := enclosing_turns_of_lower_gaps order absent (fun {_} => lowerHeight)
  have turnPort {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
      portColumn g j = j.castSucc ∧ j.succ = g ∧ portColumn g j ∈ chain.lowerColumns := by
    have last (j : Fin word.length) : j.castSucc ≠ g :=
      fun same => j.isLt.ne (congrArg Fin.val same)
    rcases incident with ⟨eq,_⟩ | ⟨eq,mem⟩
    · exact (last j eq).elim
    · exact ⟨ite_eq_right (last j),eq,by simpa only [portColumn,ite_eq_right (last j)] using mem⟩
  let ports : Set (Nat × Wall word.length) := {w | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident w.2.2 j ∧
      w.2.2 ∈ blocks.columns i ∧ j.val % 2 = w.1}
  have active {side p} (req : (side,p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_,_,_,pm,_⟩ := req
    exact columns ▸ pm
  have notKept {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ) :
      ¬ RetainedCut (partition.part 0) j := by
    rw [lowerPart]
    intro kept
    have member {p} (pm : p ∈ chain.lowerColumns) : p ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem pm
    exact cross ((blocks.mem_columns.mp (member kept.1)).symm.trans (blocks.mem_columns.mp (member kept.2)))
  have ready : OutermostExposure lower g ports := by
    constructor
    · intro j incident a
      obtain ⟨atP,eq,mem⟩ := turnPort incident
      apply (free _ _).mpr
      have leaves : ¬ RetainedCut (partition.part 0) j := by
        intro kept
        have old : j.succ ∈ chain.lowerColumns := lowerPart ▸ kept.2
        exact absent (eq ▸ old)
      exact childOrder.exposed j leaves (lowerPart.symm ▸ mem) (Or.inl atP) a
    · intro side p req mem
      obtain ⟨j,cross,incident,_,rfl⟩ := req
      refine ⟨(free _ _).mpr (childOrder.exposed j (notKept cross) (lowerPart.symm ▸ mem) incident p.1),?_⟩
      intro k atCut _
      obtain ⟨atP,atG,turnMem⟩ := turnPort atCut
      have terminal : (portColumn g k).val = (RayDiagram.word pre).length := by
        rw [atP]
        have eq : k.val + 1 = word.length := congrArg Fin.val atG
        exact Nat.succ.inj (eq.trans length)
      have turnPart : portColumn g k ∈ partition.part 0 := lowerPart.symm ▸ turnMem
      have pPart : p.2 ∈ partition.part 0 := lowerPart.symm ▸ mem
      rw [coord]
      by_cases same : p.2 = portColumn g k
      · rcases p with ⟨a,q⟩
        change q = _ at same
        subst q
        have walls := childOrder.order.ordered _ turnPart
        cases a
        · exact ⟨le_rfl,walls.le⟩
        · exact ⟨walls.le,le_rfl⟩
      · have inside := enclosure _ turnPart (attachesInPart _ turnPart terminal) _ pPart same
        have walls := childOrder.order.ordered _ pPart
        rcases p with ⟨a,q⟩
        cases a
        · exact ⟨inside.1.le,(walls.trans inside.2).le⟩
        · exact ⟨(inside.1.trans walls).le,inside.2.le⟩
  obtain ⟨out,keep,encloses,exposed⟩ :=
    (outermost_extension_with_exposure_iff lower absent turns ports (fun {_ _} req => active req)).mpr ready
  let walls : PartialWallOrder first word.get (blocks.columns i) := columns.symm ▸ out
  have outCoord : walls.coord = out.coord := carryCoord columns.symm out
  have outFree (side : Nat) (p : Wall word.length) :
      walls.Exposed side p ↔ out.Exposed side p := carryFree columns.symm out side p
  let result : blocks.LocalWallOrder height i := ⟨walls,by
    intro p q pm qm overlaps low
    rw [outCoord]
    rcases Finset.mem_insert.mp (columns ▸ pm) with rfl | pl
    · have ng : q ≠ g := fun eq => by subst q; exact (lt_irrefl _) low
      exact ((highest qm ng).not_ge low.le).elim
    rcases Finset.mem_insert.mp (columns ▸ qm) with rfl | ql
    · exact encloses p pl
    have nest := childOrder.contains (lowerPart.symm ▸ pl) (lowerPart.symm ▸ ql) overlaps low
    rw [← coord] at nest
    exact ⟨(keep ql pl).mpr nest.1,(keep pl ql).mpr nest.2⟩,by
    intro j cross p incident pm a
    exact (outFree _ _).mpr (exposed _ _ ⟨j,cross,incident,pm,rfl⟩)⟩
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result
  · intro p pm ne
    change InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)
    rw [outCoord]
    exact encloses p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  · intro j k crosses meets left right same
    have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) crosses).1 left
    have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) meets).2 right
    have ne := parity (markerPoint j) (markerPoint k) lo.symm hi.symm
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
    omega

/-- A covered unmarked final turn with no visible ray whose attachment
is the highest gap below the ceiling. -/
structure CoveredFinalTurnWithOneChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  covered : GapCovered x height (Fin.last word.length)
  visible : ∀ j, ¬ VisibleToGap x height j (Fin.last word.length)
  attaches : ∀ p : Gap word, p.val + 1 = word.length → ∀ q : Gap word, q ≠ p →
    (gapSegment order injective q).Within (gapSegment order injective (Fin.last word.length)) →
    (gapSegment order injective q).height < (gapSegment order injective (Fin.last word.length)).height →
    height (gapRun word q) < height (gapRun word p)

theorem CoveredFinalTurnWithOneChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnWithOneChild order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,covered,visible,attach⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  obtain ⟨n,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have zero : n = 0 := Nat.eq_zero_of_not_pos (fun pos => visible _ (chain.ray ⟨0,pos⟩).property)
  subst n
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
  have length : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    have letters := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at letters
    rw [letters,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  have roof := (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
    (topComponent checked (gapSegment order injective (Fin.last _))).property
  have span := spanSidesOpposite_of_covered_unmarked_final stations checked drawn nonempty unmarked
    roof covered smallerParity
  apply blocks.hasCheckedComponentOrder_of_covered_final_turn_with_one_child stations checked top
    drawn nonempty unmarked chain columns _ (smaller _ length) span
  intro p before q own ne
  have low := (chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨0,own⟩)
  exact attach p before q ne low.2 low.1

/-- An unmarked covered final turn with an exposed attaching gap. -/
structure CoveredFinalTurnWithExposedChild {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  lastRun : Run
  drawing : drawWord x height = prefixRuns ++ [lastRun]
  nonempty : prefixRuns ≠ []
  unmarked : lastRun.marks = []
  covered : GapCovered x height (Fin.last word.length)
  turn : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  isTurn : (word.get turn).switchWalls = false
  lower : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : (gapSegment order injective turn.castSucc).Within lower.val.ofBelowHeight
  exposable : AttachingGapCanBeExposed order injective turn.castSucc
    lower.val.ofBelowHeight (turn.val % 2)

/-- A nonroot attaching gap uses the child's overlap comparisons to
enclose any same-side exterior port of that child. -/
def CoveredFinalTurnWithExposedChild.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : CoveredFinalTurnWithExposedChild order injective) (blocks : Blocks first x) : Prop :=
  gapSegment order injective shape.turn.castSucc = shape.lower.val.ofBelowHeight ∨
    ∀ (k : Fin word.length) (p : Gap word),
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
      (gapSegment order injective p).Within shape.lower.val.ofBelowHeight →
      k.val % 2 = shape.turn.val % 2 → p ≠ shape.turn.castSucc →
      GapOverlap x p shape.turn.castSucc ∧ height (gapRun word p) < height (gapRun word shape.turn.castSucc)

theorem CoveredFinalTurnWithExposedChild.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnWithExposedChild order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (fits : shape.PortsCompatible blocks)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,covered,j,last,turn,lower,inside,attaches,exposable⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let p := j.castSucc
  let seg := gapSegment order injective
  have length : (RayDiagram.word pre).length < word.length := by
    have letters := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at letters
    change _ < (RayDiagram.word (pre ++ [r])).length
    rw [letters,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  obtain ⟨m,⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
  exact blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port stations checked top
    drawn nonempty unmarked chain columns covered last turn lower inside attaches exposable fits (smaller _ length)

/-- A covered final turn at its attaching child root. -/
structure CoveredFinalTurnAtChildRoot {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  lastRun : Run
  drawing : drawWord x height = prefixRuns ++ [lastRun]
  nonempty : prefixRuns ≠ []
  unmarked : lastRun.marks = []
  covered : GapCovered x height (Fin.last word.length)
  turn : Fin word.length
  atEnd : turn.succ = Fin.last word.length
  isTurn : (word.get turn).switchWalls = false
  lower : LowerComponent (gapSegment order injective (Fin.last word.length))
  inside : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last word.length))
  attaches : gapSegment order injective turn.castSucc = lower.val.ofBelowHeight

theorem CoveredFinalTurnAtChildRoot.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : CoveredFinalTurnAtChildRoot order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (_smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let exposed : CoveredFinalTurnWithExposedChild order injective :=
    ⟨shape.prefixRuns,shape.lastRun,shape.drawing,shape.nonempty,shape.unmarked,shape.covered,
      shape.turn,shape.atEnd,shape.isTurn,shape.lower,shape.inside,
      shape.attaches.symm ▸ Within.refl _,Or.inl shape.attaches⟩
  exact exposed.assemble stations checked top gm highest (Or.inl shape.attaches) smaller


end MapFolding.ComponentAssembly
