import MapFolding.TerminalRayCeilingCoveredTurnOneChild

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

private theorem lower_component_eq_of_common_port
    {runs : List Run} (checked : check runs = true) {roof p : Segment runs}
    {A B : LowerComponent roof}
    (left : p.Within A.val.ofBelowHeight) (right : p.Within B.val.ofBelowHeight) : A = B := by
  by_contra ne
  have separated := below_top_spans_separated checked ne
  have al := span_bounds left
  have br := span_bounds right
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at al br
  have width := p.nonempty checked
  omega

/-- The attaching child fixes the end ports of an uncovered final
ceiling, including exterior rays meeting that child's outer edge. -/
private theorem UncoveredFinalTurnWithChild.end_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredFinalTurnWithChild order injective) {m : Nat}
    (chain : CeilingSideChain order injective shape.cut (goingRight word word.length) m)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (columns : chain.columns = shape.cut.sideColumns blocks i (goingRight word word.length))
    (attach : shape.turn.castSucc ∈ chain.columns)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ k : Fin m, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      shape.cut.EndPorts chain blocks i phase := by
  let g := Fin.last word.length
  let j := shape.turn
  let p := j.castSucc
  let b := goingRight word word.length
  let e := if b then (0 : Fin (m + 1)) else Fin.last m
  obtain ⟨t, own⟩ := chain.mem_columns.mp attach
  have prior : goingRight word p.val = !b := by
    have flip := travel_reverses_at_turn shape.noRay
    change goingRight word j.succ.val = !goingRight word p.val at flip
    rw [shape.last] at flip
    change b = !goingRight word p.val at flip
    cases h : goingRight word p.val <;> simp_all
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val shape.last).symm
  have endChild : t = e := by
    cases dir : b
    · have right : x (gapRight word g) = x (gapRight word p) := by
        congr 1
        change (if b then g.succ else g.castSucc) =
          (if goingRight word p.val then p.succ else p.castSucc)
        simp only [prior,dir,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      simpa only [e,dir,Bool.false_eq_true,ite_false] using
        (chain.owner_at_ceiling_end checked own).2 right.le
    · have left : x (gapLeft word p) = x (gapLeft word g) := by
        congr 1
        change (if goingRight word p.val then p.castSucc else p.succ) =
          (if b then g.castSucc else g.succ)
        simp only [prior,dir,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      simpa only [e,dir,ite_true] using (chain.owner_at_ceiling_end checked own).1 left.le
  have atEnd : chain.Owns e p := endChild ▸ own
  have lower p' (inc : GapIncident g p') : p' = j := by
    rcases inc with first | last
    · exact (p'.isLt.ne (congrArg Fin.val first.symm)).elim
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (last.symm.trans shape.last.symm)))
  have wordEnd := shape.cut.span_edge_at_final_endpoint order injective
  change (if b then (gapSegment order injective g).spanRight = x g.succ
    else (gapSegment order injective g).spanLeft = x g.succ) at wordEnd
  have index : j.val + 1 = word.length := congrArg Fin.val shape.last
  have span := spanSidesOpposite_of_check order injective checked g
  have atExterior (k : Fin word.length) {q : Gap word} (qm : q ∈ shape.cut.sideColumns blocks i b)
      (inc : GapIncident q k) (cross : blocks.index k.castSucc ≠ blocks.index k.succ) :
      chain.Owns e q ∧ k.val % 2 = j.val % 2 := by
    obtain ⟨inBlock,_,side⟩ := shape.cut.mem_sideColumns.mp qm
    obtain ⟨t,own⟩ := chain.mem_columns.mp (columns.symm ▸ qm)
    have ray := (blocks.atBoundary k cross).1
    have asPort : q = rightTunnelColumn word k ∨ q = leftTunnelColumn word k := by
      cases dir : goingRight word k.val <;>
        simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using inc
    have idx := (blocks.mem_columns.mp inBlock).symm
    rcases asPort with rfl | rfl
    · have edge := (blocks.span_edges_at_interfaces checked top gm highest cross).1 idx
      have atPoint := congrArg x (adjacent_ray_gaps k ray).2
      have le : x (gapLeft word (rightTunnelColumn word k)) ≤ x (gapLeft word g) :=
        (atPoint.trans edge.symm).le.trans (span_bounds (Within.refl (gapSegment order injective g))).1
      have first := (chain.owner_at_ceiling_end checked own).1 le
      have atOwn : chain.Owns 0 (rightTunnelColumn word k) := first ▸ own
      by_cases dir : b = true
      · have right : (gapSegment order injective g).spanRight = x g.succ := by
          rwa [ite_eq_left dir] at wordEnd
        have diff := span (markerPoint k) g.succ edge.symm right.symm
        change (k.val + 1) % 2 ≠ (word.length + 1) % 2 at diff
        refine ⟨by simpa [e,dir] using atOwn,?_⟩
        omega
      · have far : shape.cut.left < x (gapLeft word (rightTunnelColumn word k)) := by
          change (if b then x (gapRight word (rightTunnelColumn word k)) ≤ shape.cut.left
            else shape.cut.left < x (gapLeft word (rightTunnelColumn word k))) at side
          rwa [ite_eq_right dir] at side
        exact ((le.trans shape.cut.inside.1).not_gt far).elim
    · have edge := (blocks.span_edges_at_interfaces checked top gm highest cross).2 idx
      have atPoint := congrArg x (adjacent_ray_gaps k ray).1
      have le : x (gapRight word g) ≤ x (gapRight word (leftTunnelColumn word k)) :=
        (span_bounds (Within.refl (gapSegment order injective g))).2.trans (edge.trans atPoint.symm).le
      have finish := (chain.owner_at_ceiling_end checked own).2 le
      have atOwn : chain.Owns (Fin.last m) (leftTunnelColumn word k) := finish ▸ own
      by_cases dir : b = true
      · have near : x (gapRight word (leftTunnelColumn word k)) ≤ shape.cut.left := by
          change (if b then x (gapRight word (leftTunnelColumn word k)) ≤ shape.cut.left
            else shape.cut.left < x (gapLeft word (leftTunnelColumn word k))) at side
          rwa [ite_eq_left dir] at side
        exact (shape.cut.inside.2.not_ge (le.trans near)).elim
      · have left : (gapSegment order injective g).spanLeft = x g.succ := by
          rwa [ite_eq_right dir] at wordEnd
        have diff := span g.succ (markerPoint k) left.symm edge.symm
        change (word.length + 1) % 2 ≠ (k.val + 1) % 2 at diff
        refine ⟨by simpa [e,dir] using atOwn,?_⟩
        omega

  have goalPorts (phase : Nat)
      (endPhase : j.val % 2 = (if b then (phase + 1) % 2 else (phase + m) % 2)) :
      shape.cut.EndPorts chain blocks i phase := by
    intro k q qm inc port
    have ⟨own, page⟩ : chain.Owns e q ∧ k.val % 2 = j.val % 2 := by
      rcases port with roof | cross
      · have kj := lower k roof
        subst k
        have qj := inc.resolve_right (fun same => (shape.cut.mem_sideColumns.mp qm).2.1
          (same.trans shape.last))
        exact ⟨qj.symm ▸ atEnd,rfl⟩
      · exact atExterior k qm inc cross
    change if b then chain.Owns 0 q ∧ k.val % 2 = (phase + 1) % 2
      else chain.Owns (Fin.last m) q ∧ k.val % 2 = (phase + m) % 2
    rw [page]
    cases dir : b <;> simp only [e,dir,Bool.false_eq_true,ite_false,ite_true] at own endPhase ⊢
    · exact ⟨own,endPhase⟩
    · exact ⟨own,endPhase⟩
  by_cases empty : m = 0
  · let phase := if b then j.val + 1 else j.val
    refine ⟨phase,(fun k => False.elim (by have := k.isLt; omega)),goalPorts _ ?_⟩
    cases dir : b
    · simp [phase, dir, empty]
    · simp [phase, dir]
      omega
  have pos := Nat.pos_of_ne_zero empty
  let firstRay : Fin m := ⟨0,pos⟩
  let lastRay : Fin m := ⟨m-1,by omega⟩
  let phase := (chain.ray firstRay).val.val % 2
  have alternate : ∀ k : Fin m, (chain.ray k).val.val % 2 = (phase + k.val) % 2 :=
    chain.alternating_contact_phase parity pos
  have eqChild : (chain.component e).lower = shape.child :=
    lower_component_eq_of_common_port checked atEnd shape.attaches
  have rightPhase (s : WordPoint word) (edge : x s = (chain.component e).lower.val.ofBelowHeight.spanRight) :
      (s.val + 1) % 2 = rightEndParity word g := by
    rw [eqChild] at edge
    have spanBound := span_bounds shape.attaches
    have fromLeft : shape.child.val.spanLeft ≤ x (gapLeft word p) :=
      (spans_ofBelowHeight shape.child.val).1.symm.trans_le spanBound.1
    have toRight : x (gapRight word p) ≤ shape.child.val.spanRight :=
      spanBound.2.trans_eq (spans_ofBelowHeight shape.child.val).2
    have onSide := (chain.component e).property
    change (if b then (chain.component e).lower.val.spanRight ≤ shape.cut.left
      else shape.cut.left < (chain.component e).lower.val.spanLeft) at onSide
    rw [eqChild] at onSide
    obtain ⟨childGap,atChildGap⟩ := (gapSegment_bijective order injective).2 shape.child.val.ofBelowHeight
    have childParity : shape.child.val.ofBelowHeight.SpanSidesOpposite :=
      atChildGap ▸ spanSidesOpposite_of_check order injective checked childGap
    cases dir : b
    · have right : x (gapRight word g) = x (gapRight word p) := by
        congr 1
        change (if b then g.succ else g.castSucc) =
          (if goingRight word p.val then p.succ else p.castSucc)
        simp only [prior,dir,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      have starts : shape.cut.left < shape.child.val.spanLeft := by simpa [dir] using onSide
      exact child_side_phase_at_boundary checked shape.child true
        ⟨shape.cut.inside.1.trans starts.le, fromLeft.trans_lt ((order.gaps p).trans_eq right.symm),
          right.trans_le toRight⟩ childParity s (edge.trans (spans_ofBelowHeight _).2)
    · have left : x (gapLeft word p) = x (gapLeft word g) := by
        congr 1
        change (if goingRight word p.val then p.castSucc else p.succ) =
          (if b then g.castSucc else g.succ)
        simp only [prior,dir,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,atTurn]
        rfl
      have ends : shape.child.val.spanRight ≤ shape.cut.left := by simpa [dir] using onSide
      exact child_side_phase_at_boundary checked shape.child false
        ⟨fromLeft.trans_eq left, left.symm.trans_lt ((order.gaps p).trans_le toRight),
          ends.trans shape.cut.inside.2.le⟩ childParity s (edge.trans (spans_ofBelowHeight _).2)
  refine ⟨phase,alternate,goalPorts _ ?_⟩
  cases dir : b
  · have atLast : lastRay.succ = Fin.last m := Fin.ext (by change m-1+1=m; omega)
    obtain ⟨s, right⟩ := span_right_word_point order injective (chain.component e).lower.val.ofBelowHeight
    have page := rightPhase s right
    have left := chain.rightStart lastRay
    rw [atLast] at left
    have edge : x (markerPoint (chain.ray lastRay).val) = (chain.component e).lower.val.ofBelowHeight.spanLeft := by
      simpa only [e,dir,Bool.false_eq_true,ite_false,spans_ofBelowHeight] using left.symm
    have different := parity e (markerPoint (chain.ray lastRay).val) s edge right
    have fold := alternate lastRay
    change (chain.ray lastRay).val.val % 2 = (phase + (m-1)) % 2 at fold
    change ((chain.ray lastRay).val.val+1) % 2 ≠ s.val % 2 at different
    change (s.val+1) % 2 = (if b then word.length % 2 else (word.length+1) % 2) at page
    simp only [dir,Bool.false_eq_true,ite_false] at page ⊢
    omega
  · have right := chain.leftEnd firstRay
    rw [show firstRay.castSucc = 0 from rfl] at right
    have edge : x (markerPoint (chain.ray firstRay).val) = (chain.component e).lower.val.ofBelowHeight.spanRight := by
      simpa only [e,dir,ite_true,spans_ofBelowHeight] using right.symm
    have page := rightPhase (markerPoint (chain.ray firstRay).val) edge
    change ((chain.ray firstRay).val.val + 2) % 2 =
      (if b then word.length % 2 else (word.length+1) % 2) at page
    simp only [dir,ite_true] at page ⊢
    dsimp [phase]
    omega

/-- An uncovered final turn with an attaching port that can be
exposed in the inherited child order. -/
structure FinalTurnWithExposedChildPhase {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    extends UncoveredFinalTurnWithChild order injective where
  prefixRuns : List Run
  finalRun : Run
  drawing : drawWord x height = prefixRuns ++ [finalRun]
  nonempty : prefixRuns ≠ []
  unmarked : finalRun.marks = []
  exposed : AttachingGapCanBeExposed order injective turn.castSucc
    child.val.ofBelowHeight (turn.val % 2)

/-- At a final turn, the attaching child's root already encloses
its exterior ports. Otherwise the geometric comparisons suffice. -/
def FinalTurnWithExposedChildPhase.PortsCompatible
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} (shape : FinalTurnWithExposedChildPhase order injective)
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)) : Prop :=
  shape.cut.PortsCompatible blocks i height ∨
    gapSegment order injective shape.turn.castSucc = shape.child.val.ofBelowHeight

set_option maxHeartbeats 1400000 in
/-- An exposed attaching gap reassembles the final turn when its
exterior ports meet the required comparisons. -/
theorem FinalTurnWithExposedChildPhase.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : FinalTurnWithExposedChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (compatible : shape.PortsCompatible blocks i)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨frame,pre,r,drawn,nonempty,unmarked,exposed⟩ := shape
  classical
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  let j := frame.turn
  have lengthRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at lengthRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [lengthRead,List.length_append,List.length_singleton]
  have shorter : (RayDiagram.word pre).length < word.length := length ▸ Nat.lt_succ_self _
  have index : j.val = (RayDiagram.word pre).length :=
    Nat.succ.inj ((congrArg Fin.val frame.last).trans length)
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have within : (seg j.castSucc).Within (seg g) := frame.attaches.trans frame.inside
  have same := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,within,Within.refl _⟩
  have mem : j.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr
    ((blocks.mem_columns.mp gm).trans ((top j.castSucc g).mpr same).symm)
  have ne : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have side := frame.cut.mem_terminal_prefix_side order mem ne
  have nonemptySide := frame.cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) side
  obtain ⟨m,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain frame.cut order injective stations checked gm
    (fun _ => highest) (goingRight word word.length) nonemptySide
  have columns := chain.columns_eq_sideColumns frame.cut checked top gm (fun _ => highest)
  have parity (t : Fin (m + 1)) : (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  obtain ⟨phase,alternate,ends⟩ :=
    frame.end_ports chain stations checked top gm (@highest) columns (columns.symm ▸ side) parity
  have attach (t : Fin (m + 1)) (p : Gap word) (own : chain.Owns t p)
      (last : p.val = (RayDiagram.word pre).length) :
      (∀ q, chain.Owns t q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
      (∀ k : Fin word.length, chain.Owns t k.castSucc → chain.Owns t k.succ →
        k.val % 2 ≠ (RayDiagram.word pre).length % 2) := by
    have same : p = j.castSucc := Fin.ext (last.trans index.symm)
    subst p
    have childEq := lower_component_eq_of_common_port checked own frame.attaches
    rcases exposed with root | cutFree
    · apply Or.inl
      intro q qm different
      have under : (seg q).Within (seg j.castSucc) := by
        change (seg q).Within (chain.component t).lower.val.ofBelowHeight at qm
        rw [childEq] at qm
        exact (show seg j.castSucc = _ from root).symm ▸ qm
      have low := lt_of_le_of_ne under.height_le
        (fun eq => different (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
      simpa only [seg, Segment.height, gapSegment_height] using low
    · apply Or.inr
      intro k left right
      change (seg k.castSucc).Within (chain.component t).lower.val.ofBelowHeight at left
      change (seg k.succ).Within (chain.component t).lower.val.ofBelowHeight at right
      rw [childEq] at left right
      exact index ▸ cutFree k left right
  have opposite {j k : Fin word.length}
      (crossJ : blocks.index j.castSucc ≠ blocks.index j.succ)
      (crossK : blocks.index k.castSucc ≠ blocks.index k.succ)
      (enter : blocks.index (rightTunnelColumn word j) = i)
      (exit : blocks.index (leftTunnelColumn word k) = i) :
      j.val % 2 ≠ k.val % 2 := by
    intro equal
    have left := (blocks.span_edges_at_interfaces checked top gm (@highest) crossJ).1 enter
    have right := (blocks.span_edges_at_interfaces checked top gm (@highest) crossK).2 exit
    have different := spanSidesOpposite_of_check order injective checked g (markerPoint j) (markerPoint k) left.symm right.symm
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at different
    omega
  have shorterOrders := smaller _ shorter
  have compat : frame.cut.PortsCompatible blocks i height ∨ seg j.castSucc = frame.child.val.ofBelowHeight := compatible
  rcases compat with geometry | atRoot
  · exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top
      frame.cut gm (fun _ => highest) drawn whole nonempty run
      (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternate ends attach
      geometry (fun {_ _} => opposite) shorterOrders
  have childUnder (t : Fin (m + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  let b := goingRight word word.length
  let partition := chain.partition first phase stations checked alternate
  have owners (t : Fin (m + 1)) (q : Gap word) : q ∈ partition.part t ↔ chain.Owns t q :=
    chain.mem_partition_part first phase stations checked alternate
  have inherit (t : Fin (m + 1)) :
      ∃ child : partition.ChildOrder height t, ∀ u ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ u → height (gapRun word q) < height (gapRun word u)) →
        ∀ q ∈ partition.part t, q ≠ u →
          InsideTunnel (coordinateInterval child.order.coord q) (coordinateInterval child.order.coord u) := by
    obtain ⟨p,underRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).lower (childUnder t) (owners t)
    exact partition.exists_child_order_of_maximal_final_run_with_enclosure order injective drawn whole nonempty
      (Segment.ofColumn whole g) run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p underRoof low component (by
        intro p pm last
        rcases attach t p ((owners t p).mp pm) last with high | free
        · exact Or.inl (fun q qm ne => high q ((owners t q).mp qm) ne)
        · exact Or.inr (fun j kept => free j ((owners _ _).mp kept.1) ((owners _ _).mp kept.2))) shorterOrders
  let children (t : Fin (m + 1)) := (inherit t).choose
  obtain ⟨localSide,compare⟩ := frame.cut.exists_side_wall_order_of_chain_with_comparisons checked stations
    top gm (fun _ => highest) phase chain alternate children ends
  have otherEmpty (a : Bool) (different : a ≠ b) : frame.cut.sideColumns blocks i a = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,pm⟩
    have location := frame.cut.side_columns_before_after order pm
    change (if (a == b) = true then p.val < g.val else g.val < p.val) at location
    have absent : (a == b) ≠ true := fun eq => different (beq_iff_eq.mp eq)
    have after : g.val < p.val := by simpa only [absent,Bool.false_eq_true,↓reduceIte] using location
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) after
  let sides (a : Bool) : CeilingCut.SideWallOrder blocks g height (frame.cut.sideColumns blocks i a) :=
    if eq : a = b then eq.symm ▸ localSide else CeilingCut.SideWallOrder.of_empty (otherEmpty a eq)
  have sideEq : sides b = localSide := by simp [sides]
  obtain ⟨result,_,enclosed,_⟩ :=
    frame.cut.exists_local_wall_order_of_compatible_side_orders order gm (fun _ => highest)
      true (fun a => (sides a).order) (fun a => (sides a).nested) (fun a => (sides a).free) (by
      intro u k p inc cross pPort pm diff _
      have atG : GapIncident g u := inc.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      have same : u = j := by
        rcases atG with left | right
        · exact (u.isLt.ne (congrArg Fin.val left.symm)).elim
        · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (right.symm.trans frame.last.symm)))
      subst u
      have portEq : portColumn g j = j.castSucc := by
        have distinct : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
        simp [portColumn,distinct]
      by_cases samePort : p = j.castSucc
      · exact Or.inl (samePort.trans portEq.symm)
      have pmSide : p ∈ frame.cut.sideColumns blocks i b :=
        frame.cut.mem_terminal_prefix_side order pm diff
      have pMember := ends k pmSide pPort (Or.inr cross)
      have jMember := ends j side (Or.inl rfl) (Or.inl (Or.inr frame.last.symm))
      let endChild := if b then (0 : Fin (m + 1)) else Fin.last m
      have pOwn : chain.Owns endChild p := by
        change if b then chain.Owns 0 p ∧ _ else chain.Owns (Fin.last m) p ∧ _ at pMember
        cases dir : b <;> simp only [endChild,dir,Bool.false_eq_true,↓reduceIte] at pMember ⊢ <;> exact pMember.1
      have jOwn : chain.Owns endChild j.castSucc := by
        change if b then chain.Owns 0 j.castSucc ∧ _ else chain.Owns (Fin.last m) j.castSucc ∧ _ at jMember
        cases dir : b <;> simp only [endChild,dir,Bool.false_eq_true,↓reduceIte] at jMember ⊢ <;> exact jMember.1
      have rootEq := lower_component_eq_of_common_port checked jOwn frame.attaches
      have jHighest (u : Gap word) (own : u ∈ partition.part endChild) (ne : u ≠ j.castSucc) :
          height (gapRun word u) < height (gapRun word j.castSucc) := by
        have under := (owners endChild u).mp own
        change (seg u).Within (chain.component endChild).lower.val.ofBelowHeight at under
        rw [rootEq,← atRoot] at under
        have lt := lt_of_le_of_ne under.height_le
          (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
        simpa only [seg,Segment.height,gapSegment_height] using lt
      have pIn := (owners endChild p).mpr pOwn
      have jIn := (owners endChild j.castSucc).mpr jOwn
      have inside := (inherit endChild).choose_spec _ jIn jHighest _ pIn samePort
      have portMem : portColumn g j ∈ frame.cut.sideColumns blocks i b := by
        rw [portEq]
        exact side
      refine Or.inr ⟨b,pmSide,portMem,?_⟩
      change InsideTunnel (coordinateInterval (sides b).order.coord p)
        (coordinateInterval (sides b).order.coord (portColumn g j))
      rw [portEq,sideEq]
      exact ⟨((compare endChild) jIn pIn).mpr inside.1,((compare endChild) pIn jIn).mpr inside.2⟩)
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest) result enclosed (fun {_ _} => opposite)

/-- With no exterior interfaces, attachment exposure and the child
phase suffice to reassemble the final turn. -/
theorem FinalTurnWithExposedChildPhase.assemble_of_no_exterior
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : FinalTurnWithExposedChildPhase order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (noExterior : ∀ j : Fin word.length, blocks.index j.castSucc = blocks.index j.succ)
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w) :
    blocks.HasCheckedComponentOrder order injective i :=
  shape.assemble stations checked top gm highest
    (Or.inl (fun {_ _ _} _ cross _ _ _ _ => (cross (noExterior _)).elim)) smaller

set_option maxHeartbeats 1000000 in
/-- An uncovered terminal turn with aligned span endpoints can be
assembled when the prefix supplies an exposed attaching gap.
The remaining port data come from shorter span parities. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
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
    (gm : Fin.last _ ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last _ →
      height (gapRun _ p) < height (gapRun _ (Fin.last _)))
    (uncovered : ¬ GapCovered x height (Fin.last _))
    (leftEdge : (gapSegment order injective (Fin.last _)).spanLeft = x (gapLeft _ (Fin.last _)))
    (rightEdge : (gapSegment order injective (Fin.last _)).spanRight = x (gapRight _ (Fin.last _)))
    (attached : ∀ (p : Gap (RayDiagram.word (pre ++ [r]))) (lower : LowerComponent (gapSegment order injective (Fin.last _))),
      p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      (gapSegment order injective p).Within lower.val.ofBelowHeight →
      AttachingGapCanBeExposed order injective p lower.val.ofBelowHeight (p.val % 2))
    (smaller : CheckedComponentOrders (RayDiagram.word pre))
    (smallerParity : CheckedSpanSides (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  let g := Fin.last long.length
  let b := goingRight long long.length
  let seg := gapSegment order injective
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : long.length = short.length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1
    rw [wordRead,List.length_append,List.length_singleton]
  have run : (Segment.ofColumn whole g).run = r :=
    (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have root := blocks.highest_gap_eq_top_root checked top gm (@highest)
  have topGap : (gapSegment order injective (Fin.last long.length)).IsTop := root.symm ▸ (topComponent checked (seg g)).property
  have carry {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → (cast (congrArg Segment eq) s).IsTop := by cases eq; exact id
  have eq : cast (congrArg Segment drawn) (seg g) = Segment.ofColumn whole g := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g]
    congr 1
  have maximal : (Segment.ofColumn whole g).IsTop := eq ▸ carry drawn _ topGap
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered (fun _ => highest)
  by_cases existsLower : ∃ p ∈ blocks.columns i, p ≠ g
  · obtain ⟨p,pm,pg⟩ := existsLower
    have onSide : p ∈ cut.sideColumns blocks i b := cut.mem_terminal_prefix_side order pm pg
    obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
      (fun _ => highest) b (cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) onSide)
    have parity (k : Fin (n + 1)) : (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite := by
      let lower := (chain.component k).lower
      obtain ⟨q,hq⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
      have own : chain.Owns k q := by
        change (gapSegment order injective q).Within lower.val.ofBelowHeight
        rw [hq]
        exact Within.refl _
      have data := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,own⟩)
      exact spanParity_of_lower_component_of_top_final_turn lower (hq ▸ data.2.1) stations checked
        drawn whole nonempty unmarked maximal run smallerParity
    obtain ⟨phase,alternates,ends⟩ := blocks.phase_and_end_ports_of_span_parities stations checked top
      gm (fun _ => highest) cut chain leftEdge rightEdge parity
    have left {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
        (enter : blocks.index (rightTunnelColumn long j) = i) :
        x (gapLeft long g) = x (markerPoint j) :=
      leftEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 enter)
    have right {j : Fin long.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
        (exit : blocks.index (leftTunnelColumn long j) = i) :
        x (gapRight long g) = x (markerPoint j) :=
      rightEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (@highest) cross).2 exit)
    have span := Segment.spanSidesOpposite_of_endpoint_span stations checked leftEdge rightEdge
    apply blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top cut gm
      (fun _ => highest) drawn whole nonempty run
      (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternates ends ?_
      (cut.portsCompatible_of_aligned_interfaces order injective stations checked (fun _ => highest) (@left) (@right))
      ?_ smaller
    · intro k q own last
      have atEnd : q.val + 1 = long.length := by
        change q.val = short.length at last
        exact (congrArg (· + 1) last).trans length.symm
      rcases attached q (chain.component k).lower atEnd own with eqRoot | free
      · apply Or.inl
        intro s sm different
        have inside : (gapSegment order injective s).Within (gapSegment order injective q) := eqRoot.symm ▸ sm
        have low := lt_of_le_of_ne inside.height_le
          (fun eq => different (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
        simpa only [seg,Segment.height,gapSegment_height] using low
      · exact Or.inr (fun j a b => last ▸ free j a b)
    · intro j k jc kc enter exit same
      have ne := span (markerPoint j) (markerPoint k)
        (((blocks.span_edges_at_interfaces checked top gm (@highest) jc).1 enter).symm)
        (((blocks.span_edges_at_interfaces checked top gm (@highest) kc).2 exit).symm)
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
      exact ne (by omega)
  · apply blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
    intro j both
    by_cases first : j.castSucc = g
    · exact existsLower ⟨j.succ,both.2,fun second => Fin.castSucc_lt_succ.ne (first.trans second.symm)⟩
    · exact existsLower ⟨j.castSucc,both.1,first⟩

/-- An uncovered unmarked final ceiling with aligned span endpoints
and exposed attaching walls. -/
structure UncoveredFinalTurnWithEndpointSpan {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  uncovered : ¬ GapCovered x height (Fin.last word.length)
  leftEdge : (gapSegment order injective (Fin.last word.length)).spanLeft =
    x (gapLeft word (Fin.last word.length))
  rightEdge : (gapSegment order injective (Fin.last word.length)).spanRight =
    x (gapRight word (Fin.last word.length))
  attached : ∀ (p : Gap word) (lower : LowerComponent (gapSegment order injective (Fin.last word.length))),
    p.val + 1 = word.length → (gapSegment order injective p).Within lower.val.ofBelowHeight →
    AttachingGapCanBeExposed order injective p lower.val.ofBelowHeight (p.val % 2)

theorem UncoveredFinalTurnWithEndpointSpan.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : UncoveredFinalTurnWithEndpointSpan order injective)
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
  obtain ⟨pre,r,drawn,nonempty,unmarked,uncovered,left,right,attached⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have shorter : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead,List.length_append,List.length_singleton]
    exact Nat.lt_succ_self _
  exact blocks.hasCheckedComponentOrder_of_uncovered_unmarked_final_with_endpoint_span
    stations checked top drawn nonempty unmarked gm (@highest) uncovered left right attached
    (smaller _ shorter) (smallerParity _ shorter)


end MapFolding.ComponentAssembly
