import MapFolding.TerminalRayCeilingFinalAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat}
variable (chain : CoveredCeilingChain order injective g m)

/-- Consecutive child spans cover every point between the two outer
ends of the chain. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_covering_of_between_ends {t : Nat}
    (lo : (chain.component 0).val.val.spanLeft ≤ t)
    (hi : t < (chain.component (Fin.last m)).val.val.spanRight) :
    ∃ k, (chain.component k).val.val.spanLeft ≤ t ∧ t < (chain.component k).val.val.spanRight := by
  let reach (i : Nat) := ∃ h : i < m + 1, t < (chain.component ⟨i, h⟩).val.val.spanRight
  have last : ∃ i, reach i := ⟨m, Nat.lt_succ_self _, hi⟩
  classical
  let i := Nat.find last
  obtain ⟨bound, right⟩ := Nat.find_spec last
  have left : (chain.component ⟨i, bound⟩).val.val.spanLeft ≤ t := by
    by_cases empty : i = 0
    · have eq : (⟨i, bound⟩ : Fin (m + 1)) = 0 := Fin.ext empty
      rw [eq]
      exact lo
    have pred : i - 1 < m := by omega
    let k : Fin m := ⟨i - 1, pred⟩
    have earlier : ¬ reach (i - 1) := Nat.find_min last (by change i - 1 < i; omega)
    have endLe : (chain.component k.castSucc).val.val.spanRight ≤ t :=
      Nat.le_of_not_gt (fun h => earlier ⟨by omega, h⟩)
    have same : k.succ = ⟨i, bound⟩ := Fin.ext (by change i - 1 + 1 = i; omega)
    rw [← same, chain.rightStart k, ← chain.leftEnd k]
    exact endLe
  exact ⟨⟨i, bound⟩, left, right⟩

/-- An uncovered ceiling with one chain of lower components overhangs
that chain at one or both of its ends. -/
private theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends
    (lo : (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g))
    (hi : x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight) :
    GapCovered x height g := by
  intro p before after
  obtain ⟨k, left, right⟩ := RayFaceAccounting.CoveredCeilingChain.exists_child_covering_of_between_ends chain
    (lo.trans before) (after.trans_le hi)
  obtain ⟨s, _, atLeft, atRight⟩ := (chain.component k).val.val.spans_are_covered left right
  obtain ⟨q, root⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have low : s.ofBelowHeight.height < (gapSegment order injective g).height :=
    (mem_belowHeight.mp s.runMem).2
  have lower := congrArg Segment.left root
  have upper := congrArg Segment.right root
  obtain ⟨runLeft, runRight⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps q
  have below := root.symm ▸ low
  refine ⟨q, ?_, runLeft.trans (lower.trans_le atLeft), atRight.trans_le (upper.symm.le.trans runRight)⟩
  simpa only [Segment.height, gapSegment_height] using below

/-- The span of a contacting lower component lies inside the span of
the ceiling's full component, including when the ceiling overhangs. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check
    (checked : check (drawWord x height) = true) (k : Fin (m + 1)) :
    (chain.component k).val.val.ofBelowHeight.Within (gapSegment order injective g) := by
  obtain ⟨p, eq⟩ := (gapSegment_bijective order injective).2 (chain.component k).val.val.ofBelowHeight
  have own : chain.Owns k p := by
    change (gapSegment order injective p).Within (chain.component k).val.val.ofBelowHeight
    rw [eq]
    exact Within.refl _
  exact eq ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨_, own⟩)).2

def TerminalRayCeilingInternal.NeedsStart : Prop :=
  m = 0 ∨ (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g)

def TerminalRayCeilingInternal.NeedsFinish : Prop :=
  m = 0 ∨ x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight

theorem TerminalRayCeilingInternal.even_contacts_of_both_ends (checked : check (drawWord x height) = true)
    (left : NeedsStart chain) (right : NeedsFinish chain) : m % 2 = 0 := by
  rcases left with empty | left
  · rw [empty]
  rcases right with empty | right
  · rw [empty]
  exact chain.even_contacts checked
    (RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends chain left right)

theorem TerminalRayCeilingInternal.exists_order_with_needed_ends (first : Bool)
    (checked : check (drawWord x height) = true) :
    Nonempty (RayChain.EndOrder m (chain.advance first) (NeedsStart chain) (NeedsFinish chain)) := by
  by_cases empty : m = 0
  · obtain ⟨strip⟩ := chain.exists_order_of_no_contacts first empty
    exact ⟨strip.withEndRequirements _ _⟩
  by_cases left : NeedsStart chain
  · by_cases right : NeedsFinish chain
    · obtain ⟨strip⟩ := chain.exists_order first checked
        (RayFaceAccounting.CoveredCeilingChain.gapCovered_of_inside_chain_ends chain
          (left.resolve_left empty) (right.resolve_left empty))
      exact ⟨strip.withEndRequirements _ _⟩
    · obtain ⟨strip⟩ := RayChain.exists_order_with_start_exposed
        (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
      rw [List.length_ofFn] at strip
      exact ⟨strip.weaken (fun _ => trivial) (fun h => (right h).elim)⟩
  · obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed
      (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
    rw [List.length_ofFn] at strip
    exact ⟨strip.weaken (fun h => (left h).elim) (fun _ => trivial)⟩

end

theorem TerminalRayCeilingInternal.turn_ports_at_needed_ends
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word} {m : Nat}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
    (NeedsStart chain ∧ chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (NeedsFinish chain ∧ chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2) := by
  let p := portColumn g j
  have pm := port_mem incident
  obtain ⟨t,own⟩ := chain.mem_lowerColumns.mp pm
  by_cases empty : m = 0
  · have owner (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, owner 0 ▸ own, page⟩
    · exact Or.inr ⟨Or.inl empty, owner (Fin.last m) ▸ own, by simp only [empty,Nat.add_zero]; omega⟩
  let pos := Nat.pos_of_ne_zero empty
  let first : Fin m := ⟨0,pos⟩
  let last : Fin m := ⟨m - 1,by omega⟩
  have lastChild : last.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
  have opposite := chain.opposite_contacts_of_child_span_parity parity
  have atG : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
  rcases chain.incident_turn_port_at_end stations checked incident with
    ⟨owner, atLeft, pLeft⟩ | ⟨owner, atRight, pRight⟩
  · let child := (chain.component 0).val
    have contact : child.val.spanRight = x (markerPoint (chain.ray first).val) :=
      chain.leftEnd first
    have seen := (chain.ray first).property.2.1
    have left := (span_bounds owner).1
    rw [(spans_ofBelowHeight _).1] at left
    have need : NeedsStart chain := Or.inr (left.trans_eq (pLeft.trans atLeft))
    have phase := child_side_phase_at_boundary checked child false
      ⟨need.resolve_left empty,seen.1.trans_eq contact.symm,contact.trans_le seen.2.le⟩
      (parity 0) _ contact.symm
    change ((chain.ray first).val.val + 2) % 2 = rightEndParity word g at phase
    have alternates := chain.contact_parity opposite first
    change (chain.ray first).val.val % 2 = (chain.phase + 0) % 2 at alternates
    have jSide : rightEndParity word g ≠ j.val % 2 := by
      intro eq
      have rightPoint := (right_end_iff_parity atG).mpr eq
      exact (order.gaps g).ne (atLeft.symm.trans (congrArg x rightPoint).symm)
    exact Or.inl ⟨need, owner, by omega⟩
  · have rightPoint : gapRight word g = markerPoint j := by
      rcases incident_end atG with left | right
      · exact ((order.gaps g).ne ((congrArg x left).trans atRight)).elim
      · exact right
    let child := (chain.component (Fin.last m)).val
    have contact : child.val.spanLeft = x (markerPoint (chain.ray last).val) := by
      change (chain.component (Fin.last m)).val.val.spanLeft = _
      rw [← lastChild]
      exact chain.rightStart last
    have seen := (chain.ray last).property.2.1
    obtain ⟨s,atRightSpan⟩ := span_right_word_point order injective child.val.ofBelowHeight
    have right := (span_bounds owner).2
    rw [(spans_ofBelowHeight _).2] at right
    have need : NeedsFinish chain := Or.inr ((pRight.trans atRight).symm.trans_le right)
    have phase := child_side_phase_at_boundary checked child true
      ⟨seen.1.le.trans_eq contact.symm,contact.trans_lt seen.2,need.resolve_left empty⟩
      (parity (Fin.last m)) s (atRightSpan.trans (spans_ofBelowHeight child.val).2)
    have different := parity (Fin.last m) (markerPoint (chain.ray last).val) s
      (contact.symm.trans (spans_ofBelowHeight child.val).1.symm) atRightSpan
    have alternates := chain.contact_parity opposite last
    change (chain.ray last).val.val % 2 = (chain.phase + (m - 1)) % 2 at alternates
    change ((chain.ray last).val.val + 1) % 2 ≠ s.val % 2 at different
    have jSide := (right_end_iff_parity atG).mp rightPoint
    exact Or.inr ⟨need, owner, by omega⟩

/-- Child span parities locate both attaching turns of a covered
ceiling on the exposed pages of its end children. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.turn_ports_use_exposed_ends_of_child_span_parity
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {g : Gap word} {m : Nat}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (_covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
    (chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2) :=
  (turn_ports_at_needed_ends chain stations checked parity incident).imp And.right And.right

/-- A component order can expose the walls of an attaching gap when
the gap is the root or no retained cut uses the attaching side. -/
def AttachingGapCanBeExposed
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (p : Gap word) (root : Segment (drawWord x height)) (side : Nat) : Prop :=
  gapSegment order injective p = root ∨ ∀ j : Fin word.length,
    (gapSegment order injective j.castSucc).Within root →
    (gapSegment order injective j.succ).Within root → j.val % 2 ≠ side

/-- Assemble a checked covered ceiling from its child orders. An exterior
port on a turn's page only needs to fit inside the attaching port in the
order of their common child. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder height t)
    (fits : ∀ (t : Fin (m + 1)) {j k : Fin word.length} {p : Gap word},
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
      IncidentCut chain.lowerColumns g j → j.val % 2 = k.val % 2 →
      chain.Owns t p → chain.Owns t (portColumn g j) → p ≠ portColumn g j →
      InsideTunnel (coordinateInterval (children t).order.coord p)
        (coordinateInterval (children t).order.coord (portColumn g j))) :
    blocks.HasCheckedComponentOrder order injective i := by
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  let partition := chain.partition first stations checked opposite
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part stations checked opposite
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  let ports : Set (Nat × Wall word.length) := {w | ∃ c : Fin word.length,
    blocks.index c.castSucc ≠ blocks.index c.succ ∧ GapIncident w.2.2 c ∧
      w.2.2 ∈ insert g chain.lowerColumns ∧ c.val % 2 = w.1}
  have turnEnds (c : Fin word.length) (inc : IncidentCut chain.lowerColumns g c) :=
    chain.turn_ports_use_exposed_ends_of_child_span_parity stations checked covered parity inc
  have used {page p} (req : (page,p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_,_,_,mem,_⟩ := req
    exact mem
  have exteriorEnds {page p} (req : (page,p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns) :
      (chain.Owns 0 p.2 ∧ page = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed page p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ page = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed page p) := by
    obtain ⟨c,cross,inc,_,rfl⟩ := req
    have free {t : Fin (m + 1)} (own : chain.Owns t p.2) : (children t).order.Exposed (c.val % 2) p := by
      apply (children t).exposed c _ ((owns _ _).mpr own) inc p.1
      intro kept
      have member {q} (qm : q ∈ partition.part t) : q ∈ blocks.columns i :=
        columns.symm ▸ Finset.mem_insert_of_mem (partition.mem_part.mp qm).1
      exact cross ((blocks.mem_columns.mp (member kept.1)).symm.trans (blocks.mem_columns.mp (member kept.2)))
    rcases blocks.covered_exterior_port_uses_end_child chain checked covered top columns parity cross inc mem
      with ⟨own,page⟩ | ⟨own,page⟩
    · exact Or.inl ⟨own,page,free own⟩
    · exact Or.inr ⟨own,page,free own⟩
  have compatible {page p} (req : (page,p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      (c : Fin word.length) (inc : IncidentCut chain.lowerColumns g c) (same : c.val % 2 = page) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g c) ∧
        (children t).order.coord (false,portColumn g c) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true,portColumn g c) := by
    have bounds (t : Fin (m + 1)) (own : chain.Owns t p.2) (attach : chain.Owns t (portColumn g c)) :
        (children t).order.coord (false,portColumn g c) ≤ (children t).order.coord p ∧
          (children t).order.coord p ≤ (children t).order.coord (true,portColumn g c) := by
      have pMem := (owns _ _).mpr own
      have attachMem := (owns _ _).mpr attach
      by_cases eq : p.2 = portColumn g c
      · rcases p with ⟨a,q⟩
        change q = _ at eq
        subst q
        have ordered := (children t).order.ordered _ attachMem
        cases a
        · exact ⟨le_rfl,ordered.le⟩
        · exact ⟨ordered.le,le_rfl⟩
      · obtain ⟨k,cross,port,_,pageEq⟩ := req
        have inside := fits t cross port inc (same.trans pageEq.symm) own attach eq
        have ordered := (children t).order.ordered _ pMem
        rcases p with ⟨a,q⟩
        cases a
        · exact ⟨inside.1.le,(ordered.trans inside.2).le⟩
        · exact ⟨(inside.1.trans ordered).le,inside.2.le⟩
    have even := chain.even_contacts checked covered
    rcases exteriorEnds req mem with ⟨e,h,_⟩ | ⟨e,h,_⟩
      <;> rcases turnEnds c inc with ⟨turnOwn,t⟩ | ⟨turnOwn,t⟩
    · exact ⟨0,e,turnOwn,bounds 0 e turnOwn⟩
    · omega
    · omega
    · exact ⟨Fin.last m,e,turnOwn,bounds (Fin.last m) e turnOwn⟩
  obtain ⟨out,nested,exposed,enclosed⟩ :=
    chain.exists_wall_order_with_outermost_ceiling stations checked covered opposite children turnEnds
      ports (fun {_ _} => used) (fun {_ _} => exteriorEnds) (fun {_ _} => compatible)
  let walls : PartialWallOrder first word.get (blocks.columns i) := columns.symm ▸ out
  have outCoord : walls.coord = out.coord := by
    generalize blocks.columns i = dest at columns walls
    subst dest
    rfl
  have outFree (side : Nat) (p : Wall word.length) : walls.Exposed side p ↔ out.Exposed side p := by
    generalize blocks.columns i = dest at columns walls
    subst dest
    rfl
  let result : blocks.LocalWallOrder height i := ⟨walls,by
    intro p q pm qm overlaps levels
    rw [outCoord]
    exact nested (columns ▸ pm) (columns ▸ qm) overlaps levels,by
    intro c cross p inc pm a
    exact (outFree _ _).mpr (exposed _ _ ⟨c,cross,inc,columns ▸ pm,rfl⟩)⟩
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result
  · intro p pm ne
    change InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g)
    rw [outCoord]
    exact enclosed p ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
  · intro a b ca cb entrance exit same
    have span := chain.spanSidesOpposite_of_children checked covered parity (markerPoint a) (markerPoint b)
      (((blocks.span_edges_at_interfaces checked top gm highest ca).1 entrance).symm)
      (((blocks.span_edges_at_interfaces checked top gm highest cb).2 exit).symm)
    change (a.val + 1) % 2 ≠ (b.val + 1) % 2 at span
    omega

/-- Exterior rays aligned with the ceiling edges need no port
comparisons with the attaching turns. -/
theorem Blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling_with_child_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (covered : GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder height t)
    (aligned : ∀ {j : Fin word.length} {p : Gap word},
      blocks.index j.castSucc ≠ blocks.index j.succ → GapIncident p j → p ∈ chain.lowerColumns →
        x (markerPoint j) = x (gapLeft word g) ∨ x (markerPoint j) = x (gapRight word g)) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports stations checked top
    chain columns covered parity children
  intro t j k p cross port incident same own _ _
  have low {q : Gap word} (mem : q ∈ chain.lowerColumns) :
      height (gapRun word q) < height (gapRun word g) := by
    obtain ⟨u, h⟩ := chain.mem_lowerColumns.mp mem
    exact ((chain.owns_iff_span_overlap checked).mp h).1
  have noRay : (word.get j).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    have level := congrArg height (ray_same_run j ray)
    rcases incident with ⟨atCeiling, mem⟩ | ⟨atCeiling, mem⟩
    · exact (low mem).ne (level.symm.trans (congrArg (height ∘ gapRun word) atCeiling))
    · exact (low mem).ne (level.trans (congrArg (height ∘ gapRun word) atCeiling))
  have station : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at noRay
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at noRay <;> simp [IsStation, markerPoint, read]
  have distinct : x (markerPoint j) ≠ x (markerPoint k) := by
    intro eq
    have ray := (blocks.atBoundary k cross).1
    have isRay := (switchWalls_eq_isRay k).symm.trans ray
    exact markerPoint_not_station isRay (stations station eq ▸ station)
  have atG : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
  have atJ := marker_at_end_of_incident_gap (x := x) atG
  rcases atJ with atJ | atJ <;> rcases aligned cross port (chain.mem_lowerColumns.mpr ⟨t, own⟩) with atK | atK
  · exact (distinct (atJ.trans atK.symm)).elim
  · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atJ.symm atK.symm) same).elim
  · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atK.symm atJ.symm) same.symm).elim
  · exact (distinct (atJ.trans atK.symm)).elim

/-- A covered ceiling spanning its component has a checked order
when its children have only internal turns. The ceiling's span places
each child's attaching turns and the exterior rays at the needed edges. -/
theorem Blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling_with_turn_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {q}, q ∈ blocks.columns i → q ≠ g → height (gapRun word q) < height (gapRun word g))
    (covered : GapCovered x height g)
    (spans : x (gapLeft word g) = (gapSegment order injective g).spanLeft ∧
      x (gapRight word g) = (gapSegment order injective g).spanRight)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    blocks.HasCheckedComponentOrder order injective i := by
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm highest
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  have children (t : Fin (m + 1)) : Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
    apply chain.exists_turn_child_order_of_span_sides stations checked opposite t (parity t) (onlyTurns t)
    intro j p leaves own port turn
    have low := chain.mem_lowerColumns.mpr ⟨t, own⟩
    have pm : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem low
    have kept : RetainedCut (blocks.columns i) j := by
      have same := blocks.overlaps (RayStationStack.incident_gaps_overlap_of_turn order turn)
      rcases port with rfl | rfl
      · exact ⟨pm, blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans same)⟩
      · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp pm).trans same.symm), pm⟩
    have noCut : ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) := fun both =>
      leaves.elim (fun h => h.2 both.2) (fun h => h.2 both.1)
    obtain ⟨inc, attached⟩ := chain.turn_incident_to_cut_free_child checked own port turn (columns ▸ kept) noCut
    have ends := chain.incident_turn_port_at_end stations checked inc
    have childEnds := chain.span_eq_child_ends checked covered
    rw [attached] at ends
    rcases ends with ⟨owner, atCeiling, edge⟩ | ⟨owner, atCeiling, edge⟩
    · have atFirst := chain.owns_unique checked own owner
      subst t
      exact ⟨fun _ => edge.trans (atCeiling.trans (spans.1.trans childEnds.1)),
        fun eq => ((order.gaps p).ne (edge.trans eq.symm)).elim⟩
    · have atLast := chain.owns_unique checked own owner
      subst t
      exact ⟨fun eq => ((order.gaps p).ne (eq.trans edge.symm)).elim,
        fun _ => edge.trans (atCeiling.trans (spans.2.trans childEnds.2))⟩
  apply blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling_with_child_orders stations checked top
    chain columns covered parity (fun t => Classical.choice (children t))
  intro j p cross port mem
  have pm : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem mem
  have part := (blocks.mem_columns.mp pm).symm
  have options : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
    cases dir : goingRight word j.val <;>
      simpa [GapIncident,rightTunnelColumn,leftTunnelColumn,dir,or_comm] using port
  obtain ⟨left,right⟩ := blocks.span_edges_at_interfaces checked top gm highest cross
  rcases options with rfl | rfl
  · exact Or.inl ((left part).symm.trans spans.1.symm)
  · exact Or.inr ((right part).symm.trans spans.2.symm)

set_option maxHeartbeats 1500000 in
/-- Reattach a covered final turn whose attaching port can be exposed.
A nonroot port needs direct overlap with the exterior ports it encloses. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port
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
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (_turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (_underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : (gapSegment order injective j.castSucc).Within lower.val.ofBelowHeight)
    (exposable : AttachingGapCanBeExposed order injective j.castSucc lower.val.ofBelowHeight (j.val % 2))
    (fits : gapSegment order injective j.castSucc = lower.val.ofBelowHeight ∨
      ∀ (k : Fin (RayDiagram.word (pre ++ [r])).length) (p : Gap (RayDiagram.word (pre ++ [r]))),
        blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k →
        (gapSegment order injective p).Within lower.val.ofBelowHeight →
        k.val % 2 = j.val % 2 → p ≠ j.castSucc → GapOverlap x p j.castSucc ∧
          height (gapRun _ p) < height (gapRun _ j.castSucc))
    (orders : CheckedComponentOrders (RayDiagram.word pre)) :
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
  have lastIndex : j.val + 1 = word.length := congrArg Fin.val last
  have attachChild {t : Fin (m + 1)} (own : chain.Owns t j.castSucc) :
      chain.component t = lower := by
    by_contra ne
    have disjoint := below_top_spans_separated checked ne
    have a := span_bounds own
    have b := span_bounds attachment
    rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at a b
    have width := (gapSegment order injective j.castSucc).nonempty checked
    rcases disjoint with before | after <;> omega
  have childUnder (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).val.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨t,own⟩)).2
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
    exact atQ ▸ spanSidesOpposite_of_check order injective checked q
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  let partition := chain.partition first stations checked opposite
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part stations checked opposite
  have data (t : Fin (m + 1)) :
      ∃ out : partition.ChildOrder height t, ∀ p ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ p → height (gapRun word q) < height (gapRun word p)) →
        ∀ q ∈ partition.part t, q ≠ p →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord p) := by
    obtain ⟨p,inRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).val (childUnder t) (owns t)
    refine partition.exists_child_order_of_maximal_final_run_with_enclosure order injective
      drawn whole nonempty _ run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p inRoof low component (fun a am al => ?_) orders
    have atAttach : a = j.castSucc := Fin.ext (al.trans (Nat.succ.inj (lastIndex.trans length)).symm)
    subst a
    have atChild := attachChild ((owns t _).mp am)
    have index : (RayDiagram.word pre).length = j.val := Nat.succ.inj (length.symm.trans lastIndex.symm)
    rcases exposable with root | unused
    · left
      intro q qm ne
      have within : (seg q).Within (seg j.castSucc) := by
        have own : (seg q).Within (chain.component t).val.val.ofBelowHeight := (owns t q).mp qm
        rwa [atChild, ← root] at own
      have strict := lt_of_le_of_ne within.height_le
        (fun eq => ne (gapSegment_injective order injective (within.eq_of_height_eq checked eq)))
      simpa only [seg,Segment.height,gapSegment_height] using strict
    · right
      intro k kept
      rw [index]
      have left : (seg k.castSucc).Within (chain.component t).val.val.ofBelowHeight := (owns t _).mp kept.1
      have right : (seg k.succ).Within (chain.component t).val.val.ofBelowHeight := (owns t _).mp kept.2
      rw [atChild] at left right
      exact unused k left right
  choose children enclosesChild using data
  apply blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports stations checked top
    chain columns covered parity children
  intro t c k p cross port inc same own attach ne
  have notCast : c.castSucc ≠ g := fun eq => c.isLt.ne (congrArg Fin.val eq)
  have atCut : c = j := by
    rcases inc with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact (notCast eq).elim
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val (eq.trans last.symm)))
  have atPort : portColumn g c = j.castSucc :=
    (ite_eq_right notCast).trans (congrArg Fin.castSucc atCut)
  have pMem := (owns _ _).mpr own
  have attachMem := (owns _ _).mpr attach
  have childEq := attachChild (atPort ▸ attach)
  rcases fits with root | direct
  · apply enclosesChild t _ attachMem _ _ pMem ne
    intro u um different
    have within : (seg u).Within (chain.component t).val.val.ofBelowHeight := (owns _ _).mp um
    rw [childEq, ← root, ← atPort] at within
    have strict := lt_of_le_of_ne within.height_le
      (fun eq => different (gapSegment_injective order injective (within.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using strict
  · have within : (seg p).Within lower.val.ofBelowHeight := childEq ▸ own
    have page : k.val % 2 = j.val % 2 := same.symm.trans (congrArg (fun (j : Fin word.length) => j.val % 2) atCut)
    obtain ⟨overlap, below⟩ := direct k p cross port within page (atPort ▸ ne)
    exact (children t).contains pMem attachMem (atPort.symm ▸ overlap) (atPort.symm ▸ below)

theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_at_child_root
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
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (orders : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_covered_final_turn_with_exposed_port stations checked top drawn nonempty
    unmarked chain columns covered last turn lower underRoof
    (attachment.symm ▸ Within.refl _) (Or.inl attachment) (Or.inl attachment) orders

theorem Blocks.hasCheckedComponentOrder_of_covered_final_turn_after_ray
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
    {m : Nat} (chain : CoveredCeilingChain order injective (Fin.last _) m)
    (columns : blocks.columns i = insert (Fin.last _) chain.lowerColumns)
    (covered : GapCovered x height (Fin.last _))
    {j k : Fin (RayDiagram.word (pre ++ [r])).length} (last : j.succ = Fin.last _)
    (turn : ((RayDiagram.word (pre ++ [r])).get j).switchWalls = false)
    (_before : k.succ = j.castSucc) (_ray : ((RayDiagram.word (pre ++ [r])).get k).switchWalls = true)
    (_pass : InGap x (markerPoint k) (Fin.last _))
    (lower : LowerComponent (gapSegment order injective (Fin.last _)))
    (underRoof : lower.val.ofBelowHeight.Within (gapSegment order injective (Fin.last _)))
    (attachment : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (orders : CheckedComponentOrders (RayDiagram.word pre))
    (_spans : CheckedSpanSides (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i :=
  blocks.hasCheckedComponentOrder_of_covered_final_turn_at_child_root stations checked top drawn nonempty
    unmarked chain columns covered last turn lower underRoof attachment orders

end MapFolding.ComponentAssembly
