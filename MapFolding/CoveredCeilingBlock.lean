import MapFolding.CoveredCeilingParity

/-! Apply covered-ceiling assembly to a maximal overlap component.
The port conditions follow when the relevant gaps span their children. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelWallOrder TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat}

/-- The highest gap of a block is its maximal overlap root. -/
theorem Blocks.highest_gap_eq_top_root
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    gapSegment order injective g = (topComponent checked (gapSegment order injective g)).val := by
  let seg := gapSegment order injective
  let root := topComponent checked (seg g)
  have gWithin : (seg g).Within root.val := within_topComponent checked (seg g)
  obtain ⟨r, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have sameRoot : topComponent checked (seg r) = root :=
    topComponent_eq_of_within checked (atRoot.symm ▸ Within.refl root.val)
  have rm : r ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top r g).mpr sameRoot).symm)
  have same : r = g := by
    by_contra ne
    have low := highest rm ne
    have ge : (seg g).height ≤ (gapSegment order injective r).height := by
      rw [atRoot]
      exact gWithin.height_le
    simp only [seg, Segment.height, gapSegment_height] at ge
    exact low.not_ge ge
  have rootEq : seg g = root.val := same ▸ atRoot
  exact rootEq

/-- The strict descendants of the highest gap are precisely the
remaining gaps in its maximal component. -/
theorem Blocks.columns_eq_insert_lowerColumns
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    blocks.columns i = insert g chain.lowerColumns := by
  let seg := gapSegment order injective
  have rootEq := blocks.highest_gap_eq_top_root checked top gm highest
  ext p
  rw [Finset.mem_insert, chain.mem_lowerColumns_iff_within checked]
  constructor
  · intro pm
    by_cases eq : p = g
    · exact Or.inl eq
    · have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
      refine Or.inr ⟨?_, ?_⟩
      · simpa only [Segment.height, gapSegment_height] using highest pm eq
      · change (gapSegment order injective p).Within (gapSegment order injective g)
        rw [rootEq]
        change (gapSegment order injective p).Within (topComponent checked (gapSegment order injective g)).val
        rw [← same]
        exact within_topComponent checked (seg p)
  · rintro (rfl | ⟨_, within⟩)
    · exact gm
    · exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans
        ((top p g).mpr (topComponent_eq_of_within checked (rootEq ▸ within))).symm)

private theorem exterior_bounds {j : Fin word.length}
    (cross : blocks.index j.castSucc ≠ blocks.index j.succ) (gm : g ∈ blocks.columns i) :
    (blocks.index (rightTunnelColumn word j) = i → x (markerPoint j) ≤ x (gapLeft word g)) ∧
      (blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) ≤ x (markerPoint j)) := by
  obtain ⟨ray, _, t, left, right, _⟩ := blocks.atBoundary j cross
  obtain ⟨lEnd, rStart⟩ := adjacent_ray_gaps j ray
  have same := (blocks.mem_columns.mp gm).symm
  constructor
  · intro entry
    have before : blocks.index (leftTunnelColumn word j) < blocks.index g := by
      rw [same, ← entry, left, right]
      exact Nat.lt_succ_self _
    simpa only [lEnd] using blocks.geometricOrder before
  · intro exit
    have before : blocks.index g < blocks.index (rightTunnelColumn word j) := by
      rw [same, ← exit, left, right]
      exact Nat.lt_succ_self _
    simpa only [rStart] using blocks.geometricOrder before

/-- An exterior port faces its component from the left or right. Its
abscissa bounds the ceiling from that side. -/
private theorem exterior_port_position
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    {p : Gap word} (port : GapIncident p j) (pm : p ∈ blocks.columns i) (gm : g ∈ blocks.columns i) :
    (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j)) := by
  have ray := (blocks.atBoundary j cross).1
  obtain ⟨lEnd, rStart⟩ := adjacent_ray_gaps j ray
  have whereAt : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;>
      simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  have same := (blocks.mem_columns.mp pm).symm
  obtain ⟨lo, hi⟩ := exterior_bounds blocks cross gm
  rcases whereAt with rfl | rfl
  · exact Or.inr ⟨congrArg x lEnd, hi same⟩
  · exact Or.inl ⟨congrArg x rStart, lo same⟩

private theorem cast_coord {n : Nat} {b : Bool} {w : Fin n → Junction}
    {a c : Finset (Fin (n + 1))} (same : a = c) (o : PartialWallOrder b w a) :
    (same ▸ o : PartialWallOrder b w c).coord = o.coord := by
  subst c
  rfl

private theorem cast_exposed {n : Nat} {b : Bool} {w : Fin n → Junction}
    {a c : Finset (Fin (n + 1))} (same : a = c) (o : PartialWallOrder b w a)
    (parity : Nat) (p : Wall n) :
    (same ▸ o : PartialWallOrder b w c).Exposed parity p ↔ o.Exposed parity p := by
  subst c
  rfl

/-- Given child orders and spanning exterior ports, a covered ceiling
assembles with full overlap nesting and exposure at the specified
leaving rays. The retained set may be a lower-height component. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_order_with_outermost_spanning_ceiling
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (leaves : Fin word.length → Prop)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut (insert g chain.lowerColumns) j)
    (leavingRay : ∀ j, leaves j → (word.get j).switchWalls = true)
    (exteriorSpans : ∀ {j p}, leaves j → GapIncident p j → p ∈ chain.lowerColumns →
      ∃ t, chain.Spans t p ∧
        ((x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
          (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j)))) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ {j p}, leaves j → GapIncident p j → p ∈ insert g chain.lowerColumns →
        ∀ a, combined.Exposed (j.val % 2) (a, p)) ∧
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord g) := by
  let partition := chain.partition first stations checked opposite
  have exposedEnd {j : Fin word.length} {p : Gap word} (cross : leaves j)
      (port : GapIncident p j) (pm : p ∈ chain.lowerColumns) :
      (chain.Spans 0 p ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (chain.Spans (Fin.last m) p ∧ j.val % 2 = (chain.phase + m) % 2) := by
    obtain ⟨t, spans, boundary⟩ := exteriorSpans cross port pm
    exact chain.spanning_ray_port_uses_exposed_end stations checked opposite spans boundary
  have turns (j : Fin word.length) (incident : IncidentCut chain.lowerColumns g j) :=
    chain.turn_ports_use_exposed_ends stations checked opposite turnSpans incident
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    leaves j ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ insert g chain.lowerColumns ∧ tag.1 = j.val % 2}
  have active {side p} (tag : (side, p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_, _, _, mem, _⟩ := tag
    exact mem
  have exteriorFree {j : Fin word.length} {p : Wall word.length} {t : Fin (m + 1)}
      (cross : leaves j) (port : GapIncident p.2 j)
      (own : chain.Owns t p.2) : (children t).order.Exposed (j.val % 2) p := by
    have ownPart := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
    have leaves : ¬ RetainedCut (partition.part t) j := by
      intro kept
      exact notRetained j cross ⟨Finset.mem_insert_of_mem (partition.mem_part.mp kept.1).1,
        Finset.mem_insert_of_mem (partition.mem_part.mp kept.2).1⟩
    exact (children t).exposed j leaves ownPart port p.1
  have portEnds {side p} (tag : (side, p) ∈ ports) (pm : p.2 ∈ chain.lowerColumns) :
      (chain.Owns 0 p.2 ∧ side = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed side p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ side = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed side p) := by
    obtain ⟨j, cross, inc, _, rfl⟩ := tag
    rcases exposedEnd cross inc pm with ⟨span, side⟩ | ⟨span, side⟩
    · exact Or.inl ⟨span.1, side, exteriorFree cross inc span.1⟩
    · exact Or.inr ⟨span.1, side, exteriorFree cross inc span.1⟩
  have compatible {side p} (tag : (side, p) ∈ ports) (pm : p.2 ∈ chain.lowerColumns)
      (j : Fin word.length) (incident : IncidentCut chain.lowerColumns g j) (sameSide : j.val % 2 = side) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g j) ∧
        (children t).order.coord (false, portColumn g j) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true, portColumn g j) := by
    obtain ⟨k, cross, port, _, rfl⟩ := tag
    have ray := leavingRay k cross
    have nest (t : Fin (m + 1)) (spans : chain.Spans t p.2) (own : chain.Owns t (portColumn g j)) :
        (children t).order.coord (false, portColumn g j) ≤ (children t).order.coord p ∧
          (children t).order.coord p ≤ (children t).order.coord (true, portColumn g j) := by
      obtain ⟨overlap, low⟩ := chain.spanning_exterior_port_below_turn stations checked ray port sameSide
        incident spans.1 own spans.2.1 spans.2.2
      have pMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr spans.1
      have qMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
      have inner := (children t).contains pMem qMem overlap low
      have pair := (children t).order.ordered _ pMem
      rcases p with ⟨a, _⟩
      cases a
      · exact ⟨inner.1.le, (pair.trans inner.2).le⟩
      · exact ⟨(inner.1.trans pair).le, inner.2.le⟩
    have even := chain.even_contacts checked covered
    rcases exposedEnd cross port pm with ⟨spans, pSide⟩ | ⟨spans, pSide⟩ <;>
      rcases turns j incident with ⟨own, qSide⟩ | ⟨own, qSide⟩
    · exact ⟨0, spans.1, own, nest 0 spans own⟩
    · omega
    · omega
    · exact ⟨Fin.last m, spans.1, own, nest (Fin.last m) spans own⟩
  obtain ⟨combined, nested, exposed, inside⟩ := chain.exists_wall_order_with_outermost_ceiling
    stations checked covered opposite children turns ports (fun {_ _} => active)
      (fun {_ _} => portEnds) (fun {_ _} => compatible)
  exact ⟨combined, nested, (fun {j p} cross inc mem a =>
    exposed (j.val % 2) (a, p) ⟨j, cross, inc, mem, rfl⟩), inside⟩

/-- Spanning ports suffice for inserting the covered ceiling. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_order_with_spanning_ports
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (leaves : Fin word.length → Prop)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut (insert g chain.lowerColumns) j)
    (leavingRay : ∀ j, leaves j → (word.get j).switchWalls = true)
    (exteriorSpans : ∀ {j p}, leaves j → GapIncident p j → p ∈ chain.lowerColumns →
      ∃ t, chain.Spans t p ∧
        ((x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
          (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j)))) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ {j p}, leaves j → GapIncident p j → p ∈ insert g chain.lowerColumns →
        ∀ a, combined.Exposed (j.val % 2) (a, p)) := by
  obtain ⟨combined, nested, free, _⟩ := chain.exists_order_with_outermost_spanning_ceiling
    stations checked covered opposite children turnSpans leaves notRetained leavingRay exteriorSpans
  exact ⟨combined, nested, free⟩

/-- Spanning exterior ports and turn ports that reach their inner
contacts allow a covered ceiling to preserve its maximal component's
exterior wall exposure. -/
theorem Blocks.exists_local_order_with_covered_ceiling_outermost
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (exteriorSpans : ∀ {j p}, blocks.index j.castSucc ≠ blocks.index j.succ →
      GapIncident p j → p ∈ chain.lowerColumns → ∃ t, chain.Spans t p) :
    ∃ result : blocks.LocalWallOrder height i,
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g) := by
  have gm : g ∈ blocks.columns i := by simp [columns]
  have lowerSubset : chain.lowerColumns ⊆ blocks.columns i := by
    intro p hp
    rw [columns]
    exact Finset.mem_insert_of_mem hp
  obtain ⟨combined, nested, exposed, inside⟩ := chain.exists_order_with_outermost_spanning_ceiling
    stations checked covered
    opposite children turnSpans (fun j => blocks.index j.castSucc ≠ blocks.index j.succ)
    (fun j cross kept => cross ((blocks.mem_columns.mp (columns.symm ▸ kept.1)).symm.trans
      (blocks.mem_columns.mp (columns.symm ▸ kept.2))))
    (fun j cross => (blocks.atBoundary j cross).1)
    (fun cross port pm => by
      obtain ⟨t, span⟩ := exteriorSpans cross port pm
      exact ⟨t, span, exterior_port_position blocks cross port (lowerSubset pm) gm⟩)
  let result : blocks.LocalWallOrder height i := ⟨columns.symm ▸ combined, by
    intro p q pm qm ov low
    rw [cast_coord]
    exact nested (columns ▸ pm) (columns ▸ qm) ov low, by
    intro j cross p inc mem a
    exact (cast_exposed columns.symm combined _ _).mpr
      (exposed cross inc (columns ▸ mem) a)⟩
  have coords : result.order.coord = combined.coord := cast_coord columns.symm combined
  exact ⟨result, coords.symm ▸ inside⟩

/-- An aligned exterior ray can use a spanning gap in its end child
to certify its page, even when its own port stops before the contact. -/
theorem Blocks.exists_local_order_of_aligned_covered_ceiling
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (leftAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (leftWitness : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → rightTunnelColumn word j ∈ chain.lowerColumns →
      ∃ q, chain.Spans 0 q ∧ x (gapLeft word q) = x (markerPoint j))
    (rightWitness : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → leftTunnelColumn word j ∈ chain.lowerColumns →
      ∃ q, chain.Spans (Fin.last m) q ∧ x (gapRight word q) = x (markerPoint j)) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      (∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
        blocks.index k.castSucc ≠ blocks.index k.succ →
        blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
        j.val % 2 ≠ k.val % 2) := by
  let partition := chain.partition first stations checked opposite
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ insert g chain.lowerColumns ∧ tag.1 = j.val % 2}
  have active {side p} (tag : (side, p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨_, _, _, mem, _⟩ := tag
    exact mem
  have exterior {j : Fin word.length} {p : Gap word}
      (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (port : GapIncident p j) (pm : p ∈ insert g chain.lowerColumns) :
      (p = rightTunnelColumn word j ∧ x (gapLeft word g) = x (markerPoint j)) ∨
      (p = leftTunnelColumn word j ∧ x (gapRight word g) = x (markerPoint j)) := by
    have placed := (blocks.mem_columns.mp (columns.symm ▸ pm)).symm
    have choices : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
      cases travel : goingRight word j.val <;>
        simpa [GapIncident,rightTunnelColumn,leftTunnelColumn,travel,or_comm] using port
    exact choices.imp (fun h => ⟨h,leftAligned cross (h ▸ placed)⟩)
      (fun h => ⟨h,rightAligned cross (h ▸ placed)⟩)
  have free {j : Fin word.length} {p : Wall word.length} {t : Fin (m + 1)}
      (cross : blocks.index j.castSucc ≠ blocks.index j.succ) (port : GapIncident p.2 j)
      (own : chain.Owns t p.2) : (children t).order.Exposed (j.val % 2) p := by
    have ownPart := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
    have leaves : ¬ RetainedCut (partition.part t) j := by
      intro kept
      exact cross ((blocks.mem_columns.mp (columns.symm ▸ Finset.mem_insert_of_mem
        (partition.mem_part.mp kept.1).1)).symm.trans
        (blocks.mem_columns.mp (columns.symm ▸ Finset.mem_insert_of_mem (partition.mem_part.mp kept.2).1)))
    exact (children t).exposed j leaves ownPart port p.1
  have portEnds {side p} (tag : (side, p) ∈ ports) (pm : p.2 ∈ chain.lowerColumns) :
      (chain.Owns 0 p.2 ∧ side = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed side p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ side = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed side p) := by
    obtain ⟨j,cross,port,mem,rfl⟩ := tag
    obtain ⟨t,own⟩ := chain.mem_lowerColumns.mp pm
    have lowWitness : ∃ (u : Fin (m+1)) (q : Gap word), chain.Spans u q ∧ chain.Owns u p.2 ∧
        ((x (gapLeft word q) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
          (x (gapRight word q) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j))) := by
      have placed := (blocks.mem_columns.mp (columns.symm ▸ mem)).symm
      obtain ⟨eq,edge⟩ | ⟨eq,edge⟩ := exterior cross port mem
      · obtain ⟨q,spans,starts⟩ := leftWitness cross (eq ▸ placed) (eq ▸ pm)
        have atP : x (gapLeft word p.2) = x (markerPoint j) :=
          eq.symm ▸ congrArg x (adjacent_ray_gaps j (blocks.atBoundary j cross).1).2
        have atFirst := (chain.owner_at_ceiling_end checked own).1 (atP.trans_le edge.ge)
        exact ⟨0,q,spans,atFirst ▸ own,Or.inl ⟨starts,edge.ge⟩⟩
      · obtain ⟨q,spans,ends⟩ := rightWitness cross (eq ▸ placed) (eq ▸ pm)
        have atP : x (gapRight word p.2) = x (markerPoint j) :=
          eq.symm ▸ congrArg x (adjacent_ray_gaps j (blocks.atBoundary j cross).1).1
        have atLast := (chain.owner_at_ceiling_end checked own).2 (edge.le.trans atP.symm.le)
        exact ⟨Fin.last m,q,spans,atLast ▸ own,Or.inr ⟨ends,edge.le⟩⟩
    obtain ⟨u,q,span,assigned,boundary⟩ := lowWitness
    have follows {v : Fin (m+1)} (qOwn : chain.Owns v q) : chain.Owns v p.2 :=
      (chain.owns_unique checked span.1 qOwn) ▸ assigned
    rcases chain.spanning_ray_port_uses_exposed_end stations checked opposite span boundary
      with ⟨atFirst,page⟩ | ⟨atLast,page⟩
    · exact Or.inl ⟨follows atFirst.1,page,free cross port (follows atFirst.1)⟩
    · exact Or.inr ⟨follows atLast.1,page,free cross port (follows atLast.1)⟩
  have compatible {side p} (tag : (side,p) ∈ ports) (_pm : p.2 ∈ chain.lowerColumns)
      (j : Fin word.length) (incident : IncidentCut chain.lowerColumns g j) (same : j.val % 2 = side) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g j) ∧
        (children t).order.coord (false,portColumn g j) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true,portColumn g j) := by
    obtain ⟨k,cross,port,mem,rfl⟩ := tag
    have jAt : GapIncident g j := (incident.imp And.left And.left).imp Eq.symm Eq.symm
    have rayK := (blocks.atBoundary k cross).1
    have turn : (word.get j).switchWalls = false := by
      have low {p : Gap word} (pm : p ∈ chain.lowerColumns) : height (gapRun word p) < height (gapRun word g) := by
        obtain ⟨t,own⟩ := chain.mem_lowerColumns.mp pm
        exact ((chain.owns_iff_span_overlap checked).mp own).1
      by_contra! ray
      have sameRun := congrArg height (ray_same_run j (by simpa using ray))
      rcases incident with ⟨atG,mem⟩ | ⟨atG,mem⟩
      · exact (low mem).ne (sameRun.symm.trans (congrArg (height ∘ gapRun word) atG))
      · exact (low mem).ne (sameRun.trans (congrArg (height ∘ gapRun word) atG))
    have station : IsStation word (markerPoint j) := by
      change word[j.val].switchWalls = false at turn
      cases read : word[j.val] <;> simp [Junction.switchWalls,read] at turn <;> simp [IsStation,markerPoint,read]
    have distinct : x (markerPoint j) ≠ x (markerPoint k) := fun equal =>
      markerPoint_not_station ((switchWalls_eq_isRay k).symm.trans rayK) (stations station equal ▸ station)
    obtain ⟨_,atK⟩ | ⟨_,atK⟩ := exterior cross port mem <;>
      rcases marker_at_end_of_incident_gap (x := x) jAt with atJ | atJ
    · exact (distinct (atJ.trans atK)).elim
    · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atK atJ.symm) same.symm).elim
    · exact ((Blocks.opposite_sides_of_spanning_gap order injective stations checked atJ.symm atK) same).elim
    · exact (distinct (atJ.trans atK)).elim
  obtain ⟨combined,nested,exposed,inside⟩ := chain.exists_wall_order_with_outermost_ceiling
    stations checked covered opposite children (fun j inc =>
      chain.turn_ports_use_exposed_ends stations checked opposite turnSpans inc)
    ports (fun {_ _} => active) (fun {_ _} => portEnds) (fun {_ _} => compatible)
  let result : blocks.LocalWallOrder height i := ⟨columns.symm ▸ combined, by
    intro p q pm qm overlap low
    rw [cast_coord]
    exact nested (columns ▸ pm) (columns ▸ qm) overlap low, by
    intro j cross p inc mem a
    apply (cast_exposed columns.symm combined _ _).mpr
    exact exposed (j.val % 2) (a,p) ⟨j,cross,inc,columns ▸ mem,rfl⟩⟩
  have coords : result.order.coord = combined.coord := cast_coord columns.symm combined
  refine ⟨result,coords.symm ▸ inside,?_⟩
  intro j k jc kc enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (leftAligned jc enters) (rightAligned kc exits)

/-- Assemble a covered ceiling with spanning lower ports in its
maximal component. -/
theorem Blocks.exists_local_order_of_covered_ceiling_chain
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (exteriorSpans : ∀ {j p}, blocks.index j.castSucc ≠ blocks.index j.succ →
      GapIncident p j → p ∈ chain.lowerColumns → ∃ t, chain.Spans t p) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨result, _⟩ := blocks.exists_local_order_with_covered_ceiling_outermost
    chain stations checked covered columns opposite children turnSpans exteriorSpans
  exact ⟨result⟩

/-- The abscissa of an exterior ray is the corresponding endpoint
of the whole component span. -/
theorem Blocks.span_edges_at_interfaces
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ) :
    (blocks.index (rightTunnelColumn word j) = i →
      (gapSegment order injective g).spanLeft = x (markerPoint j)) ∧
    (blocks.index (leftTunnelColumn word j) = i →
      (gapSegment order injective g).spanRight = x (markerPoint j)) := by
  let seg := gapSegment order injective
  let a := leftTunnelColumn word j
  let b := rightTunnelColumn word j
  obtain ⟨ray,_,t,left,right,_⟩ := blocks.atBoundary j cross
  have distinct : blocks.index a ≠ blocks.index b := by
    change blocks.index (leftTunnelColumn word j) ≠ blocks.index (rightTunnelColumn word j)
    rw [left,right]
    exact (fun h => (Nat.succ_ne_self _ (congrArg Fin.val h).symm).elim)
  let u := topComponent checked (seg a)
  let v := topComponent checked (seg b)
  have ne : u ≠ v := fun same => distinct ((top a b).mpr same)
  have ab : ¬ u.val.Within v.val := fun h => ne (Subtype.ext (u.property _ h))
  have ba : ¬ v.val.Within u.val := fun h => ne (Subtype.ext (v.property _ h).symm)
  obtain ⟨atL,atR⟩ := adjacent_ray_gaps j ray
  have ends := spans_touch checked (within_topComponent checked (seg a))
    (within_topComponent checked (seg b)) _ (congrArg x atL) (congrArg x atR) ab ba
  have root := blocks.highest_gap_eq_top_root checked top gm highest
  constructor
  · intro enters
    have same : v = topComponent checked (seg g) :=
      (top b g).mp (enters.trans (blocks.mem_columns.mp gm))
    rw [root]
    change (topComponent checked (seg g)).val.spanLeft = _
    rw [← same]
    exact ends.2
  · intro exits
    have same : u = topComponent checked (seg g) :=
      (top a g).mp (exits.trans (blocks.mem_columns.mp gm))
    rw [root]
    change (topComponent checked (seg g)).val.spanRight = _
    rw [← same]
    exact ends.1

/-- A maximal component between the two word endpoints has opposite
folded sides at its span extremes. -/
theorem Blocks.spanSidesOpposite_of_straddling_word_ends
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (maximal : (gapSegment order injective g).IsTop)
    (ends : blocks.WordEndsStraddle i) :
    (gapSegment order injective g).SpanSidesOpposite := by
  have threshold (t : Nat) (lo : i.val ≤ t) (hi : t ≤ i.val + 1) :
      ¬ ((blocks.index (0 : Gap word)).val < t ↔
        (blocks.index (Fin.last word.length)).val < t) := by
    intro eq
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · have left : (blocks.index (0 : Gap word)).val < i.val := a
      have right : i.val < (blocks.index (Fin.last word.length)).val := b
      exact (Nat.not_lt.mpr (by omega)) (eq.mp (left.trans_le lo))
    · have left : (blocks.index (Fin.last word.length)).val < i.val := a
      have right : i.val < (blocks.index (0 : Gap word)).val := b
      exact (Nat.not_lt.mpr (by omega)) (eq.mpr (left.trans_le lo))
  obtain ⟨j,jc,jAt⟩ := blocks.exists_crossing_of_index_threshold i.val
    (threshold _ le_rfl (Nat.le_succ _))
  obtain ⟨k,kc,kAt⟩ := blocks.exists_crossing_of_index_threshold (i.val + 1)
    (threshold _ (Nat.le_succ _) le_rfl)
  have enter : blocks.index (rightTunnelColumn word j) = i := Fin.ext jAt
  have exit : blocks.index (leftTunnelColumn word k) = i := by
    obtain ⟨_,_,b,l,r,_⟩ := blocks.atBoundary k kc
    rw [r,Fin.val_succ] at kAt
    exact l.trans (Fin.ext (Nat.succ.inj kAt))
  have highest {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have under := within_topComponent checked (gapSegment order injective p)
    rw [same,← maximal _ (within_topComponent checked _)] at under
    have low := lt_of_le_of_ne under.height_le
      (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
    simpa only [Segment.height,gapSegment_height] using low
  have jl := (blocks.span_edges_at_interfaces checked top gm highest jc).1 enter
  have kr := (blocks.span_edges_at_interfaces checked top gm highest kc).2 exit
  have phase := blocks.opposite_exterior_of_straddling_word_ends order injective
    stations checked top gm maximal ends jc kc enter exit
  intro a b left right
  rw [RayStationStack.coincident_point_parity order injective stations checked (left.trans jl),
    RayStationStack.coincident_point_parity order injective stations checked (right.trans kr)]
  change (j.val + 1) % 2 ≠ (k.val + 1) % 2
  omega

/-- The lower components at the ends of a covered ceiling have gaps
reaching both of their respective extremes. -/
def Blocks.HasCoveredCeilingWithSpanningEnds (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) : Prop :=
  GapCovered x height g ∧ ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m),
    blocks.columns i = insert g chain.lowerColumns ∧
    ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) → ∃ p, chain.Spans t p

/-- A covered component containing neither word endpoint has opposite
span sides if its two end children have spanning gaps. -/
theorem Blocks.spanSidesOpposite_of_spanning_ends_and_exterior_word_ends
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i) (maximal : (gapSegment order injective g).IsTop)
    (shape : blocks.HasCoveredCeilingWithSpanningEnds i order injective g)
    (start : blocks.index (0 : Gap word) ≠ i) (finish : blocks.index (Fin.last word.length) ≠ i) :
    (gapSegment order injective g).SpanSidesOpposite := by
  have sameSide :
      (blocks.index (0 : Gap word) < i ∧ blocks.index (Fin.last word.length) < i) ∨
      (i < blocks.index (0 : Gap word) ∧ i < blocks.index (Fin.last word.length)) →
      (gapSegment order injective g).SpanSidesOpposite := by
    intro endpoints
    obtain ⟨covered,m,chain,columns,endSpans⟩ := shape
    exact chain.spanSidesOpposite_of_spanning_end_children stations checked covered
      (blocks.opposite_contacts_of_word_ends_in_exterior_blocks chain stations checked columns endpoints)
      endSpans
  rcases lt_or_gt_of_ne start with h | h <;> rcases lt_or_gt_of_ne finish with k | k
  · exact sameSide (Or.inl ⟨h,k⟩)
  · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal (Or.inl ⟨h,k⟩)
  · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal (Or.inr ⟨k,h⟩)
  · exact sameSide (Or.inr ⟨h,k⟩)

/-- Spanning end children determine the span parity when both word
endpoints lie on one side of the ceiling, even inside an end child. -/
theorem Blocks.spanSidesOpposite_of_spanning_ends_and_word_ends_to_one_side
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (shape : blocks.HasCoveredCeilingWithSpanningEnds i order injective g)
    (ends : WordEndsToOneSide x g) :
    (gapSegment order injective g).SpanSidesOpposite := by
  obtain ⟨covered,m,chain,columns,endSpans⟩ := shape
  exact chain.spanSidesOpposite_of_spanning_end_children stations checked covered
    (blocks.opposite_contacts_of_word_ends_to_one_side chain stations checked columns ends) endSpans

/-- Only the folded sides at the span extremes of the two end
children are needed for the covered-ceiling parity argument. -/
def Blocks.HasCoveredCeilingWithEndParities (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) : Prop :=
  GapCovered x height g ∧ ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m),
    blocks.columns i = insert g chain.lowerColumns ∧
    ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) → (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite

theorem Blocks.HasCoveredCeilingWithSpanningEnds.endParities
    (shape : blocks.HasCoveredCeilingWithSpanningEnds i order injective g)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    blocks.HasCoveredCeilingWithEndParities i order injective g := by
  obtain ⟨covered, m, chain, columns, spans⟩ := shape
  refine ⟨covered, m, chain, columns, fun t endChild a b left right => ?_⟩
  obtain ⟨p, _, atLeft, atRight⟩ := spans t endChild
  rw [(spans_ofBelowHeight _).1, ← atLeft] at left
  rw [(spans_ofBelowHeight _).2, ← atRight] at right
  rw [RayStationStack.coincident_point_parity order injective stations checked left,
    RayStationStack.coincident_point_parity order injective stations checked right]
  cases dir : goingRight word p.val <;> simp [gapLeft, gapRight, dir] <;> omega

theorem Blocks.HasCoveredCeilingWithEndParities.of_cut_free_end_children
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (maximal : (gapSegment order injective g).IsTop)
    (covered : GapCovered x height g) (columns : blocks.columns i = insert g chain.lowerColumns)
    (noStart : blocks.index (0 : Gap word) ≠ i) (noFinish : blocks.index (Fin.last word.length) ≠ i)
    (noCut : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ)) :
    blocks.HasCoveredCeilingWithEndParities i order injective g := by
  refine ⟨covered, m, chain, columns, fun t endChild => ?_⟩
  have outside {p : Gap word} (ne : blocks.index p ≠ i) : ¬ chain.Owns t p := by
    intro inside
    have mem : p ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, inside⟩)
    exact ne (blocks.mem_columns.mp mem).symm
  exact chain.child_spanSidesOpposite_of_no_retained_cuts stations checked maximal t
    (noCut t endChild) (outside noStart) (outside noFinish)

theorem Blocks.spanSidesOpposite_of_covered_ceiling_end_parities
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i) (maximal : (gapSegment order injective g).IsTop)
    (shape : blocks.HasCoveredCeilingWithEndParities i order injective g)
    (ends : WordEndsToOneSide x g ∨
      (blocks.index (0 : Gap word) ≠ i ∧ blocks.index (Fin.last word.length) ≠ i)) :
    (gapSegment order injective g).SpanSidesOpposite := by
  obtain ⟨covered, m, chain, columns, parity⟩ := shape
  have sameSide (ends : WordEndsToOneSide x g) : (gapSegment order injective g).SpanSidesOpposite :=
    chain.spanSidesOpposite_of_end_children stations checked covered
      (blocks.opposite_contacts_of_word_ends_to_one_side chain stations checked columns ends) parity
  have exteriorSide (ends :
      (blocks.index (0 : Gap word) < i ∧ blocks.index (Fin.last word.length) < i) ∨
      (i < blocks.index (0 : Gap word) ∧ i < blocks.index (Fin.last word.length))) :
      (gapSegment order injective g).SpanSidesOpposite :=
    chain.spanSidesOpposite_of_end_children stations checked covered
      (blocks.opposite_contacts_of_word_ends_in_exterior_blocks chain stations checked columns ends) parity
  rcases ends with ends | ⟨start, finish⟩
  · exact sameSide ends
  rcases lt_or_gt_of_ne start with left | left <;> rcases lt_or_gt_of_ne finish with right | right
  · exact exteriorSide (Or.inl ⟨left, right⟩)
  · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal (Or.inl ⟨left, right⟩)
  · exact blocks.spanSidesOpposite_of_straddling_word_ends stations checked top gm maximal (Or.inr ⟨right, left⟩)
  · exact exteriorSide (Or.inr ⟨left, right⟩)

/-- End-child span parities can be joined using alternating contacts
or by locating both word endpoints in one outer child. -/
def Blocks.HasCoveredCeilingSpanCertificate (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height) (g : Gap word) : Prop :=
  GapCovered x height g ∧ ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m),
    blocks.columns i = insert g chain.lowerColumns ∧
    (∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite) ∧
    ((∀ l r : Fin m, l.val + 1 = r.val → (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2) ∨
      ∃ u : Fin (m + 1), (u = 0 ∨ u = Fin.last m) ∧ chain.Owns u 0 ∧
        chain.Owns u (Fin.last word.length))

theorem Blocks.HasCoveredCeilingSpanCertificate.spanSidesOpposite
    (shape : blocks.HasCoveredCeilingSpanCertificate i order injective g)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    (gapSegment order injective g).SpanSidesOpposite := by
  obtain ⟨covered, m, chain, columns, parity, reason⟩ := shape
  rcases reason with opposite | ⟨u, outer, start, finish⟩
  · exact chain.spanSidesOpposite_of_end_children stations checked covered opposite parity
  · exact blocks.spanSidesOpposite_of_word_ends_in_outer_child chain stations checked covered columns
      outer start finish parity

theorem Blocks.HasCoveredCeilingSpanCertificate.of_spanning_middle_children
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (ends : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    (middle : ∀ t : Fin (m + 1), 0 < t.val → t.val < m → ∃ p, chain.Spans t p) :
    blocks.HasCoveredCeilingSpanCertificate i order injective g := by
  refine ⟨covered, m, chain, columns, ends, Or.inl ?_⟩
  apply chain.opposite_contacts_of_spanning_children stations checked
  intro l r next
  obtain ⟨p, _, left, right⟩ := middle l.succ (Nat.zero_lt_succ _) (next.trans_lt r.isLt)
  exact ⟨p, left, right⟩

/-- The span parities identify which end child and folded side an
exterior port uses. -/
theorem Blocks.covered_exterior_port_uses_end_child
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {j : Fin word.length} {p : Gap word} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (inc : GapIncident p j) (pm : p ∈ chain.lowerColumns) :
    (chain.Owns 0 p ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (chain.Owns (Fin.last m) p ∧ j.val % 2 = (chain.phase + m) % 2) := by
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap word} (qm : q ∈ blocks.columns i) (ne : q ≠ g) :
      height (gapRun word q) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne)
    simpa only [Segment.height,gapSegment_height] using low.1
  obtain ⟨spanLeft,spanRight⟩ := chain.span_eq_child_ends checked covered
  obtain ⟨s,own⟩ := chain.mem_lowerColumns.mp pm
  by_cases empty : m = 0
  · have root (t : Fin (m + 1)) : s = t := Fin.ext (by have := s.isLt; have := t.isLt; omega)
    by_cases side : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨root 0 ▸ own,side⟩
    · exact Or.inr ⟨root (Fin.last m) ▸ own,by simp only [empty,Nat.add_zero]; omega⟩
  have nonempty := Nat.pos_of_ne_zero empty
  have member : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem pm
  have atPort : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
    cases travel : goingRight word j.val <;>
      simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, travel, or_comm] using inc
  rcases atPort with rfl | rfl
  · have enter := (blocks.mem_columns.mp member).symm
    have ext := (blocks.span_edges_at_interfaces checked top gm highest cross).1 enter
    have atLeft := congrArg x (adjacent_ray_gaps j (blocks.atBoundary j cross).1).2
    have near := (exterior_bounds blocks cross gm).1 enter
    have atFirst := (chain.owner_at_ceiling_end checked own).1 (atLeft.trans_le near)
    have owns : chain.Owns 0 (rightTunnelColumn word j) := atFirst ▸ own
    let k : Fin m := ⟨0,nonempty⟩
    have head : (chain.component 0).val.val.spanRight = x (markerPoint (chain.ray k).val) :=
      chain.leftEnd k
    have side := parity 0 (markerPoint j) (markerPoint (chain.ray k).val)
      (by simpa only [spans_ofBelowHeight, ← spanLeft] using ext.symm)
      (by simpa only [spans_ofBelowHeight] using head.symm)
    change (j.val + 1) % 2 ≠ ((chain.ray k).val.val + 1) % 2 at side
    have atHead := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at atHead
    have page : j.val % 2 = (chain.phase + 1) % 2 := by omega
    exact Or.inl ⟨owns,page⟩
  · have exit := (blocks.mem_columns.mp member).symm
    have ext := (blocks.span_edges_at_interfaces checked top gm highest cross).2 exit
    have atRight := congrArg x (adjacent_ray_gaps j (blocks.atBoundary j cross).1).1
    have near := (exterior_bounds blocks cross gm).2 exit
    have atLast := (chain.owner_at_ceiling_end checked own).2 (near.trans_eq atRight.symm)
    have owns : chain.Owns (Fin.last m) (leftTunnelColumn word j) := atLast ▸ own
    let k : Fin m := ⟨m - 1,by omega⟩
    have fin : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have tail := chain.rightStart k
    rw [fin] at tail
    have side := parity (Fin.last m) (markerPoint (chain.ray k).val) (markerPoint j)
      (by simpa only [spans_ofBelowHeight] using tail.symm)
      (by simpa only [spans_ofBelowHeight, ← spanRight] using ext.symm)
    change ((chain.ray k).val.val + 1) % 2 ≠ (j.val + 1) % 2 at side
    have atTail := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at atTail
    have page : j.val % 2 = (chain.phase + m) % 2 := by omega
    exact Or.inr ⟨owns,page⟩

/-- Assemble a covered ceiling with no lower incident cuts using the
parities of the child spans instead of spanning gaps. -/
theorem Blocks.exists_local_order_of_covered_ceiling_with_span_parity
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (noCut : ∀ j, ¬ IncidentCut chain.lowerColumns g j)
    (parity : ∀ k, (chain.component k).val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ j, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder height j) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      (∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
        blocks.index k.castSucc ≠ blocks.index k.succ → blocks.index (rightTunnelColumn word j) = i →
        blocks.index (leftTunnelColumn word k) = i → j.val % 2 ≠ k.val % 2) := by
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  let partition := chain.partition first stations checked opposite
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have low := (chain.mem_lowerColumns_iff_within checked).mp
      ((Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne)
    simpa only [Segment.height, gapSegment_height] using low.1
  have oppositeOuter {j k : Fin word.length} (jc : blocks.index j.castSucc ≠ blocks.index j.succ)
      (kc : blocks.index k.castSucc ≠ blocks.index k.succ) (enter : blocks.index (rightTunnelColumn word j) = i)
      (exit : blocks.index (leftTunnelColumn word k) = i) : j.val % 2 ≠ k.val % 2 := by
    have sides := chain.spanSidesOpposite_of_children checked covered parity (markerPoint j) (markerPoint k)
      (((blocks.span_edges_at_interfaces checked top gm highest jc).1 enter).symm)
      (((blocks.span_edges_at_interfaces checked top gm highest kc).2 exit).symm)
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at sides
    omega
  obtain ⟨lower,contains,compare,start,finish⟩ := chain.exists_lower_wall_order stations checked covered opposite children
  have freeChild {j : Fin word.length} {p : Wall word.length} {k : Fin (m + 1)}
      (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (incident : GapIncident p.2 j) (own : chain.Owns k p.2) :
      (children k).order.Exposed (j.val % 2) p := by
    have mem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
    apply (children k).exposed j _ mem incident p.1
    intro kept
    have toBlock {q : Gap word} (qm : q ∈ partition.part k) : q ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (partition.mem_part.mp qm).1
    exact cross ((blocks.mem_columns.mp (toBlock kept.1)).symm.trans
      (blocks.mem_columns.mp (toBlock kept.2)))
  have free {j : Fin word.length} {p : Wall word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (inc : GapIncident p.2 j) (pm : p.2 ∈ chain.lowerColumns) :
      lower.Exposed (j.val % 2) p := by
    rcases blocks.covered_exterior_port_uses_end_child chain checked covered top columns parity cross inc pm
      with ⟨own,page⟩ | ⟨own,page⟩
    · exact page.symm ▸ start own (page ▸ freeChild cross inc own)
    · exact page.symm ▸ finish own (page ▸ freeChild cross inc own)
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident tag.2.2 j ∧
    tag.2.2 ∈ insert g chain.lowerColumns ∧ tag.1 = j.val % 2}
  obtain ⟨walls,nested,enclosed,exposed⟩ := chain.extend_outermost_of_no_incident_cut lower
    (fun {_ _} => contains) noCut ports (fun {_ _} ⟨_,_,_,mem,_⟩ => mem)
    (by
      intro side p request pm
      obtain ⟨j,cross,inc,_,same⟩ := request
      change side = j.val % 2 at same
      subst side
      exact free cross inc pm)
  let result : blocks.LocalWallOrder height i := ⟨columns.symm ▸ walls, by
    intro p q pm qm ov low
    rw [cast_coord]
    exact nested (columns ▸ pm) (columns ▸ qm) ov low, by
    intro j cross p inc pm a
    exact (cast_exposed columns.symm walls _ _).mpr
      (exposed _ _ ⟨j,cross,inc,columns ▸ pm,rfl⟩)⟩
  have coords : result.order.coord = walls.coord := cast_coord columns.symm walls
  exact ⟨result, coords.symm ▸ enclosed, fun crossJ crossK enter exit => oppositeOuter crossJ crossK enter exit⟩

/-- A lower gap meets a covered ceiling's exterior interface whenever
the ceiling itself meets that interface. -/
private theorem lower_gap_at_ceiling_interface
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    {t : Nat} (separator : DiagramSeparator x t) :
    (x (gapLeft word g) = t →
      ∃ p ∈ chain.lowerColumns, x (gapLeft word p) = t) ∧
    (x (gapRight word g) = t →
      ∃ p ∈ chain.lowerColumns, x (gapRight word p) = t) := by
  have add {p : Gap word} (low : height (gapRun word p) < height (gapRun word g))
      (overlap : GapOverlap x p g) : p ∈ chain.lowerColumns := by
    have below : (gapSegment order injective p).height < (gapSegment order injective g).height := by
      simpa only [Segment.height, gapSegment_height] using low
    exact (chain.mem_lowerColumns_iff_within checked).mpr ⟨below, Within.of_overlap below.le overlap⟩
  have width := order.gaps g
  constructor
  · intro edge
    obtain ⟨p, low, lo, hi⟩ := exists_lower_gap_covering order injective covered le_rfl width
    have sep := separator.separated p
    have atP : x (gapLeft word p) = t := by omega
    refine ⟨p, add low ?_, atP⟩
    unfold GapOverlap
    omega
  · intro edge
    obtain ⟨p, low, lo, hi⟩ := exists_lower_gap_covering order injective covered
      (t := x (gapRight word g) - 1) (by omega) (by omega)
    have sep := separator.separated p
    have atP : x (gapRight word p) = t := by omega
    refine ⟨p, add low ?_, atP⟩
    unfold GapOverlap
    omega

/-- A right exterior interface at a covered ceiling also
has an exit through a lower gap of that component. -/
theorem Blocks.exists_lower_exit_at_covered_ceiling
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (covered : GapCovered x height g)
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (exit : leftTunnelColumn word j = g) :
    ∃ k : Fin word.length, blocks.index k.castSucc ≠ blocks.index k.succ ∧
      leftTunnelColumn word k ∈ chain.lowerColumns := by
  obtain ⟨ray, separator, _⟩ := blocks.atBoundary j cross
  have atEdge : x (gapRight word g) = x (markerPoint j) :=
    congrArg x (exit ▸ (adjacent_ray_gaps j ray).1)
  obtain ⟨p, pm, edge⟩ := (lower_gap_at_ceiling_interface chain checked covered separator).2 atEdge
  have nonstation : ¬ IsStation word (gapRight word p) := by
    intro station
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      (stations station edge ▸ station)
  obtain ⟨k, point, rayK⟩ := RayParity.exists_ray_of_not_station nonstation
  have incident : p = k.castSucc ∨ p = k.succ := by
    have val := congrArg Fin.val point
    change k.val + 1 = (gapRight word p).val at val
    cases travel : goingRight word p.val
    · exact Or.inr (Fin.ext (by simpa [gapRight,travel] using val.symm))
    · exact Or.inl (Fin.ext (by simpa [gapRight,travel] using val.symm))
  have isPort : p = leftTunnelColumn word k := by
    have port : p = leftTunnelColumn word k ∨ p = rightTunnelColumn word k := by
      cases travel : goingRight word k.val <;>
        simpa [leftTunnelColumn,rightTunnelColumn,travel,or_comm] using incident
    refine port.resolve_right ?_
    intro right
    have ends := (adjacent_ray_gaps k rayK).2
    exact (order.gaps p).ne (congrArg x ((right ▸ ends).trans point))
  have both : blocks.index (leftTunnelColumn word k) ≠ blocks.index (rightTunnelColumn word k) := by
    intro same
    have opposite := topComponent_ne_of_separator checked
      (show (gapSegment order injective (leftTunnelColumn word k)).right ≤ x (markerPoint j) from
        (congrArg x (adjacent_ray_gaps k rayK).1).trans_le ((congrArg x point).trans edge).le)
      (show x (markerPoint j) ≤ (gapSegment order injective (rightTunnelColumn word k)).left from by
        change x (markerPoint j) ≤ x (gapLeft word (rightTunnelColumn word k))
        rw [(adjacent_ray_gaps k rayK).2, point, edge])
      (fun s => by
        obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 s
        exact separator.separated q)
    exact opposite ((top _ _).mp same)
  have atWord : blocks.index k.castSucc ≠ blocks.index k.succ := by
    cases travel : goingRight word k.val
    · simpa [leftTunnelColumn,rightTunnelColumn,travel,ne_comm] using both
    · simpa [leftTunnelColumn,rightTunnelColumn,travel] using both
  exact ⟨k,atWord,isPort ▸ pm⟩

/-- Every lower gap reaching an exterior interface spans its child.
This property only concerns gaps incident to actual interfaces of the
maximal component. -/
def Blocks.LowerPortsSpan (chain : CoveredCeilingChain order injective g m)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
    ∀ {j : Fin word.length} {p : Gap word}, blocks.index j.castSucc ≠ blocks.index j.succ →
      p ∈ chain.lowerColumns →
      ((blocks.index (rightTunnelColumn word j) = i ∧ x (gapLeft word p) = x (markerPoint j)) ∨
        (blocks.index (leftTunnelColumn word j) = i ∧ x (gapRight word p) = x (markerPoint j))) →
      ∃ t, chain.Spans t p

/-- The lower gaps at the exterior interfaces have two word cuts. -/
def Blocks.LowerPortsNonterminal (chain : CoveredCeilingChain order injective g m)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
    ∀ {j : Fin word.length} {p : Gap word}, blocks.index j.castSucc ≠ blocks.index j.succ →
      p ∈ chain.lowerColumns →
      ((blocks.index (rightTunnelColumn word j) = i ∧ x (gapLeft word p) = x (markerPoint j)) ∨
        (blocks.index (leftTunnelColumn word j) = i ∧ x (gapRight word p) = x (markerPoint j))) →
      p ≠ 0 ∧ p ≠ Fin.last word.length

/-- A turn incident to a port of a cut-free child connects the
port to the ceiling if both gaps of the turn are retained. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.turn_incident_to_cut_free_child
    (chain : CoveredCeilingChain order injective g m) (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} {p : Gap word} (own : chain.Owns t p) {k : Fin word.length}
    (port : GapIncident p k) (turn : (word.get k).switchWalls = false)
    (kept : RetainedCut (insert g chain.lowerColumns) k)
    (noCut : ¬ (chain.Owns t k.castSucc ∧ chain.Owns t k.succ)) :
    IncidentCut chain.lowerColumns g k ∧ portColumn g k = p := by
  have pm := chain.mem_lowerColumns.mpr ⟨t, own⟩
  have pg : p ≠ g := by
    intro eq
    exact (lt_irrefl _) (eq ▸ (chain.owns_iff_span_overlap checked).mp own |>.1)
  have bounds := span_bounds own
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  have partner {q : Gap word} (ov : GapOverlap x p q) (out : ¬ chain.Owns t q)
      (qm : q ∈ insert g chain.lowerColumns) : q = g := by
    rcases Finset.mem_insert.mp qm with eq | mem
    · exact eq
    · have low := ((chain.mem_lowerColumns_iff_within checked).mp mem).1
      have wordLow : height (gapRun word q) < height (gapRun word g) := by
        simpa only [Segment.height, gapSegment_height] using low
      exact (out ((chain.owns_iff_span_overlap checked).mpr
        ⟨wordLow, bounds.1.trans_lt ov.1, ov.2.trans_le bounds.2⟩)).elim
  have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases port with rfl | rfl
  · have eq := partner overlap (fun other => noCut ⟨own, other⟩) kept.2
    exact ⟨Or.inr ⟨eq, pm⟩, by simp [portColumn, pg]⟩
  · have eq := partner overlap.symm (fun other => noCut ⟨other, own⟩) kept.1
    exact ⟨Or.inl ⟨eq, pm⟩, by simp [portColumn, eq]⟩

/-- When a covered ceiling has an internal contact and its end children
retain no cuts, its nonterminal lower exterior ports span their children. -/
theorem Blocks.lowerPortsSpan_of_no_retained_end_cuts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (nonempty : 0 < m)
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ k : Fin word.length, ¬ (chain.Owns t k.castSucc ∧ chain.Owns t k.succ))
    (nonterminal : blocks.LowerPortsNonterminal chain i) :
    blocks.LowerPortsSpan chain i := by
  intro j p cross pm side
  obtain ⟨start, finish⟩ := nonterminal cross pm side
  obtain ⟨t, own⟩ := chain.mem_lowerColumns.mp pm
  have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  obtain ⟨lo, hi⟩ := exterior_bounds blocks cross gm
  have boundary :
      (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j)) :=
    side.imp (fun h => ⟨h.2, lo h.1⟩) (fun h => ⟨h.2, hi h.1⟩)
  have owner := chain.owner_at_ceiling_end checked own
  have noCut := noEndCuts t (boundary.imp
    (fun h => owner.1 (h.1.trans_le h.2)) (fun h => owner.2 (h.2.trans h.1.symm.le)))
  exact ⟨t, chain.nonterminal_exterior_ray_port_spans stations checked nonempty
    own (blocks.atBoundary j cross).1 start finish noCut
    (fun k port turn => by
      have kept : RetainedCut (blocks.columns i) k := by
        have inBlock : p ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_of_mem pm
        have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
        have same := blocks.overlaps overlap
        rcases port with rfl | rfl
        · exact ⟨inBlock, blocks.mem_columns.mpr ((blocks.mem_columns.mp inBlock).trans same)⟩
        · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp inBlock).trans same.symm), inBlock⟩
      exact chain.turn_incident_to_cut_free_child checked own port turn (columns ▸ kept) (noCut k))
    boundary⟩

theorem Blocks.lowerPortsSpan_of_no_retained_cuts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (nonempty : 0 < m)
    (noCut : ∀ t (k : Fin word.length), ¬ (chain.Owns t k.castSucc ∧ chain.Owns t k.succ))
    (nonterminal : blocks.LowerPortsNonterminal chain i) :
    blocks.LowerPortsSpan chain i :=
  blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns nonempty
    (fun t _ => noCut t) nonterminal

/-- Given the orders under a child's own covered ceiling, cut-free
end children then give the spans needed to assemble it. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.assemble_interior_covered_child
    (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (parent.ray j).val.val % 2 ≠ (parent.ray k).val.val % 2)
    (t : Fin (m + 1)) (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (covered : GapCovered x height q) (contacts : 0 < n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (start : ¬ parent.Owns t 0) (finish : ¬ parent.Owns t (Fin.last word.length))
    (noEndCuts : ∀ u : Fin (n + 1), (u = 0 ∨ u = Fin.last n) →
      ∀ j : Fin word.length, ¬ (child.Owns u j.castSucc ∧ child.Owns u j.succ))
    (childOpposite : ∀ l r : Fin n, l.val + 1 = r.val →
      (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2)
    (children : ∀ u, (child.partition first stations checked childOpposite).ChildOrder height u) :
    Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) := by
  let columns := insert q child.lowerColumns
  have mem (p : Gap word) : p ∈ columns ↔ parent.Owns t p :=
    (parent.owns_iff_insert_lowerColumns child checked root p).symm
  have ceilingOwn : parent.Owns t q := (mem _).mp (Finset.mem_insert_self _ _)
  have lower (u : Fin (n + 1)) {p : Gap word} (own : child.Owns u p) : parent.Owns t p :=
    (mem _).mp (Finset.mem_insert_of_mem (child.mem_lowerColumns.mpr ⟨u, own⟩))
  have nonterminal {p : Gap word} (own : parent.Owns t p) : p ≠ 0 ∧ p ≠ Fin.last word.length :=
    ⟨fun eq => start (eq ▸ own), fun eq => finish (eq ▸ own)⟩
  have turnPorts (j : Fin word.length) (inc : IncidentCut child.lowerColumns q j) :
      portColumn q j ≠ 0 ∧ portColumn q j ≠ Fin.last word.length := by
    have hm : portColumn q j ∈ child.lowerColumns := TunnelInsertion.port_mem inc
    exact nonterminal ((mem _).mp (Finset.mem_insert_of_mem hm))
  have leavesRay (j : Fin word.length) (leaves : parent.Leaves t j) : (word.get j).switchWalls = true := by
    obtain ⟨_, ray, _, _⟩ := parent.interior_exit_at_contact stations checked after before leaves
    exact ray
  have notRetained (j : Fin word.length) (leaves : parent.Leaves t j) (kept : RetainedCut columns j) : False :=
    leaves.elim (fun h => h.2 ((mem _).mp kept.2)) (fun h => h.2 ((mem _).mp kept.1))
  have exits {j : Fin word.length} {p : Gap word} (own : parent.Owns t p) (adjacent : GapIncident p j)
      (out : ¬ RetainedCut columns j) : parent.Leaves t j := by
    rcases adjacent with rfl | rfl
    · exact Or.inl ⟨own, fun h => out ⟨(mem _).mpr own, (mem _).mpr h⟩⟩
    · exact Or.inr ⟨own, fun h => out ⟨(mem _).mpr h, (mem _).mpr own⟩⟩
  obtain ⟨walls, contains, exposed⟩ := child.exists_order_with_spanning_ports stations checked covered
    childOpposite children
    (fun j inc count => child.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc count
      (turnPorts j inc).1 (turnPorts j inc).2) (parent.Leaves t) notRetained leavesRay (by
      intro j p leaves adjacent pm
      obtain ⟨u, own⟩ := child.mem_lowerColumns.mp pm
      have aboveOwn := lower u own
      obtain ⟨notStart, notFinish⟩ := nonterminal aboveOwn
      have ray := leavesRay j leaves
      have geometry {p : Gap word} (own : parent.Owns t p) (adjacent : GapIncident p j) :
          (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word q)) ∨
          (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word q) ≤ x (markerPoint j)) := by
        have bounds := parent.port_bounds_of_leaving_ray checked own ray leaves
        obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
        have incident : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
          cases dir : goingRight word j.val <;>
            simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using adjacent
        rcases incident with rfl | rfl
        · exact Or.inr ⟨congrArg x left, bounds.2 left q ceilingOwn⟩
        · exact Or.inl ⟨congrArg x right, bounds.1 right q ceilingOwn⟩
      have boundary := geometry aboveOwn adjacent
      have endChild := child.owner_at_ceiling_end checked own
      have noCut := noEndCuts u (boundary.imp
        (fun h => endChild.1 (h.1.trans_le h.2)) (fun h => endChild.2 (h.2.trans h.1.symm.le)))
      exact ⟨u, child.nonterminal_exterior_ray_port_spans stations checked contacts own ray notStart notFinish
        noCut (fun k port turn => by
          have kept : RetainedCut columns k := by
            by_contra out
            exact Bool.noConfusion (turn.symm.trans (leavesRay k (exits aboveOwn port out)))
          exact child.turn_incident_to_cut_free_child checked own port turn kept (noCut k))
        boundary, boundary⟩)
  have columnEq : (parent.partition first stations checked opposite).part t = insert q child.lowerColumns :=
    Finset.ext fun p => (parent.mem_partition_part stations checked opposite).trans (mem p).symm
  refine ⟨⟨columnEq.symm ▸ walls, ?_, ?_⟩⟩
  · intro p r pm rm overlap below
    rw [cast_coord]
    exact contains (columnEq ▸ pm) (columnEq ▸ rm) overlap below
  · intro j notKept p pm port a
    have inColumns : p ∈ insert q child.lowerColumns := columnEq ▸ pm
    have own := (mem p).mp inColumns
    have out : ¬ RetainedCut (insert q child.lowerColumns) j := columnEq ▸ notKept
    exact (cast_exposed columnEq.symm walls _ _).mpr
      (exposed (exits own port out) port (columnEq ▸ pm) a)

/-- An interior child topped by a covered ceiling has a wall order
with exposed ports when its own lower children are cut-free and
both word endpoints lie outside the interior child. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_interior_child_order_of_covered_ceiling
    (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (parent.ray j).val.val % 2 ≠ (parent.ray k).val.val % 2)
    (t : Fin (m + 1)) (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (covered : GapCovered x height q) (contacts : 0 < n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (start : ¬ parent.Owns t 0) (finish : ¬ parent.Owns t (Fin.last word.length))
    (noCut : ∀ u (j : Fin word.length), ¬ (child.Owns u j.castSucc ∧ child.Owns u j.succ)) :
    Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) := by
  have lower (u : Fin (n + 1)) {p : Gap word} (own : child.Owns u p) : parent.Owns t p :=
    (parent.owns_iff_insert_lowerColumns child checked root p).mpr
      (Finset.mem_insert_of_mem (child.mem_lowerColumns.mpr ⟨u, own⟩))
  have childOpposite (l r : Fin n) (next : l.val + 1 = r.val) :
      (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2 := by
    have atRight : l.succ = r.castSucc := Fin.ext next
    have before : l.succ.val < n := by change l.val + 1 < n; rw [next]; exact r.isLt
    obtain ⟨p, _, left, right⟩ := child.interior_child_has_spanning_gap stations checked
      (Nat.zero_lt_succ _) before (noCut l.succ) (fun h => start (lower _ h.1))
    rw [child.rightStart l] at left
    rw [atRight, child.leftEnd r] at right
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked left right
  obtain ⟨children⟩ := child.child_orders_of_no_retained_cuts first stations checked childOpposite noCut
  exact parent.assemble_interior_covered_child stations checked opposite t after before child covered contacts
    root start finish (fun u _ => noCut u) childOpposite children

/-- At two exterior interfaces of a covered component, spanning
lower ports inherit the opposite exterior sides of its balanced chain. -/
theorem Blocks.opposite_interfaces_of_covered_ceiling_chain
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (spans : blocks.LowerPortsSpan chain i)
    {u v : Fin word.length} (uCross : blocks.index u.castSucc ≠ blocks.index u.succ)
    (vCross : blocks.index v.castSucc ≠ blocks.index v.succ)
    (entry : blocks.index (rightTunnelColumn word u) = i)
    (exit : blocks.index (leftTunnelColumn word v) = i) :
    u.val % 2 ≠ v.val % 2 := by
  have gm : g ∈ blocks.columns i := by simp [columns]
  have left := blocks.atBoundary u uCross
  have right := blocks.atBoundary v vCross
  have uAt := congrArg x (adjacent_ray_gaps u left.1).2
  have vAt := congrArg x (adjacent_ray_gaps v right.1).1
  have gBounds := blocks.gap_bounds_of_adjacent_interfaces uCross vCross (entry.trans exit.symm)
    ((blocks.mem_columns.mp gm).symm.trans entry.symm)
  have leftPort : ∃ p ∈ chain.lowerColumns, x (gapLeft word p) = x (markerPoint u) := by
    have pm := (Finset.mem_insert.mp (columns ▸ blocks.mem_columns.mpr entry.symm))
    rcases pm with eq | low
    · rw [eq] at uAt
      exact (lower_gap_at_ceiling_interface chain checked covered left.2.1).1 uAt
    · exact ⟨_, low, uAt⟩
  have rightPort : ∃ p ∈ chain.lowerColumns, x (gapRight word p) = x (markerPoint v) := by
    have pm := (Finset.mem_insert.mp (columns ▸ blocks.mem_columns.mpr exit.symm))
    rcases pm with eq | low
    · rw [eq] at vAt
      exact (lower_gap_at_ceiling_interface chain checked covered right.2.1).2 vAt
    · exact ⟨_, low, vAt⟩
  obtain ⟨p, pm, pEdge⟩ := leftPort
  obtain ⟨q, qm, qEdge⟩ := rightPort
  obtain ⟨a, pa⟩ := spans uCross pm (Or.inl ⟨entry, pEdge⟩)
  obtain ⟨b, qb⟩ := spans vCross qm (Or.inr ⟨exit, qEdge⟩)
  by_cases empty : m = 0
  · have eq : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    have pRight := pa.2.2
    rw [eq, ← qb.2.2, qEdge] at pRight
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked pEdge pRight
  have nonempty := Nat.pos_of_ne_zero empty
  have noLast : ¬ chain.Spans (Fin.last m) p := by
    intro s
    let k : Fin m := ⟨m - 1, by omega⟩
    have fin : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have starts := chain.rightStart k
    rw [fin, ← s.2.1, pEdge] at starts
    exact (chain.ray k).property.2.1.1.not_ge (starts ▸ gBounds.1)
  have noFirst : ¬ chain.Spans 0 q := by
    intro s
    let k : Fin m := ⟨0, nonempty⟩
    have ends := chain.leftEnd k
    change (chain.component 0).val.val.spanRight = _ at ends
    rw [← s.2.2, qEdge] at ends
    exact (chain.ray k).property.2.1.2.not_ge (ends ▸ gBounds.2)
  have pSide := chain.spanning_ray_port_uses_exposed_end stations checked opposite pa (Or.inl ⟨pEdge, gBounds.1⟩)
  have qSide := chain.spanning_ray_port_uses_exposed_end stations checked opposite qb (Or.inr ⟨qEdge, gBounds.2⟩)
  have uParity := (pSide.resolve_right (fun h => noLast h.1)).2
  have vParity := (qSide.resolve_left (fun h => noFirst h.1)).2
  have even := chain.even_contacts checked covered
  omega

/-- A covered component with opposite facing child interfaces and
spanning exterior ports. Child orders expose junctions to the ceiling
or neighboring components. -/
structure Blocks.SpanningCoveredCeiling (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) where
  ceiling : Gap word
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  columns : blocks.columns i = insert ceiling chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  turns : ∀ j, IncidentCut chain.lowerColumns ceiling j → 0 < contacts →
      (x (markerPoint j) = x (gapLeft word ceiling) →
        x (gapRight word (portColumn ceiling j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word ceiling) →
        x (gapLeft word (portColumn ceiling j)) = (chain.component (Fin.last contacts)).val.val.spanLeft)
  exterior : blocks.LowerPortsSpan chain i
  children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j

/-- Every lower gap incident to an exterior ray of a certified
covered ceiling spans its child. -/
theorem Blocks.SpanningCoveredCeiling.exterior_spans_of_incident
    {stations : ∀ {p q}, IsStation word p → x p = x q → p = q}
    {checked : check (drawWord x height) = true}
    (cert : blocks.SpanningCoveredCeiling i order injective stations checked)
    {j : Fin word.length} {p : Gap word} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (incident : GapIncident p j) (mem : p ∈ cert.chain.lowerColumns) : ∃ t, cert.chain.Spans t p := by
  have physical : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases travel : goingRight word j.val <;>
      simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, travel, or_comm] using incident
  have assigned : blocks.index p = i := (blocks.mem_columns.mp
    (cert.columns.symm ▸ Finset.mem_insert_of_mem mem)).symm
  have ray := (blocks.atBoundary j cross).1
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  rcases physical with rfl | rfl
  · exact cert.exterior cross mem (Or.inr ⟨assigned, congrArg x left⟩)
  · exact cert.exterior cross mem (Or.inl ⟨assigned, congrArg x right⟩)

/-- With no retained child cuts, both the opposite-side condition and
the child wall orders follow from the drawing. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_no_retained_cuts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turns : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (exterior : blocks.LowerPortsSpan chain i)
    (noCut : ∀ t (j : Fin word.length), ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have opposite := blocks.opposite_contacts_of_no_retained_child_cuts chain stations checked covered columns noCut
  exact ⟨g, m, chain, covered, columns, opposite, turns, exterior,
    Classical.choice (chain.child_orders_of_no_retained_cuts first stations checked opposite noCut)⟩

/-- For a covered ceiling with an internal contact, the no-cut case
can be certified from the nonterminal port positions. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_nonterminal_ports
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (nonempty : 0 < m)
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i)
    (noCut : ∀ t (j : Fin word.length), ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ)) :
    blocks.SpanningCoveredCeiling i order injective stations checked :=
  Blocks.SpanningCoveredCeiling.of_no_retained_cuts blocks chain stations checked covered columns
    (fun j inc pos => chain.nonterminal_turn_port_reaches_contact stations checked noCut inc pos
      (turnPorts j inc).1 (turnPorts j inc).2)
    (blocks.lowerPortsSpan_of_no_retained_cuts chain stations checked columns nonempty noCut exterior)
    noCut

/-- The nonterminal port at the first contact of a cut-free end child
gives a spanning witness at an aligned left exterior ray. -/
theorem Blocks.left_contact_spans_of_aligned_exterior
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (pos : 0 < m)
    (noCut : ∀ k : Fin word.length, ¬ (chain.Owns 0 k.castSucc ∧ chain.Owns 0 k.succ))
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (aligned : x (gapLeft word g) = x (markerPoint j)) :
    let q := leftTunnelColumn word (chain.ray ⟨0,pos⟩).val
    q ≠ 0 → q ≠ Fin.last word.length →
    chain.Spans 0 q ∧ x (gapLeft word q) = x (markerPoint j) := by
  let k : Fin m := ⟨0,pos⟩
  let q := leftTunnelColumn word (chain.ray k).val
  dsimp only
  intro start finish
  have own : chain.Owns 0 q := chain.leftPort k
  have atContact : x (gapRight word q) = x (markerPoint (chain.ray k).val) :=
    congrArg x (adjacent_ray_gaps _ (chain.ray k).property.1).1
  have ends : x (gapRight word q) = (chain.component 0).val.val.spanRight :=
    atContact.trans (chain.leftEnd k).symm
  obtain ⟨u,incident,atU⟩ := CoveredCeilingChain.exists_cut_at_gap_endpoint (p := q) start finish (s := gapLeft word q)
    (by cases d : goingRight word q.val <;> simp [gapLeft,d])
  have qMem := chain.mem_lowerColumns.mpr ⟨0,own⟩
  have ray : (word.get u).switchWalls = true := by
    by_contra! bad
    have turn : (word.get u).switchWalls = false := by simpa using bad
    have kept : RetainedCut (insert g chain.lowerColumns) u := by
      have mem := columns.symm ▸ Finset.mem_insert_of_mem qMem
      have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
      have same := blocks.overlaps overlap
      rw [← columns]
      rcases incident with eq | eq
      · rw [eq] at mem
        exact ⟨mem,blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans same)⟩
      · rw [eq] at mem
        exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans same.symm),mem⟩
    obtain ⟨attaches,equal⟩ :=
      chain.turn_incident_to_cut_free_child checked own incident turn kept (noCut u)
    obtain ⟨_,left,_⟩ | ⟨_,_,right⟩ := chain.incident_turn_port_at_end stations checked attaches
    · have station : IsStation word (markerPoint u) := by
        change word[u.val].switchWalls = false at turn
        cases read : word[u.val] <;> simp [Junction.switchWalls,read] at turn <;> simp [IsStation,markerPoint,read]
      exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans (blocks.atBoundary j cross).1)
        (stations station (left.trans aligned) ▸ station)
    · have equalEnds := (congrArg x atU).symm.trans (equal ▸ right).symm
      exact (order.gaps q).ne equalEnds
  have leaves := chain.leaves_of_incident_no_cut own incident (noCut u)
  have starts := (chain.owned_gap_end_at_leaving_ray checked own ray leaves).1 (congrArg x atU).symm
  have sep := (blocks.atBoundary j cross).2.1
  have bound : x (markerPoint j) ≤ x (gapLeft word q) :=
    (sep.separated q).resolve_left (fun inequality =>
      (chain.ray k).property.2.1.1.not_ge (atContact.symm.trans_le (inequality.trans_eq aligned.symm)))
  obtain ⟨p,pm,left⟩ := (lower_gap_at_ceiling_interface chain checked covered sep).1 aligned
  obtain ⟨t,pOwn⟩ := chain.mem_lowerColumns.mp pm
  have first := (chain.owner_at_ceiling_end checked pOwn).1 (left.trans_le aligned.ge)
  have pBound := span_bounds (first ▸ pOwn : chain.Owns 0 p)
  rw [(spans_ofBelowHeight _).1] at pBound
  exact ⟨⟨own,starts,ends⟩,le_antisymm (starts.trans_le (pBound.1.trans_eq left)) bound⟩

/-- The nonterminal port at the last contact of a cut-free end child
gives a spanning witness at an aligned right exterior ray. -/
theorem Blocks.right_contact_spans_of_aligned_exterior
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (pos : 0 < m)
    (noCut : ∀ k : Fin word.length, ¬ (chain.Owns (Fin.last m) k.castSucc ∧ chain.Owns (Fin.last m) k.succ))
    {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (aligned : x (gapRight word g) = x (markerPoint j)) :
    let q := rightTunnelColumn word (chain.ray ⟨m-1,by omega⟩).val
    q ≠ 0 → q ≠ Fin.last word.length →
    chain.Spans (Fin.last m) q ∧ x (gapRight word q) = x (markerPoint j) := by
  let k : Fin m := ⟨m-1,by omega⟩
  let q := rightTunnelColumn word (chain.ray k).val
  dsimp only
  intro start finish
  have last : k.succ = Fin.last m := Fin.ext (by change m-1+1 = m; omega)
  have own : chain.Owns (Fin.last m) q := last ▸ chain.rightPort k
  have atContact : x (gapLeft word q) = x (markerPoint (chain.ray k).val) :=
    congrArg x (adjacent_ray_gaps _ (chain.ray k).property.1).2
  have starts : x (gapLeft word q) = (chain.component (Fin.last m)).val.val.spanLeft :=
    atContact.trans (last ▸ chain.rightStart k).symm
  obtain ⟨u,incident,atU⟩ := CoveredCeilingChain.exists_cut_at_gap_endpoint (p := q) start finish (s := gapRight word q)
    (by cases d : goingRight word q.val <;> simp [gapRight,d])
  have qMem := chain.mem_lowerColumns.mpr ⟨Fin.last m,own⟩
  have ray : (word.get u).switchWalls = true := by
    by_contra! bad
    have turn : (word.get u).switchWalls = false := by simpa using bad
    have kept : RetainedCut (insert g chain.lowerColumns) u := by
      have mem := columns.symm ▸ Finset.mem_insert_of_mem qMem
      have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
      have same := blocks.overlaps overlap
      rw [← columns]
      rcases incident with eq | eq
      · rw [eq] at mem
        exact ⟨mem,blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans same)⟩
      · rw [eq] at mem
        exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp mem).trans same.symm),mem⟩
    obtain ⟨attaches,equal⟩ :=
      chain.turn_incident_to_cut_free_child checked own incident turn kept (noCut u)
    obtain ⟨_,_,left⟩ | ⟨_,right,_⟩ := chain.incident_turn_port_at_end stations checked attaches
    · have equalEnds := (equal ▸ left).trans (congrArg x atU)
      exact (order.gaps q).ne equalEnds
    · have station : IsStation word (markerPoint u) := by
        change word[u.val].switchWalls = false at turn
        cases read : word[u.val] <;> simp [Junction.switchWalls,read] at turn <;> simp [IsStation,markerPoint,read]
      exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans (blocks.atBoundary j cross).1)
        (stations station (right.trans aligned) ▸ station)
  have leaves := chain.leaves_of_incident_no_cut own incident (noCut u)
  have ends := (chain.owned_gap_end_at_leaving_ray checked own ray leaves).2 (congrArg x atU).symm
  have sep := (blocks.atBoundary j cross).2.1
  have bound : x (gapRight word q) ≤ x (markerPoint j) :=
    (sep.separated q).resolve_right (fun inequality =>
      (chain.ray k).property.2.1.2.not_ge (aligned.trans_le (inequality.trans_eq atContact)))
  obtain ⟨p,pm,right⟩ := (lower_gap_at_ceiling_interface chain checked covered sep).2 aligned
  obtain ⟨t,pOwn⟩ := chain.mem_lowerColumns.mp pm
  have atLast := (chain.owner_at_ceiling_end checked pOwn).2 (aligned.trans_le right.ge)
  have pBound := span_bounds (atLast ▸ pOwn : chain.Owns (Fin.last m) p)
  rw [(spans_ofBelowHeight _).2] at pBound
  exact ⟨⟨own,starts,ends⟩,le_antisymm bound (right.symm.trans_le (pBound.2.trans_eq ends.symm))⟩

/-- A covered ceiling whose exterior rays meet its endpoints and use
the exposed sides of its end children. A spanning witness in the
child can certify an exterior ray even if its own port is terminal. -/
structure Blocks.AlignedCoveredCeiling (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) where
  ceiling : Gap word
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  columns : blocks.columns i = insert ceiling chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j
  turns : ∀ j, IncidentCut chain.lowerColumns ceiling j → 0 < contacts →
    (x (markerPoint j) = x (gapLeft word ceiling) →
      x (gapRight word (portColumn ceiling j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word ceiling) →
      x (gapLeft word (portColumn ceiling j)) = (chain.component (Fin.last contacts)).val.val.spanLeft)
  leftAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)
  leftWitness : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → rightTunnelColumn word j ∈ chain.lowerColumns →
    ∃ q, chain.Spans 0 q ∧ x (gapLeft word q) = x (markerPoint j)
  rightWitness : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → leftTunnelColumn word j ∈ chain.lowerColumns →
    ∃ q, chain.Spans (Fin.last contacts) q ∧ x (gapRight word q) = x (markerPoint j)

/-- At a cut-free end, the nonterminal port of the first or last
internal contact supplies the spanning witness for an aligned exterior. -/
def Blocks.AlignedCoveredCeiling.of_cut_free_end_contacts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (pos : 0 < m)
    (opposite : ∀ j k : Fin m, j.val+1 = k.val → (chain.ray j).val.val%2 ≠ (chain.ray k).val.val%2)
    (children : ∀ j, (chain.partition first stations checked opposite).ChildOrder height j)
    (turns : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (leftAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightAligned : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (leftEnd : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → rightTunnelColumn word j ∈ chain.lowerColumns →
      let q := leftTunnelColumn word (chain.ray ⟨0,pos⟩).val
      q ≠ 0 ∧ q ≠ Fin.last word.length ∧
        ∀ k : Fin word.length, ¬ (chain.Owns 0 k.castSucc ∧ chain.Owns 0 k.succ))
    (rightEnd : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → leftTunnelColumn word j ∈ chain.lowerColumns →
      let q := rightTunnelColumn word (chain.ray ⟨m-1,by omega⟩).val
      q ≠ 0 ∧ q ≠ Fin.last word.length ∧
        ∀ k : Fin word.length, ¬ (chain.Owns (Fin.last m) k.castSucc ∧ chain.Owns (Fin.last m) k.succ)) :
    blocks.AlignedCoveredCeiling i order injective stations checked := by
  refine ⟨g,m,chain,covered,columns,opposite,children,turns,leftAligned,rightAligned,?_,?_⟩
  · intro j cross enters lower
    obtain ⟨start,finish,noCut⟩ := leftEnd cross enters lower
    exact ⟨_,blocks.left_contact_spans_of_aligned_exterior chain stations checked covered columns pos noCut
      cross (leftAligned cross enters) start finish⟩
  · intro j cross exits lower
    obtain ⟨start,finish,noCut⟩ := rightEnd cross exits lower
    exact ⟨_,blocks.right_contact_spans_of_aligned_exterior chain stations checked covered columns pos noCut
      cross (rightAligned cross exits) start finish⟩

end MapFolding.ComponentAssembly
