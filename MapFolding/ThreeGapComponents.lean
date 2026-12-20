import MapFolding.ThreeGapRayOrders
import MapFolding.ThreeGapTurnOrders
import MapFolding.TerminalRayComponent
import MapFolding.FourGapSingleRayOrders
import MapFolding.CoveredRunCeiling
import MapFolding.UncoveredTwoRunCeiling
import MapFolding.CoveredCeilingBlock

/-! Assemble checked ray diagrams from small components and from larger
turn components with a containment forest. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly TunnelInsertion RayDiagram

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

private theorem third_mem_of_card_le_two {α : Type*} [DecidableEq α] {s : Finset α}
    (bound : s.card ≤ 2) {a b c : α} (ab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : c = a ∨ c = b := by
  by_contra! distinct
  have exactSize : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨ab, distinct.1.symm, distinct.2.symm⟩
  have subset : ({a, b, c} : Finset α) ⊆ s := by
    intro p mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have tooMany := Finset.card_le_card subset
  omega

theorem Blocks.atMostThree_of_card_le_three {component : Fin (blocks.boundaries + 1)}
    (bound : (blocks.columns component).card ≤ 3) : AtMostThree blocks.index component := by
  intro a b c d aAt ab ac bc aB aC aD
  by_contra! distinct
  let others : Finset (Gap word) := {a, b, c}
  have three : others.card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨ab, ac, bc⟩
  have dAway : d ∉ others := by simp [others, distinct.1, distinct.2.1, distinct.2.2]
  have four : (insert d others).card = 4 := by rw [Finset.card_insert_of_notMem dAway, three]
  have subset : insert d others ⊆ blocks.columns component := by
    intro p mem
    simp only [others, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact blocks.mem_columns.mpr (aAt.symm.trans aD)
    · exact blocks.mem_columns.mpr aAt.symm
    · exact blocks.mem_columns.mpr (aAt.symm.trans aB)
    · exact blocks.mem_columns.mpr (aAt.symm.trans aC)
  have tooMany := Finset.card_le_card subset
  omega

/-- A component with at most two gaps has a local wall order that
preserves overlap nesting and exposes its joining ports. -/
theorem Blocks.exists_local_wall_order_of_card_le_two
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {component : Fin (blocks.boundaries + 1)} (bound : (blocks.columns component).card ≤ 2) :
    Nonempty (blocks.LocalWallOrder height component) := by
  let cols := blocks.columns component
  let level (g : Gap word) := height (gapRun word g)
  obtain ⟨rank, distinct, ordered, laminar, contains⟩ := exists_height_nested_ranks level
  have endpoints (j : Fin word.length) : j.castSucc ≠ j.succ := by
    intro eq
    have same := congrArg Fin.val eq
    change j.val = j.val + 1 at same
    omega
  have fiber {g} (mem : g ∈ cols) := blocks.mem_columns.mp mem
  have step (j : Fin word.length) (keep : RetainedCut cols j) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have same := (fiber keep.1).symm.trans (fiber keep.2)
    have overlap := overlap_in_two_gap_component blocks order injective checked top (endpoints j) same
      (fun eq => third_mem_of_card_le_two bound (endpoints j) keep.1 keep.2
        (blocks.mem_columns.mpr ((fiber keep.1).trans eq)))
    have different := DiagramCut.gap_run_ne_of_overlap order.gaps (endpoints j) overlap
    have turn : (word.get j).switchWalls = false := Bool.eq_false_iff.mpr (fun ray => different (ray_same_run j ray))
    cases kind : word.get j with
    | north => rw [kind] at turn; cases turn
    | south => rw [kind] at turn; cases turn
    | east => exact contains (order.east j kind)
    | west => exact contains (order.west j kind)
  let localOrder : PartialWallOrder first word.get cols := {
    coord := fun p => (rank p).val
    distinct := by
      intro p hp q hq eq
      exact distinct (Fin.ext eq)
    ordered := fun g _ => ordered g
    laminar := fun _ _ ne => laminar ne
    step := step
    links := by
      intro j k hj hk ne side _ _
      obtain ⟨ll, _, rl, _⟩ := TunnelWallOrder.separated_cuts ne side
      have options := third_mem_of_card_le_two bound (endpoints j) hj.1 hj.2 hk.1
      exact (options.elim ll.symm rl.symm).elim }
  refine ⟨⟨localOrder, fun _ _ _ low => contains low, ?_⟩⟩
  intro j jCross p port pMem _ k retained side _
  have different : j ≠ k := fun eq => jCross (eq ▸ (fiber retained.1).symm.trans (fiber retained.2))
  obtain ⟨ll, lr, rl, rr⟩ := TunnelWallOrder.separated_cuts different side.symm
  have options := third_mem_of_card_le_two bound (endpoints k) retained.1 retained.2 pMem
  rcases port with rfl | rfl <;> rcases options with eq | eq
  · exact (ll eq).elim
  · exact (lr eq).elim
  · exact (rl eq).elim
  · exact (rr eq).elim

/-- Each maximal overlap component of the drawing has at most three gaps. -/
def ThreeGapBound (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) : Prop :=
  ∀ p : Gap word,
    let top := fun q => Segment.topComponent checked (RayFaceAccounting.gapSegment order injective q)
    (Finset.univ.filter (fun q => top p = top q)).card ≤ 3

/-- A coloring constant along overlaps certifies the component-size
bound if every color appears at most three times. -/
theorem threeGapBound_of_overlap_coloring {α : Type*} [DecidableEq α]
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (color : Gap word → α)
    (size : ∀ p, (Finset.univ.filter (fun q => color p = color q)).card ≤ 3)
    (preserves : ∀ {a b}, GapOverlap x a b → color a = color b) :
    ThreeGapBound order injective checked := by
  intro p
  apply le_trans (Finset.card_le_card _) (size p)
  intro q mem
  have same := (Finset.mem_filter.mp mem).2
  have path := overlap_walk_of_same_top order injective checked same
  have colorOfPath {a b : Gap word} (path : Relation.ReflTransGen (GapOverlap x) a b) : color a = color b := by
    induction path with
    | refl => rfl
    | tail _ overlap ih => exact ih.trans (preserves overlap)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, colorOfPath path⟩

/-- A local order whose internal ray junctions all occur at word endpoints. -/
def Blocks.HasLocalOrderWithTerminalRays (runHeight : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  Nonempty (blocks.LocalWallOrder runHeight i) ∧
    ∀ c, RetainedCut (blocks.columns i) c → (word.get c).switchWalls = true →
      c.val = 0 ∨ c.val + 1 = word.length

/-- A local wall order with opposite folded sides at the two exterior
interfaces whenever both are present. -/
def Blocks.HasLocalOrderWithOppositeInterfaces (runHeight : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  Nonempty (blocks.LocalWallOrder runHeight i) ∧
    ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2

theorem Blocks.HasLocalOrderWithTerminalRays.withOppositeInterfaces
    {i : Fin (blocks.boundaries + 1)} (terminal : blocks.HasLocalOrderWithTerminalRays height i)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  refine ⟨terminal.1, ?_⟩
  intro j k jCross kCross entry exit side
  obtain ⟨c, ray, left, right, bottom, upper⟩ :=
    blocks.nonterminal_ray_of_adjacent_interfaces_same_side order injective stations checked
      jCross kCross (entry.trans exit.symm) side
  rcases terminal.2 c ⟨blocks.mem_columns.mpr (entry.symm.trans left.symm),
    blocks.mem_columns.mpr (entry.symm.trans right.symm)⟩ ray with first | last <;> omega

/-- A covered ceiling with a visible ray supplies a certified local
order in a component of at most four gaps. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_covered_four_gap
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {i : Fin (blocks.boundaries + 1)}
    (small : (blocks.columns i).card ≤ 4) {g : Gap word} (mem : g ∈ blocks.columns i)
    (covered : RayFaceAccounting.GapCovered x height g)
    (visible : ∃ j, RayFaceAccounting.VisibleToGap x height j g) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨j, k, ⟨chain⟩⟩ :=
    blocks.exists_covered_four_gap_chain order injective stations checked small mem covered visible
  exact ⟨chain.exists_local_wall_order blocks order injective stations checked,
    chain.opposite_interface_sides blocks order injective stations checked⟩

/-- Two internal rays certify a four-gap component, including the
case where the common ceiling is uncovered. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_two_four_gap_rays
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {i : Fin (blocks.boundaries + 1)} (small : (blocks.columns i).card ≤ 4)
    {j k : Fin word.length} (different : j ≠ k)
    (jRay : (word.get j).switchWalls = true) (kRay : (word.get k).switchWalls = true)
    (jKept : RetainedCut (blocks.columns i) j) (kKept : RetainedCut (blocks.columns i) k) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, _, ⟨chain⟩⟩ := blocks.exists_four_gap_ray_chain order injective stations checked top small
    different jRay kRay jKept kKept
  exact ⟨chain.exists_local_wall_order blocks order injective stations checked,
    chain.opposite_interface_sides blocks order injective stations checked⟩

/-- Any four-gap component still unresolved by the component
soundness reduction has exactly one internal ray. -/
theorem Blocks.exists_unique_internal_ray_of_uncertified_four_gap
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {i : Fin (blocks.boundaries + 1)} (small : (blocks.columns i).card ≤ 4)
    (missing : ¬ blocks.HasLocalOrderWithOppositeInterfaces height i)
    (hasRay : ¬ blocks.InternalTurns i) :
    ∃! j : Fin word.length, RetainedCut (blocks.columns i) j ∧ (word.get j).switchWalls = true := by
  classical
  by_cases found : ∃ j : Fin word.length, RetainedCut (blocks.columns i) j ∧ (word.get j).switchWalls = true
  · obtain ⟨j, hj⟩ := found
    refine ⟨j, hj, ?_⟩
    intro k hk
    by_contra different
    exact missing (blocks.hasLocalOrderWithOppositeInterfaces_of_two_four_gap_rays
      order injective stations checked top small (Ne.symm different) hj.2 hk.2 hj.1 hk.1)
  · exact (hasRay (fun j kept => Bool.eq_false_iff.mpr fun ray => found ⟨j, kept, ray⟩)).elim

/-- Every four-gap component with an internal ray and two disjoint
pairs admits a local wall order with opposite exterior interfaces. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_four_gaps
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {i : Fin (blocks.boundaries + 1)} (size : (blocks.columns i).card = 4)
    (pairs : blocks.HasTwoDisjointPairs i) (hasRay : ¬ blocks.InternalTurns i) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  classical
  by_contra missing
  obtain ⟨r, ⟨kept, ray⟩, only⟩ := blocks.exists_unique_internal_ray_of_uncertified_four_gap
    order injective stations checked top size.le missing hasRay
  obtain ⟨_, _, ⟨chain⟩⟩ := blocks.exists_four_gap_single_ray order injective stations checked top
    size pairs ray kept (fun t atT tRay => only t ⟨atT, tRay⟩)
  exact missing ⟨chain.exists_local_wall_order blocks order injective stations checked top,
    chain.opposite_interface_sides blocks order injective stations checked top⟩

/-- A covered ceiling above a single run supplies a component
certificate for assembly, regardless of the number of rays. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_covered_single_lower_run
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {i : Fin (blocks.boundaries + 1)} (shape : blocks.HasCoveredCeilingOverSingleLowerRun height i) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨g, gm, covered, low, sameRun⟩ := shape
  obtain ⟨_, _, ⟨chain⟩⟩ := blocks.exists_covered_run_ceiling order injective checked top gm covered low sameRun
  exact ⟨chain.exists_local_wall_order order injective checked,
    chain.opposite_interface_sides order injective stations checked⟩

/-- A ceiling and a single lower run supply a component certificate, including
when the ceiling extends past a terminal end of the lower run. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_single_lower_run
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {i : Fin (blocks.boundaries + 1)} (shape : blocks.HasCeilingOverSingleLowerRun height i) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨g, gm, lower, low, sameRun⟩ := shape
  obtain ⟨start, n, ⟨chain⟩⟩ := blocks.exists_run_ceiling order injective checked top gm lower low sameRun
  by_cases covered : RayFaceAccounting.GapCovered x height g
  · let full : CoveredRunCeiling blocks (i := i) height g start n := ⟨chain, covered⟩
    exact ⟨full.exists_local_wall_order order injective checked,
      full.opposite_interface_sides order injective stations checked⟩
  · exact ⟨chain.exists_local_wall_order_of_terminal order (chain.terminal_of_uncovered order covered),
      chain.opposite_interface_sides_of_uncovered order injective stations checked covered⟩

/-- An uncovered ceiling with one lower run on either side of an empty
cut supplies a local order and opposite exterior interfaces. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_uncovered_two_run_ceiling
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (blocks.boundaries + 1)} (shape : blocks.HasUncoveredTwoRunCeiling height i) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, _, _, _, ⟨cert⟩⟩ := shape
  exact ⟨cert.exists_local_wall_order order injective stations checked,
    cert.opposite_interface_sides order injective stations checked⟩

/-- The child orders and spanning ports certify assembly of a covered
ceiling component and give opposite sides at its exterior interfaces. -/
theorem Blocks.SpanningCoveredCeiling.withOppositeInterfaces
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (blocks.boundaries + 1)}
    (cert : blocks.SpanningCoveredCeiling i order injective stations checked) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  have ports {j : Fin word.length} {p : Gap word} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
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
  exact ⟨blocks.exists_local_order_of_covered_ceiling_chain cert.chain stations checked cert.covered
      cert.columns cert.opposite cert.children cert.turns ports,
    blocks.opposite_interfaces_of_covered_ceiling_chain cert.chain stations checked cert.covered
      cert.columns cert.opposite cert.exterior⟩

/-- Assemble small components and components with a local order and
opposite folded sides at facing interfaces. -/
private theorem Blocks.exists_layout_of_small_or_opposite_interface_orders
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨
      blocks.HasLocalOrderWithOppositeInterfaces height i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  have smallOrder (i : Fin (blocks.boundaries + 1)) (bound : (blocks.columns i).card ≤ 3) : Nonempty (blocks.LocalWallOrder height i) := by
    have small : AtMostThree blocks.index i := blocks.atMostThree_of_card_le_three bound
    by_cases hasRay : ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ RetainedCut (blocks.columns i) j
    · obtain ⟨j, ray, left, right⟩ := hasRay
      have atLeft := blocks.mem_columns.mp left
      have atRight := blocks.mem_columns.mp right
      have localSmall : AtMostThree blocks.index (blocks.index j.castSucc) := atLeft ▸ small
      exact atLeft.symm ▸ exists_local_wall_order_of_three_gap_component_with_ray blocks order injective
        checked top ray (atLeft.symm.trans atRight) localSmall
    · have turns (j : Fin word.length) (kept : RetainedCut (blocks.columns i) j) :
          (word.get j).switchWalls = false :=
        Bool.eq_false_iff.mpr fun ray => hasRay ⟨j, ray, kept⟩
      exact exists_local_wall_order_of_three_gap_component_with_only_turns blocks order injective stations checked small turns
  have localOrders (i : Fin (blocks.boundaries + 1)) : Nonempty (blocks.LocalWallOrder height i) :=
    (coverage i).elim (smallOrder i) fun found => found.1
  let orders (i : Fin (blocks.boundaries + 1)) := Classical.choice (localOrders i)
  obtain ⟨layout, respects, _⟩ := blocks.exists_layout_of_local_wall_orders injective orders (by
    intro j k side jCross kCross shared
    rcases coverage (blocks.index (rightTunnelColumn word j)) with small | ⟨_, opposite⟩
    · exact (opposite_sides_of_adjacent_three_gap_component blocks order injective stations checked top
        jCross kCross shared (blocks.atMostThree_of_card_le_three small) side).elim
    · exact (opposite jCross kCross rfl shared.symm side).elim)
  exact ⟨layout, respects⟩

/-- Components with terminal internal rays impose no additional
same-side check at adjacent interfaces. -/
private theorem Blocks.exists_layout_of_small_or_terminal_ray_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨
      blocks.HasLocalOrderWithTerminalRays height i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  blocks.exists_layout_of_small_or_opposite_interface_orders order injective stations checked top
    (fun i => (coverage i).imp_right fun terminal =>
      terminal.withOppositeInterfaces blocks order injective stations checked)

/-- Small components and turn components with certified containment can be
combined in a single checked diagram, with no bound on the size of the latter. -/
theorem Blocks.exists_layout_of_small_or_turn_forest_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨
      blocks.InternalTurns i ∧
        ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply blocks.exists_layout_of_small_or_terminal_ray_components order injective stations checked top
  intro i
  exact (coverage i).imp_right fun ⟨turns, forest⟩ =>
    ⟨(blocks.exists_local_wall_order_iff_turn_forest turns).mpr forest,
      fun c kept ray => Bool.noConfusion ((turns c kept).symm.trans ray)⟩

/-- Components with a common cross section can have any size in the
assembly with three-gap components. -/
theorem Blocks.exists_layout_of_small_or_common_section_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ blocks.CommonSection i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  blocks.exists_layout_of_small_or_turn_forest_components order injective stations checked top
    (fun i => (coverage i).imp_right fun shared =>
      ⟨shared.internalTurns blocks, blocks.exists_turn_forest_of_commonSection shared order injective stations checked⟩)

/-- A turn component with one disjoint pair can be assembled alongside
small components and components with a common section. -/
theorem Blocks.exists_layout_of_small_common_section_or_one_disjoint_pair
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ blocks.CommonSection i ∨
      blocks.InternalTurns i ∧ ∃ a b, blocks.OneDisjointPair i a b) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply blocks.exists_layout_of_small_or_turn_forest_components order injective stations checked top
  intro i
  rcases coverage i with small | shared | ⟨turns, a, b, pair⟩
  · exact Or.inl small
  · exact Or.inr ⟨shared.internalTurns blocks,
      blocks.exists_turn_forest_of_commonSection shared order injective stations checked⟩
  · exact Or.inr ⟨turns,
      blocks.exists_turn_forest_of_one_disjoint_pair pair turns order injective stations checked⟩

/-- Assemble the certified local orders together with the orders supplied
by common sections and single disjoint pairs. -/
theorem Blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_opposite_interfaces
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ blocks.CommonSection i ∨
      (∃ a b, blocks.OneDisjointPair i a b) ∨
      blocks.HasLocalOrderWithOppositeInterfaces height i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  apply blocks.exists_layout_of_small_or_opposite_interface_orders order injective stations checked top
  intro i
  rcases coverage i with small | shared | ⟨a, b, pair⟩ | certified
  · exact Or.inl small
  · have turns := shared.internalTurns blocks
    have terminal : blocks.HasLocalOrderWithTerminalRays height i :=
      ⟨(blocks.exists_local_wall_order_iff_turn_forest turns).mpr
        (blocks.exists_turn_forest_of_commonSection shared order injective stations checked),
        fun c kept ray => Bool.noConfusion ((turns c kept).symm.trans ray)⟩
    exact Or.inr (terminal.withOppositeInterfaces blocks order injective stations checked)
  · by_cases small : (blocks.columns i).card ≤ 3
    · exact Or.inl small
    · have third : ∃ g ∈ blocks.columns i, g ≠ a ∧ g ≠ b := by
        by_contra! none
        have subset : blocks.columns i ⊆ ({a, b} : Finset (Gap word)) := by
          intro g mem
          by_cases eq : g = a
          · simp [eq]
          · have eq' := none g mem eq
            simp [eq']
        exact small ((Finset.card_le_card subset).trans (Finset.card_le_two.trans (by decide)))
      have terminals (c : Fin word.length) (kept : RetainedCut (blocks.columns i) c)
          (ray : (word.get c).switchWalls = true) :=
        pair.internal_ray_is_terminal blocks order injective stations checked kept ray third
      apply Or.inr
      apply Blocks.HasLocalOrderWithTerminalRays.withOppositeInterfaces blocks
        (order := order) (injective := injective) (stations := stations) (checked := checked)
      refine ⟨?_, terminals⟩
      by_cases hasRay : ∃ c, RetainedCut (blocks.columns i) c ∧ (word.get c).switchWalls = true
      · obtain ⟨c, kept, ray⟩ := hasRay
        exact pair.exists_local_wall_order_of_internal_ray blocks order injective stations checked kept ray third
      · have turns : blocks.InternalTurns i := fun c kept =>
          Bool.eq_false_iff.mpr fun ray => hasRay ⟨c, kept, ray⟩
        exact (blocks.exists_local_wall_order_iff_turn_forest turns).mpr
          (blocks.exists_turn_forest_of_one_disjoint_pair pair turns order injective stations checked)
  · exact Or.inr certified

/-- Assemble the certified local orders together with the orders supplied
by common sections and single disjoint pairs. -/
theorem Blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_terminal_ray_order
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ blocks.CommonSection i ∨
      (∃ a b, blocks.OneDisjointPair i a b) ∨
      blocks.HasLocalOrderWithTerminalRays height i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_opposite_interfaces
    order injective stations checked top (fun i => (coverage i).imp_right fun h =>
      h.imp_right fun h => h.imp_right fun terminal =>
        terminal.withOppositeInterfaces blocks order injective stations checked)

/-- An overlap component with just one disjoint pair can be assembled
regardless of its size and whether the pair joins at a ray. -/
theorem Blocks.exists_layout_of_small_or_at_most_one_disjoint_pair
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ blocks.CommonSection i ∨
      ∃ a b, blocks.OneDisjointPair i a b) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height :=
  blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_terminal_ray_order
    order injective stations checked top (fun i => (coverage i).imp_right
      fun other => other.imp_right Or.inl)

/-- Static soundness for checked indexed diagrams with at most three
gaps per maximal overlap component, regardless of word length. -/
theorem exists_layout_of_three_gap_components (first : Bool)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (size : ThreeGapBound order injective checked) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  have bound (i : Fin (blocks.boundaries + 1)) : (blocks.columns i).card ≤ 3 := by
    by_cases nonempty : ∃ p : Gap word, p ∈ blocks.columns i
    · obtain ⟨p, pMem⟩ := nonempty
      have pAt := blocks.mem_columns.mp pMem
      have columnsEq : blocks.columns i = Finset.univ.filter (fun q =>
          Segment.topComponent checked (RayFaceAccounting.gapSegment order injective p) =
            Segment.topComponent checked (RayFaceAccounting.gapSegment order injective q)) := by
        ext q
        simp only [Blocks.mem_columns, Finset.mem_filter, Finset.mem_univ, true_and, pAt, top p q]
      exact columnsEq.symm ▸ size p
    · have empty : blocks.columns i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun p mem => nonempty ⟨p, mem⟩)
      simp [empty]
  exact blocks.exists_layout_of_small_or_turn_forest_components order injective stations checked top
    (fun i => Or.inl (bound i))

/-- Static soundness for diagrams whose components have at most two
gaps or have three gaps and an internal ray. There is no bound on the
number of components or the word length. -/
theorem exists_layout_of_small_or_three_gap_ray_components (first : Bool)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (size : ∀ p : Gap word,
      let top := fun q => Segment.topComponent checked (RayFaceAccounting.gapSegment order injective q)
      let fiber := Finset.univ.filter (fun q => top p = top q)
      fiber.card ≤ 2 ∨
        (fiber.card ≤ 3 ∧ ∃ j : Fin word.length, (word.get j).switchWalls = true ∧
          j.castSucc ∈ fiber ∧ j.succ ∈ fiber)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply exists_layout_of_three_gap_components first order injective stations checked
  intro p
  exact (size p).elim (fun two => two.trans (by decide)) And.left

end MapFolding.ComponentAssembly

namespace MapFolding.GluingCandidate

open ComponentAssembly

/-- For soundness, it remains to treat drawings having a maximal
overlap component with at least four gaps. -/
theorem solveAssignment_sound_iff_with_four_gap_component :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      ∀ (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
        (∀ {s t}, IsStation w s → x s = x t → s = t) →
        ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true),
          ¬ ThreeGapBound order injective checked → FlatFoldable (Assignment.fromJunctions false w.get) := by
  rw [solveAssignment_sound_iff_word]
  constructor
  · intro sound w x height order injective stations checked _
    exact sound w ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
      ⟨x, height, order, injective, stations, checked⟩)
  · intro sound w accepted
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
    classical
    by_cases size : ThreeGapBound order injective checked
    · obtain ⟨layout, _⟩ := exists_layout_of_three_gap_components false order injective stations checked size
      exact (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩
    · exact sound w x height order injective stations checked size

/-- Soundness reduces to checked diagrams with a large component that
has an internal ray or does not admit a turn containment forest. -/
theorem solveAssignment_sound_iff_with_uncovered_component :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
        (∀ a b : Gap w, blocks.index a = blocks.index b ↔
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
        (∃ i, 3 < (blocks.columns i).card ∧
          ¬ (blocks.InternalTurns i ∧
            ∃ forest : TunnelForest (Gap w), blocks.TurnContainments height i forest.inside)) →
        FlatFoldable (Assignment.fromJunctions false w.get) := by
  rw [solveAssignment_sound_iff_word]
  constructor
  · intro sound w x height order injective stations checked _ _ _
    exact sound w ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
      ⟨x, height, order, injective, stations, checked⟩)
  · intro sound w accepted
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
    obtain ⟨blocks, top⟩ := exists_blocks false order injective stations checked
    classical
    by_cases uncovered : ∃ i, 3 < (blocks.columns i).card ∧
        ¬ (blocks.InternalTurns i ∧
          ∃ forest : TunnelForest (Gap w), blocks.TurnContainments height i forest.inside)
    · exact sound w x height order injective stations checked blocks top uncovered
    · obtain ⟨layout, _⟩ := blocks.exists_layout_of_small_or_turn_forest_components
        order injective stations checked top (fun i => or_iff_not_imp_left.mpr
          fun large => not_not.mp fun noForest => uncovered ⟨i, Nat.lt_of_not_ge large, noForest⟩)
      exact (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩

/-- A checked word folds when each unresolved component admits the
soundness implication for that word. -/
theorem flatFoldable_of_opposite_interface_component_soundness (w : List Junction) (accepted : solveWordCached w = true)
    (sound :
    ∀ (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
        (∀ a b : Gap w, blocks.index a = blocks.index b ↔
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
        (∃ i, 3 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i ∧
          ¬ blocks.HasLocalOrderWithOppositeInterfaces height i) →
        FlatFoldable (Assignment.fromJunctions false w.get)) : FlatFoldable (Assignment.fromJunctions false w.get) := by
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  obtain ⟨blocks, top⟩ := exists_blocks false order injective stations checked
  classical
  by_cases uncertified : ∃ i, 3 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i ∧
      ¬ blocks.HasLocalOrderWithOppositeInterfaces height i
  · exact sound x height order injective stations checked blocks top uncertified
  · apply (flatFoldable_iff_tunnelWallOrder false w.get).mpr
    obtain ⟨layout, _⟩ := blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_opposite_interfaces
      order injective stations checked top (fun i => by
        by_cases small : (blocks.columns i).card ≤ 3
        · exact Or.inl small
        · by_cases multiple : blocks.HasTwoDisjointPairs i
          · exact Or.inr (Or.inr (Or.inr (not_not.mp fun missing =>
              uncertified ⟨i, Nat.lt_of_not_ge small, multiple, missing⟩)))
          · exact Or.inr ((blocks.commonSection_or_oneDisjointPair_of_not_two order.gaps multiple).imp_right Or.inl))
    exact ⟨layout⟩

/-- A checked word folds when each unresolved component admits the
soundness implication for that word. -/
theorem flatFoldable_of_component_soundness (w : List Junction) (accepted : solveWordCached w = true)
    (sound :
    ∀ (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
        (∀ a b : Gap w, blocks.index a = blocks.index b ↔
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
        (∃ i, 3 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i ∧
          ¬ blocks.HasLocalOrderWithTerminalRays height i) →
        FlatFoldable (Assignment.fromJunctions false w.get)) : FlatFoldable (Assignment.fromJunctions false w.get) := by
  apply flatFoldable_of_opposite_interface_component_soundness w accepted
  intro x height order injective stations checked blocks top
  rintro ⟨i, large, pairs, missing⟩
  exact sound x height order injective stations checked blocks top
    ⟨i, large, pairs, fun terminal =>
      missing (terminal.withOppositeInterfaces blocks order injective stations checked)⟩

/-- Soundness reduces to a large component with two disjoint pairs
that lacks a local order with only terminal internal rays. -/
theorem solveAssignment_sound_iff_with_uncertified_component :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
        (∀ a b : Gap w, blocks.index a = blocks.index b ↔
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
        (∃ i, 3 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i ∧
          ¬ blocks.HasLocalOrderWithTerminalRays height i) →
        FlatFoldable (Assignment.fromJunctions false w.get) := by
  rw [solveAssignment_sound_iff_word]
  constructor
  · intro sound w x height order injective stations checked _ _ _
    exact sound w ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
      ⟨x, height, order, injective, stations, checked⟩)
  · intro sound w accepted
    exact flatFoldable_of_component_soundness w accepted (sound w)

/-- It remains to prove soundness for checked drawings having a maximal
component with at least four gaps and at least two disjoint pairs. -/
theorem solveAssignment_sound_iff_with_large_component_with_two_disjoint_pairs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
        (∀ a b : Gap w, blocks.index a = blocks.index b ↔
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
        (∃ i, 3 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i) →
        FlatFoldable (Assignment.fromJunctions false w.get) := by
  constructor
  · intro sound w x height order injective stations checked _ _ _
    exact (solveAssignment_sound_iff_word.mp sound) w
      ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
        ⟨x, height, order, injective, stations, checked⟩)
  · intro sound
    apply solveAssignment_sound_iff_with_uncertified_component.mpr
    intro w x height order injective stations checked blocks top
    rintro ⟨i, large, multiple, _⟩
    exact sound w x height order injective stations checked blocks top ⟨i, large, multiple⟩

end MapFolding.GluingCandidate
