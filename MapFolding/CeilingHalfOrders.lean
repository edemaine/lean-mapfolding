import MapFolding.CeilingCutPorts
import MapFolding.CeilingCutRestriction
import MapFolding.WordIntervalOrders

/-! Folds of the prefix and suffix at an empty ceiling cut give wall
orders on the two sets of original columns, with the ceiling in both. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

namespace CeilingCut

variable (cut : CeilingCut x g)

/-- The physical side determines whether a retained gap belongs to
the prefix or the suffix adjacent to the ceiling. -/
theorem side_columns_before_after (order : WordDrawingOrder x height)
    {b : Bool} {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b) :
    if b == goingRight word g.val then p.val < g.val else g.val < p.val := by
  have head := cut.word_point_le_iff order p.castSucc
  have tail := cut.word_point_le_iff order p.succ
  have zone := (cut.mem_sideColumns.mp pm).2
  have wide := order.gaps p
  change (x p.castSucc ≤ cut.left ↔ if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at head
  change (x p.succ ≤ cut.left ↔ if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at tail
  cases b <;> cases dir : goingRight word g.val <;>
    simp [dir] at head tail zone ⊢ <;>
    cases heading : goingRight word p.val <;>
    simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at wide zone <;> omega

/-- The corresponding subword's column interval contains the ceiling
and all lower columns on its side of the cut. -/
theorem side_with_ceiling_subset_interval (order : WordDrawingOrder x height) (b : Bool) :
    insert g (cut.sideColumns blocks i b) ⊆
      if b == goingRight word g.val then (JunctionInterval.beforeGap word g).columns
      else (JunctionInterval.afterGap word g).columns := by
  intro p pm
  rcases Finset.mem_insert.mp pm with rfl | lower
  · split
    · exact JunctionInterval.beforeGap_mem.mpr le_rfl
    · exact JunctionInterval.afterGap_mem.mpr le_rfl
  · have h := cut.side_columns_before_after order lower
    by_cases before : (b == goingRight word g.val) = true
    · simp only [before, ite_true] at h ⊢
      exact JunctionInterval.beforeGap_mem.mpr h.le
    · simp only [before] at h ⊢
      exact JunctionInterval.afterGap_mem.mpr h.le

/-- Static folds of the two shorter words give partial orders on
the original block columns, retaining the ceiling in each order. -/
theorem exists_half_wall_orders_of_flatFoldable (order : WordDrawingOrder x height)
    (prefixFold : FlatFoldable (Assignment.fromJunctions first (word.take g.val).get))
    (suffixFold : FlatFoldable (Assignment.fromJunctions first (word.drop g.val).get)) :
    Nonempty (∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b))) := by
  obtain ⟨pre⟩ := (JunctionInterval.beforeGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using prefixFold)
  obtain ⟨post⟩ := (JunctionInterval.afterGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using suffixFold)
  refine ⟨fun b => ?_⟩
  have included := cut.side_with_ceiling_subset_interval (blocks := blocks) (i := i) order b
  by_cases before : (b == goingRight word g.val) = true
  · exact pre.restrictTo (by simpa only [before, ite_true] using included)
  · exact post.restrictTo (by simpa only [before, Bool.false_eq_true, ite_false] using included)

/-- Orders for both halves reassemble a maximal component when each
shortened ceiling encloses its half and the lower exterior walls
are exposed. Alignment certifies the interface sides. -/
theorem assemble_halves_preserving_sides
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (halves b).coord) ∧
      (∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
  let lower (b : Bool) := (halves b).restrictTo (Finset.subset_insert g (cut.sideColumns blocks i b))
  have free (b : Bool) (j : Fin word.length) {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b)
      (port : GapIncident p j) (leaving : GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ)
      (a : Bool) : (lower b).Exposed (j.val % 2) (a, p) := by
    obtain ⟨_, ne, _⟩ := cut.mem_sideColumns.mp pm
    rcases leaving with atG | cross
    · have absent : g ∉ cut.sideColumns blocks i b := fun h => (cut.mem_sideColumns.mp h).2.1 rfl
      have incident : IncidentCut (cut.sideColumns blocks i b) g j := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · exact Or.inr ⟨r.symm, pm⟩
        · exact Or.inl ⟨l.symm, pm⟩
        · exact (ne r.symm).elim
      have position : portColumn g j = p := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · simp [portColumn, ne]
        · simp [portColumn, l.symm]
        · exact (ne r.symm).elim
      have turns := enclosing_turns_of_lower_gaps order absent
        (fun hp => highest _ (cut.mem_sideColumns.mp hp).1 (cut.mem_sideColumns.mp hp).2.1)
      have exposed := (outermost_extension_iff_exposed (lower b) absent turns).mp
        ⟨halves b, (fun _ _ => Iff.rfl), inside b⟩
      rw [← position]
      exact fun k kept parity v => exposed j k incident kept parity.symm a v
    · intro k kept parity v
      exact exterior b j pm port cross a k ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩ parity v
  obtain ⟨result, compare, contained⟩ := cut.exists_local_wall_order_preserving_sides order gm highest lower nested free
    (cut.portsCompatible_of_aligned_interfaces order injective stations checked highest leftInterface rightInterface)
  refine ⟨result, compare, contained, ⟨result⟩, ?_⟩
  intro j k jCross kCross enter exit
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (leftInterface jCross enter) (rightInterface kCross exit)

/-- Reassemble the halves when both clipped ceilings are outermost
and the exterior ports remain exposed. -/
theorem assemble_outermost_halves
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, _, result⟩ := cut.assemble_halves_preserving_sides order injective stations checked gm highest
    halves inside nested exterior leftInterface rightInterface
  exact result

/-- The segment of a half-order column in the actual clipped diagram. -/
noncomputable def halfSegment (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) {p : Gap word} (pm : p ∈ insert g (cut.sideColumns blocks i b)) :
    Segment (slice (drawWord (fun q => 2 * x q) height) (cut.doubledWindow bound b).1
      (cut.doubledWindow bound b).2) :=
  Segment.clip (RunConditions.of_check (doubled_drawing_checked checked))
    (cut.doubled_retained_gap order injective within b p
      ((Finset.mem_insert.mp pm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)))

theorem halfSegment_within_iff (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) {p q : Gap word} (pm : p ∈ insert g (cut.sideColumns blocks i b))
    (qm : q ∈ insert g (cut.sideColumns blocks i b)) :
    (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) ↔
      (gapSegment order injective p).Within (gapSegment order injective q) := by
  let pKeep := (Finset.mem_insert.mp pm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)
  let qKeep := (Finset.mem_insert.mp qm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)
  have h := cut.doubled_retained_gap_connectedBelow_iff order injective checked within b
    (gapSegment order injective q).height pKeep qKeep
  unfold halfSegment Segment.Within
  rw [Segment.clip_height]
  simpa only [CeilingCut.doubled_retained_gap, Segment.height, gapSegment_height, pKeep, qKeep] using h

/-- Beneath the ceiling, a containment connection cannot cross its
empty cut. A lower ancestor stays in the same half as its descendants. -/
theorem mem_same_side_of_within (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {p q : Gap word} (pm : p ∈ cut.sideColumns blocks i b)
    (qm : q ∈ blocks.columns i) (ne : q ≠ g)
    (connection : (gapSegment order injective p).Within (gapSegment order injective q)) :
    q ∈ cut.sideColumns blocks i b := by
  let segment := gapSegment order injective
  have lowQ : (segment q).height < (segment g).height := by
    simpa only [segment, Segment.height, gapSegment_height] using highest q qm ne
  have lowP := connection.height_le.trans_lt lowQ
  let a := (segment p).toBelowHeight lowP
  let c := (segment q).toBelowHeight lowQ
  have below : a.Within c := by
    apply Segment.within_ofBelowHeight_iff.mp
    simpa only [a, c, Segment.ofBelowHeight_toBelowHeight] using connection
  obtain ⟨A, hc⟩ := Segment.exists_top_belowHeight checked c
  have leftP := (Segment.span_bounds (below.trans hc)).1
  have rightP := (Segment.span_bounds (below.trans hc)).2
  have leftQ := (Segment.span_bounds hc).1
  have rightQ := (Segment.span_bounds hc).2
  have leftP' : A.val.spanLeft ≤ x (gapLeft word p) := leftP
  have rightP' : x (gapRight word p) ≤ A.val.spanRight := rightP
  have leftQ' : A.val.spanLeft ≤ x (gapLeft word q) := leftQ
  have rightQ' : x (gapRight word q) ≤ A.val.spanRight := rightQ
  have width := order.gaps p
  have side := (cut.mem_sideColumns.mp pm).2.2
  have one := cut.lower_span_on_one_side order injective A
  apply cut.mem_sideColumns.mpr
  refine ⟨qm, ne, ?_⟩
  cases b
  · exact (one.resolve_left (fun endAt => side.not_ge (width.le.trans (rightP'.trans endAt)))).trans_le leftQ'
  · exact rightQ'.trans (one.resolve_right (fun startAt => (startAt.trans_le leftP').not_ge (width.le.trans side)))

/-- A half-order that realizes strict containment in its clipped
component meets the nesting hypotheses for ceiling reassembly. -/
theorem assemble_halves_preserving_slice_containment
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (contains : ∀ b {p q}, ∀ (pm : p ∈ insert g (cut.sideColumns blocks i b))
      (qm : q ∈ insert g (cut.sideColumns blocks i b)), p ≠ q →
      (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
        (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
  have roof := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have insideCeiling (b : Bool) (p : Gap word) (pm : p ∈ cut.sideColumns blocks i b) :
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g) := by
    obtain ⟨member, ne, _⟩ := cut.mem_sideColumns.mp pm
    have eq := (top p g).mp ((blocks.mem_columns.mp member).symm.trans (blocks.mem_columns.mp gm))
    have inside : (gapSegment order injective p).Within (gapSegment order injective g) := by
      rw [roof, ← eq]
      exact Segment.within_topComponent checked _
    apply contains b (Finset.mem_insert_of_mem pm) (Finset.mem_insert_self _ _) ne
    exact (cut.halfSegment_within_iff order injective checked within b _ _).mpr inside
  have nested (b : Bool) {p q : Gap word} (pm : p ∈ cut.sideColumns blocks i b) (qm : q ∈ cut.sideColumns blocks i b)
      (overlap : GapOverlap x p q) (low : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q) := by
    have ne : p ≠ q := by
      intro eq
      subst q
      exact (Nat.lt_irrefl _) low
    have inside : (gapSegment order injective p).Within (gapSegment order injective q) := by
      have ov : (gapSegment order injective p).Overlaps (gapSegment order injective q) := overlap
      apply Segment.Within.of_overlap _ ov
      simpa only [Segment.height, gapSegment_height] using low.le
    apply contains b (Finset.mem_insert_of_mem pm) (Finset.mem_insert_of_mem qm) ne
    exact (cut.halfSegment_within_iff order injective checked within b _ _).mpr inside

  obtain ⟨result, compare, contained, ports⟩ := cut.assemble_halves_preserving_sides order injective stations checked
    gm highest halves insideCeiling nested exterior leftInterface rightInterface
  refine ⟨result, ?_, ports⟩
  intro p q pm qm ne relation
  by_cases atCeiling : q = g
  · subst q
    exact contained p pm ne
  have below : p ≠ g := by
    intro eq
    subst p
    have low := highest q qm atCeiling
    have le := relation.height_le
    simp only [Segment.height, gapSegment_height] at le
    exact low.not_ge le
  have sameSide (b : Bool) (pb : p ∈ cut.sideColumns blocks i b) :
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q) := by
    have qb := cut.mem_same_side_of_within order injective checked highest pb qm atCeiling relation
    have h := contains b (Finset.mem_insert_of_mem pb) (Finset.mem_insert_of_mem qb) ne
      ((cut.halfSegment_within_iff order injective checked within b _ _).mpr relation)
    exact ⟨(compare b qb pb).mpr h.1, (compare b pb qb).mpr h.2⟩
  rcases cut.excludes p below with left | right
  · exact sameSide true (cut.mem_sideColumns.mpr ⟨pm, below, left⟩)
  · exact sameSide false (cut.mem_sideColumns.mpr ⟨pm, below, right⟩)

/-- Containment and exposure in the clipped halves give a local
component order with opposite exterior interfaces. -/
theorem assemble_halves_respecting_slice_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (contains : ∀ b {p q}, ∀ (pm : p ∈ insert g (cut.sideColumns blocks i b))
      (qm : q ∈ insert g (cut.sideColumns blocks i b)), p ≠ q →
      (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, result⟩ := cut.assemble_halves_preserving_slice_containment order injective stations checked top gm
    highest within halves contains exterior leftInterface rightInterface
  exact result

end CeilingCut
end MapFolding.ComponentAssembly
