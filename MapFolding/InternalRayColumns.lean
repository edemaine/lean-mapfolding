import MapFolding.ComponentLocalOrders
import MapFolding.ThreeGapInterfaces
import MapFolding.RayBalancePairing

/-! At each internal ray abscissa, the highest marker and the lowest
through gap determine the first ceiling. A covered ceiling gives an
opposite ray in the same component. An uncovered ceiling supplies a
cut through that gap with no lower tunnel. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private theorem Blocks.ports_in_ceiling_component (order : WordDrawingOrder x height)
    {j : Fin word.length} {g : Gap word} (pass : InGap x (markerPoint j) g) :
    blocks.index g = blocks.index j.castSucc ∧ blocks.index g = blocks.index j.succ :=
  ⟨blocks.overlaps (gap_overlap_at_end pass (order.gaps j.castSucc) (Or.inr rfl)),
    blocks.overlaps (gap_overlap_at_end pass (order.gaps j.succ) (Or.inl rfl))⟩

/-- An internal ray abscissa has a visible ceiling in its component.
Every ray aligned there is retained in that same component. -/
theorem Blocks.exists_ceiling_of_internal_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j)
    (ray : (word.get j).switchWalls = true) :
    ∃ k g, x (markerPoint k) = x (markerPoint j) ∧ VisibleToGap x height k g ∧ g ∈ blocks.columns i ∧
      ∀ l, x (markerPoint l) = x (markerPoint j) → RetainedCut (blocks.columns i) l := by
  have sameBlock := (blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2)
  have pass := through_gap_of_internal_ray blocks order injective checked top ray sameBlock
  have matched := (geometryValid_of_check checked).2
  obtain ⟨k, g, atK, visible, _, _⟩ :=
    RayStationStack.exists_visible_at_ray_of_through order injective stations matched ray pass
  have through : InGap x (markerPoint j) g := by
    simpa only [InGap, atK] using visible.2.1
  have member : i = blocks.index g :=
    (blocks.mem_columns.mp kept.1).trans (blocks.ports_in_ceiling_component order through).1.symm
  refine ⟨k, g, atK, visible, blocks.mem_columns.mpr member, fun l atL => ?_⟩
  have passL : InGap x (markerPoint l) g := by simpa only [InGap, atL] using through
  obtain ⟨left, right⟩ := blocks.ports_in_ceiling_component order passL
  exact ⟨blocks.mem_columns.mpr (member.trans left), blocks.mem_columns.mpr (member.trans right)⟩

/-- At a visible ceiling, the ray's two tunnels belong to different
overlap components below the ceiling. Both join the ceiling's
component when its gap is added. -/
theorem visible_ceiling_joins_lower_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} {g : Gap word} (sees : VisibleToGap x height j g) :
    let seg := gapSegment order injective
    let left := leftTunnelColumn word j
    let right := rightTunnelColumn word j
    (seg left).Within (seg g) ∧ (seg right).Within (seg g) ∧
      ¬ SameLowerComponent order injective g left right := by
  let seg := gapSegment order injective
  let left := leftTunnelColumn word j
  let right := rightTunnelColumn word j
  have matched := (geometryValid_of_check checked).2
  have level (a : Gap word) : (seg a).height = height (gapRun word a) :=
    gapSegment_height order injective a
  obtain ⟨endLeft, endRight⟩ := adjacent_ray_gaps j sees.1
  obtain ⟨runLeft, runRight⟩ := adjacent_ray_runs j sees.1
  have leftAt : (seg left).right = x (markerPoint j) := congrArg x endLeft
  have rightAt : (seg right).left = x (markerPoint j) := congrArg x endRight
  have leftLow : (seg left).height < (seg g).height := by
    rw [level, level, runLeft]
    exact sees.2.2.1
  have rightLow : (seg right).height < (seg g).height := by
    rw [level, level, runRight]
    exact sees.2.2.1
  have leftOverlap : (seg left).Overlaps (seg g) := by
    have width := order.gaps left
    rw [endLeft] at width
    exact ⟨width.trans sees.2.1.2, lt_of_lt_of_le sees.2.1.1 leftAt.ge⟩
  have rightOverlap : (seg right).Overlaps (seg g) := by
    have width := order.gaps right
    rw [endRight] at width
    exact ⟨lt_of_le_of_lt rightAt.le sees.2.1.2, sees.2.1.1.trans width⟩
  refine ⟨Segment.Within.of_overlap leftLow.le leftOverlap,
    Segment.Within.of_overlap rightLow.le rightOverlap, fun connected => ?_⟩
  have split (s : Segment (drawWord x height)) (below : s.height ≤ (seg g).height - 1) :
      ¬ (s.left < x (markerPoint j) ∧ x (markerPoint j) < s.right) := by
    intro passes
    obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 s
    have pass : InGap x (markerPoint j) q := passes
    have above := RayStationStack.through_higher order injective matched sees.1 pass
    have low : height (gapRun word q) < height (gapRun word g) := by
      rw [level, level] at below
      have ceiling := sees.2.2.1
      omega
    have span := Horizontal.gap_in_run_span_of_gaps order.gaps q
    exact sees.2.2.2 ⟨q, above, low, span.1.trans pass.1.le, pass.2.le.trans span.2⟩
  have rightLeft := Segment.ConnectedBelow.stays_left_of connected leftAt.le split
  exact ((seg right).nonempty checked).not_ge (rightLeft.trans_eq rightAt.symm)

/-- A ray seeing a covered gap has an opposite partner at a different
abscissa. Both partner tunnels are in the ceiling's component. -/
theorem Blocks.exists_opposite_ray_of_covered_ceiling
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} {g : Gap word} (mem : g ∈ blocks.columns i)
    (covered : GapCovered x height g) (sees : VisibleToGap x height j g) :
    ∃ k, RetainedCut (blocks.columns i) k ∧ VisibleToGap x height k g ∧
      word.get k ≠ word.get j ∧ x (markerPoint k) ≠ x (markerPoint j) := by
  have balance := ((check_iff_indexed_balance order injective).mp checked).2 g covered
  obtain ⟨pair⟩ := (indexedVisibleBalance_eq_zero_iff_pairing g).mp balance
  have existsMate : ∃ k, VisibleToGap x height k g ∧ word.get k ≠ word.get j := by
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans sees.1)
    cases color with
    | north =>
      let k := pair ⟨j, sees, read⟩
      refine ⟨k.val, k.property.1, fun eq => ?_⟩
      rw [← eq, k.property.2] at read
      cases read
    | south =>
      let k := pair.symm ⟨j, sees, read⟩
      refine ⟨k.val, k.property.1, fun eq => ?_⟩
      rw [← eq, k.property.2] at read
      cases read
  obtain ⟨k, visible, different⟩ := existsMate
  obtain ⟨left, right⟩ := blocks.ports_in_ceiling_component order visible.2.1
  have atComponent := blocks.mem_columns.mp mem
  exact ⟨k, ⟨blocks.mem_columns.mpr (atComponent.trans left),
    blocks.mem_columns.mpr (atComponent.trans right)⟩, visible, different,
    fun same => different (congrArg word.get (visible.eq_of_same_x order injective sees same))⟩

/-- Just to the right of a point of an uncovered gap, the lower gaps
separate into two sides of a cut. In doubled coordinates the cut is
strictly inside the uncovered gap at the odd coordinate `2 * x p + 1`. -/
theorem exists_lower_cut_of_not_covered
    (order : WordDrawingOrder x height) {g : Gap word} (uncovered : ¬ GapCovered x height g) :
    ∃ p : WordPoint word, x (gapLeft word g) ≤ x p ∧ x p < x (gapRight word g) ∧
      ∀ q : Gap word, height (gapRun word q) < height (gapRun word g) →
        x (gapRight word q) ≤ x p ∨ x p < x (gapLeft word q) := by
  classical
  unfold GapCovered at uncovered
  push Not at uncovered
  obtain ⟨p, lo, hi, missing⟩ := uncovered
  refine ⟨p, lo, hi, fun q low => ?_⟩
  by_contra! spans
  have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps q
  exact (spans.1.trans_le bounds.2).not_ge (missing q low (bounds.1.trans spans.2))

/-- The first ceiling at an internal ray either pairs its highest
marker with an opposite ray in the component or admits a cut with no
lower gap through it. -/
theorem Blocks.internal_ray_ceiling_alternatives
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    {j : Fin word.length} (kept : RetainedCut (blocks.columns i) j)
    (ray : (word.get j).switchWalls = true) :
    ∃ k g, x (markerPoint k) = x (markerPoint j) ∧ RetainedCut (blocks.columns i) k ∧
      VisibleToGap x height k g ∧ g ∈ blocks.columns i ∧
      ¬ SameLowerComponent order injective g (leftTunnelColumn word k) (rightTunnelColumn word k) ∧
      ((∃ l, RetainedCut (blocks.columns i) l ∧ VisibleToGap x height l g ∧
        word.get l ≠ word.get k ∧ x (markerPoint l) ≠ x (markerPoint k)) ∨
      (∃ p : WordPoint word, x (gapLeft word g) ≤ x p ∧ x p < x (gapRight word g) ∧
        ∀ q : Gap word, height (gapRun word q) < height (gapRun word g) →
          x (gapRight word q) ≤ x p ∨ x p < x (gapLeft word q))) := by
  obtain ⟨k, g, atK, visible, member, aligned⟩ :=
    blocks.exists_ceiling_of_internal_ray order injective stations checked top kept ray
  refine ⟨k, g, atK, aligned k atK, visible, member,
    (visible_ceiling_joins_lower_components order injective checked visible).2.2, ?_⟩
  by_cases covered : GapCovered x height g
  · exact Or.inl (blocks.exists_opposite_ray_of_covered_ceiling order injective checked member covered visible)
  · exact Or.inr (exists_lower_cut_of_not_covered order covered)


private abbrev heightSplitWord : List Junction :=
  [.east, .north, .south, .east, .south, .north, .north, .south, .west]

private def heightSplitX : WordPoint heightSplitWord → Nat :=
  ([1, 8, 5, 3, 2, 3, 5, 11, 13, 17, 9] : List Nat).get

private def heightSplitLevel : RunIndex heightSplitWord → Nat :=
  ([3, 1, 0, 2] : List Nat).get

private theorem heightSplitOrder : WordDrawingOrder heightSplitX heightSplitLevel := by
  constructor <;> decide

private theorem heightSplitInjective : Function.Injective heightSplitLevel := by
  unfold Function.Injective
  decide

private def heightSplitRank : Wall heightSplitWord.length → Fin (2 * (heightSplitWord.length + 1)) :=
  fun (high, g) =>
    if high then ([19, 10, 14, 18, 17, 13, 4, 6, 8, 9] : List (Fin 20)).get g
    else ([0, 1, 11, 15, 16, 12, 3, 5, 7, 2] : List (Fin 20)).get g

private def heightSplitLayout : TunnelWallOrder false heightSplitWord.get where
  wallRank := heightSplitRank
  distinct := by unfold Function.Injective; decide
  ordered := by decide
  laminar := by unfold BelowTunnel InsideTunnel; decide
  step := by
    intro j
    fin_cases j <;> unfold TunnelStep <;> dsimp [BelowTunnel, InsideTunnel] <;> decide
  links := by unfold Alternates; decide

private theorem heightSplit_separated (left right : Gap heightSplitWord) (h cut : Nat)
    (separates : ∀ q : Gap heightSplitWord, heightSplitLevel (gapRun heightSplitWord q) ≤ h →
      ¬ (heightSplitX (gapLeft heightSplitWord q) < cut ∧ cut < heightSplitX (gapRight heightSplitWord q)))
    (ends : heightSplitX (gapRight heightSplitWord left) ≤ cut ∧ cut < heightSplitX (gapRight heightSplitWord right)) :
    ¬ Segment.ConnectedBelow h (gapSegment heightSplitOrder heightSplitInjective left)
        (gapSegment heightSplitOrder heightSplitInjective right) := by
  intro connected
  have split (s : Segment (drawWord heightSplitX heightSplitLevel)) (low : s.height ≤ h) :
      ¬ (s.left < cut ∧ cut < s.right) := by
    obtain ⟨q, rfl⟩ := (gapSegment_bijective heightSplitOrder heightSplitInjective).2 s
    rw [Segment.height, gapSegment_height] at low
    exact separates q low
  exact ends.2.not_ge (connected.stays_left_of ends.1 split)

/-- A checked diagram can be realized by a stack even though keeping
every pair in different height-restricted overlap components disjoint
would make realization impossible. The pairs of gaps 1 and 7, and 2
and 9, already rule out that stronger layer constraint. -/
private theorem heightSplit_obstruction :
    let seg := gapSegment heightSplitOrder heightSplitInjective
    check (drawWord heightSplitX heightSplitLevel) = true ∧
    (∃ layout : TunnelWallOrder false heightSplitWord.get,
      RespectsTunnelNesting layout heightSplitX heightSplitLevel) ∧
    ¬ Segment.ConnectedBelow 1 (seg 1) (seg 7) ∧
    ¬ Segment.ConnectedBelow 2 (seg 2) (seg 9) ∧
    ∀ layout : TunnelWallOrder false heightSplitWord.get,
      RespectsTunnelNesting layout heightSplitX heightSplitLevel →
      let t := wallInterval layout.wallRank
      ¬ ((BelowTunnel (t 1) (t 7) ∨ BelowTunnel (t 7) (t 1)) ∧
        (BelowTunnel (t 2) (t 9) ∨ BelowTunnel (t 9) (t 2))) := by
  refine ⟨by decide, ⟨heightSplitLayout, ?_⟩,
    heightSplit_separated 1 7 1 11 (by decide) (by decide),
    heightSplit_separated 2 9 2 5 (by decide) (by decide), ?_⟩
  · unfold RespectsTunnelNesting GapOverlap InsideTunnel
    decide
  · intro layout respects t split
    have top := respects 3 0 (by decide) (by unfold GapOverlap; decide)
    have inner := respects 6 1 (by decide) (by unfold GapOverlap; decide)
    have bound := respects 6 9 (by decide) (by unfold GapOverlap; decide)
    have endInside := respects 8 9 (by decide) (by unfold GapOverlap; decide)
    have ray1 := layout.step 1
    have ray2 := layout.step 2
    have ray6 := layout.step 6
    have ray7 := layout.step 7
    change BelowTunnel (t 1) (t 2) at ray1
    change BelowTunnel (t 2) (t 3) at ray2
    change BelowTunnel (t 6) (t 7) at ray6
    change BelowTunnel (t 7) (t 8) at ray7
    have order2 : (t 2).1 < (t 2).2 := layout.ordered 2
    have order3 : (t 3).1 < (t 3).2 := layout.ordered 3
    have order6 : (t 6).1 < (t 6).2 := layout.ordered 6
    have order7 : (t 7).1 < (t 7).2 := layout.ordered 7
    have order8 : (t 8).1 < (t 8).2 := layout.ordered 8
    have move := layout.link_between_iff (j := 0) (k := 6) (by decide) (by decide) true true
    change TunnelWallOrder.BetweenWalls (t 0).2 (t 1).2 (t 6).2 ↔
      TunnelWallOrder.BetweenWalls (t 0).2 (t 1).2 (t 7).1 at move
    change InsideTunnel (t 3) (t 0) at top
    change InsideTunnel (t 6) (t 1) at inner
    change InsideTunnel (t 6) (t 9) at bound
    change InsideTunnel (t 8) (t 9) at endInside
    unfold InsideTunnel BelowTunnel TunnelWallOrder.BetweenWalls at *
    omega

/-- There is a checked diagram with a compatible stack, but none of
its compatible stacks separates all overlap components at every
height cutoff. -/
theorem exists_checked_diagram_without_separated_height_prefixes :
    ∃ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height),
      (∀ {s t}, IsStation w s → x s = x t → s = t) ∧ check (drawWord x height) = true ∧
      (∃ layout : TunnelWallOrder false w.get, RespectsTunnelNesting layout x height) ∧
      ¬ ∃ layout : TunnelWallOrder false w.get, RespectsTunnelNesting layout x height ∧
        ∀ h a b, height (gapRun w a) ≤ h → height (gapRun w b) ≤ h →
          ¬ Segment.ConnectedBelow h (gapSegment order injective a) (gapSegment order injective b) →
          BelowTunnel (wallInterval layout.wallRank a) (wallInterval layout.wallRank b) ∨
            BelowTunnel (wallInterval layout.wallRank b) (wallInterval layout.wallRank a) := by
  obtain ⟨checked, compatible, firstSplit, secondSplit, obstruction⟩ := heightSplit_obstruction
  refine ⟨heightSplitWord, heightSplitX, heightSplitLevel, heightSplitOrder, heightSplitInjective,
    ?_, checked, compatible, ?_⟩
  · intro s t
    revert s t
    unfold IsStation
    decide
  · rintro ⟨layout, respects, separates⟩
    exact obstruction layout respects
      ⟨separates 1 1 7 (by decide) (by decide) firstSplit,
        separates 2 2 9 (by decide) (by decide) secondSplit⟩

end MapFolding.ComponentAssembly
