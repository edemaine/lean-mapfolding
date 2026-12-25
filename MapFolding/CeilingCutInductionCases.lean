import MapFolding.CeilingCutInductionAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- The geometric hypotheses for the shorter-word induction at an
uncovered ceiling. -/
structure Blocks.AlignedNonterminalCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)

/-- A nonterminal uncovered ceiling with compatible half ports. -/
structure Blocks.NonterminalCeilingWithSeparatedPorts {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  shareSide : cut.SameSideExteriorTurns blocks i
  lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ ceiling ∧ leftTunnelColumn word k ≠ ceiling

/-- A nonterminal uncovered ceiling at an exterior interface has
compatible half ports when the two exterior interfaces are on
opposite folded sides. The other interface can be unaligned. -/
def Blocks.nonterminalCeiling_of_exterior_port
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    {c : Fin word.length} (exterior : blocks.index c.castSucc ≠ blocks.index c.succ)
    (port : g = rightTunnelColumn word c ∨ g = leftTunnelColumn word c)
    (opposite : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2) : blocks.NonterminalCeilingWithSeparatedPorts height i :=
  ⟨g, cut, gm, highest, nonterminal,
    cut.sameSideExteriorTurns_of_exterior_ceiling order injective stations checked gm exterior port,
    fun jCross kCross enters exits same => (opposite jCross kCross enters exits same).elim⟩

/-- A set with no retained cuts admits a wall order realizing strict
containment in the drawing. -/
theorem exists_wall_order_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (first : Bool) (columns : Finset (Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut columns j) :
    ∃ walls : PartialWallOrder first word.get columns,
      ∀ {p q}, p ≠ q → (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q) := by
  obtain ⟨wall, distinct, ordered, nesting, separated, _⟩ :=
    Segment.exists_ordered_component_walls checked (RayStationStack.rayDirection first x)
  let seg := gapSegment order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  have nested {p q : Gap word} (ne : p ≠ q) (inside : (seg p).Within (seg q)) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) :=
    nesting inside (fun eq => ne ((gapSegment_injective order injective) eq))
  let walls : PartialWallOrder first word.get columns := ⟨coord, by
    rintro ⟨a, p⟩ _ ⟨b, q⟩ _ equal
    obtain ⟨side, columns⟩ := Prod.mk.inj (distinct equal)
    exact Prod.ext side (gapSegment_injective order injective columns), fun p _ => ordered (seg p), by
    intro p q _ _ ne
    by_cases forward : (seg p).Within (seg q)
    · exact Or.inr (Or.inr (Or.inl (nested ne forward)))
    · by_cases backward : (seg q).Within (seg p)
      · exact Or.inr (Or.inr (Or.inr (nested ne.symm backward)))
      · exact (separated forward backward).imp id (fun h => Or.inl h),
    fun j kept => (cutFree j kept).elim, fun j _ kept => (cutFree j kept).elim⟩
  exact ⟨walls, nested⟩

/-- If a component retains no junctions, the geometric containment
forest already supplies all required comparisons and exposed walls. -/
theorem Blocks.hasCheckedComponentOrder_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut (blocks.columns i) j) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨walls, nested⟩ := exists_wall_order_of_no_retained_cuts first (blocks.columns i)
    order injective checked cutFree
  let seg := gapSegment order injective
  let result : blocks.LocalWallOrder height i := ⟨walls, by
    intro p q _ _ overlap low
    have ne : p ≠ q := fun eq => low.ne (congrArg (height ∘ gapRun word) eq)
    have levels : (seg p).height ≤ (seg q).height := by
      simpa only [seg, Segment.height, gapSegment_height] using low.le
    exact nested ne (Within.of_overlap levels overlap), by
    intro _ _ _ _ _ _ j kept
    exact (cutFree j kept).elim⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have same := (top p q).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp qm))
    have root := maximal _ (within_topComponent checked (seg q))
    have inside := within_topComponent checked (seg p)
    change (seg p).Within (topComponent checked (seg p)).val at inside
    rw [same, ← root] at inside
    exact nested ne inside
  intro j k same jCross kCross enters exits
  obtain ⟨t, _, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side order injective
    stations checked jCross kCross (enters.trans exits.symm) same
  exact (cutFree t
    ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
      blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩).elim

/-- In a turn-only component the sweep can put the geometric
maximum outside all other tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (onlyTurns : blocks.InternalTurns i) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases nonempty : (blocks.columns i).Nonempty
  swap
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
      (fun j kept => nonempty ⟨j.castSucc, kept.1⟩)
  obtain ⟨start, startMem⟩ := nonempty
  let seg := gapSegment order injective
  let root := topComponent checked (seg start)
  obtain ⟨g, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have sameRoot : topComponent checked (seg g) = root :=
    topComponent_eq_of_within checked (atRoot.symm ▸ Within.refl root.val)
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp startMem).trans ((top g start).mpr sameRoot).symm)
  have inside {p} (pm : p ∈ blocks.columns i) : (seg p).Within (seg g) := by
    rw [show seg g = root.val from atRoot, ← sameRoot, ← (top p g).mp
      ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))]
    exact within_topComponent checked (seg p)
  have highest (p) (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have own := inside pm
    have lt := lt_of_le_of_ne own.height_le
      (fun eq => ne (gapSegment_injective order injective (own.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using lt
  obtain ⟨forest, contains, outer⟩ := blocks.exists_turn_forest_of_internal_turns_with_maximum
    order injective stations checked onlyTurns (some g)
    (fun selected p pm ne => by cases Option.some.inj selected; exact highest p pm ne)
  have notRetained (j : Fin word.length) (crosses : blocks.index j.castSucc ≠ blocks.index j.succ)
      (kept : RetainedCut (blocks.columns i) j) : False :=
    crosses ((blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
  obtain ⟨walls, overlap, exposed, nested⟩ :=
    ComponentAssembly.TurnContainments.exists_wall_order_preserving_forest
      (first := first) contains onlyTurns notRetained
  let result : blocks.LocalWallOrder height i := ⟨walls, overlap,
    fun {j} crosses {p} port mem => exposed j crosses (p := p) port mem⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have eq := gapSegment_injective order injective (maximal _ (inside qm))
    subst q
    exact nested (outer rfl gm pm ne)
  · intro j k side jCross kCross enters exits
    obtain ⟨c, ray, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side
      order injective stations checked jCross kCross (enters.trans exits.symm) side
    have kept : RetainedCut (blocks.columns i) c :=
      ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
        blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩
    exact Bool.noConfusion ((onlyTurns c kept).symm.trans ray)

/-- When every nonmaximal gap is on one run, each of those gaps
overlaps the maximum, so the local comparison already gives enclosure. -/
theorem Blocks.hasCheckedComponentOrder_of_single_lower_run
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) =
        topComponent checked (gapSegment order injective b))
    (shape : blocks.HasCeilingOverSingleLowerRun height i) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, gm, lower, low, sameRun⟩ := shape
  obtain ⟨start, n, ⟨chain⟩⟩ := blocks.exists_run_ceiling
    order injective checked top gm lower low sameRun
  obtain ⟨⟨result⟩, opposite⟩ := blocks.hasLocalOrderWithOppositeInterfaces_of_single_lower_run
    order injective stations checked top
    (show blocks.HasCeilingOverSingleLowerRun height i from ⟨g, gm, lower, @low, @sameRun⟩)
  apply blocks.hasCheckedComponentOrder_of_outermost top gm low result _ opposite
  intro p pm ne
  have onRun : p ∈ rayRunColumns word start n :=
    (Finset.mem_insert.mp (chain.columns ▸ pm)).resolve_left ne
  exact result.contains pm gm (chain.overlap onRun) (low pm ne)

/-- A checked drawing with at most two runs has an order for every
component, including enclosure of the maximal gap and exterior exposure. -/
theorem checkedComponentOrders_of_at_most_one_turn {word : List Junction}
    (few : runNumber word word.length ≤ 1) : CheckedComponentOrders word := by
  intro first x height order injective stations checked blocks top i
  by_cases free : ∀ j : Fin word.length, ¬ RetainedCut (blocks.columns i) j
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top free
  push Not at free
  obtain ⟨j, pMem, qMem⟩ := free
  let seg := gapSegment order injective
  let roof := topComponent checked (seg j.castSucc)
  obtain ⟨g, roofEq⟩ := (gapSegment_bijective order injective).2 roof.val
  change seg g = roof.val at roofEq
  have maximum : (seg g).IsTop := roofEq ▸ roof.property
  have gTop : topComponent checked (seg g) = roof := by
    apply Subtype.ext
    exact (maximum _ (within_topComponent checked (seg g))).symm.trans roofEq
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp pMem).trans ((top _ _).mpr gTop).symm)
  have lower : ∃ p ∈ blocks.columns i, p ≠ g := by
    by_cases eq : j.castSucc = g
    · exact ⟨j.succ, qMem, fun same => Fin.castSucc_lt_succ.ne (eq.trans same.symm)⟩
    · exact ⟨j.castSucc, pMem, eq⟩
  have low {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    have inside : (seg p).Within (seg g) := by
      have h := within_topComponent checked (seg p)
      rw [same, gTop, ← roofEq] at h
      exact h
    have less := lt_of_le_of_ne inside.height_le
      (fun eq => ne (gapSegment_injective order injective (inside.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using less
  refine blocks.hasCheckedComponentOrder_of_single_lower_run order injective stations checked top
    ⟨g, gm, lower, @low, ?_⟩
  intro p q pm pn qm qn
  have pg := (low pm pn).ne
  have qg := (low qm qn).ne
  apply Fin.ext
  have pBound := (gapRun word p).isLt
  have qBound := (gapRun word q).isLt
  have gBound := (gapRun word g).isLt
  have valNe (p : Gap word) (ne : height (gapRun word p) ≠ height (gapRun word g)) :
      (gapRun word p).val ≠ (gapRun word g).val :=
    fun eq => ne (congrArg height (Fin.ext eq))
  have pNe := valNe p pg
  have qNe := valNe q qg
  change (gapRun word p).val < runNumber word word.length + 1 at pBound
  change (gapRun word q).val < runNumber word word.length + 1 at qBound
  change (gapRun word g).val < runNumber word word.length + 1 at gBound
  exact (by omega : (gapRun word p).val = (gapRun word q).val)

/-- A spanning covered-ceiling certificate supplies the local
order and puts the highest gap outside all its lower tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.SpanningCoveredCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, ceiling⟩ := blocks.exists_local_order_with_covered_ceiling_outermost shape.chain
    stations checked shape.covered shape.columns shape.opposite shape.children shape.turns shape.exterior_spans_of_incident
  have gm : shape.ceiling ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p} (pm : p ∈ blocks.columns i) (ne : p ≠ shape.ceiling) :
      height (gapRun word p) < height (gapRun word shape.ceiling) := by
    have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne
    have h := ((shape.chain.mem_lowerColumns_iff_within checked).mp lower).1
    simpa only [Segment.height, gapSegment_height] using h
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => ceiling p ((Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne))
    (blocks.opposite_interfaces_of_covered_ceiling_chain shape.chain stations checked shape.covered
      shape.columns shape.opposite shape.exterior)

/-- An aligned covered ceiling supplies its local order, including the
exposure of exterior ports and enclosure by the highest gap. -/
theorem Blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.AlignedCoveredCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result,ceiling,opposite⟩ := blocks.exists_local_order_of_aligned_covered_ceiling shape.chain
    stations checked shape.covered shape.columns shape.opposite shape.children shape.turns
    shape.leftAligned shape.rightAligned shape.leftWitness shape.rightWitness
  have gm : shape.ceiling ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p} (pm : p ∈ blocks.columns i) (ne : p ≠ shape.ceiling) :
      height (gapRun word p) < height (gapRun word shape.ceiling) := by
    have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne
    have h := ((shape.chain.mem_lowerColumns_iff_within checked).mp lower).1
    simpa only [Segment.height, gapSegment_height] using h
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => ceiling p ((Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne)) opposite

/-- An uncovered ceiling can enclose its component when both open
chains supply orders for their children and exposed end ports. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.UncoveredChainCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.cut.exists_local_wall_order_with_outermost_ceiling_of_chains
    checked stations top shape.ceilingMem shape.highest shape.contacts shape.phase shape.chain shape.alternates
    shape.children shape.ends (shape.cut.portsCompatible_of_aligned_interfaces order injective stations checked
      shape.highest shape.leftInterface shape.rightInterface)
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

/-- The cut-free construction also covers a terminal maximum and
permits one of the two sides to be empty. -/
theorem Blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CutFreeUncoveredCeiling i order injective) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.exists_local_order_with_outermost_ceiling stations checked top
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

end MapFolding.ComponentAssembly
