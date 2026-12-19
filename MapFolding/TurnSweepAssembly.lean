import MapFolding.RisingOverlap
import MapFolding.TurnSweep

/-! In a turn-only component the two geometric ends have opposite folded
sides. A sweep orders its tunnels in one chain and satisfies the two
noncrossing rules by how it introduces and closes interval pairs. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayParity RayStationStack TunnelForest TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private theorem incident_of_left_eq {g : Gap word} {j : Fin word.length}
    (same : gapLeft word g = markerPoint j) : GapIncident g j := by
  cases dir : goingRight word g.val
  · have eq := congrArg Fin.val (show g.succ = markerPoint j by simpa [gapLeft, dir] using same)
    exact Or.inl (Fin.ext (Nat.succ.inj eq))
  · have eq := congrArg Fin.val (show g.castSucc = markerPoint j by simpa [gapLeft, dir] using same)
    exact Or.inr (Fin.ext eq)

private theorem neighbors_of_same_left {a b : Gap word} (ne : a ≠ b)
    (same : gapLeft word a = gapLeft word b) :
    ∃ j : Fin word.length, (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc) := by
  have endpoints := congrArg Fin.val same
  cases da : goingRight word a.val <;> cases db : goingRight word b.val
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ] at endpoints
    exact (ne (Fin.ext (Nat.succ.inj endpoints))).elim
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] at endpoints
    let j : Fin word.length := ⟨a.val, by have hb := b.isLt; omega⟩
    exact ⟨j, Or.inl ⟨rfl, Fin.ext endpoints.symm⟩⟩
  · simp only [gapLeft, da, db, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc] at endpoints
    let j : Fin word.length := ⟨b.val, by have ha := a.isLt; omega⟩
    exact ⟨j, Or.inr ⟨Fin.ext endpoints, rfl⟩⟩
  · simp only [gapLeft, da, db, ↓reduceIte, Fin.val_castSucc] at endpoints
    exact (ne (Fin.ext endpoints)).elim

private theorem marker_of_adjacent_same_left {j : Fin word.length}
    (same : gapLeft word j.castSucc = gapLeft word j.succ) :
    gapLeft word j.castSucc = markerPoint j := by
  cases travel : goingRight word j.val
  · simpa only [gapLeft, Fin.val_castSucc, travel, Bool.false_eq_true, ite_false] using
      (show j.castSucc.succ = markerPoint j from rfl)
  · have ends := congrArg Fin.val same
    cases next : goingRight word (j.val + 1) <;>
      simp only [gapLeft, Fin.val_castSucc, Fin.val_succ, travel, next,
        Bool.false_eq_true, ↓reduceIte] at ends <;> omega

private theorem height_comparison_at_births
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height)) (onlyTurns : blocks.InternalTurns i)
    {a b g : Gap word} (ha : a ∈ blocks.columns i) (hb : b ∈ blocks.columns i)
    (same : x (gapLeft word a) = x (gapLeft word b))
    (before : x (gapLeft word g) < x (gapLeft word a)) (after : x (gapLeft word a) < x (gapRight word g)) :
    (height (gapRun word g) < height (gapRun word a) ↔ height (gapRun word g) < height (gapRun word b)) := by
  by_cases eq : a = b
  · simp [eq]
  by_cases atRay : ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ x (markerPoint j) = x (gapLeft word a)
  · obtain ⟨j, rayJ, xJ⟩ := atRay
    have notStation : ¬ IsStation word (gapLeft word a) := fun station =>
      markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans rayJ) (stations station xJ.symm ▸ station)
    obtain ⟨k, point, ray⟩ := exists_ray_of_not_station notStation
    have incident := incident_of_left_eq point.symm
    have crosses : blocks.index k.castSucc ≠ blocks.index k.succ := by
      intro sameBlock
      have both : RetainedCut (blocks.columns i) k := by
        rcases incident with rfl | rfl
        · exact ⟨ha, blocks.mem_columns.mpr ((blocks.mem_columns.mp ha).trans sameBlock)⟩
        · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp ha).trans sameBlock.symm), ha⟩
      exact Bool.noConfusion ((onlyTurns k both).symm.trans ray)
    obtain ⟨_, separator, _⟩ := blocks.atBoundary k crosses
    rw [← point] at before after
    exact ((separator.separated g).elim after.not_ge before.not_ge).elim
  · have noRay (j : Fin word.length) (atJ : x (markerPoint j) = x (gapLeft word a)) :
        (word.get j).switchWalls = false :=
      Bool.eq_false_iff.mpr fun r => atRay ⟨j, r, atJ⟩
    have station := station_of_no_ray_at noRay rfl
    have samePoint := stations station same
    obtain ⟨j, adjacent⟩ := neighbors_of_same_left eq samePoint
    have atTurn : x (markerPoint j) = x (gapLeft word a) := by
      rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact congrArg x (marker_of_adjacent_same_left samePoint).symm
      · exact congrArg x ((marker_of_adjacent_same_left samePoint.symm).symm.trans samePoint.symm)
    have through : InGap x (markerPoint j) g := ⟨atTurn.symm ▸ before, atTurn.symm ▸ after⟩
    rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases height_outside_turn_of_through order injective stations clear (onlyTurns j ⟨ha, hb⟩) through with
        ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega
    · rcases height_outside_turn_of_through order injective stations clear (onlyTurns j ⟨hb, ha⟩) through with
        ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

private theorem ray_port_on_right (order : WordDrawingOrder x height) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {p : Gap word} (port : GapIncident p j)
    (here : gapLeft word p = markerPoint j) : p = rightTunnelColumn word j := by
  obtain ⟨leftEnd, _⟩ := adjacent_ray_gaps j ray
  have leftOrRight : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  refine leftOrRight.resolve_left ?_
  intro same
  have wide := order.gaps p
  rw [here, same, leftEnd] at wide
  exact Nat.lt_irrefl _ wide

private theorem ray_port_on_left (order : WordDrawingOrder x height) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {p : Gap word} (port : GapIncident p j)
    (here : gapRight word p = markerPoint j) : p = leftTunnelColumn word j := by
  obtain ⟨_, rightEnd⟩ := adjacent_ray_gaps j ray
  have leftOrRight : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using port
  refine leftOrRight.resolve_right ?_
  intro same
  have wide := order.gaps p
  rw [here, same, rightEnd] at wide
  exact Nat.lt_irrefl _ wide

/-- A turn-only component admits a containment forest. The horizontal
sweep orders all of its gaps in one chain, preserving local turns and
exposure at every joining ray. -/
theorem Blocks.exists_turn_forest_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  let left (g : Gap word) := x (gapLeft word g)
  let right (g : Gap word) := x (gapRight word g)
  let level (g : Gap word) := height (gapRun word g)
  let closing (p q : Gap word) :=
    ∃ k, RetainedCut (blocks.columns i) k ∧ p = turnInner word.get k ∧ q = turnOuter word.get k ∧
      gapRight word p = markerPoint k ∧ gapRight word q = markerPoint k
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (geometryValid_of_check checked).1
  have closingEnd (p q) (pair : closing p q) : right p = right q := by
    obtain ⟨k, _, _, _, atP, atQ⟩ := pair
    exact congrArg x (atP.trans atQ.symm)
  have closingClear (p q) (pair : closing p q) (a : Gap word) (_ : a ∈ blocks.columns i)
      (lo : left a < right p) (hi : right p < right a) : TurnSweep.Outside level p q a := by
    obtain ⟨k, hk, pEq, qEq, atP, _⟩ := pair
    have atK : right p = x (markerPoint k) := congrArg x atP
    have through : InGap x (markerPoint k) a := ⟨atK ▸ lo, atK ▸ hi⟩
    have apart := height_outside_turn_of_through order injective stations clear (onlyTurns k hk) through
    subst p
    subst q
    unfold TurnSweep.Outside level
    rcases turnInner_mem word.get k with u | u <;> rcases turnOuter_mem word.get k with v | v
    all_goals rw [u, v]
    all_goals rcases apart with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  obtain ⟨rank, rankInj, rankOverlap, leftLinks, rightLinks⟩ :=
    TurnSweep.exists_rank (blocks.columns i) left right level closing (fun a _ => order.gaps a)
      (fun a _ b _ ne overlap eq => DiagramCut.gap_run_ne_of_overlap order.gaps ne overlap (injective eq))
      (fun _ ha _ hb eq _ _ before after =>
        height_comparison_at_births blocks order injective stations clear onlyTurns ha hb eq before after)
      closingEnd closingClear
  have turnStep {k : Fin word.length} (hk : RetainedCut (blocks.columns i) k) :
      rank (turnInner word.get k) < rank (turnOuter word.get k) := by
    have turn := onlyTurns k hk
    have overlap := incident_gaps_overlap_of_turn order turn
    have inside : GapOverlap x (turnInner word.get k) (turnOuter word.get k) := by
      by_cases east : word[k.val] = .east
      · simpa [turnInner, turnOuter, east] using overlap.symm
      · simpa [turnInner, turnOuter, east] using overlap
    exact rankOverlap _ _ (blocks.turn_end_mem hk (Or.inl rfl)) (blocks.turn_end_mem hk (Or.inr rfl))
      inside (turn_height order turn)
  have mkClosing {k : Fin word.length} (hk : RetainedCut (blocks.columns i) k)
      (endK : gapRight word (turnOuter word.get k) = markerPoint k) :
      closing (turnInner word.get k) (turnOuter word.get k) :=
    ⟨k, hk, rfl, rfl, inner_end_of_outer_right order (onlyTurns k hk) endK, endK⟩
  obtain ⟨v, phase⟩ := blocks.exists_right_end_parity onlyTurns order injective stations checked
  let forest : TunnelForest (Gap word) := {
    inside := fun a b => a ∈ blocks.columns i ∧ b ∈ blocks.columns i ∧ rank a < rank b
    irrefl := fun _ h => (Nat.lt_irrefl _ h.2.2)
    trans := fun ab bc => ⟨ab.1, bc.2.1, ab.2.2.trans bc.2.2⟩
    chain := by
      intro a b c ab ac
      rcases lt_trichotomy (rank b) (rank c) with lt | eq | gt
      · exact Or.inr (Or.inl ⟨ab.2.1, ac.2.1, lt⟩)
      · exact Or.inl (rankInj _ _ ab.2.1 ac.2.1 eq)
      · exact Or.inr (Or.inr ⟨ac.2.1, ab.2.1, gt⟩)
  }
  refine ⟨forest, ⟨fun ha hb overlap low => ⟨ha, hb, rankOverlap _ _ ha hb overlap low⟩,
      fun hk => ⟨blocks.turn_end_mem hk (Or.inl rfl), blocks.turn_end_mem hk (Or.inr rfl), turnStep hk⟩, ?_, ?_⟩⟩
  · intro j k hj hk ne sameSide outside middle
    have turnJ := onlyTurns j hj
    have turnK := onlyTurns k hk
    have ji := blocks.turn_end_mem hj (Or.inl rfl)
    have jo := blocks.turn_end_mem hj (Or.inr rfl)
    have ki := blocks.turn_end_mem hk (Or.inl rfl)
    have ko := blocks.turn_end_mem hk (Or.inr rfl)
    refine ⟨ji, ki, ?_⟩
    by_contra! wrong
    have distinct : turnInner word.get j ≠ turnInner word.get k :=
      separate_turn_columns ne sameSide (Or.inl rfl) (Or.inl rfl)
    have lower : rank (turnInner word.get k) < rank (turnInner word.get j) :=
      lt_of_le_of_ne wrong (fun e => distinct (rankInj _ _ ki ji e).symm)
    have mid : rank (turnInner word.get j) < rank (turnOuter word.get k) := middle.2.2
    have outer : rank (turnOuter word.get k) < rank (turnOuter word.get j) := outside.2.2
    have ends := blocks.same_end_of_same_folded_side phase jo ko
      (turnOuter_mem word.get j) (turnOuter_mem word.get k) sameSide
    have diffX : x (markerPoint j) ≠ x (markerPoint k) := fun eq =>
      ne (markerPoint_injective (stations (station_of_turn turnJ) eq))
    rcases ends with ⟨jEnd, kEnd⟩ | ⟨jEnd, kEnd⟩ <;>
      rcases lt_or_gt_of_ne diffX with lt | gt
    · have pairK : left (turnInner word.get k) = left (turnOuter word.get k) :=
        congrArg x ((inner_end_of_outer_left order turnK kEnd).trans kEnd.symm)
      have earlier : left (turnInner word.get j) < left (turnInner word.get k) := by
        dsimp [left]
        rwa [inner_end_of_outer_left order turnJ jEnd, inner_end_of_outer_left order turnK kEnd]
      have free := leftLinks _ _ _ ki ko ji pairK earlier
      unfold TurnSweep.Outside at free
      omega
    · have pairJ : left (turnInner word.get j) = left (turnOuter word.get j) :=
        congrArg x ((inner_end_of_outer_left order turnJ jEnd).trans jEnd.symm)
      have earlier : left (turnOuter word.get k) < left (turnInner word.get j) := by
        dsimp [left]
        rwa [kEnd, inner_end_of_outer_left order turnJ jEnd]
      have free := leftLinks _ _ _ ji jo ko pairJ earlier
      unfold TurnSweep.Outside at free
      omega
    · have later : right (turnInner word.get j) < right (turnOuter word.get k) := by
        dsimp [right]
        rwa [inner_end_of_outer_right order turnJ jEnd, kEnd]
      have free := rightLinks _ _ _ ji jo ko (mkClosing hj jEnd) later
      unfold TurnSweep.Outside at free
      omega
    · have later : right (turnInner word.get k) < right (turnInner word.get j) := by
        dsimp [right]
        rwa [inner_end_of_outer_right order turnK kEnd, inner_end_of_outer_right order turnJ jEnd]
      have free := rightLinks _ _ _ ki ko ji (mkClosing hk kEnd) later
      unfold TurnSweep.Outside at free
      omega
  · intro k p hk hp faces inside
    obtain ⟨j, crosses, port, side⟩ := faces
    obtain ⟨ray, _, jBlock, leftIndex, rightIndex, _⟩ := blocks.atBoundary j crosses
    have turn := onlyTurns k hk
    have belongs : j ≠ k := fun eq => crosses (eq ▸ (blocks.mem_columns.mp hk.1).symm.trans (blocks.mem_columns.mp hk.2))
    have xi := blocks.turn_end_mem hk (Or.inl rfl)
    have xo := blocks.turn_end_mem hk (Or.inr rfl)
    have distinct : p ≠ turnInner word.get k := by
      obtain ⟨a, b, c, d⟩ := separated_cuts belongs side
      rcases port with rfl | rfl <;> rcases (turnInner_mem word.get k) with h | h <;> rw [h]
      · exact a
      · exact b
      · exact c
      · exact d
    refine ⟨hp, xi, ?_⟩
    by_contra! wrong
    have above := lt_of_le_of_ne wrong (fun eq => distinct (rankInj _ _ xi hp eq).symm)
    have below : rank p < rank (turnOuter word.get k) := inside.2.2
    have ends := blocks.same_end_of_same_folded_side phase hp xo port (turnOuter_mem word.get k) side
    have different := abscissa_ray_ne_turn stations ray turn
    obtain ⟨atLeft, atRight⟩ := adjacent_ray_gaps j ray
    rcases ends with ⟨pEnd, kEnd⟩ | ⟨pEnd, kEnd⟩
    · have pRight := ray_port_on_right order ray port pEnd
      have aligned : blocks.index (turnOuter word.get k) = blocks.index (rightTunnelColumn word j) :=
        (blocks.mem_columns.mp xo).symm.trans (pRight ▸ blocks.mem_columns.mp hp)
      have index : blocks.index (leftTunnelColumn word j) < blocks.index (turnOuter word.get k) := by
        rw [aligned, leftIndex, rightIndex]
        exact Nat.lt_succ_self _
      have before := blocks.geometricOrder index
      rw [atLeft, kEnd] at before
      have earlier : left p < left (turnInner word.get k) := by
        dsimp [left]
        rw [pEnd, inner_end_of_outer_left order turn kEnd]
        exact lt_of_le_of_ne before different
      have pairK : left (turnInner word.get k) = left (turnOuter word.get k) :=
        congrArg x ((inner_end_of_outer_left order turn kEnd).trans kEnd.symm)
      have free := leftLinks _ _ _ xi xo hp pairK earlier
      unfold TurnSweep.Outside at free
      omega
    · have pLeft := ray_port_on_left order ray port pEnd
      have aligned : blocks.index (turnOuter word.get k) = blocks.index (leftTunnelColumn word j) :=
        (blocks.mem_columns.mp xo).symm.trans (pLeft ▸ blocks.mem_columns.mp hp)
      have index : blocks.index (turnOuter word.get k) < blocks.index (rightTunnelColumn word j) := by
        rw [aligned, leftIndex, rightIndex]
        exact Nat.lt_succ_self _
      have after := blocks.geometricOrder index
      rw [kEnd, atRight] at after
      have later : right (turnInner word.get k) < right p := by
        dsimp [right]
        rw [pEnd, inner_end_of_outer_right order turn kEnd]
        exact lt_of_le_of_ne after different.symm
      have free := rightLinks _ _ _ xi xo hp (mkClosing hk kEnd) later
      unfold TurnSweep.Outside at free
      omega

/-- A turn-only overlap component has a local wall order of arbitrary size. -/
theorem Blocks.exists_local_wall_order_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    Nonempty (blocks.LocalWallOrder height i) :=
  (blocks.exists_local_wall_order_iff_turn_forest onlyTurns).mpr
    (blocks.exists_turn_forest_of_internal_turns order injective stations checked onlyTurns)

/-- A turn-only component can use the terminal-ray-order case of assembly. -/
theorem Blocks.hasLocalOrderWithTerminalRays_of_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    blocks.HasLocalOrderWithTerminalRays height i :=
  ⟨blocks.exists_local_wall_order_of_internal_turns order injective stations checked onlyTurns,
    fun c kept ray => Bool.noConfusion ((onlyTurns c kept).symm.trans ray)⟩

/-- Assemble a stack when each component is small, has at most one
nonoverlapping pair, has a local order with terminal internal rays,
or has only turns at its internal junctions. -/
theorem Blocks.exists_layout_of_internal_turn_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ ¬ blocks.HasTwoDisjointPairs i ∨
      blocks.HasLocalOrderWithTerminalRays height i ∨ blocks.InternalTurns i) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_terminal_ray_order
    order injective stations checked top
  intro i
  rcases coverage i with small | few | givenOrder | turns
  · exact Or.inl small
  · exact Or.inr ((blocks.commonSection_or_oneDisjointPair_of_not_two order.gaps few).imp_right Or.inl)
  · exact Or.inr (Or.inr (Or.inr givenOrder))
  · exact Or.inr (Or.inr (Or.inr
      (blocks.hasLocalOrderWithTerminalRays_of_internal_turns order injective stations checked turns)))

end MapFolding.ComponentAssembly
