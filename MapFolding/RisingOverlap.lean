import MapFolding.ThreeGapComponents

/-! Rising chains of overlaps give a containment relation satisfying the
turn and exposure rules. Clearance of a turn prevents such a chain from
crossing the connector while it stays between the incident heights. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting RayStationStack TunnelForest TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- Overlap oriented from the lower gap to the higher gap. -/
def RisingOverlap (x : WordPoint word → Nat) (height : RunIndex word → Nat) (a b : Gap word) : Prop :=
  GapOverlap x a b ∧ height (gapRun word a) < height (gapRun word b)

/-- Reachability by a nonempty chain of rising overlaps. -/
abbrev Rising (x : WordPoint word → Nat) (height : RunIndex word → Nat) :=
  Relation.TransGen (RisingOverlap x height)

namespace Rising

theorem height_lt {a b : Gap word} (path : Rising x height a b) :
    height (gapRun word a) < height (gapRun word b) := by
  induction path with
  | single h => exact h.2
  | tail _ edge ih => exact ih.trans edge.2

/-- A rising path stays within the sublevel at its upper endpoint. -/
theorem within (order : WordDrawingOrder x height) (injective : Function.Injective height)
    {a b : Gap word} (path : Rising x height a b) :
    (gapSegment order injective a).Within (gapSegment order injective b) := by
  have step {i j : Gap word} (edge : RisingOverlap x height i j) :
      (gapSegment order injective i).Within (gapSegment order injective j) :=
    Segment.Within.of_overlap (by simpa only [Segment.height, gapSegment_height] using edge.2.le) edge.1
  induction path with
  | single edge => exact step edge
  | tail _ edge ih => exact ih.trans (step edge)

/-- If the retained gaps contain every rising predecessor of a
retained gap, the wall containment comparisons extend along rising paths. -/
theorem inside_of_closed {a b : Gap word} (path : Rising x height a b)
    {retained : Gap word → Prop} {interval : Gap word → Nat × Nat}
    (closed : ∀ {p q}, RisingOverlap x height p q → retained q → retained p)
    (nested : ∀ {p q}, retained p → retained q → RisingOverlap x height p q →
      InsideTunnel (interval p) (interval q))
    (mem : retained b) : InsideTunnel (interval a) (interval b) := by
  induction path with
  | single edge => exact nested (closed edge mem) mem edge
  | tail _ edge ih =>
    have atMiddle := closed edge mem
    have inside := ih atMiddle
    have encloses := nested atMiddle mem edge
    exact ⟨encloses.1.trans inside.1, inside.2.trans encloses.2⟩

private theorem crossing_left {a b : Gap word} (path : Rising x height a b) {cut : Nat}
    (startSide : x (gapLeft word a) < cut) (finishSide : cut ≤ x (gapLeft word b)) :
    ∃ p, (p = a ∨ Rising x height a p) ∧ Rising x height p b ∧
      x (gapLeft word p) < cut ∧ cut < x (gapRight word p) := by
  induction path with
  | single edge =>
    exact ⟨_, Or.inl rfl, .single edge, startSide, finishSide.trans_lt edge.1.2⟩
  | @tail m b walk edge ih =>
    by_cases mid : cut ≤ x (gapLeft word m)
    · obtain ⟨p, reaches, rest, lo, hi⟩ := ih mid
      exact ⟨p, reaches, .tail rest edge, lo, hi⟩
    · exact ⟨m, Or.inr walk, .single edge, Nat.lt_of_not_ge mid, finishSide.trans_lt edge.1.2⟩

private theorem crossing_right {a b : Gap word} (path : Rising x height a b) {cut : Nat}
    (startSide : cut < x (gapRight word a)) (finishSide : x (gapRight word b) ≤ cut) :
    ∃ p, (p = a ∨ Rising x height a p) ∧ Rising x height p b ∧
      x (gapLeft word p) < cut ∧ cut < x (gapRight word p) := by
  induction path with
  | single edge =>
    exact ⟨_, Or.inl rfl, .single edge, edge.1.1.trans_le finishSide, startSide⟩
  | @tail m b walk edge ih =>
    by_cases mid : x (gapRight word m) ≤ cut
    · obtain ⟨p, reaches, rest, lo, hi⟩ := ih mid
      exact ⟨p, reaches, .tail rest edge, lo, hi⟩
    · exact ⟨m, Or.inr walk, .single edge, edge.1.1.trans_le finishSide, Nat.lt_of_not_ge mid⟩

end Rising

/-- The inside gap of a turn is below its outside gap. -/
theorem turn_height (order : WordDrawingOrder x height)
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) :
    height (gapRun word (turnInner word.get k)) < height (gapRun word (turnOuter word.get k)) := by
  cases read : word[k.val] with
  | east => simpa [turnInner, turnOuter, read] using order.east k read
  | west => simpa [turnInner, turnOuter, read] using order.west k read
  | north => simp [read, Junction.switchWalls] at turn
  | south => simp [read, Junction.switchWalls] at turn

/-- Both gaps incident to a turn use the same geometric end at its station. -/
theorem turn_ends {k : Fin word.length} (turn : (word.get k).switchWalls = false) :
    (gapLeft word (turnInner word.get k) = markerPoint k ∧
      gapLeft word (turnOuter word.get k) = markerPoint k) ∨
    (gapRight word (turnInner word.get k) = markerPoint k ∧
      gapRight word (turnOuter word.get k) = markerPoint k) := by
  have swapped := travel_reverses_at_turn turn
  have atEnd : k.castSucc.succ = markerPoint k := rfl
  have atStart : k.succ.castSucc = markerPoint k := rfl
  have ends :
      (gapLeft word k.castSucc = markerPoint k ∧ gapLeft word k.succ = markerPoint k) ∨
      (gapRight word k.castSucc = markerPoint k ∧ gapRight word k.succ = markerPoint k) := by
    cases direction : goingRight word k.val
    · have next : goingRight word (k.val + 1) = true := by simpa [direction] using swapped
      exact Or.inl ⟨by simp [gapLeft, direction, atEnd], by simp [gapLeft, next, atStart]⟩
    · have next : goingRight word (k.val + 1) = false := by simpa [direction] using swapped
      exact Or.inr ⟨by simp [gapRight, direction, atEnd], by simp [gapRight, next, atStart]⟩
  by_cases east : word[k.val] = .east
  · simpa [turnInner, turnOuter, east, and_comm] using ends
  · simpa [turnInner, turnOuter, east] using ends

private theorem gap_below_turn (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (clear : ConnectorsClear (drawWord x height))
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) {p : Gap word}
    (through : InGap x (markerPoint k) p)
    (lower : height (gapRun word p) < height (gapRun word (turnOuter word.get k))) :
    height (gapRun word p) < height (gapRun word (turnInner word.get k)) := by
  have outside := height_outside_turn_of_through order injective stations clear turn through
  rcases turnOuter_mem word.get k with h | h <;>
    rw [h] at lower <;>
    rcases turnInner_mem word.get k with e | e <;> rw [e] <;> omega

private theorem below_inner_of_rising_from_outside
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (clear : ConnectorsClear (drawWord x height))
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) {p : Gap word}
    (path : Rising x height p (turnOuter word.get k))
    (outside :
      (x (gapLeft word p) < x (markerPoint k) ∧ gapLeft word (turnOuter word.get k) = markerPoint k) ∨
      (x (markerPoint k) < x (gapRight word p) ∧ gapRight word (turnOuter word.get k) = markerPoint k)) :
    ∃ q, (q = p ∨ Rising x height p q) ∧ InGap x (markerPoint k) q ∧
      height (gapRun word q) < height (gapRun word (turnInner word.get k)) := by
  have across : ∃ q, (q = p ∨ Rising x height p q) ∧ Rising x height q (turnOuter word.get k) ∧
      InGap x (markerPoint k) q := by
    rcases outside with ⟨before, atEnd⟩ | ⟨before, atEnd⟩
    · exact path.crossing_left before (atEnd ▸ le_rfl)
    · exact path.crossing_right before (atEnd ▸ le_rfl)
  obtain ⟨q, fromP, toOuter, through⟩ := across
  exact ⟨q, fromP, through, gap_below_turn order injective stations clear turn through toOuter.height_lt⟩

/-- A rising path starting outside a turn and reaching its outer gap
also reaches its inner gap. The path crosses the connector's column
strictly below its lower endpoint. -/
theorem rising_to_inner_of_outside
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (clear : ConnectorsClear (drawWord x height))
    {k : Fin word.length} (turn : (word.get k).switchWalls = false) {p : Gap word}
    (path : Rising x height p (turnOuter word.get k))
    (outside :
      (x (gapLeft word p) < x (markerPoint k) ∧ gapLeft word (turnOuter word.get k) = markerPoint k) ∨
      (x (markerPoint k) < x (gapRight word p) ∧ gapRight word (turnOuter word.get k) = markerPoint k)) :
    Rising x height p (turnInner word.get k) := by
  obtain ⟨q, fromP, through, lower⟩ := below_inner_of_rising_from_outside order injective stations clear turn path outside
  have overlap : GapOverlap x q (turnInner word.get k) := by
    have width := order.gaps (turnInner word.get k)
    unfold GapOverlap
    rcases turn_ends turn with endpoints | endpoints
    · rw [endpoints.1] at width ⊢
      exact ⟨through.1.trans width, through.2⟩
    · rw [endpoints.1] at width ⊢
      exact ⟨through.1, width.trans through.2⟩
  rcases fromP with rfl | walk
  · exact .single ⟨overlap, lower⟩
  · exact .tail walk ⟨overlap, lower⟩

/-- Both turn gaps have the same left end when the outer gap starts at the station. -/
theorem inner_end_of_outer_left (order : WordDrawingOrder x height)
    {k : Fin word.length} (turn : (word.get k).switchWalls = false)
    (left : gapLeft word (turnOuter word.get k) = markerPoint k) :
    gapLeft word (turnInner word.get k) = markerPoint k := by
  rcases turn_ends turn with h | h
  · exact h.1
  · have ordered := order.gaps (turnOuter word.get k)
    rw [left, h.2] at ordered
    exact (Nat.lt_irrefl _ ordered).elim

/-- Both turn gaps have the same right end when the outer gap ends at the station. -/
theorem inner_end_of_outer_right (order : WordDrawingOrder x height)
    {k : Fin word.length} (turn : (word.get k).switchWalls = false)
    (right : gapRight word (turnOuter word.get k) = markerPoint k) :
    gapRight word (turnInner word.get k) = markerPoint k := by
  rcases turn_ends turn with h | h
  · have ordered := order.gaps (turnOuter word.get k)
    rw [right, h.2] at ordered
    exact (Nat.lt_irrefl _ ordered).elim
  · exact h.1

private theorem left_le_of_separator {a b : Gap word} (path : Rising x height a b) {cut : Nat}
    (sep : DiagramSeparator x cut) (start : cut ≤ x (gapLeft word a)) :
    cut ≤ x (gapLeft word b) := by
  induction path with
  | single edge =>
    exact (sep.separated _).resolve_left (fun stop => edge.1.1.not_ge (stop.trans start))
  | tail _ edge ih =>
    exact (sep.separated _).resolve_left (fun stop => edge.1.1.not_ge (stop.trans ih))

private theorem right_le_of_separator {a b : Gap word} (path : Rising x height a b) {cut : Nat}
    (sep : DiagramSeparator x cut) (start : x (gapRight word a) ≤ cut) :
    x (gapRight word b) ≤ cut := by
  induction path with
  | single edge =>
    exact (sep.separated _).resolve_right (fun stop => edge.1.2.not_ge (start.trans stop))
  | tail _ edge ih =>
    exact (sep.separated _).resolve_right (fun stop => edge.1.2.not_ge (ih.trans stop))

namespace Blocks

variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- Rising overlaps already satisfy the turn and port implications. To
use this relation itself as the containment forest, it remains to establish
that each gap's strict containers form a chain. -/
theorem rising_turnContainments
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i) :
    blocks.TurnContainments height i (Rising x height) := by
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (geometryValid_of_check checked).1
  obtain ⟨phase, samePhase⟩ := blocks.exists_right_end_parity onlyTurns order injective stations checked
  have turnOverlap {k : Fin word.length} (turn : (word.get k).switchWalls = false) :
      GapOverlap x (turnInner word.get k) (turnOuter word.get k) := by
    have overlap := incident_gaps_overlap_of_turn order turn
    by_cases east : word[k.val] = .east
    · simpa [turnInner, turnOuter, east] using overlap.symm
    · simpa [turnInner, turnOuter, east] using overlap
  refine ⟨fun _ _ over h => .single ⟨over, h⟩,
    fun hk => .single ⟨turnOverlap (onlyTurns _ hk), turn_height order (onlyTurns _ hk)⟩, ?_, ?_⟩
  · intro j k hj hk ne side outer inner
    have tj := onlyTurns j hj
    have tk := onlyTurns k hk
    have notEqual : x (markerPoint j) ≠ x (markerPoint k) :=
      fun eq => ne (markerPoint_injective (stations (station_of_turn tj) eq))
    have jMem := blocks.turn_end_mem hj (Or.inr rfl)
    have kMem := blocks.turn_end_mem hk (Or.inr rfl)
    have aligned := blocks.same_end_of_same_folded_side samePhase jMem kMem
      (turnOuter_mem word.get j) (turnOuter_mem word.get k) side
    have noBackwards (outside :
        (x (gapLeft word (turnOuter word.get k)) < x (markerPoint j) ∧
          gapLeft word (turnOuter word.get j) = markerPoint j) ∨
        (x (markerPoint j) < x (gapRight word (turnOuter word.get k)) ∧
          gapRight word (turnOuter word.get j) = markerPoint j)) : False := by
      obtain ⟨q, reaches, _, low⟩ :=
        below_inner_of_rising_from_outside order injective stations clear tj outer outside
      have le : height (gapRun word (turnOuter word.get k)) ≤ height (gapRun word q) :=
        reaches.elim (fun eq => eq ▸ le_rfl) (fun h => h.height_lt.le)
      exact (le.trans_lt low).not_ge inner.height_lt.le
    apply rising_to_inner_of_outside order injective stations clear tk inner
    rcases aligned with ⟨jLeft, kLeft⟩ | ⟨jRight, kRight⟩
    · have lt : x (markerPoint j) < x (markerPoint k) := by
        rcases lt_or_gt_of_ne notEqual with lt | gt
        · exact lt
        · exact (noBackwards (Or.inl ⟨kLeft.symm ▸ gt, jLeft⟩)).elim
      exact Or.inl ⟨(inner_end_of_outer_left order tj jLeft).symm ▸ lt, kLeft⟩
    · have lt : x (markerPoint k) < x (markerPoint j) := by
        rcases lt_or_gt_of_ne notEqual with lt | gt
        · exact (noBackwards (Or.inr ⟨kRight.symm ▸ lt, jRight⟩)).elim
        · exact gt
      exact Or.inr ⟨(inner_end_of_outer_right order tj jRight).symm ▸ lt, kRight⟩
  · intro k p hk hp facing path
    have turn := onlyTurns k hk
    obtain ⟨j, crosses, port, side⟩ := facing
    obtain ⟨ray, separator, _⟩ := blocks.atBoundary j crosses
    have distinct := abscissa_ray_ne_turn stations ray turn
    have outer := blocks.turn_end_mem hk (Or.inr rfl)
    have aligned := blocks.same_end_of_same_folded_side samePhase hp outer port (turnOuter_mem word.get k) side
    apply rising_to_inner_of_outside order injective stations clear turn path
    rcases aligned with ⟨pLeft, kLeft⟩ | ⟨pRight, kRight⟩
    · have start : x (markerPoint j) ≤ x (gapLeft word p) := by rw [pLeft]
      have endBound := left_le_of_separator path separator start
      rw [kLeft] at endBound
      exact Or.inl ⟨pLeft.symm ▸ lt_of_le_of_ne endBound distinct, kLeft⟩
    · have start : x (gapRight word p) ≤ x (markerPoint j) := by rw [pRight]
      have endBound := right_le_of_separator path separator start
      rw [kRight] at endBound
      exact Or.inr ⟨pRight.symm ▸ lt_of_le_of_ne endBound distinct.symm, kRight⟩

/-- At each gap, the higher gaps that overlap it also overlap each other. -/
def HigherNeighborsOverlap (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∀ a ∈ blocks.columns i, ∀ {b c}, RisingOverlap x height a b → RisingOverlap x height a c →
    b ≠ c → GapOverlap x b c

/-- The higher overlapping neighbors of each gap are comparable by
rising paths. The paths may pass through other gaps of the component. -/
def HigherNeighborsComparable (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∀ a ∈ blocks.columns i, ∀ {b c}, RisingOverlap x height a b → RisingOverlap x height a c →
    b ≠ c → Rising x height b c ∨ Rising x height c b

/-- Actual overlap suffices for comparability of two higher neighbors. -/
theorem higherNeighborsComparable_of_overlap
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (clique : blocks.HigherNeighborsOverlap height i) : blocks.HigherNeighborsComparable height i := by
  intro a ha b c ab ac different
  have overlap := clique a ha ab ac different
  have distinct : height (gapRun word b) ≠ height (gapRun word c) :=
    fun eq => DiagramCut.gap_run_ne_of_overlap order.gaps different overlap (injective eq)
  exact (lt_or_gt_of_ne distinct).imp (fun lt => .single ⟨overlap, lt⟩) (fun gt => .single ⟨overlap.symm, gt⟩)

private theorem rising_chain_of_comparable_higher_neighbors
    (neighbors : blocks.HigherNeighborsComparable height i) {a : Gap word} (ha : a ∈ blocks.columns i)
    {b c : Gap word} (ab : Rising x height a b) (ac : Rising x height a c) :
    b = c ∨ Rising x height b c ∨ Rising x height c b := by
  classical
  let level (g : Gap word) := height (gapRun word g)
  let highest := Finset.univ.sup level
  let depth (g : Gap word) := highest - level g
  have decreases {u v : Gap word} (edge : RisingOverlap x height u v) : depth v < depth u := by
    have below : level v ≤ highest := Finset.le_sup (Finset.mem_univ v)
    have higher : level u < level v := edge.2
    dsimp [depth]
    omega
  induction a using (measure depth).wf.induction generalizing b c with
  | h a ih =>
    obtain ⟨u, au, ub⟩ := Relation.TransGen.head'_iff.mp ab
    obtain ⟨v, av, vc⟩ := Relation.TransGen.head'_iff.mp ac
    have through {g : Gap word} (ag : RisingOverlap x height a g)
        (gb : Relation.ReflTransGen (RisingOverlap x height) g b)
        (gc : Relation.ReflTransGen (RisingOverlap x height) g c) :
        b = c ∨ Rising x height b c ∨ Rising x height c b := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp gb with rfl | higherB
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp gc with rfl | higherC
        · exact Or.inl rfl
        · exact Or.inr (Or.inl higherC)
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp gc with rfl | higherC
        · exact Or.inr (Or.inr higherB)
        · have here : g ∈ blocks.columns i :=
            blocks.mem_columns.mpr ((blocks.mem_columns.mp ha).trans (blocks.overlaps ag.1))
          exact ih g (decreases ag) here higherB higherC
    by_cases same : u = v
    · exact through au ub (same.symm ▸ vc)
    rcases neighbors a ha au av same with uv | vu
    · exact through au ub (uv.to_reflTransGen.trans vc)
    · exact through av (vu.to_reflTransGen.trans ub) vc

/-- Comparable higher neighbors make rising reachability a containment
forest. In a turn-only component it satisfies the crease and port constraints. -/
theorem exists_local_wall_order_of_comparable_higher_neighbors
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i)
    (neighbors : blocks.HigherNeighborsComparable height i) :
    Nonempty (blocks.LocalWallOrder height i) := by
  let forest : TunnelForest (Gap word) := {
    inside := fun a b => a ∈ blocks.columns i ∧ b ∈ blocks.columns i ∧ Rising x height a b
    irrefl := fun _ h => (Nat.lt_irrefl _ h.2.2.height_lt)
    trans := fun ab bc => ⟨ab.1, bc.2.1, ab.2.2.trans bc.2.2⟩
    chain := by
      intro a b c ab ac
      rcases blocks.rising_chain_of_comparable_higher_neighbors neighbors ab.1 ab.2.2 ac.2.2 with eq | bc | cb
      · exact Or.inl eq
      · exact Or.inr (Or.inl ⟨ab.2.1, ac.2.1, bc⟩)
      · exact Or.inr (Or.inr ⟨ac.2.1, ab.2.1, cb⟩)
  }
  have rules := blocks.rising_turnContainments order injective stations checked onlyTurns
  apply (blocks.exists_local_wall_order_iff_turn_forest onlyTurns).mpr
  refine ⟨forest, ⟨fun ha hb overlap lt => ⟨ha, hb, rules.overlaps ha hb overlap lt⟩, ?_, ?_, ?_⟩⟩
  · intro k hk
    exact ⟨blocks.turn_end_mem hk (Or.inl rfl), blocks.turn_end_mem hk (Or.inr rfl), rules.turns hk⟩
  · intro j k hj hk ne side outer inner
    exact ⟨blocks.turn_end_mem hj (Or.inl rfl), blocks.turn_end_mem hk (Or.inl rfl),
      rules.sameSide hj hk ne side outer.2.2 inner.2.2⟩
  · intro k p hk hp contact outer
    exact ⟨hp, blocks.turn_end_mem hk (Or.inl rfl), rules.ports hk hp contact outer.2.2⟩

/-- A turn-only component with comparable higher neighbors can use the
local-order case of the diagram assembly theorem. -/
theorem hasLocalOrderWithTerminalRays_of_comparable_higher_neighbors
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (onlyTurns : blocks.InternalTurns i)
    (neighbors : blocks.HigherNeighborsComparable height i) :
    blocks.HasLocalOrderWithTerminalRays height i :=
  ⟨blocks.exists_local_wall_order_of_comparable_higher_neighbors order injective stations checked onlyTurns neighbors,
    fun c kept ray => Bool.noConfusion ((onlyTurns c kept).symm.trans ray)⟩

end Blocks

/-- Soundness when each geometric component is small, has at most one
nonoverlapping pair, already has a local order with terminal internal rays,
or is a turn component with comparable higher neighbors. -/
theorem Blocks.exists_layout_of_comparable_higher_neighbors {first : Bool} (blocks : Blocks first x)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    (coverage : ∀ i, (blocks.columns i).card ≤ 3 ∨ ¬ blocks.HasTwoDisjointPairs i ∨
      blocks.HasLocalOrderWithTerminalRays height i ∨
        (blocks.InternalTurns i ∧ blocks.HigherNeighborsComparable height i)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  apply blocks.exists_layout_of_small_or_at_most_one_disjoint_pair_or_terminal_ray_order
    order injective stations checked top
  intro i
  rcases coverage i with small | few | givenOrder | ⟨turns, clue⟩
  · exact Or.inl small
  · exact Or.inr ((blocks.commonSection_or_oneDisjointPair_of_not_two order.gaps few).imp_right Or.inl)
  · exact Or.inr (Or.inr (Or.inr givenOrder))
  · exact Or.inr (Or.inr (Or.inr
      (blocks.hasLocalOrderWithTerminalRays_of_comparable_higher_neighbors order injective stations checked turns clue)))

end MapFolding.ComponentAssembly
