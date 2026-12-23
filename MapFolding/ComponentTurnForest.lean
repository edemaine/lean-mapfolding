import MapFolding.ComponentLocalOrders
import MapFolding.SeparatorTraversal
import MapFolding.TurnForest
import MapFolding.TurnPortExposure
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Archimedean

/-! A containment criterion for overlap components whose retained cuts
are all turns. Sibling order is unrestricted in these components. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- The containment conditions for a component with only internal turns. -/
structure TurnContainments (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (columns : Finset (Gap word)) (leaves : Fin word.length → Prop)
    (inside : Gap word → Gap word → Prop) : Prop where
  overlaps : ∀ {a b}, a ∈ columns → b ∈ columns → GapOverlap x a b →
    height (gapRun word a) < height (gapRun word b) → inside a b
  turns : ∀ {k}, RetainedCut columns k →
    inside (turnInner word.get k) (turnOuter word.get k)
  sameSide : ∀ {j k}, RetainedCut columns j → RetainedCut columns k →
    j ≠ k → j.val % 2 = k.val % 2 →
    inside (turnOuter word.get k) (turnOuter word.get j) →
    inside (turnInner word.get j) (turnOuter word.get k) →
    inside (turnInner word.get j) (turnInner word.get k)
  ports : ∀ {k p}, RetainedCut columns k → p ∈ columns → (∃ j, leaves j ∧ GapIncident p j ∧ j.val % 2 = k.val % 2) →
    inside p (turnOuter word.get k) → inside p (turnInner word.get k)

namespace Blocks

variable {i : Fin (blocks.boundaries + 1)}

/-- Every cut retained in the component is a turn. -/
def InternalTurns (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∀ k, RetainedCut (blocks.columns i) k → (word.get k).switchWalls = false

/-- A port is incident to a joining cut on the same folded side as the
specified retained cut. -/
def FacesPort (k : Fin word.length) (p : Gap word) : Prop :=
  ∃ j : Fin word.length, blocks.index j.castSucc ≠ blocks.index j.succ ∧
    GapIncident p j ∧ j.val % 2 = k.val % 2

/-- The turn-containment conditions for a whole overlap component. -/
abbrev TurnContainments (height : RunIndex word → Nat) (i : Fin (blocks.boundaries + 1))
    (inside : Gap word → Gap word → Prop) : Prop :=
  ComponentAssembly.TurnContainments x height (blocks.columns i)
    (fun j => blocks.index j.castSucc ≠ blocks.index j.succ) inside

theorem turn_end_mem {k : Fin word.length} {p : Gap word}
    (kept : RetainedCut (blocks.columns i) k) (endpt : p = turnInner word.get k ∨ p = turnOuter word.get k) :
    p ∈ blocks.columns i := by
  rcases endpt with rfl | rfl
  · rcases turnInner_mem word.get k with h | h
    · exact h ▸ kept.1
    · exact h ▸ kept.2
  · rcases turnOuter_mem word.get k with h | h
    · exact h ▸ kept.1
    · exact h ▸ kept.2

private theorem leaving_port_ne_turn_end {columns : Finset (Gap word)} {j k : Fin word.length} {p q : Gap word}
    (kept : RetainedCut columns k) (leaves : ¬ RetainedCut columns j)
    (contact : GapIncident p j) (side : j.val % 2 = k.val % 2)
    (endpt : q = turnInner word.get k ∨ q = turnOuter word.get k) : p ≠ q := by
  have ne : j ≠ k := fun eq => leaves (eq ▸ kept)
  have portEnd : p = turnInner word.get j ∨ p = turnOuter word.get j := by
    unfold GapIncident at contact
    by_cases east : word.get j = .east
    · simpa only [turnInner, turnOuter, east, ↓reduceIte, or_comm] using contact
    · simpa only [turnInner, turnOuter, east, ↓reduceIte] using contact
  exact TunnelForest.separate_turn_columns ne side portEnd endpt

private theorem port_ne_turn_end {k : Fin word.length} {p q : Gap word}
    (kept : RetainedCut (blocks.columns i) k) (faces : blocks.FacesPort k p)
    (endpt : q = turnInner word.get k ∨ q = turnOuter word.get k) : p ≠ q := by
  obtain ⟨j, crosses, contact, side⟩ := faces
  exact leaving_port_ne_turn_end kept
    (fun h => crosses ((blocks.mem_columns.mp h.1).symm.trans (blocks.mem_columns.mp h.2)))
    contact side endpt

/-- A turn step is exactly the nesting of its inner tunnel in its outer tunnel. -/
theorem turn_step_iff {k : Fin word.length} (turn : (word.get k).switchWalls = false)
    (coord : Wall word.length → Nat) :
    TunnelStep (word.get k) (tunnelPhase first word.get k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ) ↔
    InsideTunnel (coordinateInterval coord (turnInner word.get k))
      (coordinateInterval coord (turnOuter word.get k)) := by
  cases h : word.get k <;> simp_all [Junction.switchWalls, turnInner, turnOuter, TunnelStep]

end Blocks

/-- Turn containments give an overlap-compatible order with exposed
ports in any retained set of columns. -/
theorem TurnContainments.exists_wall_order_preserving_forest
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    {forest : TunnelForest (Gap word)}
    (h : TurnContainments x height columns leaves forest.inside)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ j, leaves j → ∀ {p}, GapIncident p j → p ∈ columns →
        ∀ a, order.Exposed (j.val % 2) (a, p)) ∧
      ∀ {p q}, forest.inside p q →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q) := by
  obtain ⟨coord, _⟩ := TunnelForest.exists_coordinates_of_priority (forest := forest)
    (priority := Fin.val) Fin.val_injective
  have nested {k} (kept : RetainedCut columns k) :=
    (coord.inside_iff _ _).mpr (h.turns kept)
  let order : PartialWallOrder first word.get columns := {
    coord := coord.wall
    distinct := coord.distinct.injOn
    ordered := fun a _ => coord.ordered a
    laminar := fun _ _ ne => coord.laminar ne
    step := fun k kept => (Blocks.turn_step_iff (onlyTurns k kept) coord.wall).mpr (nested kept)
    links := by
      intro j k hj hk ne side
      apply (TunnelForest.turn_links_noncrossing_iff coord.wall (onlyTurns j hj) (onlyTurns k hk)
        (nested hj) (nested hk) (coord.ordered _) (coord.ordered _)
        (fun atJ atK => coord.laminar (TunnelForest.separate_turn_columns ne side atJ atK))).mpr
      simp only [coord.inside_iff]
      exact ⟨h.sameSide hj hk ne side, h.sameSide hk hj ne.symm side.symm⟩
  }
  refine ⟨order, fun ha hb overlap lt => (coord.inside_iff _ _).mpr (h.overlaps ha hb overlap lt), ?_,
    fun {_ _} inside => (coord.inside_iff _ _).mpr inside⟩
  intro j leaving p contact hp b k hk side a
  have portNe {q} (endpt : q = turnInner word.get k ∨ q = turnOuter word.get k) : p ≠ q :=
    Blocks.leaving_port_ne_turn_end hk (notRetained j leaving) contact side.symm endpt
  apply (walls_exposed_at_turn_iff coord.wall coord.ordered (onlyTurns k hk) p (nested hk)
    (coord.laminar (portNe (Or.inr rfl)))
    (coord.laminar (portNe (Or.inl rfl)))).mpr ?_ a b
  change InsideTunnel (TunnelForest.interval coord.wall p) (TunnelForest.interval coord.wall (turnOuter word.get k)) →
    InsideTunnel (TunnelForest.interval coord.wall p) (TunnelForest.interval coord.wall (turnInner word.get k))
  simpa only [coord.inside_iff] using h.ports hk hp ⟨j, leaving, contact, side.symm⟩

/-- Turn containments give an overlap-compatible order with exposed ports. -/
theorem TurnContainments.exists_wall_order
    {columns : Finset (Gap word)} {leaves : Fin word.length → Prop}
    {forest : TunnelForest (Gap word)}
    (h : TurnContainments x height columns leaves forest.inside)
    (onlyTurns : ∀ k, RetainedCut columns k → (word.get k).switchWalls = false)
    (notRetained : ∀ j, leaves j → ¬ RetainedCut columns j) :
    ∃ order : PartialWallOrder first word.get columns,
      (∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)) ∧
      (∀ j, leaves j → ∀ {p}, GapIncident p j → p ∈ columns →
        ∀ a, order.Exposed (j.val % 2) (a, p)) := by
  obtain ⟨order, overlap, exposed, _⟩ := h.exists_wall_order_preserving_forest onlyTurns notRetained
  exact ⟨order, overlap, exposed⟩

namespace Blocks

variable {i : Fin (blocks.boundaries + 1)}

/-- A local wall order in a component with only internal turns exists
exactly when a containment forest satisfies the component constraints. -/
theorem exists_local_wall_order_iff_turn_forest (onlyTurns : blocks.InternalTurns i) :
    Nonempty (blocks.LocalWallOrder height i) ↔
      ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  constructor
  · rintro ⟨layout⟩
    let coord := layout.order.coord
    let inside (a b : Gap word) := InsideTunnel (TunnelForest.interval coord a) (TunnelForest.interval coord b)
    let forest : TunnelForest (Gap word) := {
      inside := fun a b => a ∈ blocks.columns i ∧ b ∈ blocks.columns i ∧ inside a b
      irrefl := fun _ h => Nat.lt_irrefl _ h.2.2.1
      trans := fun ab bc => ⟨ab.1, bc.2.1, bc.2.2.1.trans ab.2.2.1, ab.2.2.2.trans bc.2.2.2⟩
      chain := by
        intro a b c ab ac
        by_cases eq : b = c
        · exact Or.inl eq
        have cmp := LaminarTunnels.containers_comparable
          (layout.order.laminar ab.2.1 ac.2.1 eq) (layout.order.ordered a ab.1).le ab.2.2 ac.2.2
        exact Or.inr (cmp.imp (fun h => ⟨ab.2.1, ac.2.1, h⟩) (fun h => ⟨ac.2.1, ab.2.1, h⟩))
    }
    have nested {k} (kept : RetainedCut (blocks.columns i) k) :
        inside (turnInner word.get k) (turnOuter word.get k) :=
      (turn_step_iff (first := first) (onlyTurns k kept) coord).mp (layout.order.step k kept)
    have innerMem {k} (kept : RetainedCut (blocks.columns i) k) :
        turnInner word.get k ∈ blocks.columns i := turn_end_mem blocks kept (Or.inl rfl)
    have outerMem {k} (kept : RetainedCut (blocks.columns i) k) :
        turnOuter word.get k ∈ blocks.columns i := turn_end_mem blocks kept (Or.inr rfl)
    refine ⟨forest, ⟨fun ha hb overlap lt => ⟨ha, hb, layout.contains ha hb overlap lt⟩,
      fun hk => ⟨innerMem hk, outerMem hk, nested hk⟩, ?_, ?_⟩⟩
    · intro j k hj hk ne side outside mid
      have laminar {a b} (atJ : a = turnInner word.get j ∨ a = turnOuter word.get j)
          (atK : b = turnInner word.get k ∨ b = turnOuter word.get k) :=
        layout.order.laminar (turn_end_mem blocks hj atJ) (turn_end_mem blocks hk atK)
          (TunnelForest.separate_turn_columns ne side atJ atK)
      have rules := (TunnelForest.turn_links_noncrossing_iff coord (onlyTurns j hj) (onlyTurns k hk)
        (nested hj) (nested hk) (layout.order.ordered _ (innerMem hj))
        (layout.order.ordered _ (innerMem hk)) laminar).mp (layout.order.links j k hj hk ne side)
      exact ⟨innerMem hj, innerMem hk, rules.1 outside.2.2 mid.2.2⟩
    · intro k p hk hp faces outside
      have outsideWalls := (walls_exposed_at_turn_iff_of_ordered coord (onlyTurns k hk) p
        (layout.order.ordered p hp) (layout.order.ordered _ hk.1) (layout.order.ordered _ hk.2)
        (nested hk) (layout.order.laminar hp (outerMem hk) (port_ne_turn_end blocks hk faces (Or.inr rfl)))
        (layout.order.laminar hp (innerMem hk) (port_ne_turn_end blocks hk faces (Or.inl rfl)))).mp
      obtain ⟨j, crosses, contact, side⟩ := faces
      exact ⟨hp, innerMem hk, outsideWalls
        (fun a b => layout.exposed crosses contact hp b k hk side.symm a) outside.2.2⟩
  · rintro ⟨forest, h⟩
    have notRetained (j : Fin word.length) (crosses : blocks.index j.castSucc ≠ blocks.index j.succ)
        (kept : RetainedCut (blocks.columns i) j) : False :=
      crosses ((blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
    obtain ⟨order, contains, free⟩ := ComponentAssembly.TurnContainments.exists_wall_order
      (first := first) h onlyTurns notRetained
    exact ⟨⟨order, contains, fun {j} crosses {p} port mem => free j crosses (p := p) port mem⟩⟩

/-- If the height comparisons at overlaps follow the order of the word
(or its reverse), an entire turn component can be nested in that order. -/
theorem exists_turn_forest_of_monotone_overlaps
    (onlyTurns : blocks.InternalTurns i) (order : WordDrawingOrder x height) (ascending : Bool)
    (compatible : ∀ {a b}, a ∈ blocks.columns i → b ∈ blocks.columns i → GapOverlap x a b →
      height (gapRun word a) < height (gapRun word b) → if ascending then a < b else b < a) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  let inside (a b : Gap word) := if ascending then a < b else b < a
  let forest : TunnelForest (Gap word) := {
    inside
    irrefl := by intro a; cases ascending <;> simp [inside]
    trans := by
      intro a b c ab bc
      cases ascending <;> simp only [inside, Bool.false_eq_true, ↓reduceIte] at ab bc ⊢
      · exact bc.trans ab
      · exact ab.trans bc
    chain := by
      intro _ b c _ _
      by_cases eq : b = c
      · exact Or.inl eq
      · exact Or.inr (by cases ascending <;> simpa [inside, or_comm] using lt_or_gt_of_ne eq)
  }
  refine ⟨forest, ⟨compatible, ?_, ?_, ?_⟩⟩
  · intro k hk
    have turn := onlyTurns k hk
    have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
    cases kind : word.get k with
    | north => rw [kind] at turn; cases turn
    | south => rw [kind] at turn; cases turn
    | east =>
      simpa only [turnInner, turnOuter, kind, ↓reduceIte] using
        compatible hk.2 hk.1 overlap.symm (order.east k kind)
    | west =>
      have notEast : word.get k ≠ .east := by rw [kind]; decide
      simpa only [turnInner, turnOuter, notEast, ↓reduceIte] using
        compatible hk.1 hk.2 overlap (order.west k kind)
  · intro j k _ _ ne side outside mid
    have separated : j.val + 1 < k.val ∨ k.val + 1 < j.val := by
      have different := Fin.val_injective.ne ne
      omega
    change inside (turnOuter word.get k) (turnOuter word.get j) at outside
    change inside (turnInner word.get j) (turnOuter word.get k) at mid
    by_cases jEast : word.get j = .east <;> by_cases kEast : word.get k = .east <;>
      cases ascending <;>
      simp only [inside, turnInner, turnOuter, jEast, kEast, Bool.false_eq_true, ↓reduceIte,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at outside mid <;> omega
  · intro k p hk _ faces outside
    have innerAway := Fin.val_injective.ne (port_ne_turn_end blocks hk faces (Or.inl rfl))
    change inside p (turnOuter word.get k) at outside
    change inside p (turnInner word.get k)
    by_cases east : word.get k = .east <;> cases ascending <;>
      simp only [inside, turnInner, turnOuter, east, Bool.false_eq_true, ↓reduceIte,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at innerAway outside ⊢ <;> omega

/-- A consecutive component in which all cuts have the same turn
direction admits a containment forest of arbitrary size. -/
theorem exists_turn_forest_of_consecutive_same_turn
    (order : WordDrawingOrder x height) (consecutive : (↑(blocks.columns i) : Set (Gap word)).OrdConnected)
    (ascending : Bool)
    (kind : ∀ k, RetainedCut (blocks.columns i) k → word.get k = if ascending then .west else .east) :
    blocks.InternalTurns i ∧
      ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  have onlyTurns : blocks.InternalTurns i := by
    intro k hk
    rw [kind k hk]
    cases ascending <;> rfl
  refine ⟨onlyTurns, blocks.exists_turn_forest_of_monotone_overlaps onlyTurns order ascending ?_⟩
  let level (g : Gap word) := height (gapRun word g)
  have neighboring (g : Gap word) (notMax : ¬ IsMax g)
      (hg : g ∈ blocks.columns i) (hs : Order.succ g ∈ blocks.columns i) :
      if ascending then level g < level (Order.succ g) else level (Order.succ g) < level g := by
    induction g using Fin.lastCases with
    | last => exact (notMax (by intro _ _; exact Fin.le_last _)).elim
    | cast k =>
      rw [Fin.orderSucc_castSucc] at hs ⊢
      have letter := kind k ⟨hg, hs⟩
      cases ascending
      · exact order.east k letter
      · exact order.west k letter
  intro a b ha hb _ low
  cases ascending
  · have anti : StrictAntiOn level (↑(blocks.columns i) : Set (Gap word)) :=
      strictAntiOn_of_succ_lt consecutive neighboring
    exact lt_of_not_ge fun ge => low.not_ge (anti.antitoneOn ha hb ge)
  · have mono : StrictMonoOn level (↑(blocks.columns i) : Set (Gap word)) :=
      strictMonoOn_of_lt_succ consecutive neighboring
    exact lt_of_not_ge fun ge => low.not_ge (mono.monotoneOn hb ha ge)

/-- Adjacent joining cuts at a turn-only component face opposite sides. -/
theorem opposite_sides_of_turn_component
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (turns : blocks.InternalTurns (blocks.index (rightTunnelColumn word j))) :
    j.val % 2 ≠ k.val % 2 := by
  intro side
  obtain ⟨c, ray, a, b⟩ :=
    blocks.internal_ray_of_adjacent_interfaces_same_side order injective stations checked jCross kCross shared side
  exact Bool.noConfusion ((turns c ⟨blocks.mem_columns.mpr a.symm, blocks.mem_columns.mpr b.symm⟩).symm.trans ray)

/-- A checked diagram with only turns inside its components admits a
compatible stack as soon as those components admit the specified forests. -/
theorem exists_layout_of_turn_component_forests
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ i, blocks.InternalTurns i)
    (forests : ∀ i, ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height := by
  classical
  let orders (i : Fin (blocks.boundaries + 1)) :=
    Classical.choice ((blocks.exists_local_wall_order_iff_turn_forest (onlyTurns i)).mpr (forests i))
  obtain ⟨layout, respects, _⟩ := blocks.exists_layout_of_local_wall_orders injective orders (by
    intro j k side jCross kCross shared
    exact (blocks.opposite_sides_of_turn_component order injective stations checked jCross kCross shared
      (onlyTurns _) side).elim)
  exact ⟨layout, respects⟩

end Blocks
end MapFolding.ComponentAssembly
