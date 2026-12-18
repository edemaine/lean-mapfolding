import MapFolding.ComponentFoldedSide

/-! A common cross section forces all the gaps of a component to nest
in height order. In a checked drawing, that order respects the turns
and exposes every joining endpoint. -/

namespace MapFolding.ComponentAssembly.Blocks

open GluingCandidate RayDiagram StackAssembly TunnelInsertion TunnelWallOrder

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- Every gap in the component contains the open unit interval
between two consecutive integer abscissas. -/
def CommonSection (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ m : Nat, ∀ g ∈ blocks.columns i, x (gapLeft word g) ≤ m ∧ m < x (gapRight word g)

/-- Pairwise overlap is equivalent to a common cross section. -/
theorem commonSection_iff_pairwise_overlap :
    blocks.CommonSection i ↔ ∀ a ∈ blocks.columns i, ∀ b ∈ blocks.columns i, GapOverlap x a b := by
  constructor
  · rintro ⟨_, shared⟩ a ha b hb
    exact ⟨(shared a ha).1.trans_lt (shared b hb).2, (shared b hb).1.trans_lt (shared a ha).2⟩
  · intro pairwise
    by_cases h : (blocks.columns i).Nonempty
    · obtain ⟨a, ha, max⟩ := Finset.exists_max_image (blocks.columns i) (fun g => x (gapLeft word g)) h
      exact ⟨x (gapLeft word a), fun b hb => ⟨max b hb, (pairwise a ha b hb).1⟩⟩
    · exact ⟨0, fun a ha => (h ⟨a, ha⟩).elim⟩

/-- An internal ray separates its two incident gaps, so they do not
share a cross section. -/
theorem CommonSection.internalTurns (shared : blocks.CommonSection i) : blocks.InternalTurns i := by
  intro j hk
  obtain ⟨m, common⟩ := shared
  apply Bool.eq_false_iff.mpr
  intro ray
  have leftMem : leftTunnelColumn word j ∈ blocks.columns i := by
    cases dir : goingRight word j.val
    · simpa [leftTunnelColumn, dir] using hk.2
    · simpa [leftTunnelColumn, dir] using hk.1
  have rightMem : rightTunnelColumn word j ∈ blocks.columns i := by
    cases dir : goingRight word j.val
    · simpa [rightTunnelColumn, dir] using hk.1
    · simpa [rightTunnelColumn, dir] using hk.2
  have l := (common _ leftMem).2
  have r := (common _ rightMem).1
  obtain ⟨lh, rh⟩ := adjacent_ray_gaps j ray
  rw [lh] at l
  rw [rh] at r
  exact l.not_ge r

private theorem one_cut_through_other_gap {a b : Gap word} {j k : Fin word.length}
    (overlap : GapOverlap x a b)
    (ends : (gapLeft word a = markerPoint j ∧ gapLeft word b = markerPoint k) ∨
      (gapRight word a = markerPoint j ∧ gapRight word b = markerPoint k))
    (different : x (markerPoint j) ≠ x (markerPoint k)) :
    InGap x (markerPoint j) b ∨ InGap x (markerPoint k) a := by
  unfold InGap GapOverlap at *
  rcases ends with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> rw [ea, eb] at overlap ⊢ <;> omega

/-- An overlapping gap at the same geometric end as a joining port
has its cut strictly inside that port's gap. -/
theorem through_joining_gap {a b : Gap word} {j k : Fin word.length}
    (overlap : GapOverlap x a b)
    (ends : (gapLeft word a = markerPoint j ∧ gapLeft word b = markerPoint k) ∨
      (gapRight word a = markerPoint j ∧ gapRight word b = markerPoint k))
    (different : x (markerPoint j) ≠ x (markerPoint k))
    (sep : DiagramSeparator x (x (markerPoint j))) : InGap x (markerPoint k) a := by
  have separated := sep.separated b
  have width := sep.ordered b
  unfold InGap GapOverlap at *
  rcases ends with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
    rw [eb] at width separated <;> rw [ea, eb] at overlap <;> rw [ea] <;> omega

/-- A gap through a turn is either below the inner tunnel or above
the outer tunnel. -/
theorem height_outside_turn_tunnels_of_through
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height))
    {k : Fin word.length} (turn : (word.get k).switchWalls = false)
    {p : Gap word} (pass : InGap x (markerPoint k) p) :
    height (gapRun word p) < height (gapRun word (turnInner word.get k)) ∨
      height (gapRun word (turnOuter word.get k)) < height (gapRun word p) := by
  have clearP := height_outside_turn_of_through order injective stations clear turn pass
  by_cases east : word.get k = .east <;>
    simp only [turnInner, turnOuter, east, ↓reduceIte] <;>
    rcases clearP with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- The height comparisons required for noncrossing turn links follow
from clearance at the nearer connector. -/
theorem inner_height_lt_of_same_end_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : ConnectorsClear (drawWord x height))
    {j k : Fin word.length} (different : j ≠ k)
    (jTurn : (word.get j).switchWalls = false) (kTurn : (word.get k).switchWalls = false)
    (overlap : GapOverlap x (turnInner word.get j) (turnOuter word.get k))
    (ends :
      (gapLeft word (turnInner word.get j) = markerPoint j ∧ gapLeft word (turnOuter word.get k) = markerPoint k) ∨
      (gapRight word (turnInner word.get j) = markerPoint j ∧ gapRight word (turnOuter word.get k) = markerPoint k))
    (outerIn : height (gapRun word (turnOuter word.get k)) ≤ height (gapRun word (turnOuter word.get j)))
    (innerIn : height (gapRun word (turnInner word.get j)) ≤ height (gapRun word (turnOuter word.get k))) :
    height (gapRun word (turnInner word.get j)) < height (gapRun word (turnInner word.get k)) := by
  have neX : x (markerPoint j) ≠ x (markerPoint k) :=
    fun eq => different (markerPoint_injective (stations (station_of_turn jTurn) eq))
  rcases one_cut_through_other_gap overlap ends neX with pass | pass
  · exact ((height_outside_turn_tunnels_of_through order injective stations clear jTurn pass).elim
      innerIn.not_gt outerIn.not_gt).elim
  · exact (height_outside_turn_tunnels_of_through order injective stations clear kTurn pass).resolve_right
      innerIn.not_gt

/-- Nest a turn component by height when the gaps compared at same-side
turns overlap and a joining port overlaps an incident gap at each facing
turn. Distinct gaps of equal height are ordered by their word indices. -/
theorem exists_turn_forest_of_local_overlaps
    (turns : blocks.InternalTurns i)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (turnOverlap : ∀ {j k}, RetainedCut (blocks.columns i) j → RetainedCut (blocks.columns i) k →
      j ≠ k → j.val % 2 = k.val % 2 → GapOverlap x (turnInner word.get j) (turnOuter word.get k))
    (portOverlap : ∀ {k p}, RetainedCut (blocks.columns i) k → p ∈ blocks.columns i → blocks.FacesPort k p →
      ∃ a : Gap word, GapIncident a k ∧ GapOverlap x p a) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  let level (g : Gap word) := height (gapRun word g)
  let key (g : Gap word) := toLex (level g, g)
  let forest : TunnelForest (Gap word) := {
    inside := fun a b => key a < key b
    irrefl := fun a => lt_irrefl (key a)
    trans := fun ab bc => lt_trans ab bc
    chain := by
      intro _ b c _ _
      rcases lt_trichotomy (key b) (key c) with lt | eq | gt
      · exact Or.inr (Or.inl lt)
      · exact Or.inl (congrArg Prod.snd (toLex.injective eq))
      · exact Or.inr (Or.inr gt)
  }
  have fromHeight {a b} (h : level a < level b) : forest.inside a b :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have heightLe {a b} (h : forest.inside a b) : level a ≤ level b :=
    (Prod.Lex.toLex_lt_toLex.mp h).elim Nat.le_of_lt (fun eq => eq.1.le)
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  obtain ⟨v, phase⟩ := blocks.exists_right_end_parity turns order injective stations checked
  refine ⟨forest, ⟨fun _ _ _ low => fromHeight low, ?_, ?_, ?_⟩⟩
  · intro k hk
    apply fromHeight
    have turn := turns k hk
    cases kind : word.get k with
    | north => rw [kind] at turn; cases turn
    | south => rw [kind] at turn; cases turn
    | east => simpa only [turnInner, turnOuter, kind, ↓reduceIte, level] using order.east k kind
    | west =>
      have away : word.get k ≠ .east := by rw [kind]; decide
      simpa only [turnInner, turnOuter, away, ↓reduceIte, level] using order.west k kind
  · intro j k hj hk ne side outerIn innerIn
    have jMem := blocks.turn_end_mem hj (Or.inl rfl)
    have koMem := blocks.turn_end_mem hk (Or.inr rfl)
    have ends := blocks.same_end_of_same_folded_side phase jMem koMem
      (turnInner_mem word.get j) (turnOuter_mem word.get k) side
    exact fromHeight (inner_height_lt_of_same_end_turns order injective stations clear ne
      (turns j hj) (turns k hk) (turnOverlap hj hk ne side) ends (heightLe outerIn) (heightLe innerIn))
  · intro k p hk hp faces nested
    obtain ⟨a, atTurn, overlaps⟩ := portOverlap hk hp faces
    have aMem : a ∈ blocks.columns i := by
      rcases atTurn with rfl | rfl
      · exact hk.1
      · exact hk.2
    obtain ⟨j, crosses, port, side⟩ := faces
    obtain ⟨ray, sep, _⟩ := blocks.atBoundary j crosses
    have ends := blocks.same_end_of_same_folded_side phase hp aMem port atTurn side
    have pass := through_joining_gap overlaps ends (abscissa_ray_ne_turn stations ray (turns k hk)) sep
    have outside := height_outside_turn_tunnels_of_through order injective stations clear (turns k hk) pass
    exact fromHeight (outside.resolve_right (heightLe nested).not_gt)

/-- A common cross section gives a height-ordered containment forest
for the component, including the constraints at its joining ports. -/
theorem exists_turn_forest_of_commonSection
    (shared : blocks.CommonSection i)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ forest : TunnelForest (Gap word), blocks.TurnContainments height i forest.inside := by
  have overlap := blocks.commonSection_iff_pairwise_overlap.mp shared
  apply blocks.exists_turn_forest_of_local_overlaps (shared.internalTurns blocks) order injective stations checked
  · intro j k hj hk _ _
    exact overlap _ (blocks.turn_end_mem hj (Or.inl rfl)) _ (blocks.turn_end_mem hk (Or.inr rfl))
  · intro k p hk hp _
    exact ⟨k.castSucc, Or.inl rfl, overlap _ hp _ hk.1⟩

end MapFolding.ComponentAssembly.Blocks
