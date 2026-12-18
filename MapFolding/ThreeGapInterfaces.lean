import MapFolding.SmallComponents
import MapFolding.SeparatorTraversal

/-! In a component with only three gaps, neighboring interfaces have
opposite folded sides. An odd traversal would have one interior ray,
which is seen by a constrained ceiling. Balance then forces a fourth gap. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram

/-- The specified fiber of the component index has at most three elements. -/
def AtMostThree {α β : Type*} (index : α → β) (component : β) : Prop :=
  ∀ {a b c d : α}, index a = component → a ≠ b → a ≠ c → b ≠ c →
    index a = index b → index a = index c → index a = index d → d = a ∨ d = b ∨ d = c

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- An internal ray in a maximal overlap component has a gap passing
through its abscissa. -/
theorem through_gap_of_internal_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (inside : blocks.index j.castSucc = blocks.index j.succ) :
    ∃ g : Gap word, InGap x (markerPoint j) g := by
  by_contra none
  have sep : DiagramSeparator x (x (markerPoint j)) := by
    refine ⟨order.gaps, fun g => ?_⟩
    by_contra! straddles
    exact none ⟨g, straddles.2, straddles.1⟩
  have joins := sep.joinsBlocks_iff.mpr ⟨ray, rfl⟩
  apply joins
  have walk := overlap_walk_of_same_top order injective checked ((top _ _).mp inside)
  have stable {a b : Gap word} (path : Relation.ReflTransGen (GapOverlap x) a b) :
      DiagramSeparator.rightBlock x (x (markerPoint j)) a =
        DiagramSeparator.rightBlock x (x (markerPoint j)) b := by
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (sep.same_block_of_overlap edge)
  exact stable walk

/-- If a component has at most three gaps and an internal ray, the
third gap must pass through the ray abscissa. -/
theorem third_gap_through_internal_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (internal : blocks.index j.castSucc = blocks.index j.succ)
    (small : AtMostThree blocks.index (blocks.index j.castSucc))
    {g : Gap word} (same : blocks.index j.castSucc = blocks.index g)
    (notLeft : g ≠ j.castSucc) (notRight : g ≠ j.succ) :
    InGap x (markerPoint j) g := by
  obtain ⟨other, through⟩ := through_gap_of_internal_ray blocks order injective checked top ray internal
  have overlap := (gap_overlap_at_end through (order.gaps j.castSucc) (Or.inr rfl)).symm
  have endpoints : j.castSucc ≠ j.succ := by
    intro eq
    have val := congrArg Fin.val eq
    change j.val = j.val + 1 at val
    omega
  rcases small rfl endpoints notLeft.symm notRight.symm internal same (blocks.overlaps overlap) with eq | eq | rfl
  · have width := order.gaps j.castSucc
    rw [eq] at through
    change InGap x j.castSucc.succ j.castSucc at through
    cases dir : goingRight word j.castSucc.val <;>
      simp only [InGap, gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at through <;> omega
  · rw [eq] at through
    change InGap x j.succ.castSucc j.succ at through
    cases dir : goingRight word j.succ.val <;>
      simp only [InGap, gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at through <;> omega
  · exact through

/-- In a three-gap component, the third gap's walls are exposed to
an internal ray in any order that respects overlap nesting. -/
theorem third_gap_exposed_at_internal_ray
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (internal : blocks.index j.castSucc = blocks.index j.succ)
    (small : AtMostThree blocks.index (blocks.index j.castSucc))
    {g : Gap word} (same : blocks.index j.castSucc = blocks.index g)
    (notLeft : g ≠ j.castSucc) (notRight : g ≠ j.succ)
    (coord : StackAssembly.Wall word.length → Nat)
    (ordered : ∀ g, coord (false, g) < coord (true, g))
    (contains : ∀ {a b}, GapOverlap x a b → height (gapRun word a) < height (gapRun word b) →
      InsideTunnel (StackAssembly.coordinateInterval coord a) (StackAssembly.coordinateInterval coord b))
    (a b : Bool) :
    ¬ TunnelWallOrder.BetweenWalls (coord (StackAssembly.link word.get j a).1)
      (coord (StackAssembly.link word.get j a).2) (coord (b, g)) := by
  have through := third_gap_through_internal_ray blocks order injective checked top ray internal small same notLeft notRight
  exact RayStationStack.through_gap_exposed order injective stations checked coord ordered contains through a b

private theorem interval_length_le_two {left right : Nat} (walk : SeparatorTraversal x left right)
    {p : Gap word} (same : ∀ g : Gap word, walk.first ≤ g → g ≤ walk.last → blocks.index g = blocks.index p)
    (small : AtMostThree blocks.index (blocks.index p)) :
    walk.last.val - walk.first.val ≤ 2 := by
  by_contra! long
  have lastBound := walk.last.isLt
  let b : Gap word := ⟨walk.first.val + 1, by omega⟩
  let c : Gap word := ⟨walk.first.val + 2, by omega⟩
  let d : Gap word := ⟨walk.first.val + 3, by omega⟩
  have aBlock := same walk.first le_rfl walk.ordered
  have bBlock := same b (by change walk.first.val ≤ walk.first.val + 1; omega)
    (by change walk.first.val + 1 ≤ walk.last.val; omega)
  have cBlock := same c (by change walk.first.val ≤ walk.first.val + 2; omega)
    (by change walk.first.val + 2 ≤ walk.last.val; omega)
  have dBlock := same d (by change walk.first.val ≤ walk.first.val + 3; omega)
    (by change walk.first.val + 3 ≤ walk.last.val; omega)
  have distinct {i j : Gap word} (lt : i.val < j.val) : i ≠ j := fun eq => lt.ne (congrArg Fin.val eq)
  have all := small aBlock (distinct (i := walk.first) (j := b) (Nat.lt_succ_self _))
    (distinct (i := walk.first) (j := c) (by change walk.first.val < walk.first.val + 2; omega))
    (distinct (i := b) (j := c) (by change walk.first.val + 1 < walk.first.val + 2; omega))
    (aBlock.trans bBlock.symm) (aBlock.trans cBlock.symm) (aBlock.trans dBlock.symm)
  rcases all with eq | eq | eq <;> have vals := congrArg (fun g : Gap word => g.val) eq <;>
    dsimp [b, c, d] at vals <;> omega

private theorem unique_interior_ray {left right : Nat} (walk : SeparatorTraversal x left right)
    (one : walk.last.val - walk.first.val = 1)
    (odd : ¬ Even (walk.interiorWord.countP Junction.switchWalls)) :
    ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ j.castSucc = walk.first ∧ j.succ = walk.last := by
  have ray : ∃ letter ∈ walk.interiorWord, letter.switchWalls = true := by
    by_contra none
    have zero : walk.interiorWord.countP Junction.switchWalls = 0 := by
      rw [List.countP_eq_zero]
      exact fun letter mem yes => none ⟨letter, mem, yes⟩
    rw [zero] at odd
    exact odd ⟨0, rfl⟩
  obtain ⟨letter, mem, switch⟩ := ray
  obtain ⟨j, read, lo, hi⟩ := walk.cut_of_mem_interiorWord mem
  have before : walk.first.val ≤ j.val := lo
  have after : j.val + 1 ≤ walk.last.val := hi
  exact ⟨j, read ▸ switch, Fin.ext (by change j.val = walk.first.val; omega),
    Fin.ext (by change j.val + 1 = walk.last.val; omega)⟩

/-- A gap on a run covering a point strictly inside an upper gap
overlaps that upper gap, even if the lower run has a marker there. -/
private theorem overlapping_gap_of_cover {g : Gap word} (order : WordDrawingOrder x height)
    {r : Run} (mem : r ∈ drawWord x height) {s : WordPoint word} (pass : InGap x s g)
    (covers : r.covers (x s) = true) :
    ∃ a : Gap word, r.height = height (gapRun word a) ∧ GapOverlap x a g := by
  obtain ⟨b, level, lo, hi⟩ := drawWord_run_span_of_gaps order.gaps mem
  have edges := Bool.and_eq_true_iff.mp covers
  obtain ⟨a, same, left, right⟩ := covered_run_has_ordered_gap order.gaps b
    ⟨lo ▸ of_decide_eq_true edges.1, hi ▸ of_decide_eq_true edges.2⟩
  exact ⟨a, level.trans (congrArg height same).symm, ⟨left.trans_lt pass.2, pass.1.trans_le right⟩⟩

/-- A gap through a ray is unconstrained if the two ray gaps are its
only lower overlapping gaps. The ray is visible, so a constrained
gap would have at least three distinct lower overlapping gaps. -/
theorem through_gap_unconstrained_of_only_lower_ray_gaps
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    {g : Gap word} (pass : InGap x (markerPoint c) g)
    (onlyLower : ∀ {a : Gap word}, height (gapRun word a) < height (gapRun word g) → GapOverlap x a g →
      a = c.castSucc ∨ a = c.succ) :
    constrained (drawWord x height) (RayFaceAccounting.gapSegment order injective g).run
      (x (gapLeft word g)) (x (gapRight word g)) = false := by
  apply Bool.eq_false_iff.mpr
  intro covered
  let seg := RayFaceAccounting.gapSegment order injective
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have low := RayStationStack.through_higher order injective matched ray pass
  have sameLevel := congrArg height (ray_same_run c ray)
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay c).symm.trans ray)
  obtain ⟨bottom, bottomMem, atHeight, mark⟩ := drawWord_mark_of_order order read
  have below : bottom.height < (seg g).run.height := by
    rw [atHeight, RayFaceAccounting.gapSegment_height order injective g]
    exact low
  have clear (r : Run) (mem : r ∈ drawWord x height)
      (lo : bottom.height < r.height) (hi : r.height < (seg g).run.height) :
      r.covers (x (markerPoint c)) = false := by
    apply Bool.eq_false_iff.mpr
    intro covers
    obtain ⟨a, rLevel, overlap⟩ := overlapping_gap_of_cover order mem pass covers
    rw [rLevel, atHeight] at lo
    rw [rLevel, RayFaceAccounting.gapSegment_height order injective g] at hi
    rcases onlyLower hi overlap with rfl | rfl
    · exact (lt_irrefl _ lo)
    · exact (lo.ne sameLevel)
  have gEdges := (seg g).bounds checked
  have hit : (seg g).run.covers (x (markerPoint c)) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (gEdges.1.trans pass.1.le), decide_eq_true (pass.2.le.trans gEdges.2)⟩
  have vis : visible (drawWord x height) bottom (seg g).run (x (markerPoint c)) = true := by
    simpa [visible, below, hit] using clear
  have marked : visibleMarks (drawWord x height) (seg g).run
      (x (gapLeft word g)) (x (gapRight word g)) ≠ [] := by
    intro nil
    have mem : (x (markerPoint c), color) ∈ visibleMarks (drawWord x height) (seg g).run
        (x (gapLeft word g)) (x (gapRight word g)) :=
      List.mem_flatMap.mpr ⟨bottom, bottomMem, List.mem_filter.mpr ⟨mark, by simp [pass.1, pass.2, vis]⟩⟩
    simp [nil] at mem
  obtain ⟨a, b, d, ab, bd, ea, eb, ed⟩ :=
    RayFaceAccounting.three_lower_gaps_of_visible_constrained order injective checked covered marked
  rcases onlyLower ea.1 ea.2 with rfl | rfl <;>
    rcases onlyLower eb.1 eb.2 with rfl | rfl <;>
    rcases onlyLower ed.1 ed.2 with rfl | rfl <;> omega

/-- In a three-gap component, a gap passing through an internal ray
cannot be constrained. The ray is visible and would require three
distinct lower overlapping gaps. -/
theorem through_gap_unconstrained_in_three_gap_component
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    {c : Fin word.length} (ray : (word.get c).switchWalls = true)
    {g : Gap word} (pass : InGap x (markerPoint c) g)
    (small : AtMostThree blocks.index (blocks.index g)) :
    constrained (drawWord x height) (RayFaceAccounting.gapSegment order injective g).run
      (x (gapLeft word g)) (x (gapRight word g)) = false := by
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have low := RayStationStack.through_higher order injective matched ray pass
  have sameLevel := congrArg height (ray_same_run c ray)
  have firstNe : c.castSucc ≠ c.succ := by
    intro eq
    have val := congrArg Fin.val eq
    change c.val = c.val + 1 at val
    omega
  have leftOverlap := (gap_overlap_at_end pass (order.gaps c.castSucc) (Or.inr rfl)).symm
  have firstG := blocks.overlaps leftOverlap

  have rightOverlap := (gap_overlap_at_end pass (order.gaps c.succ) (Or.inl rfl)).symm
  have lastG := blocks.overlaps rightOverlap
  have exhaust {a : Gap word} (inG : blocks.index a = blocks.index g) :
      a = c.castSucc ∨ a = c.succ ∨ a = g := by
    have firstNeG : c.castSucc ≠ g := fun eq => low.ne (congrArg (fun i => height (gapRun word i)) eq)
    have lastNeG : c.succ ≠ g := fun eq => low.ne (sameLevel.trans (congrArg (fun i => height (gapRun word i)) eq))
    exact small firstG firstNe firstNeG lastNeG (firstG.trans lastG.symm) firstG (firstG.trans inG.symm)
  apply through_gap_unconstrained_of_only_lower_ray_gaps order injective checked ray pass
  intro a lower overlap
  exact (exhaust (blocks.overlaps overlap)).imp_right (fun h => h.resolve_right
    (fun eq => lower.ne (congrArg (fun i => height (gapRun word i)) eq)))

/-- In a component of at most three gaps, the rays at its neighboring
interfaces are on opposite sides. -/
theorem opposite_sides_of_adjacent_three_gap_component
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
        Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b))
    {j k : Fin word.length} (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (shared : blocks.index (rightTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (small : AtMostThree blocks.index (blocks.index (rightTunnelColumn word j))) :
    j.val % 2 ≠ k.val % 2 := by
  intro side
  obtain ⟨before, walk, within⟩ := blocks.exists_traversal_of_adjacent_interfaces jCross kCross shared
  have odd : ¬ Even (walk.interiorWord.countP Junction.switchWalls) :=
    mt (walk.opposite_sides_iff_even_interior_rays order injective stations checked rfl rfl before).mpr
      (fun ne => ne side)
  have length := interval_length_le_two blocks walk within small
  have parity := walk.interior_ray_parity before order.gaps
  rw [Nat.even_iff, parity] at odd
  obtain ⟨c, ray, firstC, lastC⟩ := unique_interior_ray walk (by omega) (by
    intro even
    exact odd (parity.symm.trans (Nat.even_iff.mp even)))
  let p := rightTunnelColumn word j
  have firstIn : blocks.index c.castSucc = blocks.index p := firstC ▸ within _ le_rfl walk.ordered
  have lastIn : blocks.index c.succ = blocks.index p := lastC ▸ within _ walk.ordered le_rfl
  obtain ⟨g, pass⟩ := through_gap_of_internal_ray blocks order injective checked top ray (firstIn.trans lastIn.symm)
  let seg := RayFaceAccounting.gapSegment order injective
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have low := RayStationStack.through_higher order injective matched ray pass
  have sameLevel := congrArg height (ray_same_run c ray)
  have firstNe : c.castSucc ≠ c.succ := by
    intro eq
    have val := congrArg Fin.val eq
    change c.val = c.val + 1 at val
    omega
  have leftOverlap := (gap_overlap_at_end pass (order.gaps c.castSucc) (Or.inr rfl)).symm
  have firstG := blocks.overlaps leftOverlap
  have gIn := firstG.symm.trans firstIn
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay c).symm.trans ray)
  obtain ⟨bottom, bottomMem, atHeight, _⟩ := drawWord_mark_of_order order read
  have below : bottom.height < (seg g).run.height := by
    rw [atHeight, RayFaceAccounting.gapSegment_height order injective g]
    exact low
  have boundsOfGap (a : Gap word) (level : height (gapRun word a) = bottom.height) :
      (bottom.left ≤ x a.castSucc ∧ x a.castSucc ≤ bottom.right) ∧
      (bottom.left ≤ x a.succ ∧ x a.succ ≤ bottom.right) := by
    have bounds := (seg a).bounds checked
    have runEq := drawWord_run_eq_of_height injective (seg a).runMem bottomMem
      ((RayFaceAccounting.gapSegment_height order injective a).trans level)
    change (seg a).run.left ≤ x (gapLeft word a) ∧ x (gapRight word a) ≤ (seg a).run.right at bounds
    rw [runEq] at bounds
    have width := order.gaps a
    cases travel : goingRight word a.val <;>
      simp only [gapLeft, gapRight, travel, Bool.false_eq_true, ↓reduceIte] at bounds width <;> omega
  have start := boundsOfGap c.castSucc atHeight.symm
  have finish := boundsOfGap c.succ (sameLevel.symm.trans atHeight.symm)
  rw [firstC] at start
  rw [lastC] at finish
  have bottomL : bottom.left ≤ x (markerPoint j) := by
    rcases walk.ends with ⟨atL, _⟩ | ⟨_, atL⟩
    · exact atL ▸ start.1.1
    · exact atL ▸ finish.2.1
  have bottomR : x (markerPoint k) ≤ bottom.right := by
    rcases walk.ends with ⟨_, atR⟩ | ⟨atR, _⟩
    · exact atR ▸ finish.2.2
    · exact atR ▸ start.1.2
  have bounds := blocks.gap_bounds_of_adjacent_interfaces jCross kCross shared gIn
  have covered : constrained (drawWord x height) (seg g).run (x (gapLeft word g)) (x (gapRight word g)) = true := by
    apply (constrained_iff _ _ _ _).mpr
    intro y lo hi
    exact ⟨bottom, bottomMem, below, bottomL.trans (bounds.1.trans lo), hi.trans_le (bounds.2.trans bottomR)⟩
  have smallG : AtMostThree blocks.index (blocks.index g) := gIn.symm ▸ small
  have uncovered := through_gap_unconstrained_in_three_gap_component blocks order injective checked ray pass smallG
  exact Bool.false_ne_true (uncovered.symm.trans covered)

end MapFolding.ComponentAssembly
