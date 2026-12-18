import MapFolding.OddTurnChains

/-! Ray-bounded valleys with an odd number of consecutive descents.
The same obstruction applies to consecutive ascents after a single
descent by reversing the traversal. -/

namespace MapFolding.GluingCandidate

open List

/-- A ray, an odd number of east turns, one west turn, and another ray,
occurring as a contiguous factor. -/
def OddDescentValley (w : List Junction) : Prop :=
  ∃ (left right : Junction) (count : Nat), left.switchWalls = true ∧ right.switchWalls = true ∧
    count % 2 = 1 ∧ (left :: (List.replicate count .east ++ [.west, right])) <:+: w

/-- An odd descent valley in either traversal direction. -/
def OddTurnValley (w : List Junction) : Prop :=
  OddDescentValley w ∨ OddDescentValley (reverseWord w)

private theorem OddDescentValley.turnChains {w : List Junction} (bad : OddDescentValley w) :
    OddTurnChains w := by
  obtain ⟨left, right, count, rayL, rayR, odd, factor⟩ := bad
  exact ⟨left, right, count, 1, rayL, rayR, odd, rfl, factor⟩

/-- Static stacks exclude odd descent valleys in either direction. -/
theorem OddTurnValley.not_flatFoldable {w : List Junction} (bad : OddTurnValley w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rcases bad with direct | reversed
  · exact direct.turnChains.not_flatFoldable first
  · exact fun folded => reversed.turnChains.not_flatFoldable first
      ((flatFoldable_iff_reverseWord first w).mp folded)

/-- The cached search rejects an odd descent valley in either traversal
direction. -/
theorem OddTurnValley.solveWordCached_eq_false {w : List Junction} (bad : OddTurnValley w) :
    solveWordCached w = false := by
  rcases bad with direct | reversed
  · exact direct.turnChains.solveWordCached_eq_false
  · rw [← solveWordCached_reverseWord w]
    exact reversed.turnChains.solveWordCached_eq_false

/-- The four-junction valley is the count-one case. -/
theorem oddTurnValley_of_eastWestBetweenRays {w : List Junction} (bad : EastWestBetweenRays w) :
    OddTurnValley w := by
  obtain ⟨i, bound, rayL, east, west, rayR⟩ := bad
  refine Or.inl ⟨w[i]'(by omega), w[i + 3], 1, rayL, rayR, by decide, ?_⟩
  apply List.infix_iff_getElem?.mpr
  refine ⟨i, by simp; omega, ?_⟩
  intro j range
  change j < 4 at range
  have which : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases which with rfl | rfl | rfl | rfl
  · rw [Nat.zero_add, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [Nat.add_comm 1 i, List.getElem?_eq_getElem (by omega), east]
    rfl
  · rw [Nat.add_comm 2 i, List.getElem?_eq_getElem (by omega), west]
    rfl
  · rw [Nat.add_comm 3 i, List.getElem?_eq_getElem (by omega)]
    rfl

end MapFolding.GluingCandidate
