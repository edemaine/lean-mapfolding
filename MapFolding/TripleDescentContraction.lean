import MapFolding.TunnelBlockContraction
import MapFolding.TripleDescentCombinedFloor
import MapFolding.ValleyStackTrace

/-! A static seam placement contracts a matched middle descent to the
two-turn valley that supplies one of the combined-floor matches. -/

namespace MapFolding.GluingCandidate

open RayMatching TunnelWallOrder

private theorem countRayLabels (rays : List Ray) :
    (valleyLabels rays).countP Junction.switchWalls = rays.length := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    change (r.junction :: valleyLabels rays).countP Junction.switchWalls = rays.length+1
    rw [List.countP_cons, ih]
    cases r <;> rfl

private theorem balance_parity (rays : List Ray) : balance rays % 2 = (rays.length : Int) % 2 := by
  induction rays with
  | nil => rfl
  | cons r rays ih =>
    cases r <;> simp only [balance, Ray.turn, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢ <;> omega

/-- A seam placement can erase the matched middle descent and its lower
prefix in the static fold. The resulting two-turn valley supplies
one of the combined-floor matches. -/
theorem solveWordCached_of_placed_triple_descent_seam (first : Bool)
    (left earlier middle lower tail final : List Ray)
    (hasLeft : left ≠ []) (hasFinal : final ≠ [])
    (center : Arrangable 0 0 middle.reverse lower) :
    let leading := valleyLabels left ++ [Junction.east] ++ valleyLabels earlier
    let removed := [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels lower
    let trailing := valleyLabels tail ++ [Junction.west] ++ valleyLabels final
    ∀ (layout : TunnelWallOrder first (leading ++ removed ++ trailing).get),
      (blockLayout leading removed trailing layout).BlockSeamPlacement (blockSeam leading trailing (by simp [trailing])) →
      solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
        valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final) = true := by
  intro leading removed trailing layout placement
  have net : balance middle = balance lower := by
    simpa only [balance_reverse, Int.zero_add, Int.add_zero] using center.total_balance.symm
  have same : (middle.length : Int) % 2 = (lower.length : Int) % 2 := by
    rw [← balance_parity, ← balance_parity, net]
  have evenRays : Even (middle.length + lower.length) := by
    apply Nat.even_iff.mpr
    omega
  have removedLength : removed.length = middle.length + lower.length + 2 := by
    simp only [removed, List.length_append, List.length_singleton, valleyLabels, List.length_map]
    omega
  have counts : removed.countP Junction.switchWalls = middle.length + lower.length := by
    simp only [removed, List.countP_append, List.countP_singleton, Junction.switchWalls, Bool.false_eq_true,
      ite_false, countRayLabels, Nat.zero_add, Nat.add_zero]
  have folded := flatFoldable_of_block_seam leading removed trailing (by simp [trailing]) layout
    (removedLength ▸ evenRays.add (by decide : Even 2)) (counts ▸ evenRays) placement
  apply solveWordCached_of_contracted_triple_descent_valley first left earlier middle lower tail final
    hasLeft hasFinal center
  have read : leading ++ trailing = valleyLabels left ++ [Junction.east] ++ valleyLabels (earlier ++ tail) ++
      [Junction.west] ++ valleyLabels final := by
    simp only [leading, trailing, valleyLabels, List.map_append, List.append_assoc]
  exact read ▸ folded

end MapFolding.GluingCandidate
