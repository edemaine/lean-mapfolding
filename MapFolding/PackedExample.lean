import MapFolding.PackedAlignment
import MapFolding.SweepPlacementExample

/-! A positive and a negative test for the same word at minimum nesting. -/

namespace MapFolding.RayDiagram.Sweep.Zigzag

open GluingCandidate Packed TunnelWallOrder

local instance : NeZero w.length := ⟨by decide⟩

theorem split_counts : splits good = 1 ∧ splits bad = 4 := by decide

theorem good_best : Best good := by
  constructor
  · intro t
    change count good ≤ count t
    rw [counts.2]
    exact minimum t
  · intro t _
    rw [split_counts.1]
    have forced := valley_split t (a := 2) (l := 3) (i := 4) (r := 5) (b := 6)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact forced.elim Split.pos Split.pos

theorem fork : Split bad 0 2 ∧ Split bad 4 2 ∧ ¬ (Split bad 0 4 ∨ Split bad 4 0) := by
  unfold Split Inner InsideTunnel
  decide

theorem fork_impossible (y : WordPoint w → Nat) : ¬ Spans bad y :=
  fun h => fork.2.2 (h.no_fork fork.1 fork.2.1 (by decide))

def packed (i : WordPoint w) := ([8,9,10,8,6,7,8,7,6] : List Nat).get i

theorem walk_good : walk good = packed := by
  have values : ∀ i : WordPoint w, walk good i = packed i := by decide
  exact funext values

theorem packed_good : Spans good (walk good) := by
  rw [walk_good]
  constructor
  · decide
  · unfold Inner InsideTunnel GapOverlap; decide
  · unfold Inner InsideTunnel; decide
  · unfold Between BetweenTunnels InsideTunnel; decide
  · unfold Inner InsideTunnel IsStation; decide

theorem accepted_from_stack : solveWordCached w = true := packed_good.solve

end MapFolding.RayDiagram.Sweep.Zigzag
