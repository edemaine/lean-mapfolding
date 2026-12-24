import MapFolding.PackedCut
import MapFolding.PackedExample

/-! Repair the impossible minimum-nesting stack of NWNENWN by two
slides and a neutral reorder, without changing the nesting count. -/

namespace MapFolding.RayDiagram.Sweep.Zigzag

open GluingCandidate Packed TunnelWallOrder

local instance : NeZero w.length := ⟨by decide⟩

def firstSwap : Swap w := ⟨7,9,13,by decide,by decide,by decide⟩

theorem first_allowed : firstSwap.Allowed bad.toRank := by
  apply Exchange.allowed_of_check _ _ (fun side => side != .right)
  decide

theorem first_slide : Slide bad firstSwap true 2 3 := by
  apply slide_of_bounds
  · unfold whole member; decide
  · unfold whole member; decide
  · unfold Packed.Facing; decide

theorem first_cut : Cut bad firstSwap true 2 2 3 := by
  refine ⟨rfl,.inl ⟨rfl,rfl⟩,first_slide,?_,?_⟩
  · intro i page b
    refine link_of_facing (side := true) rfl (.inl ⟨rfl,rfl⟩) ?_ page b
    intro x
    change (7 ≤ x ∧ x < 9) ↔ (x = 8 ∨ x = 7 ∨ BetweenWalls 8 7 x)
    unfold BetweenWalls; omega
  · unfold member; decide

theorem not_best : ¬ Best bad := by
  intro best
  have bound := best.cut first_cut
  change 2 * 2 ≤ 2 at bound
  omega

def middle := exchanged bad firstSwap first_allowed

def reorder : Swap w := ⟨1,3,11,by decide,by decide,by decide⟩

theorem reorder_allowed : reorder.Allowed middle.toRank := by
  apply Exchange.allowed_of_check _ _ (fun side => side == .right)
  decide

def exposed := exchanged middle reorder reorder_allowed

theorem exposed_cost : nesting exposed = nesting middle ∧ splits exposed = splits middle := by
  apply reorder_cost
  unfold whole member
  decide

def lastSwap : Swap w := ⟨9,11,13,by decide,by decide,by decide⟩

theorem last_slide : Slide exposed lastSwap false 3 2 := by
  apply slide_of_bounds
  · unfold whole member; decide
  · unfold whole member; decide
  · unfold Packed.Facing; decide

theorem last_cut : Cut exposed lastSwap false 2 3 2 := by
  refine ⟨rfl,.inr ⟨rfl,rfl⟩,last_slide,?_,?_⟩
  · intro i page b
    refine link_of_facing (side := false) rfl (.inr ⟨rfl,rfl⟩) ?_ page b
    intro x
    change (11 ≤ x ∧ x < 13) ↔ (x = 11 ∨ x = 12 ∨ BetweenWalls 11 12 x)
    unfold BetweenWalls; omega
  · unfold member; decide

theorem improve_middle : Improvement middle := by
  refine .reorder reorder_allowed ?_ (.strict last_cut ?_)
  · unfold whole member; decide
  · decide

theorem middle_not_best : ¬ Best middle := improve_middle.not_best

def repaired := exchanged exposed lastSwap last_cut.allowed

theorem repair_counts : nesting middle = 8 ∧ splits middle = 2 ∧
    nesting repaired = 8 ∧ splits repaired = 1 := by decide

private theorem eq_of_ranks {s t : TunnelWallOrder false w.get}
    (h : s.wallRank = t.wallRank) : s = t := by
  cases s
  cases t
  cases h
  rfl

theorem repaired_eq : repaired = good := by
  apply eq_of_ranks
  have h : ∀ p : Bool × Column w, repaired.wallRank p = good.wallRank p := by decide
  exact funext h

theorem repaired_spans : Spans repaired (walk repaired) := repaired_eq.symm ▸ packed_good

end MapFolding.RayDiagram.Sweep.Zigzag
