import MapFolding.PackedGuarded

/-! NNNNWENWNEN passes the older word test. Its three splits
do not prevent acceptance, because just one ray is guarded. -/

namespace MapFolding.RayDiagram.Sweep.GuardedExample

open GluingCandidate Packed TunnelWallOrder

def w : List Junction :=
  [.north,.north,.north,.north,.west,.east,.north,.west,.north,.east,.north]

private def rank : Ranking 12 := fun (row,col) =>
  if row = 0 then
    ([18,19,16,21,14,23,4,9,7,6,5,8] : List (Fin 24)).get col
  else
    ([17,20,15,22,13,0,3,10,12,1,2,11] : List (Fin 24)).get col

def stack : TunnelWallOrder false w.get :=
  ofStack ((checkStack_iff (Assignment.fromJunctions false w.get) rank).mp (by decide))

theorem split_count : splits stack = 3 := by decide
theorem old_test : ForkPattern w := by decide
theorem guarded_count : (guardedRays w).card = 1 := by decide
theorem new_test : ¬ GuardedFork w := by decide

theorem accepted : solveWordCached w = true :=
  solveWordCached_of_no_guarded stack rfl rfl (by decide) new_test

end MapFolding.RayDiagram.Sweep.GuardedExample
