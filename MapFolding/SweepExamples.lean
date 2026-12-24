import MapFolding.SweepReservations

namespace MapFolding.RayDiagram.Sweep

/-- The S column moves one gap and the N column moves three. Both
charge the same covered gap, whose run extends from 0 to 8. -/
def unequalBatches : List Run :=
  [⟨4,7,3,[(6,.north)]⟩, ⟨7,0,2,[(6,.north),(1,.south)]⟩,
   ⟨0,8,4,[]⟩, ⟨8,2,1,[(6,.north)]⟩, ⟨2,5,0,[(3,.south)]⟩]

def unequalRanks : Ranking 10 := fun (i, j) =>
  if i = 0 then ([12,13,14,11,1,0,15,10,9,6] : List (Fin 20)).get j
  else ([3,18,17,4,2,19,16,5,8,7] : List (Fin 20)).get j

theorem unequal_batches :
    check unequalBatches = true ∧
    constrained unequalBatches ⟨0,8,4,[]⟩ 0 8 = true ∧
    charges unequalBatches ⟨0,8,4,[]⟩ 0 8 = [(6,.north),(1,.south)] ∧
    ValidStack (Assignment.fromJunctions false (word unequalBatches).get) unequalRanks := by
  exact ⟨by decide, by decide, by decide, (checkStack_iff _ _).mp (by decide)⟩

/-- A valid stack may nest the first N inside the last N on both
ends even though they represent distinct steps of the word's level walk. -/
theorem nnn_nested :
    let rank : Ranking 4 := fun (i, j) =>
      if i = 0 then ([2,5,3,4] : List (Fin 8)).get j
      else ([1,6,0,7] : List (Fin 8)).get j
    ValidStack (Assignment.fromJunctions false
      ([.north,.north,.north] : List Junction).get) rank :=
  (checkStack_iff _ _).mp (by decide)

end MapFolding.RayDiagram.Sweep
