import MapFolding.PackedForest

/-! A move across two nested ray pairs for NESNNENSSESSNSSNWSSS. -/

namespace MapFolding.RayDiagram.Sweep.DoubleCut

open GluingCandidate Packed TunnelWallOrder

def w : List Junction :=
  [.north,.east,.south,.north,.north,.east,.north,.south,.south,.east,
   .south,.south,.north,.south,.south,.north,.west,.south,.south,.south]

local instance : NeZero w.length := ⟨by decide⟩

private def rank : Ranking 21 := fun (row,col) =>
  if row = 0 then
    ([14,15,16,19,20,13,12,21,28,5,6,27,22,11,1,32,33,0,41,36,39] : List (Fin 42)).get col
  else
    ([3,30,17,18,29,4,9,24,25,8,7,26,23,10,2,31,34,35,40,37,38] : List (Fin 42)).get col

def original : TunnelWallOrder false w.get :=
  ofStack ((checkStack_iff (Assignment.fromJunctions false w.get) rank).mp (by decide))

def swapBlocks : Swap w := ⟨13,21,29,by decide,by decide,by decide⟩

theorem allowed : swapBlocks.Allowed original.toRank := by
  apply Exchange.allowed_of_check _ _ (fun side => side != .right)
  decide

def repaired := exchanged original swapBlocks allowed

def rays : Finset (Fin w.length) := {0,4}

def src (j : Fin w.length) : Column w := if j = 0 then 1 else 4
def dst (j : Fin w.length) : Column w := if j = 0 then 0 else 5

theorem move : Bundle original repaired (member original swapBlocks true) rays src dst := by
  apply Bundle.of_exchange
  · unfold Ends; decide
  · decide
  · unfold ExitRay Touches member; decide
  · unfold whole member; decide
  · unfold whole member; decide
  · unfold Packed.Facing; decide

theorem improve : Improvement original := by
  refine .bundle move ?_
  decide

theorem scores : nesting original = 41 ∧ nesting repaired = 41 ∧
    splits original = 12 ∧ splits repaired = 4 := by decide

theorem fork : Split original 6 4 ∧ Split original 8 4 ∧
    ¬ (Split original 6 8 ∨ Split original 8 6) := by
  unfold Split Inner InsideTunnel; decide

theorem impossible (y : WordPoint w → Nat) : ¬ Spans original y :=
  fun h => fork.2.2 (h.no_fork fork.1 fork.2.1 (by decide))

/-- Two branches of size two would require eight exits, but the
block has only four. This excludes optimality without counting splits. -/
theorem not_best : ¬ Best original := by
  intro best
  have bound := best.fork_bound move (by decide) (e := swapBlocks) (side := true)
    (by unfold Packed.Facing; decide) (by decide : (4 : Fin w.length) ∈ rays)
    (block_downward (by unfold whole member; decide))
    (by unfold Touches member; decide : Touches (member original swapBlocks true) 6)
    (by unfold Touches member; decide : Touches (member original swapBlocks true) 8)
    fork.1 fork.2.1 (by decide) fork.2.2
  change 2 * (2 + 2) ≤ 4 at bound
  omega

def x (i : WordPoint w) : Nat :=
  ([21,25,28,27,26,25,21,22,23,24,25,24,23,22,21,20,19,18,28,29,30,31] : List Nat).get i

theorem repaired_spans : Spans repaired (walk repaired) := by
  apply Spans.canonical (y := x)
  constructor
  · decide
  · unfold Inner InsideTunnel GapOverlap; decide
  · unfold Inner InsideTunnel; decide
  · unfold Between BetweenTunnels InsideTunnel; decide
  · unfold Inner InsideTunnel IsStation; decide

end MapFolding.RayDiagram.Sweep.DoubleCut
