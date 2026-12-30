import MapFolding.Common.Ranking
import ThreeRowOriginal

/-! Interface to the original three-row definitions from open-mathematics.
Run checks/three_rows.py. The upstream module is loaded in isolation from
the two-row development because each uses the name MapFolding.Cell. -/

namespace MapFolding.Common

variable {n : Nat}

def ofThreeRows (a : MapFolding.Assignment n) : Assignment 3 n
  | .horizontal i j => a.horizontalMountain (i, j)
  | .vertical i j => a.verticalMountain (i, j)

def toThreeRows (a : Assignment 3 n) : MapFolding.Assignment n :=
  ⟨fun ij => a (.horizontal ij.1 ij.2), fun ij => a (.vertical ij.1 ij.2)⟩

theorem of_to_threeRows (a : Assignment 3 n) : ofThreeRows (toThreeRows a) = a := by
  funext s; cases s <;> rfl

theorem to_of_threeRows (a : MapFolding.Assignment n) : toThreeRows (ofThreeRows a) = a := rfl

private def fromThree : MapFolding.Segment n → Segment 3 n
  | .inl (i, j) => .horizontal i j
  | .inr (i, j) => .vertical i j

private def fromSide : MapFolding.Side → Side
  | .top => .top
  | .bottom => .bottom
  | .left => .left
  | .right => .right

private theorem fromSide_inj (x y : MapFolding.Side) : fromSide x = fromSide y ↔ x = y := by
  cases x <;> cases y <;> simp [fromSide]

private theorem orient (x y : Cell 3 n) (s : MapFolding.Side) (b : Bool) :
    let even := (x.1.val + x.2.val) % 2
    let up := b == decide (even = 0)
    let f : MapFolding.Crease n := if even == 0 then
      if b then ⟨x,y,s⟩ else ⟨y,x,s⟩
    else if b then ⟨y,x,s⟩ else ⟨x,y,s⟩
    (if up then x else y) = f.lower ∧ (if up then y else x) = f.upper ∧
      fromSide s = fromSide f.side := by
  dsimp only
  by_cases h : (x.1.val + x.2.val) % 2 = 0 <;> cases b <;> simp [h]

private theorem transport (a : MapFolding.Assignment n) (s : MapFolding.Segment n) :
    lower (ofThreeRows a) (fromThree s) = (a.segment s).lower ∧
    upper (ofThreeRows a) (fromThree s) = (a.segment s).upper ∧
    (fromThree s).side = fromSide (a.segment s).side := by
  let side := match s with
    | .inl (i, _) => if i.val % 2 == 0 then MapFolding.Side.bottom else .top
    | .inr (_, j) => if j.val % 2 == 0 then MapFolding.Side.right else .left
  have hs : (fromThree s).side = fromSide side := by
    rcases s with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [fromThree, Segment.side, side] <;>
      split <;> rfl
  rw [hs]
  have h := orient (fromThree s).first (fromThree s).second side (ofThreeRows a (fromThree s))
  rcases s with ⟨i,j⟩ | ⟨i,j⟩ <;> exact h

private theorem allThree (P : Segment 3 n → Prop) :
    (∀ s, P s) ↔ ∀ e, P (fromThree e) := by
  refine ⟨fun h e => h _, fun h s => ?_⟩
  cases s with
  | horizontal i j => exact h (.inl (i,j))
  | vertical i j => exact h (.inr (i,j))

theorem threeRows_validStack (a : MapFolding.Assignment n) (lt : Cell 3 n → Cell 3 n → Prop) :
    ValidStack (ofThreeRows a) lt ↔ MapFolding.ValidStack a lt := by
  unfold ValidStack MapFolding.ValidStack
  rw [allThree, allThree (fun s => ∀ t : Segment 3 n, s.side = t.side → _)]
  simp only [allThree, (transport a _).1, (transport a _).2.1, (transport a _).2.2,
    fromSide_inj, Alternates, MapFolding.Alternates]

theorem threeRows_iff (a : MapFolding.Assignment n) :
    (∃ lt, MapFolding.ValidStack a lt) ↔ FlatFoldable (ofThreeRows a) :=
  exists_congr fun lt => (threeRows_validStack a lt).symm

theorem threeRows_check_iff (a : MapFolding.Assignment n) (r : Ranking 3 n) :
    MapFolding.check a r = true ↔ checkRanking (ofThreeRows a) r = true := by
  rw [MapFolding.check_iff, checkRanking_iff, ValidRanking, threeRows_validStack]

end MapFolding.Common
