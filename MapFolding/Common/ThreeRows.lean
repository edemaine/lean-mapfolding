import MapFolding.Common.Ranking
import MapFolding.ThreeRows.ThreeRowOriginal

/-! Equivalence with Nazeeh Abdul-Hadi's three-row definitions.
The vendored model uses the namespace ThreeRowOriginal so both specialized
cell types can coexist in the same environment. -/

namespace MapFolding.Common

variable {n : Nat}

def ofThreeRows (a : ThreeRowOriginal.Assignment n) : Assignment 3 n
  | .horizontal i j => a.horizontalMountain (i, j)
  | .vertical i j => a.verticalMountain (i, j)

def toThreeRows (a : Assignment 3 n) : ThreeRowOriginal.Assignment n :=
  ⟨fun ij => a (.horizontal ij.1 ij.2), fun ij => a (.vertical ij.1 ij.2)⟩

theorem of_to_threeRows (a : Assignment 3 n) : ofThreeRows (toThreeRows a) = a := by
  funext s; cases s <;> rfl

theorem to_of_threeRows (a : ThreeRowOriginal.Assignment n) : toThreeRows (ofThreeRows a) = a := rfl

private def fromThree : ThreeRowOriginal.Segment n → Segment 3 n
  | .inl (i, j) => .horizontal i j
  | .inr (i, j) => .vertical i j

private def fromSide : ThreeRowOriginal.Side → Side
  | .top => .top
  | .bottom => .bottom
  | .left => .left
  | .right => .right

private theorem fromSide_inj (x y : ThreeRowOriginal.Side) : fromSide x = fromSide y ↔ x = y := by
  cases x <;> cases y <;> simp [fromSide]

private theorem orient (x y : Cell 3 n) (s : ThreeRowOriginal.Side) (b : Bool) :
    let even := (x.1.val + x.2.val) % 2
    let up := b == decide (even = 0)
    let f : ThreeRowOriginal.Crease n := if even == 0 then
      if b then ⟨x,y,s⟩ else ⟨y,x,s⟩
    else if b then ⟨y,x,s⟩ else ⟨x,y,s⟩
    (if up then x else y) = f.lower ∧ (if up then y else x) = f.upper ∧
      fromSide s = fromSide f.side := by
  dsimp only
  by_cases h : (x.1.val + x.2.val) % 2 = 0 <;> cases b <;> simp [h]

private theorem transport (a : ThreeRowOriginal.Assignment n) (s : ThreeRowOriginal.Segment n) :
    lower (ofThreeRows a) (fromThree s) = (a.segment s).lower ∧
    upper (ofThreeRows a) (fromThree s) = (a.segment s).upper ∧
    (fromThree s).side = fromSide (a.segment s).side := by
  let side := match s with
    | .inl (i, _) => if i.val % 2 == 0 then ThreeRowOriginal.Side.bottom else .top
    | .inr (_, j) => if j.val % 2 == 0 then ThreeRowOriginal.Side.right else .left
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

theorem threeRows_validStack (a : ThreeRowOriginal.Assignment n) (lt : Cell 3 n → Cell 3 n → Prop) :
    ValidStack (ofThreeRows a) lt ↔ ThreeRowOriginal.ValidStack a lt := by
  unfold ValidStack ThreeRowOriginal.ValidStack
  rw [allThree, allThree (fun s => ∀ t : Segment 3 n, s.side = t.side → _)]
  simp only [allThree, (transport a _).1, (transport a _).2.1, (transport a _).2.2,
    fromSide_inj, Alternates, ThreeRowOriginal.Alternates]

theorem threeRows_iff (a : ThreeRowOriginal.Assignment n) :
    (∃ lt, ThreeRowOriginal.ValidStack a lt) ↔ FlatFoldable (ofThreeRows a) :=
  exists_congr fun lt => (threeRows_validStack a lt).symm

theorem threeRows_check_iff (a : ThreeRowOriginal.Assignment n) (r : Ranking 3 n) :
    ThreeRowOriginal.check a r = true ↔ checkRanking (ofThreeRows a) r = true := by
  rw [ThreeRowOriginal.check_iff, checkRanking_iff, ValidRanking, threeRows_validStack]

end MapFolding.Common

namespace ThreeRowOriginal
open MapFolding.Common

/-- Derive the original certificate theorem from the rectangular rank construction. -/
theorem exists_rank_iff_validStack {n : Nat} (mv : ThreeRowOriginal.Assignment n) :
    (∃ rank, check mv rank = true) ↔ ∃ below, ThreeRowOriginal.ValidStack mv below := by
  rw [threeRows_iff, flatFoldable_iff_ranking]
  exact exists_congr fun r => (threeRows_check_iff mv r).trans (checkRanking_iff _ _)

end ThreeRowOriginal
