import MapFolding.TunnelLinkOrder
import Mathlib.Order.Interval.Set.UnorderedInterval

/-! Static nonfoldability and abstract chain obstructions for a
ray-bounded valley with odd descent and ascent chains. -/

namespace MapFolding.GluingCandidate

open List TunnelWallOrder

/-- A ray, an odd descent chain, an odd ascent chain, and a ray,
occurring as a contiguous factor. -/
def OddTurnChains (w : List Junction) : Prop :=
  ∃ (left right : Junction) (a b : Nat), left.switchWalls = true ∧ right.switchWalls = true ∧
    a % 2 = 1 ∧ b % 2 = 1 ∧
    (left :: (replicate a .east ++ (replicate b .west ++ [right]))) <:+: w

namespace OddTurnChains.Internal

structure Valley (w : List Junction) where
  start : Nat
  a : Nat
  b : Nat
  oddA : a % 2 = 1
  oddB : b % 2 = 1
  bound : start + a + b + 1 < w.length
  firstRay : (w[start]'(by omega)).switchWalls = true
  east : ∀ i : Fin a, w[start + 1 + i.val]'(by have := i.isLt; omega) = .east
  west : ∀ j : Fin b, w[start + a + 1 + j.val]'(by have := j.isLt; omega) = .west
  lastRay : w[start + a + b + 1].switchWalls = true

theorem indices {w : List Junction} (bad : OddTurnChains w) : Nonempty (Valley w) := by
  obtain ⟨left, right, a, b, rayL, rayR, oddA, oddB, factor⟩ := bad
  let core := left :: (replicate a .east ++ (replicate b .west ++ [right]))
  obtain ⟨start, enough, read⟩ := List.infix_iff_getElem?.mp factor
  have size : core.length = a + b + 2 := by simp [core]; omega
  have fits : a + b + 2 + start ≤ w.length := size ▸ enough
  have letter (i : Nat) (hi : i < core.length) : w[start + i]'(by omega) = core[i] := by
    have eq := read i hi
    rw [Nat.add_comm i start, List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  have tail (i : Nat) (hi : i < a + b + 1) :
      w[start + (i + 1)]'(by omega) = (replicate a .east ++ (replicate b .west ++ [right]))[i]'(by simp; omega) :=
    letter (i + 1) (by omega)
  refine ⟨⟨start, a, b, oddA, oddB, by omega, ?_, ?_, ?_, ?_⟩⟩
  · exact (congrArg Junction.switchWalls (letter 0 (by omega))).trans rayL
  · intro i
    have hi := i.isLt
    have eq := tail i.val (by omega)
    rw [List.getElem_append_left (by simp), List.getElem_replicate] at eq
    simpa only [Nat.add_assoc, Nat.add_comm 1 i.val] using eq
  · intro j
    have hj := j.isLt
    have eq := tail (a + j.val) (by omega)
    simp only [List.getElem_append_right (by simp : (replicate a Junction.east).length ≤ a + j.val),
      List.length_replicate, Nat.add_sub_cancel_left] at eq
    rw [List.getElem_append_left (by simp), List.getElem_replicate] at eq
    simpa only [Nat.add_assoc, Nat.add_comm 1 j.val] using eq
  · have eq := tail (a + b) (by omega)
    simp only [List.getElem_append_right (by simp : (replicate a Junction.east).length ≤ a + b),
      List.length_replicate, Nat.add_sub_cancel_left, List.getElem_append_right (by simp : (replicate b Junction.west).length ≤ b),
      Nat.sub_self, List.getElem_cons_zero] at eq
    simpa only [Nat.add_assoc] using (congrArg Junction.switchWalls eq).trans rayR

/-- The two chains, ordered from the bottom, would interleave as arcs
on two pages. The endpoint rays close their respective pages. -/
private structure ChainOrder (a b : Nat) where
  l : Nat → Nat
  r : Nat → Nat
  bottom : l 0 = r 0
  lStep : ∀ i < a, l i < l (i + 1)
  rStep : ∀ j < b, r j < r (j + 1)
  distinct : ∀ i ≤ a, ∀ j ≤ b, 0 < i ∨ 0 < j → l i ≠ r j
  lEnd : ∀ j < b, j % 2 = 0 → r j < l a → l a < r (j + 1) → False
  rEnd : ∀ i < a, i % 2 = 0 → l i < r b → r b < l (i + 1) → False
  lCross : ∀ i < a, ∀ j < b, i % 2 ≠ j % 2 →
    r j < l i → l i < r (j + 1) → r (j + 1) < l (i + 1) → False
  rCross : ∀ i < a, ∀ j < b, i % 2 ≠ j % 2 →
    l i < r j → r j < l (i + 1) → l (i + 1) < r (j + 1) → False

private theorem ChainOrder.impossible_from {a b : Nat} (s : ChainOrder a b)
    (oddA : a % 2 = 1) (oddB : b % 2 = 1) (i j : Nat) (ia : i < a) (jb : j < b)
    (evenI : i % 2 = 0) (evenJ : j % 2 = 0)
    (passL : s.r j < s.l (i + 1)) (passR : s.l i < s.r (j + 1)) : False := by
  rcases lt_or_gt_of_ne (s.distinct (i + 1) (by omega) (j + 1) (by omega) (Or.inl (by omega))) with lNext | rNext
  · by_cases atEnd : i + 1 = a
    · exact s.lEnd j jb evenJ (atEnd ▸ passL) (atEnd ▸ lNext)
    have more : i + 1 < a := by omega
    have next : s.l (i + 2) < s.r (j + 1) := by
      rcases lt_or_gt_of_ne (s.distinct (i + 2) (by omega) (j + 1) (by omega) (Or.inl (by omega))) with lt | gt
      · exact lt
      · exact (s.lCross (i + 1) more j jb (by omega) passL lNext gt).elim
    exact s.impossible_from oddA oddB (i + 2) j (by omega) jb (by omega) evenJ
      (passL.trans ((s.lStep _ more).trans (s.lStep (i + 2) (by omega)))) next
  · by_cases atEnd : j + 1 = b
    · exact s.rEnd i ia evenI (atEnd ▸ passR) (atEnd ▸ rNext)
    have more : j + 1 < b := by omega
    have next : s.r (j + 2) < s.l (i + 1) := by
      rcases lt_or_gt_of_ne (s.distinct (i + 1) (by omega) (j + 2) (by omega) (Or.inl (by omega))) with lt | gt
      · exact (s.rCross i ia (j + 1) more (by omega) passR rNext lt).elim
      · exact gt
    exact s.impossible_from oddA oddB i (j + 2) ia (by omega) evenI (by omega)
      next (passR.trans ((s.rStep _ more).trans (s.rStep (j + 2) (by omega))))
termination_by a + b - (i + j)
decreasing_by all_goals omega

private theorem ChainOrder.impossible {a b : Nat} (s : ChainOrder a b) (oddA : a % 2 = 1) (oddB : b % 2 = 1) :
    False :=
  s.impossible_from oddA oddB 0 0 (by omega) (by omega) rfl rfl
    (s.bottom ▸ s.lStep 0 (by omega)) (s.bottom.symm ▸ s.rStep 0 (by omega))

def Before (rightward : Bool) (x y : Nat) : Prop :=
  if rightward then x < y else y < x

private theorem before_move_left {dir : Bool} {x y z : Nat}
    (before : Before dir x y) (away : y ∉ Set.uIcc x z) : Before dir z y := by
  cases dir <;> simp [Before, Set.mem_uIcc] at * <;> omega

private theorem before_move_right {dir : Bool} {x y z : Nat}
    (before : Before dir x y) (away : x ∉ Set.uIcc y z) : Before dir x z := by
  cases dir <;> simp [Before, Set.mem_uIcc] at * <;> omega

private theorem same_side_of_avoiding_chain (x : Nat → Nat) (i z : Nat)
    (away : ∀ p < i, z ∉ Set.uIcc (x p) (x (p + 1))) : x 0 < z ↔ x i < z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (fun p hp => away p (hp.trans (Nat.lt_succ_self _)))]
    have edge := away i (Nat.lt_succ_self _)
    simp only [Set.mem_uIcc] at edge
    omega

private theorem base_and_chains_cover {dir : Bool} {l r : Nat → Nat} {i j z : Nat}
    (left : Before dir (l i) z) (right : Before dir z (r j))
    (base : z ∉ Set.uIcc (l 0) (r 0))
    (avoidL : ∀ p < i, z ∉ Set.uIcc (l p) (l (p + 1)))
    (avoidR : ∀ q < j, z ∉ Set.uIcc (r q) (r (q + 1))) : False := by
  have sidesL := same_side_of_avoiding_chain l i z avoidL
  have sidesR := same_side_of_avoiding_chain r j z avoidR
  cases dir <;> simp [Before, Set.mem_uIcc] at * <;> omega

/-- Stations of the two branches below the rays, numbered upwards
from the common lowest run. -/
structure ChainDrawing (a b : Nat) where
  forward : Bool
  lx : Nat → Nat
  rx : Nat → Nat
  ly : Nat → Nat
  ry : Nat → Nat
  bottom : ly 0 = ry 0
  order : Before forward (lx 0) (rx 0)
  lStep : ∀ i < a, ly i < ly (i + 1)
  rStep : ∀ j < b, ry j < ry (j + 1)
  different : ∀ i < a, ∀ j < b, ly (i + 1) ≠ ry (j + 1)
  lClear : ∀ i < a, ∀ j < b, ry j < ly (i + 1) → ly (i + 1) < ry (j + 1) →
    rx j ∉ Set.uIcc (lx i) (lx (i + 1))
  rClear : ∀ i < a, ∀ j < b, ly i < ry (j + 1) → ry (j + 1) < ly (i + 1) →
    lx i ∉ Set.uIcc (rx j) (rx (j + 1))
  lInward : Before forward (lx (a - 1)) (lx a)
  rInward : Before forward (rx b) (rx (b - 1))
  lUnmatched : ∀ i < a, ∀ j < b, ry j < ly a →
    lx a ∉ Set.uIcc (lx 0) (rx 0) ∧
    (∀ p < i, lx a ∉ Set.uIcc (lx p) (lx (p + 1))) ∧
    (∀ q < j, lx a ∉ Set.uIcc (rx q) (rx (q + 1)))
  rUnmatched : ∀ i < a, ∀ j < b, ly i < ry b →
    rx b ∉ Set.uIcc (lx 0) (rx 0) ∧
    (∀ p < i, rx b ∉ Set.uIcc (lx p) (lx (p + 1))) ∧
    (∀ q < j, rx b ∉ Set.uIcc (rx q) (rx (q + 1)))

private theorem ChainDrawing.impossible_from {a b : Nat} (s : ChainDrawing a b)
    (i j : Nat) (hi : i < a) (hj : j < b)
    (lowL : s.ly i < s.ry (j + 1)) (lowR : s.ry j < s.ly (i + 1))
    (ordered : Before s.forward (s.lx i) (s.rx j)) : False := by
  rcases lt_or_gt_of_ne (s.different i hi j hj) with lNext | rNext
  · have next := before_move_left ordered (s.lClear i hi j hj lowR lNext)
    by_cases endL : i + 1 = a
    · have bounds : i = a - 1 := by omega
      have inward : Before s.forward (s.lx i) (s.lx a) := bounds.symm ▸ s.lInward
      obtain ⟨base, left, right⟩ := s.lUnmatched i hi j hj (endL ▸ lowR)
      exact base_and_chains_cover inward (endL ▸ next) base left right
    exact s.impossible_from (i + 1) j (by omega) hj lNext (lowR.trans (s.lStep _ (by omega))) next
  · have next := before_move_right ordered (s.rClear i hi j hj lowL rNext)
    by_cases endR : j + 1 = b
    · have bounds : j = b - 1 := by omega
      have inward : Before s.forward (s.rx b) (s.rx j) := bounds.symm ▸ s.rInward
      obtain ⟨base, left, right⟩ := s.rUnmatched i hi j hj (endR ▸ lowL)
      exact base_and_chains_cover (endR ▸ next) inward base left right
    exact s.impossible_from i (j + 1) hi (by omega) (lowL.trans (s.rStep _ (by omega))) rNext next
termination_by a + b - (i + j)
decreasing_by all_goals omega

theorem ChainDrawing.impossible {a b : Nat} (s : ChainDrawing a b) (pa : 0 < a) (pb : 0 < b) : False :=
  s.impossible_from 0 0 pa pb (s.bottom.symm ▸ s.rStep 0 pb) (s.bottom ▸ s.lStep 0 pa) s.order

namespace Valley

variable {w : List Junction} (v : Valley w)

def firstCut : Fin w.length := ⟨v.start, by have := v.bound; omega⟩
def lastCut : Fin w.length := ⟨v.start + v.a + v.b + 1, v.bound⟩
private def lCut (i : Nat) (hi : i < v.a) : Fin w.length :=
  ⟨v.start + v.a - i, by have := v.bound; omega⟩
def rCut (j : Nat) (hj : j < v.b) : Fin w.length :=
  ⟨v.start + v.a + 1 + j, by have := v.bound; omega⟩
private def lColumn (i : Nat) : Fin (w.length + 1) :=
  ⟨v.start + v.a + 1 - i, by have := v.bound; omega⟩
private def rColumn (j : Nat) : Fin (w.length + 1) :=
  ⟨v.start + v.a + 1 + min j v.b, by have := v.bound; omega⟩

private theorem right_col_value (j : Nat) (hj : j ≤ v.b) :
    (v.rColumn j).val = v.start + v.a + 1 + j := by simp [rColumn, min_eq_left hj]

theorem first_ray : (w.get v.firstCut).switchWalls = true := v.firstRay
theorem last_ray : (w.get v.lastCut).switchWalls = true := v.lastRay
private theorem l_east (i : Nat) (hi : i < v.a) : w.get (v.lCut i hi) = .east := by
  have reads := v.east ⟨v.a - (i + 1), by omega⟩
  have pos : v.start + 1 + (v.a - (i + 1)) = v.start + v.a - i := by omega
  simpa only [lCut, List.get_eq_getElem, pos] using reads
theorem r_west (j : Nat) (hj : j < v.b) : w.get (v.rCut j hj) = .west := v.west ⟨j, hj⟩
private theorem l_turn (i : Nat) (hi : i < v.a) : (w.get (v.lCut i hi)).switchWalls = false := by
  rw [v.l_east]
  rfl
private theorem r_turn (j : Nat) (hj : j < v.b) : (w.get (v.rCut j hj)).switchWalls = false := by
  rw [v.r_west]
  rfl

private theorem l_inner (i : Nat) (hi : i < v.a) : turnInner w.get (v.lCut i hi) = v.lColumn i := by
  rw [turnInner, v.l_east, ite_eq_left rfl]
  apply Fin.ext
  simp only [lCut, lColumn, Fin.val_succ]
  omega
private theorem l_outer (i : Nat) (hi : i < v.a) : turnOuter w.get (v.lCut i hi) = v.lColumn (i + 1) := by
  rw [turnOuter, v.l_east, ite_eq_left rfl]
  apply Fin.ext
  simp only [lCut, lColumn, Fin.val_castSucc]
  omega
private theorem r_inner (j : Nat) (hj : j < v.b) : turnInner w.get (v.rCut j hj) = v.rColumn j := by
  rw [turnInner, v.r_west, ite_eq_right (by decide : Junction.west ≠ .east)]
  apply Fin.ext
  simp [rCut, rColumn, min_eq_left hj.le]
private theorem r_outer (j : Nat) (hj : j < v.b) : turnOuter w.get (v.rCut j hj) = v.rColumn (j + 1) := by
  rw [turnOuter, v.r_west, ite_eq_right (by decide : Junction.west ≠ .east)]
  apply Fin.ext
  simp [rCut, rColumn, min_eq_left (Nat.succ_le_of_lt hj), Nat.add_assoc]

private theorem l_bottom : v.lColumn 0 = v.rColumn 0 := Fin.ext (by simp [lColumn, rColumn])

private theorem l_top : v.lColumn v.a = v.firstCut.succ := Fin.ext (by simp [lColumn, firstCut]; omega)
private theorem r_top : v.rColumn v.b = v.lastCut.castSucc := Fin.ext (by simp [rColumn, lastCut]; omega)

private theorem columns_ne {i j : Nat} (hj : j ≤ v.b) (pos : 0 < i ∨ 0 < j) :
    v.lColumn i ≠ v.rColumn j := by
  intro equal
  have same := congrArg Fin.val equal
  rw [v.right_col_value j hj] at same
  simp only [lColumn] at same
  omega

private theorem same_side {i j : Nat} (hi : i < v.a) (hj : j < v.b) (side : i % 2 ≠ j % 2) :
    (v.lCut i hi).val % 2 = (v.rCut j hj).val % 2 := by
  have := v.oddA
  simp only [lCut, rCut]
  omega

private theorem opposite_cuts {i j : Nat} (hi : i < v.a) (hj : j < v.b) :
    v.lCut i hi ≠ v.rCut j hj := by
  intro equal
  have same := congrArg Fin.val equal
  simp only [lCut, rCut] at same
  omega

private theorem ordered_of_same_point {first : Bool} (layout : TunnelWallOrder first w.get)
    {i j : Fin (w.length + 1)} {x : Nat}
    (iHas : (wallInterval layout.wallRank i).1 ≤ x ∧ x ≤ (wallInterval layout.wallRank i).2)
    (jHas : (wallInterval layout.wallRank j).1 ≤ x ∧ x ≤ (wallInterval layout.wallRank j).2)
    (lt : (wallInterval layout.wallRank i).2 < (wallInterval layout.wallRank j).2) :
    InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j) := by
  have ne : i ≠ j := fun e => lt.ne (congrArg (fun q => (wallInterval layout.wallRank q).2) e)
  rcases layout.laminar ne with h | h | h | h
  · exact False.elim ((Nat.not_lt_of_ge (jHas.1.trans iHas.2)) h)
  · exact False.elim ((Nat.not_lt_of_ge (iHas.1.trans jHas.2)) h)
  · exact h
  · exact False.elim (lt.asymm h.2)

include v in
theorem not_flatFoldable (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  let t := wallInterval layout.wallRank
  let l := fun i => t (v.lColumn i)
  let r := fun j => t (v.rColumn j)
  have bottom : l 0 = r 0 := congrArg t v.l_bottom
  have lNest (i : Nat) (hi : i < v.a) : InsideTunnel (l i) (l (i + 1)) := by
    simpa only [v.l_inner, v.l_outer] using layout.turn_inner_inside (v.lCut i hi) (v.l_turn i hi)
  have rNest (j : Nat) (hj : j < v.b) : InsideTunnel (r j) (r (j + 1)) := by
    simpa only [v.r_inner, v.r_outer] using layout.turn_inner_inside (v.rCut j hj) (v.r_turn j hj)
  have lHas (i : Nat) (hi : i ≤ v.a) : (l i).1 ≤ (l 0).1 ∧ (l 0).1 ≤ (l i).2 := by
    induction i with
    | zero => exact ⟨le_rfl, (layout.ordered (v.lColumn 0)).le⟩
    | succ i ih =>
      have ⟨lo, high⟩ := ih (by omega)
      exact ⟨(lNest i (by omega)).1.le.trans lo, high.trans (lNest i (by omega)).2.le⟩
  have rHas (j : Nat) (hj : j ≤ v.b) : (r j).1 ≤ (l 0).1 ∧ (l 0).1 ≤ (r j).2 := by
    rw [bottom]
    induction j with
    | zero => exact ⟨le_rfl, (layout.ordered (v.rColumn 0)).le⟩
    | succ j ih =>
      have ⟨lo, high⟩ := ih (by omega)
      exact ⟨(rNest j (by omega)).1.le.trans lo, high.trans (rNest j (by omega)).2.le⟩
  have lr {i j : Nat} (hi : i ≤ v.a) (hj : j ≤ v.b) (lt : (l i).2 < (r j).2) : InsideTunnel (l i) (r j) :=
    ordered_of_same_point layout (lHas i hi) (rHas j hj) lt
  have rl {i j : Nat} (hi : i ≤ v.a) (hj : j ≤ v.b) (lt : (r j).2 < (l i).2) : InsideTunnel (r j) (l i) :=
    ordered_of_same_point layout (rHas j hj) (lHas i hi) lt
  have different (i j : Fin w.length) (ray : (w.get i).switchWalls = true)
      (turn : (w.get j).switchWalls = false) : i ≠ j := fun eq => Bool.noConfusion ((eq ▸ ray).symm.trans turn)
  let s : ChainOrder v.a v.b :=
    { l := fun i => (l i).2
      r := fun j => (r j).2
      bottom := congrArg Prod.snd bottom
      lStep := fun i hi => (lNest i hi).2
      rStep := fun j hj => (rNest j hj).2
      distinct := fun _ _ _ hj pos eq => v.columns_ne hj pos
        (congrArg Prod.snd (layout.distinct (Fin.ext eq)))
      lEnd := by
        intro j hj even below above
        have parity : v.firstCut.val % 2 = (v.rCut j hj).val % 2 := by
          have := v.oddA
          simp only [firstCut, rCut]
          omega
        have move := layout.same_side_ray_turn_force_inside
          (different _ _ v.first_ray (v.r_turn j hj)) parity v.first_ray (v.r_turn j hj)
          (Or.inr v.l_top) (by simpa only [v.r_inner] using rl le_rfl hj.le below)
        rw [v.r_outer] at move
        exact above.asymm move.2
      rEnd := by
        intro i hi even below above
        have parity : v.lastCut.val % 2 = (v.lCut i hi).val % 2 := by
          have := v.oddB
          simp only [lastCut, lCut]
          omega
        have move := layout.same_side_ray_turn_force_inside
          (different _ _ v.last_ray (v.l_turn i hi)) parity v.last_ray (v.l_turn i hi)
          (Or.inl v.r_top) (by simpa only [v.l_inner] using lr hi.le le_rfl below)
        rw [v.l_outer] at move
        exact above.asymm move.2
      lCross := by
        intro i hi j hj side below middle above
        have move := layout.same_side_turns_force_inside
          (v.opposite_cuts hi hj) (v.same_side hi hj side) (v.l_turn i hi) (v.r_turn j hj)
          (by simpa only [v.r_outer, v.l_outer] using rl hi hj above)
          (by simpa only [v.l_inner, v.r_outer] using lr hi.le hj middle)
        rw [v.l_inner, v.r_inner] at move
        exact below.asymm move.2
      rCross := by
        intro i hi j hj side below middle above
        have move := layout.same_side_turns_force_inside
          (v.opposite_cuts hi hj).symm (v.same_side hi hj side).symm (v.r_turn j hj) (v.l_turn i hi)
          (by simpa only [v.r_outer, v.l_outer] using lr hi hj above)
          (by simpa only [v.r_inner, v.l_outer] using rl hi hj.le middle)
        rw [v.l_inner, v.r_inner] at move
        exact below.asymm move.2 }
  exact s.impossible v.oddA v.oddB

end Valley

end OddTurnChains.Internal

end MapFolding.GluingCandidate
