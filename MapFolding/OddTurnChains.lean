import MapFolding.ValleyObstruction

/-! A ray-bounded valley with an odd number of descents and an odd
number of ascents cannot fold. -/

namespace MapFolding.GluingCandidate

open List TunnelWallOrder

/-- A ray, an odd descent chain, an odd ascent chain, and a ray,
occurring as a contiguous factor. -/
def OddTurnChains (w : List Junction) : Prop :=
  ∃ (left right : Junction) (a b : Nat), left.switchWalls = true ∧ right.switchWalls = true ∧
    a % 2 = 1 ∧ b % 2 = 1 ∧
    (left :: (replicate a .east ++ (replicate b .west ++ [right]))) <:+: w

private structure Valley (w : List Junction) where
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

private theorem OddTurnChains.indices {w : List Junction} (bad : OddTurnChains w) : Nonempty (Valley w) := by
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

private def Before (rightward : Bool) (x y : Nat) : Prop :=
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
private structure ChainDrawing (a b : Nat) where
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

private theorem ChainDrawing.impossible {a b : Nat} (s : ChainDrawing a b) (pa : 0 < a) (pb : 0 < b) : False :=
  s.impossible_from 0 0 pa pb (s.bottom.symm ▸ s.rStep 0 pb) (s.bottom ▸ s.lStep 0 pa) s.order

namespace Valley

variable {w : List Junction} (v : Valley w)

private def firstCut : Fin w.length := ⟨v.start, by have := v.bound; omega⟩
private def lastCut : Fin w.length := ⟨v.start + v.a + v.b + 1, v.bound⟩
private def lCut (i : Nat) (hi : i < v.a) : Fin w.length :=
  ⟨v.start + v.a - i, by have := v.bound; omega⟩
private def rCut (j : Nat) (hj : j < v.b) : Fin w.length :=
  ⟨v.start + v.a + 1 + j, by have := v.bound; omega⟩
private def lColumn (i : Nat) : Fin (w.length + 1) :=
  ⟨v.start + v.a + 1 - i, by have := v.bound; omega⟩
private def rColumn (j : Nat) : Fin (w.length + 1) :=
  ⟨v.start + v.a + 1 + min j v.b, by have := v.bound; omega⟩

private theorem right_col_value (j : Nat) (hj : j ≤ v.b) :
    (v.rColumn j).val = v.start + v.a + 1 + j := by simp [rColumn, min_eq_left hj]

private theorem first_ray : (w.get v.firstCut).switchWalls = true := v.firstRay
private theorem last_ray : (w.get v.lastCut).switchWalls = true := v.lastRay
private theorem l_east (i : Nat) (hi : i < v.a) : w.get (v.lCut i hi) = .east := by
  have reads := v.east ⟨v.a - (i + 1), by omega⟩
  have pos : v.start + 1 + (v.a - (i + 1)) = v.start + v.a - i := by omega
  simpa only [lCut, List.get_eq_getElem, pos] using reads
private theorem r_west (j : Nat) (hj : j < v.b) : w.get (v.rCut j hj) = .west := v.west ⟨j, hj⟩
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
private theorem not_flatFoldable (first : Bool) :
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

private def gap (i : Nat) (hi : i ≤ v.a + v.b) : Fin (w.length + 1) :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

private def point (i : Nat) (hi : i ≤ v.a + v.b + 1) : WordPoint w :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

private def cut (i : Nat) (hi : i < v.a + v.b) : Fin w.length :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

@[simp] private theorem cut_before (i : Nat) (hi : i < v.a + v.b) :
    (v.cut i hi).castSucc = v.gap i hi.le := rfl
@[simp] private theorem cut_after (i : Nat) (hi : i < v.a + v.b) :
    (v.cut i hi).succ = v.gap (i + 1) hi := Fin.ext (by simp [cut, gap, Nat.add_assoc])
@[simp] private theorem cut_marker (i : Nat) (hi : i < v.a + v.b) :
    markerPoint (v.cut i hi) = v.point (i + 1) (by omega) :=
  Fin.ext (by simp [cut, point, markerPoint, Nat.add_assoc])
@[simp] private theorem gap_start (i : Nat) (hi : i ≤ v.a + v.b) :
    (v.gap i hi).castSucc = v.point i (by omega) := rfl
@[simp] private theorem gap_finish (i : Nat) (hi : i ≤ v.a + v.b) :
    (v.gap i hi).succ = v.point (i + 1) (by omega) := Fin.ext (by simp [gap, point, Nat.add_assoc])

private theorem cut_east (i : Nat) (hi : i < v.a + v.b) (descent : i < v.a) :
    w.get (v.cut i hi) = .east := v.east ⟨i, descent⟩
private theorem cut_west (i : Nat) (hi : i < v.a + v.b) (ascent : v.a ≤ i) :
    w.get (v.cut i hi) = .west := by
  let j : Fin v.b := ⟨i - v.a, by omega⟩
  have atJ : v.rCut j.val j.isLt = v.cut i hi := Fin.ext (by
    simp only [rCut, cut, j]
    omega)
  exact atJ ▸ v.r_west j.val j.isLt
private theorem cut_turn (i : Nat) (hi : i < v.a + v.b) : (w.get (v.cut i hi)).switchWalls = false := by
  by_cases descent : i < v.a
  · rw [v.cut_east i hi descent]; rfl
  · rw [v.cut_west i hi (Nat.le_of_not_gt descent)]; rfl

private theorem run_number (i : Nat) (hi : i ≤ v.a + v.b) :
    runNumber w (v.start + 1 + i) = runNumber w (v.start + 1) + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have bound : v.start + 1 + i < w.length := by have := v.bound; omega
    have before := ih (by omega)
    have turn := (switchWalls_eq_isRay (v.cut i hi)).symm.trans (v.cut_turn i hi)
    change (toRay w[v.start + 1 + i]).isSome = false at turn
    have s := runNumber_step (word := w) bound
    simp only [turn, Bool.false_eq_true, ite_false, before] at s
    simpa only [Nat.add_assoc] using s

include v in
private theorem not_checked {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) : False := by
  classical
  let top := v.a + v.b
  let X (i : Nat) := if h : i ≤ top + 1 then x (v.point i h) else 0
  let Y (i : Nat) := if h : i ≤ top then height (gapRun w (v.gap i h)) else 0
  have xeq (i : Nat) (hi : i ≤ top + 1) : X i = x (v.point i hi) := dite_eq_left hi
  have yeq (i : Nat) (hi : i ≤ top) : Y i = height (gapRun w (v.gap i hi)) := dite_eq_left hi
  have down (i : Nat) (hi : i < v.a) : Y (i + 1) < Y i := by
    have h : i < top := by omega
    rw [yeq _ h, yeq _ h.le, ← v.cut_before i h, ← v.cut_after i h]
    exact order.east (v.cut i h) (v.cut_east i h hi)
  have up (i : Nat) (hi : i < top) (after : v.a ≤ i) : Y i < Y (i + 1) := by
    rw [yeq _ hi, yeq _ hi.le, ← v.cut_before i hi, ← v.cut_after i hi]
    exact order.west (v.cut i hi) (v.cut_west i hi after)
  have different {i j : Nat} (hi : i ≤ top) (hj : j ≤ top) (ne : i ≠ j) : Y i ≠ Y j := by
    intro same
    rw [yeq i hi, yeq j hj] at same
    have sameRun := congrArg Fin.val (injective same)
    change runNumber w (v.start + 1 + i) = runNumber w (v.start + 1 + j) at sameRun
    rw [v.run_number i hi, v.run_number j hj] at sameRun
    exact ne (Nat.add_left_cancel sameRun)
  let start := runNumber w (v.start + 1)
  have direction (i : Nat) (hi : i ≤ top) :
      Before (decide ((start + i) % 2 = 0)) (X i) (X (i + 1)) := by
    have gapOrder := order.gaps (v.gap i hi)
    have heading : goingRight w (v.gap i hi).val = decide ((start + i) % 2 = 0) := by
      change (runNumber w (v.start + 1 + i) % 2 == 0) = _
      rw [v.run_number i hi]
      exact Bool.eq_iff_iff.mpr (by simp [start])
    rw [xeq _ (by omega), xeq _ (by omega)]
    by_cases even : (start + i) % 2 = 0 <;>
      simpa [Before, gapLeft, gapRight, heading, even] using gapOrder
  let runs := RayDiagram.drawWord x height
  have runAt (i : Nat) (hi : i ≤ top) :
      ∃ r ∈ runs, r.height = Y i ∧ ∀ z ∈ Set.uIcc (X i) (X (i + 1)), r.covers z = true := by
    let g := v.gap i hi
    obtain ⟨r, mem, level, left, right⟩ :=
      RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
    refine ⟨r, mem, level.trans (yeq i hi).symm, ?_⟩
    intro z inside
    have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps g
    rw [← left, ← right] at bounds
    have span := order.gaps g
    rw [xeq i (by omega), xeq (i + 1) (by omega), ← v.gap_start i hi, ← v.gap_finish i hi] at inside
    change z ∈ Set.uIcc (x g.castSucc) (x g.succ) at inside
    simp only [Set.mem_uIcc] at inside
    have cover : r.left ≤ z ∧ z ≤ r.right := by
      cases dir : goingRight w g.val <;>
        simp [gapLeft, gapRight, dir] at bounds span <;> omega
    simp [RayDiagram.Run.covers, cover.1, cover.2]
  have clear (i : Nat) (hi : i < top) (j : Nat) (hj : j ≤ top)
      (between : min (Y i) (Y (i + 1)) < Y j ∧ Y j < max (Y i) (Y (i + 1))) :
      X (i + 1) ∉ Set.uIcc (X j) (X (j + 1)) := by
    intro bounds
    obtain ⟨pair, mem, before, after, atCut⟩ := RayDiagram.turn_pair_at_station order stations (v.cut i hi)
      (v.cut_turn i hi)
    obtain ⟨r, hr, rh, covers⟩ := runAt j hj
    have avoids := RayDiagram.avoids_connector_of_between (RayDiagram.joins_of_check checked mem) hr
      (by simpa only [before, after, rh, v.cut_before, v.cut_after, ← yeq] using between)
    rw [atCut, v.cut_marker, ← xeq] at avoids
    exact avoids (by simpa [RayDiagram.Run.covers] using covers _ bounds)
  have noMarks (i : Nat) (positive : 0 < i) (hi : i < top) {r : RayDiagram.Run}
      (mem : r ∈ runs) (rh : r.height = Y i) (m : RayMatching.Mark) (hm : m ∈ r.marks) : False := by
    have prior : i - 1 < top := by omega
    have next : i - 1 + 1 = i := by omega
    have after : r.height = height (gapRun w (v.cut (i - 1) prior).succ) := by
      simpa only [v.cut_after, next] using rh.trans (yeq i hi.le)
    have before : r.height = height (gapRun w (v.cut i hi).castSucc) := by
      rw [v.cut_before, rh, yeq]
    obtain ⟨j, _, lo, high, _, _⟩ := RayDiagram.mark_between_turns order injective mem
      (v.cut_turn _ prior) (v.cut_turn i hi) after before hm
    change v.start + 1 + (i - 1) < j.val at lo
    change j.val < v.start + 1 + i at high
    omega
  have unmatched {cut : Fin w.length} (ray : (w.get cut).switchWalls = true)
      (i : Nat) (hi : i ≤ top) (sameRun : gapRun w cut.castSucc = gapRun w (v.gap i hi))
      (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y i) :
      x (markerPoint cut) ∉ Set.uIcc (X j) (X (j + 1)) := by
    intro within
    obtain ⟨lower, mem, level, covers⟩ := runAt j hj.le
    have read : (toRay w[cut.val]).isSome = true := (switchWalls_eq_isRay cut).symm.trans ray
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨r, hr, rh, marked⟩ := RayDiagram.drawWord_mark_of_order order read
    have h : lower.height < r.height := by rw [level, rh, sameRun, ← yeq]; exact below
    have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    exact noMarks j positive hj mem level _ (RayDiagram.match_of_matchingRays matched hr mem marked h (covers _ within))
  have noLeft (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y 0) :
      X 0 ∉ Set.uIcc (X j) (X (j + 1)) := by
    rw [xeq 0 (by omega)]
    have mark : v.point 0 (by omega) = markerPoint v.firstCut := rfl
    rw [mark]
    exact unmatched v.first_ray 0 (by omega) (ray_same_run v.firstCut v.first_ray) j positive hj below
  have noRight (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y top) :
      X (top + 1) ∉ Set.uIcc (X j) (X (j + 1)) := by
    rw [xeq (top + 1) le_rfl]
    have mark : v.point (top + 1) le_rfl = markerPoint v.lastCut := Fin.ext (by
      simp [point, lastCut, markerPoint, top]; omega)
    rw [mark]
    have col : v.lastCut.castSucc = v.gap top le_rfl := Fin.ext (by simp [lastCut, gap, top]; omega)
    exact unmatched v.last_ray top le_rfl (congrArg (gapRun w) col) j positive hj below
  have falls {i j : Nat} (ij : i < j) (hj : j ≤ v.a) : Y j < Y i := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := down j (by omega)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ij) with h | rfl
      · exact step.trans (ih h (by omega))
      · exact step
  have rises {i j : Nat} (hi : v.a ≤ i) (ij : i ≤ j) (hj : j ≤ top) : Y i ≤ Y j := by
    induction j with
    | zero => exact (congrArg Y (Nat.eq_zero_of_le_zero ij)).le
    | succ j ih =>
      by_cases eq : i = j + 1
      · rw [eq]
      · exact (ih (by omega) (by omega)).trans (up j (by omega) (by omega)).le
  have aOdd := v.oddA
  have bOdd := v.oddB
  have pa : 0 < v.a := by omega
  have pb : 0 < v.b := by omega
  let forward := decide ((start + v.a) % 2 = 0)
  have lIn : Before forward (X (v.a - (v.a - 1))) (X (v.a - v.a)) := by
    have shape : v.a - (v.a - 1) = 1 := by omega
    rw [shape, Nat.sub_self]
    have reads := direction 0 (by omega)
    by_cases dir : (start + v.a) % 2 = 0
    · have back : start % 2 ≠ 0 := by omega
      simpa [Before, forward, dir, back] using reads
    · have front : start % 2 = 0 := by omega
      simpa [Before, forward, dir, front] using reads
  have rIn : Before forward (X (v.a + v.b + 1)) (X (v.a + (v.b - 1) + 1)) := by
    have shape : v.a + (v.b - 1) + 1 = top := by omega
    rw [shape]
    have reads := direction top le_rfl
    by_cases dir : (start + v.a) % 2 = 0
    · have back : (start + top) % 2 ≠ 0 := by omega
      simpa [Before, forward, dir, back, top] using reads
    · have front : (start + top) % 2 = 0 := by omega
      simpa [Before, forward, dir, front, top] using reads
  let drawing : ChainDrawing v.a v.b :=
    { forward
      lx := fun i => X (v.a - i)
      rx := fun j => X (v.a + j + 1)
      ly := fun i => Y (v.a - i)
      ry := fun j => Y (v.a + j)
      bottom := by simp
      order := by simpa only [Nat.sub_zero, Nat.add_zero] using direction v.a (by omega)
      lStep := fun _ bound => falls (by omega) (by omega)
      rStep := by
        intro j hj
        exact up (v.a + j) (by omega) (by omega)
      different := by
        intro i hi j hj
        exact different (by omega) (by omega) (by omega)
      lClear := by
        intro i hi j hj lower upper
        have risesAt := up (v.a + j) (by omega) (by omega)
        have shape : v.a - (i + 1) + 1 = v.a - i := by omega
        have between := clear (v.a + j) (by omega) (v.a - (i + 1)) (by omega)
          (by rw [min_eq_left risesAt.le, max_eq_right risesAt.le]; exact ⟨lower, upper⟩)
        simpa only [shape, Set.uIcc_comm] using between
      rClear := by
        intro i hi j hj lower upper
        have shape : v.a - (i + 1) + 1 = v.a - i := by omega
        have fallsAt := down (v.a - (i + 1)) (by omega)
        have between := clear (v.a - (i + 1)) (by omega) (v.a + j + 1) (by omega)
          (by rw [min_eq_right fallsAt.le, max_eq_left fallsAt.le, shape]; exact ⟨lower, upper⟩)
        simpa only [shape, Nat.add_assoc] using between
      lInward := by simpa only [Nat.sub_self] using lIn
      rInward := rIn
      lUnmatched := by
        intro i hi j hj lower
        refine ⟨?_, ?_, ?_⟩
        · simpa only [Nat.sub_self, Nat.sub_zero, Nat.add_zero] using
            noLeft v.a pa (by omega) (falls pa le_rfl)
        · intro p hp
          have shape : v.a - (p + 1) + 1 = v.a - p := by omega
          simpa only [Nat.sub_self, shape, Set.uIcc_comm] using
            noLeft (v.a - (p + 1)) (by omega) (by omega) (falls (by omega) (by omega))
        · intro q hq
          have heightBound := rises (i := v.a + q + 1) (j := v.a + j) (by omega) (by omega) (by omega)
          simpa only [Nat.sub_self, Nat.add_assoc] using
            noLeft (v.a + q + 1) (by omega) (by omega) (heightBound.trans_lt (by simpa only [Nat.sub_self] using lower))
      rUnmatched := by
        intro i hi j hj lower
        refine ⟨?_, ?_, ?_⟩
        · have higher := up v.a (by omega) le_rfl
          exact noRight v.a pa (by omega) (higher.trans_le (rises (by omega) (by omega) le_rfl))
        · intro p hp
          have shape : v.a - (p + 1) + 1 = v.a - p := by omega
          have bound : Y (v.a - (p + 1)) ≤ Y (v.a - i) := by
            rcases lt_or_eq_of_le (show v.a - i ≤ v.a - (p + 1) by omega) with lt | eq
            · exact (falls lt (by omega)).le
            · rw [eq]
          simpa only [shape, Set.uIcc_comm] using
            noRight (v.a - (p + 1)) (by omega) (by omega) (bound.trans_lt lower)
        · intro q hq
          have higher := up (v.a + q + 1) (by omega) (by omega)
          simpa only [top, Nat.add_assoc] using noRight (v.a + q + 1) (by omega) (by omega)
            (higher.trans_le (rises (by omega) (by omega) le_rfl)) }
  exact drawing.impossible pa pb

end Valley

/-- A valley whose two chains have odd length is nonfoldable in any context. -/
theorem OddTurnChains.not_flatFoldable {w : List Junction} (bad : OddTurnChains w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨valley⟩ := bad.indices
  exact valley.not_flatFoldable first

/-- The cached solver rules out a valley whose descent and ascent
chains both have odd length. -/
theorem OddTurnChains.solveWordCached_eq_false {w : List Junction} (bad : OddTurnChains w) :
    solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v⟩ := bad.indices
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact v.not_checked order injective stations checked

end MapFolding.GluingCandidate
