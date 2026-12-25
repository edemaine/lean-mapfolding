import MapFolding.PackedReturnShade

/-! Zone-free jump formula for `visitShade`: for any two rays `i < j` and any
word step `Ends k a b` with both endpoints outside `InVisit i j`,
`visitShade s i j (wallAt s f a) + visitShade s i j (wallAt s g b) =
  splitBit s k i + splitBit s k j` in `ZMod 2`.
In particular, when both `i` and `j` are terminal rays, `visitShade s i j` is
constant across the entire prefix `≤ i` and across the entire suffix `> j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v : Column w} {i j k m : Fin w.length} {d f g f1 f2 : Bool}

open Classical in
/-- Indicator in `ZMod 2` for whether ray `k` splits across ray `j`. -/
noncomputable def splitBit (s : TunnelWallOrder first w.get) (k j : Fin w.length) : ZMod 2 :=
  if Split s k j then 1 else 0

private instance decidableBetweenWallsIS (u v t : Nat) : Decidable (BetweenWalls u v t) := by
  unfold BetweenWalls
  infer_instance

private instance decidableInnerIS (s : TunnelWallOrder first w.get) (a b : Column w) :
    Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

private theorem zmod2_eq_of_add_eq_zero_IS {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y h
  decide

/-- Zone-free two-wall between-walls parity identity: for any column `c` distinct
from both `a` and `b`, the parity of walls of `c` lying between `wallAt s f1 a`
and `wallAt s f2 b` equals `[Inner s a c] + [Inner s b c]` in `ZMod 2`. -/
theorem two_walls_between_eq_inner_add (ha : a ≠ c) (hb : b ≠ c)
    (t1 t2 : Nat) (ht1 : t1 = wallAt s f1 a) (ht2 : t2 = wallAt s f2 b) :
    (if BetweenWalls t1 t2 (wallAt s false c) then (1 : ZMod 2) else 0) +
    (if BetweenWalls t1 t2 (wallAt s true c) then (1 : ZMod 2) else 0) =
      (if Inner s a c then (1 : ZMod 2) else 0) +
      (if Inner s b c then (1 : ZMod 2) else 0) := by
  have h0a : wallAt s false c ≠ t1 := ht1 ▸ wall_diff s ha.symm false f1
  have h1a : wallAt s true c ≠ t1 := ht1 ▸ wall_diff s ha.symm true f1
  have h0b : wallAt s false c ≠ t2 := ht2 ▸ wall_diff s hb.symm false f2
  have h1b : wallAt s true c ≠ t2 := ht2 ▸ wall_diff s hb.symm true f2
  rw [← lt_add_lt_eq_between_left h0a h0b, ← lt_add_lt_eq_between_left h1a h1b]
  have hord : wallAt s false c < wallAt s true c := s.ordered c
  have one : ∀ {x : Column w} {fx : Bool} {tx : Nat}, x ≠ c → tx = wallAt s fx x →
      (if wallAt s false c < tx then (1 : ZMod 2) else 0) +
      (if wallAt s true c < tx then (1 : ZMod 2) else 0) =
        if Inner s x c then (1 : ZMod 2) else 0 := by
    intro x fx tx hx htx
    have h0 : wallAt s false c ≠ tx := htx ▸ wall_diff s hx.symm false fx
    have h1 : wallAt s true c ≠ tx := htx ▸ wall_diff s hx.symm true fx
    have hbt : BetweenWalls (wallAt s false c) (wallAt s true c) tx ↔ Inner s x c := by
      rw [htx, wall_inside_iff]
    simp only [← hbt]
    unfold BetweenWalls
    split_ifs <;> first | decide | omega
  calc
    ((if wallAt s false c < t1 then (1 : ZMod 2) else 0) +
     (if wallAt s false c < t2 then (1 : ZMod 2) else 0)) +
    ((if wallAt s true c < t1 then (1 : ZMod 2) else 0) +
     (if wallAt s true c < t2 then (1 : ZMod 2) else 0))
      = ((if wallAt s false c < t1 then (1 : ZMod 2) else 0) +
         (if wallAt s true c < t1 then (1 : ZMod 2) else 0)) +
        ((if wallAt s false c < t2 then (1 : ZMod 2) else 0) +
         (if wallAt s true c < t2 then (1 : ZMod 2) else 0)) := by ring
    _ = (if Inner s a c then (1 : ZMod 2) else 0) +
        (if Inner s b c then (1 : ZMod 2) else 0) := by
          rw [one ha ht1, one hb ht2]

/-- On a ray `m` with endpoint `c`, the page-gated parity
`[Inner s a c] + [Inner s b c]` along `Ends k a b` equals `splitBit s k m`. -/
theorem boundary_inner_add_eq_splitBit (rm : (w.get m).switchWalls = true)
    (em : Ends m c v) (e : Ends k a b) :
    (if k.val % 2 = m.val % 2 then
      (if Inner s a c then (1 : ZMod 2) else 0) +
      (if Inner s b c then (1 : ZMod 2) else 0)
     else 0) = splitBit s k m := by
  unfold splitBit
  by_cases hp : k.val % 2 = m.val % 2
  · simp only [hp, ↓reduceIte]
    by_cases ha : Inner s a c <;> by_cases hb : Inner s b c
    · have hno : ¬ Split s k m := by
        intro sp
        have nb := sp.not_both (em.imp And.left And.left)
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nb ha hb
        · exact nb hb ha
      simp only [ha, hb, hno, ↓reduceIte]
      decide
    · have hsp : Split s k m := split_of_exit e ha hb em hp rm
      simp [ha, hb, hsp]
    · have hsp : Split s k m := split_of_exit e.reverse hb ha em hp rm
      simp [ha, hb, hsp]
    · have hno : ¬ Split s k m := by
        intro sp
        have one := sp.one_in em
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact one.elim ha hb
        · exact one.elim hb ha
      simp [ha, hb, hno]
  · have hno : ¬ Split s k m := fun sp => hp sp.2.2.1
    simp [hp, hno]

/-- Page-gated boundary inner-parity change vanishes whenever both endpoints of
the step agree on `Inner s · c`. -/
theorem boundary_inner_add_eq_zero_of_iff (hiff : Inner s a c ↔ Inner s b c) :
    (if k.val % 2 = m.val % 2 then
      (if Inner s a c then (1 : ZMod 2) else 0) +
      (if Inner s b c then (1 : ZMod 2) else 0)
     else 0) = 0 := by
  by_cases hp : k.val % 2 = m.val % 2
  · simp only [hp, ↓reduceIte]
    by_cases ha : Inner s a c
    · have hb : Inner s b c := hiff.mp ha
      simp only [ha, hb, ↓reduceIte]
      decide
    · have hb : ¬ Inner s b c := mt hiff.mpr ha
      simp only [ha, hb, ↓reduceIte, add_zero]
  · simp [hp]

/-- Raw zone-free jump formula for `visitShade`: for any two steps `i < j`
(rays or turns) and any word step `Ends k a b` with both endpoints outside
`InVisit i j`, the sum of `visitShade s i j` at any walls of `a` and `b` equals
the sum of page-gated boundary inner-parity changes at `i.succ` and `j.castSucc`. -/
theorem visitShade_jump_raw (lt : i.val < j.val)
    (e : Ends k a b) (ha : ¬ InVisit i j a) (hb : ¬ InVisit i j b) (f g : Bool) :
    visitShade s i j (wallAt s f a) + visitShade s i j (wallAt s g b) =
      (if k.val % 2 = i.val % 2 then
        (if Inner s a i.succ then (1 : ZMod 2) else 0) +
        (if Inner s b i.succ then (1 : ZMod 2) else 0)
       else 0) +
      (if k.val % 2 = j.val % 2 then
        (if Inner s a j.castSucc then (1 : ZMod 2) else 0) +
        (if Inner s b j.castSucc then (1 : ZMod 2) else 0)
       else 0) := by
  have hwf : visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s false a) := by
    cases f
    · rfl
    · exact (visitShade_wall_indep ha).symm
  have hwg : visitShade s i j (wallAt s g b) =
      visitShade s i j (wallAt s (false ^^ (w.get k).switchWalls) b) := by
    cases g <;> cases (w.get k).switchWalls
    · rfl
    · exact visitShade_wall_indep hb
    · exact (visitShade_wall_indep hb).symm
    · rfl
  rw [hwf, hwg]
  have hLmem : InVisit i j i.succ :=
    ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hRmem : InVisit i j j.castSucc :=
    ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have haL : a ≠ i.succ := fun eq => ha (eq ▸ hLmem)
  have hbL : b ≠ i.succ := fun eq => hb (eq ▸ hLmem)
  have haR : a ≠ j.castSucc := fun eq => ha (eq ▸ hRmem)
  have hbR : b ≠ j.castSucc := fun eq => hb (eq ▸ hRmem)
  let P : Nat → ZMod 2 := fun x =>
    if BetweenWalls (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) x
    then 1 else 0
  have hadd := visitShade_add_eq_between_sum ha hb
    (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b) rfl rfl
  rw [strand_between_sum lt e ha hb false false,
      strand_between_sum lt e ha hb true false] at hadd
  have hsideL :
      (if k.val % 2 = i.val % 2 then P (strandWall s false i.succ) else 0) +
      (if k.val % 2 = i.val % 2 then P (strandWall s true i.succ) else 0) =
      if k.val % 2 = i.val % 2 then
        (if Inner s a i.succ then (1 : ZMod 2) else 0) +
        (if Inner s b i.succ then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h1 : k.val % 2 = i.val % 2
    · simp only [h1, ↓reduceIte]
      rw [← two_walls_eq_strands s i.succ P]
      exact two_walls_between_eq_inner_add haL hbL _ _ rfl rfl
    · simp [h1]
  have hsideR :
      (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0) =
      if k.val % 2 = j.val % 2 then
        (if Inner s a j.castSucc then (1 : ZMod 2) else 0) +
        (if Inner s b j.castSucc then (1 : ZMod 2) else 0)
      else 0 := by
    by_cases h2 : k.val % 2 = j.val % 2
    · simp only [h2, ↓reduceIte]
      rw [← two_walls_eq_strands s j.castSucc P]
      exact two_walls_between_eq_inner_add haR hbR _ _ rfl rfl
    · simp [h2]
  rw [hadd]
  change ((if k.val % 2 = i.val % 2 then P (strandWall s false i.succ) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0)) +
    ((if k.val % 2 = i.val % 2 then P (strandWall s true i.succ) else 0) +
      (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0)) = _
  calc
    ((if k.val % 2 = i.val % 2 then P (strandWall s false i.succ) else 0) +
        (if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0)) +
      ((if k.val % 2 = i.val % 2 then P (strandWall s true i.succ) else 0) +
        (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0))
      = ((if k.val % 2 = i.val % 2 then P (strandWall s false i.succ) else 0) +
          (if k.val % 2 = i.val % 2 then P (strandWall s true i.succ) else 0)) +
        ((if k.val % 2 = j.val % 2 then P (strandWall s false j.castSucc) else 0) +
          (if k.val % 2 = j.val % 2 then P (strandWall s true j.castSucc) else 0)) := by ring
    _ = _ := congrArg₂ (· + ·) hsideL hsideR

/-- Zone-free jump formula for `visitShade`: for any two rays `i < j` and any
word step `Ends k a b` with both endpoints outside `InVisit i j`, the sum of
`visitShade s i j` at any walls of `a` and `b` equals
`splitBit s k i + splitBit s k j` in `ZMod 2`. -/
theorem visitShade_jump (lt : i.val < j.val)
    (ri : (w.get i).switchWalls = true) (rj : (w.get j).switchWalls = true)
    (e : Ends k a b) (ha : ¬ InVisit i j a) (hb : ¬ InVisit i j b) (f g : Bool) :
    visitShade s i j (wallAt s f a) + visitShade s i j (wallAt s g b) =
      splitBit s k i + splitBit s k j := by
  rw [visitShade_jump_raw lt e ha hb f g,
      boundary_inner_add_eq_splitBit ri (.inr ⟨rfl, rfl⟩ : Ends i i.succ i.castSucc) e,
      boundary_inner_add_eq_splitBit rj (.inl ⟨rfl, rfl⟩ : Ends j j.castSucc j.succ) e]

theorem splitBit_eq_zero_of_not_split (h : ¬ Split s k m) : splitBit s k m = 0 := by
  unfold splitBit
  simp [h]

theorem visitShade_step_terminal (lt : i.val < j.val)
    (ti : TerminalRay s i) (tj : TerminalRay s j)
    (e : Ends k a b) (ha : ¬ InVisit i j a) (hb : ¬ InVisit i j b) (f g : Bool) :
    visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s g b) := by
  apply zmod2_eq_of_add_eq_zero_IS
  rw [visitShade_jump lt ti.1 tj.1 e ha hb f g,
      splitBit_eq_zero_of_not_split (ti.2 k),
      splitBit_eq_zero_of_not_split (tj.2 k), add_zero]

private theorem visitShade_prefix_eq_zero (lt : i.val < j.val)
    (ti : TerminalRay s i) (tj : TerminalRay s j)
    (ha : a.val ≤ i.val) :
    visitShade s i j (wallAt s false a) = visitShade s i j (wallAt s false 0) := by
  suffices ∀ n (a : Column w), a.val = n → a.val ≤ i.val →
      visitShade s i j (wallAt s false a) = visitShade s i j (wallAt s false 0)
    from this a.val a rfl ha
  intro n
  induction n with
  | zero =>
    intro a eq _
    have h0 : a = 0 := Fin.ext eq
    rw [h0]
  | succ n ih =>
    intro a eq hle
    let k : Fin w.length := ⟨n, by omega⟩
    have hkc : k.castSucc.val ≤ i.val := by simp [k]; omega
    have hks : k.succ = a := Fin.ext (by simp [k]; omega)
    have hna : ¬ InVisit i j a := fun h => by
      have := h.1; simp only [Fin.val_succ] at this; omega
    have hnk : ¬ InVisit i j k.castSucc := fun h => by
      have := h.1; simp only [Fin.val_succ, Fin.val_castSucc, k] at this; omega
    have hstep := visitShade_step_terminal lt ti tj
      (.inl ⟨rfl, hks.symm⟩ : Ends k k.castSucc a) hnk hna false false
    exact hstep.symm.trans (ih k.castSucc (by simp [k]) hkc)

/-- When both `i < j` are terminal rays, `visitShade s i j` is constant across
every wall of every column in the prefix `≤ i`. -/
theorem visitShade_prefix_const (lt : i.val < j.val)
    (ti : TerminalRay s i) (tj : TerminalRay s j)
    (ha : a.val ≤ i.val) (hb : b.val ≤ i.val) (f g : Bool) :
    visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s g b) := by
  have hna : ¬ InVisit i j a := fun h => by
    have := h.1; simp only [Fin.val_succ] at this; omega
  have hnb : ¬ InVisit i j b := fun h => by
    have := h.1; simp only [Fin.val_succ] at this; omega
  have hf : visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s false a) := by
    cases f
    · rfl
    · exact (visitShade_wall_indep hna).symm
  have hg : visitShade s i j (wallAt s g b) = visitShade s i j (wallAt s false b) := by
    cases g
    · rfl
    · exact (visitShade_wall_indep hnb).symm
  rw [hf, hg, visitShade_prefix_eq_zero lt ti tj ha, visitShade_prefix_eq_zero lt ti tj hb]

private theorem visitShade_suffix_eq_start (lt : i.val < j.val)
    (ti : TerminalRay s i) (tj : TerminalRay s j)
    (ha : j.val < a.val) :
    visitShade s i j (wallAt s false a) = visitShade s i j (wallAt s false j.succ) := by
  suffices ∀ n (a : Column w), a.val = j.val + 1 + n →
      visitShade s i j (wallAt s false a) = visitShade s i j (wallAt s false j.succ)
    from this (a.val - (j.val + 1)) a (by omega)
  intro n
  induction n with
  | zero =>
    intro a eq
    have hs : a = j.succ := Fin.ext (by simp; omega)
    rw [hs]
  | succ n ih =>
    intro a eq
    let k : Fin w.length := ⟨j.val + 1 + n, by have := a.isLt; omega⟩
    have hks : k.succ = a := Fin.ext (by simp [k]; omega)
    have hna : ¬ InVisit i j a := fun h => by
      have := h.2; simp only [Fin.val_castSucc] at this; omega
    have hnk : ¬ InVisit i j k.castSucc := fun h => by
      have := h.2; simp only [Fin.val_castSucc, k] at this; omega
    have hstep := visitShade_step_terminal lt ti tj
      (.inl ⟨rfl, hks.symm⟩ : Ends k k.castSucc a) hnk hna false false
    exact hstep.symm.trans (ih k.castSucc (by simp [k]))

/-- When both `i < j` are terminal rays, `visitShade s i j` is constant across
every wall of every column in the suffix `> j`. -/
theorem visitShade_suffix_const (lt : i.val < j.val)
    (ti : TerminalRay s i) (tj : TerminalRay s j)
    (ha : j.val < a.val) (hb : j.val < b.val) (f g : Bool) :
    visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s g b) := by
  have hna : ¬ InVisit i j a := fun h => by
    have := h.2; simp only [Fin.val_castSucc] at this; omega
  have hnb : ¬ InVisit i j b := fun h => by
    have := h.2; simp only [Fin.val_castSucc] at this; omega
  have hf : visitShade s i j (wallAt s f a) = visitShade s i j (wallAt s false a) := by
    cases f
    · rfl
    · exact (visitShade_wall_indep hna).symm
  have hg : visitShade s i j (wallAt s g b) = visitShade s i j (wallAt s false b) := by
    cases g
    · rfl
    · exact (visitShade_wall_indep hnb).symm
  rw [hf, hg, visitShade_suffix_eq_start lt ti tj ha, visitShade_suffix_eq_start lt ti tj hb]

end MapFolding.RayDiagram.Sweep.Packed
