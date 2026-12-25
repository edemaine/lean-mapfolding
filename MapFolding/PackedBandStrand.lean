import MapFolding.PackedReturnShade

/-! Lightweight single-strand shade machinery for visits `InVisit j m`,
separated from `PackedBand` to keep compilation memory low. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {j k m : Fin w.length} {a b c x : Column w} {t f : Bool}

/-- Single-strand crossing indicator in `ZMod 2` between gate `(j, y)` on
strand `t` and gate `(k, a)` on strand `f`. -/
def bandBit (s : TunnelWallOrder first w.get) (j : Fin w.length) (y : Column w)
    (k : Fin w.length) (a : Column w) (t f : Bool) : ZMod 2 :=
  if j.val % 2 = k.val % 2 then
    if strandWall s t y < strandWall s f a then 1 else 0
  else 0

private instance decidableBetweenWallsBS (p q r : Nat) : Decidable (BetweenWalls p q r) := by
  unfold BetweenWalls
  infer_instance

theorem zmod2_eq_of_add_eq_zero_bs {p q : ZMod 2} (h : p + q = 0) : p = q := by
  revert p q h
  decide

private theorem zmod2_cancel_pair {p q r t x : ZMod 2}
    (h : (p + q) + x = (p + r) + (q + t)) : x = r + t := by
  have h1 : (p + q) + x = (p + q) + (r + t) := by
    rw [h, add_assoc p r, ← add_assoc r q t, add_comm r q, add_assoc q r t, ← add_assoc p q]
  exact add_left_cancel h1

private theorem lt_add_lt_eq_between_bs {p q r : Nat} (rp : r ≠ p) (rq : r ≠ q) :
    (if r < p then (1 : ZMod 2) else 0) + (if r < q then 1 else 0) =
      if BetweenWalls p q r then 1 else 0 := by
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

private theorem natCast_zmod2 (n : Nat) : (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    by_cases h : n % 2 = 1
    · have h' : (n + 1) % 2 ≠ 1 := by omega
      simp only [h, h', ↓reduceIte]
      decide
    · have h' : (n + 1) % 2 = 1 := by omega
      simp only [h, h', ↓reduceIte, zero_add]

theorem card_visitCols (lt : j.val < m.val) :
    (visitCols j m).card = m.val - j.val := by
  rw [← Finset.card_range (m.val - j.val)]
  refine Finset.card_bij (fun c _ => c.val - j.succ.val) ?_ ?_ ?_
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at hin
    simp only [Finset.mem_range, Fin.val_succ]
    omega
  · intro c1 hc1 c2 hc2 eq
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at h1 h2
    apply Fin.ext
    simp only [Fin.val_succ] at eq
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    have hlt : j.val + 1 + n < w.length + 1 := by have := m.isLt; omega
    refine ⟨⟨j.val + 1 + n, hlt⟩, ?_, ?_⟩
    · simp only [visitCols, Finset.mem_filter, Finset.mem_univ, true_and,
        InVisit, Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [Fin.val_succ]; omega

theorem visitCols_card_zmod2 (lt : j.val < m.val) (k : Fin w.length) :
    ((visitCols j m).card : ZMod 2) =
      (if j.val % 2 = k.val % 2 then (1 : ZMod 2) else 0) +
      (if m.val % 2 = k.val % 2 then (1 : ZMod 2) else 0) := by
  rw [card_visitCols lt, natCast_zmod2]
  by_cases h1 : j.val % 2 = k.val % 2 <;> by_cases h2 : m.val % 2 = k.val % 2
  · have hmod : (m.val - j.val) % 2 ≠ 1 := by omega
    simp only [h1, h2, hmod, ↓reduceIte]
    decide
  · have hmod : (m.val - j.val) % 2 = 1 := by omega
    simp only [h1, h2, hmod, ↓reduceIte, add_zero]
  · have hmod : (m.val - j.val) % 2 = 1 := by omega
    simp only [h1, h2, hmod, ↓reduceIte, zero_add]
  · have hmod : (m.val - j.val) % 2 ≠ 1 := by omega
    simp only [h1, h2, hmod, ↓reduceIte, add_zero]

theorem strandWall_step (e : Ends k a b) (f : Bool) :
    wallAt s (tunnelPhase f w.get a ^^ (w.get k).switchWalls) b = strandWall s f b := by
  unfold strandWall
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [tunnelPhase_succ]
  · rw [tunnelPhase_succ, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Single-strand shade jump across any step `Ends k a b` with both endpoints
outside `InVisit j m`. -/
theorem shade_strand_jump (lt : j.val < m.val) (e : Ends k a b)
    (ha : ¬ InVisit j m a) (hb : ¬ InVisit j m b) (t f : Bool) :
    shade s (visitCols j m) t (strandWall s f a) +
      shade s (visitCols j m) t (strandWall s f b) =
      (if k.val % 2 = j.val % 2 then
        if BetweenWalls (strandWall s f a) (strandWall s f b) (strandWall s t j.succ)
        then (1 : ZMod 2) else 0
       else 0) +
      (if k.val % 2 = m.val % 2 then
        if BetweenWalls (strandWall s f a) (strandWall s f b) (strandWall s t m.castSucc)
        then (1 : ZMod 2) else 0
       else 0) := by
  have hsum : shade s (visitCols j m) t (strandWall s f a) +
      shade s (visitCols j m) t (strandWall s f b) =
      ∑ c ∈ visitCols j m,
        if BetweenWalls (strandWall s f a) (strandWall s f b) (strandWall s t c)
        then (1 : ZMod 2) else 0 := by
    unfold shade
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hin : InVisit j m c := (Finset.mem_filter.mp hc).2
    have hca : c ≠ a := fun eq => ha (eq ▸ hin)
    have hcb : c ≠ b := fun eq => hb (eq ▸ hin)
    exact lt_add_lt_eq_between_bs (wall_diff s hca _ _) (wall_diff s hcb _ _)
  rw [hsum]
  have hsb := strand_between_sum (s := s) lt e ha hb t (tunnelPhase f w.get a)
  rw [strandWall_step e f] at hsb
  exact hsb

/-- Evaluation of single-strand shade at an outside gate `(k, a)` whose mate `x`
lies strictly below or strictly above `a` and every column of `InVisit j m`. -/
theorem shade_strand_gate (lt : j.val < m.val) (ek : Ends k x a)
    (hx : ¬ InVisit j m x) (ha : ¬ InVisit j m a) (t f : Bool)
    (hside :
      (strandWall s f x < strandWall s f a ∧
        ∀ ⦃c : Column w⦄, InVisit j m c → strandWall s f x < strandWall s t c) ∨
      (strandWall s f a < strandWall s f x ∧
        ∀ ⦃c : Column w⦄, InVisit j m c → strandWall s t c < strandWall s f x)) :
    shade s (visitCols j m) t (strandWall s f a) =
      bandBit s j j.succ k a t f + bandBit s m m.castSucc k a t f := by
  have hjmp := shade_strand_jump (s := s) lt ek hx ha t f
  have hLmem : InVisit j m j.succ :=
    ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hRmem : InVisit j m m.castSucc :=
    ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have hneLa : j.succ ≠ a := fun eq => ha (eq ▸ hLmem)
  have hneRa : m.castSucc ≠ a := fun eq => ha (eq ▸ hRmem)
  have hneL : strandWall s t j.succ ≠ strandWall s f a := wall_diff s hneLa _ _
  have hneR : strandWall s t m.castSucc ≠ strandWall s f a := wall_diff s hneRa _ _
  rcases hside with ⟨hxa, hbelow⟩ | ⟨hax, habove⟩
  · have hsh0 : shade s (visitCols j m) t (strandWall s f x) = 0 := by
      unfold shade
      refine Finset.sum_eq_zero fun c hc => ?_
      have hlt : strandWall s f x < strandWall s t c := hbelow (Finset.mem_filter.mp hc).2
      simp [Nat.not_lt_of_gt hlt]
    have hbtL : BetweenWalls (strandWall s f x) (strandWall s f a) (strandWall s t j.succ) ↔
        strandWall s t j.succ < strandWall s f a := by
      have hxy := hbelow hLmem
      unfold BetweenWalls; omega
    have hbtR : BetweenWalls (strandWall s f x) (strandWall s f a) (strandWall s t m.castSucc) ↔
        strandWall s t m.castSucc < strandWall s f a := by
      have hxv := hbelow hRmem
      unfold BetweenWalls; omega
    rw [hsh0, zero_add] at hjmp
    rw [hjmp]
    unfold bandBit
    congr 1
    · by_cases hp : j.val % 2 = k.val % 2
      · rw [ite_eq_left hp.symm, ite_eq_left hp]; simp only [hbtL]
      · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp]
    · by_cases hp : m.val % 2 = k.val % 2
      · rw [ite_eq_left hp.symm, ite_eq_left hp]; simp only [hbtR]
      · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp]
  · have hsh1 : shade s (visitCols j m) t (strandWall s f x) = ((visitCols j m).card : ZMod 2) := by
      unfold shade
      have heq : ∑ c ∈ visitCols j m,
          (if strandWall s t c < strandWall s f x then (1 : ZMod 2) else 0) =
          ∑ _c ∈ visitCols j m, (1 : ZMod 2) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hlt : strandWall s t c < strandWall s f x := habove (Finset.mem_filter.mp hc).2
        simp [hlt]
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hterm : ∀ (p : Fin w.length) (c : Column w),
        strandWall s t c < strandWall s f x →
        strandWall s t c ≠ strandWall s f a →
        (if k.val % 2 = p.val % 2 then
          if BetweenWalls (strandWall s f x) (strandWall s f a) (strandWall s t c)
          then (1 : ZMod 2) else 0
         else 0) =
        (if p.val % 2 = k.val % 2 then (1 : ZMod 2) else 0) + bandBit s p c k a t f := by
      intro p c hcx hne
      have hbt : BetweenWalls (strandWall s f x) (strandWall s f a) (strandWall s t c) ↔
          strandWall s f a < strandWall s t c := by
        unfold BetweenWalls; omega
      unfold bandBit
      by_cases hp : p.val % 2 = k.val % 2
      · rw [ite_eq_left hp.symm, ite_eq_left hp, ite_eq_left hp]
        simp only [hbt]
        by_cases hlt : strandWall s t c < strandWall s f a
        · have hnot : ¬ strandWall s f a < strandWall s t c := Nat.not_lt_of_gt hlt
          rw [ite_eq_right hnot, ite_eq_left hlt]
          decide
        · have hgt : strandWall s f a < strandWall s t c :=
            lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
          rw [ite_eq_left hgt, ite_eq_right hlt, add_zero]
      · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp, ite_eq_right hp, add_zero]
    rw [hsh1, visitCols_card_zmod2 lt k, hterm j j.succ (habove hLmem) hneL,
        hterm m m.castSucc (habove hRmem) hneR] at hjmp
    exact zmod2_cancel_pair hjmp

/-- Noncrossing transfer of `BetweenWalls` between the two endpoints of a
same-page step `j` along a strand of another step `u ≠ j`. -/
theorem between_strandWall_iff {u : Fin w.length} (ne : u ≠ j) (page : u.val % 2 = j.val % 2)
    (f t : Bool) :
    BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t j.castSucc) ↔
    BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t j.succ) := by
  simpa only [strandWall, wallAt, tunnelPhase_succ] using
    s.link_between_iff ne page (tunnelPhase f w.get u.castSucc) (tunnelPhase t w.get j.castSucc)

/-- Single-strand shade is unchanged across a step `u` outside `InVisit j m`
whose strand segment avoids the two boundary strand walls `j.succ` and `m.castSucc`
on matching pages. -/
theorem shade_step_zero (lt : j.val < m.val) (u : Fin w.length)
    (hu1 : ¬ InVisit j m u.castSucc) (hu2 : ¬ InVisit j m u.succ) (t f : Bool)
    (hnoJ : u.val % 2 = j.val % 2 →
      ¬ BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t j.succ))
    (hnoM : u.val % 2 = m.val % 2 →
      ¬ BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t m.castSucc)) :
    shade s (visitCols j m) t (strandWall s f u.castSucc) =
      shade s (visitCols j m) t (strandWall s f u.succ) := by
  apply zmod2_eq_of_add_eq_zero_bs
  rw [shade_strand_jump lt (.inl ⟨rfl, rfl⟩) hu1 hu2 t f]
  have hzJ : (if u.val % 2 = j.val % 2 then
      if BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t j.succ)
      then (1 : ZMod 2) else 0 else 0) = 0 := by
    by_cases hp : u.val % 2 = j.val % 2
    · rw [ite_eq_left hp, ite_eq_right (hnoJ hp)]
    · exact ite_eq_right hp
  have hzM : (if u.val % 2 = m.val % 2 then
      if BetweenWalls (strandWall s f u.castSucc) (strandWall s f u.succ) (strandWall s t m.castSucc)
      then (1 : ZMod 2) else 0 else 0) = 0 := by
    by_cases hp : u.val % 2 = m.val % 2
    · rw [ite_eq_left hp, ite_eq_right (hnoM hp)]
    · exact ite_eq_right hp
  rw [hzJ, hzM, add_zero]

end MapFolding.RayDiagram.Sweep.Packed
