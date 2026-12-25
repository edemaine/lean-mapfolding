import MapFolding.PackedZones

/-! Shade parity for a visit between consecutive zone crossings.

Let `jL < jR` be consecutive zone crossings (`ConsecutiveCrossings r jL jR`)
for a zone partition `F : Zones s r`, so the visit `V = [jL.succ, jR.castSucc]`
lies entirely in one zone `Y = r jL.succ = r jR.castSucc`.  For any wall rank
`t`, `visitShade s jL jR t` counts the walls of `V` strictly below `t` modulo 2.

1. On any wall of a column `a ∉ V`, `visitShade` is independent of the wall
   choice and equals the parity of the number of columns in `V` strictly
   containing `a`.
2. Without any parity assumption on `jL, jR`, `visitShade` is invariant along
   every step internal to `Y` whose endpoints both lie outside `V`.
3. At any exterior exit `Ends k a b` (`a ∉ V`, `r b ≠ Y`), `visitShade` equals
   `(if k.val % 2 = jL.val % 2 then [Inner s a jL.succ] else 0) +
    (if k.val % 2 = jR.val % 2 then [Inner s a jR.castSucc] else 0)` in `ZMod 2`.
4. When `jL, jR` share a page and one boundary crossing `i` is terminal and
   splits across the other `j` (in either order `j < i` or `i < j`), the block
   `ReturnVisit.block` of `V` plus all shade-1 columns in `Y \ V` lies inside
   `Y`, and the links leaving it are precisely `j` and its split descendants. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k jL jR : Fin w.length} {d f f1 f2 : Bool}
    {r : Column w → Column w}

/-- Columns belonging to the zone visit between consecutive crossings `jL < jR`. -/
def InVisit (jL jR : Fin w.length) (c : Column w) : Prop :=
  jL.succ.val ≤ c.val ∧ c.val ≤ jR.castSucc.val

instance decidableInVisit (jL jR : Fin w.length) (c : Column w) :
    Decidable (InVisit jL jR c) := by
  unfold InVisit
  infer_instance

/-- The finite set of columns in the visit `[jL.succ, jR.castSucc]`. -/
def visitCols (jL jR : Fin w.length) : Finset (Column w) :=
  Finset.univ.filter (InVisit jL jR)

/-- Parity of the number of walls of `visitCols jL jR` strictly below rank `t`. -/
def visitShade (s : TunnelWallOrder first w.get) (jL jR : Fin w.length) (t : Nat) : ZMod 2 :=
  ∑ c ∈ visitCols jL jR,
    ((if wallAt s false c < t then (1 : ZMod 2) else 0) +
     (if wallAt s true c < t then (1 : ZMod 2) else 0))

private instance decidableBetweenWallsRS (u v t : Nat) : Decidable (BetweenWalls u v t) := by
  unfold BetweenWalls
  infer_instance

private instance decidableInnerRS (s : TunnelWallOrder first w.get) (a b : Column w) :
    Decidable (Inner s a b) := by
  unfold Inner InsideTunnel
  infer_instance

private theorem zmod2_eq_of_add_eq_zero {u v : ZMod 2} (h : u + v = 0) : u = v := by
  revert u v h; decide

theorem lt_add_lt_eq_between_left {u v t : Nat} (tu : t ≠ u) (tv : t ≠ v) :
    (if t < u then (1 : ZMod 2) else 0) + (if t < v then 1 else 0) =
      if BetweenWalls u v t then 1 else 0 := by
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

private theorem tunnelPhase_ne (c : Column w) :
    tunnelPhase false w.get c ≠ tunnelPhase true w.get c := by
  induction c using Fin.induction with
  | zero => simp [tunnelPhase]
  | succ k ih =>
    rw [tunnelPhase_succ, tunnelPhase_succ]
    cases (w.get k).switchWalls <;> simp [ih]

theorem two_walls_eq_strands (s : TunnelWallOrder first w.get) (c : Column w)
    (P : Nat → ZMod 2) :
    P (wallAt s false c) + P (wallAt s true c) =
      P (strandWall s false c) + P (strandWall s true c) := by
  unfold strandWall
  have hne := tunnelPhase_ne (w := w) c
  cases h0 : tunnelPhase false w.get c <;> cases h1 : tunnelPhase true w.get c
  · exact (hne (h0.trans h1.symm)).elim
  · rfl
  · exact add_comm _ _
  · exact (hne (h0.trans h1.symm)).elim

theorem visitShade_eq_shade_add (s : TunnelWallOrder first w.get) (jL jR : Fin w.length)
    (t : Nat) :
    visitShade s jL jR t =
      shade s (visitCols jL jR) false t + shade s (visitCols jL jR) true t := by
  unfold visitShade shade
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact two_walls_eq_strands s c (fun x => if x < t then (1 : ZMod 2) else 0)

theorem visitShade_eq_inner_sum (ha : ¬ InVisit jL jR a) (f : Bool) :
    visitShade s jL jR (wallAt s f a) =
      ∑ c ∈ visitCols jL jR, if Inner s a c then (1 : ZMod 2) else 0 := by
  unfold visitShade
  refine Finset.sum_congr rfl fun c hc => ?_
  have hin : InVisit jL jR c := (Finset.mem_filter.mp hc).2
  have hne : a ≠ c := fun eq => ha (eq ▸ hin)
  have h0 : wallAt s false c ≠ wallAt s f a := wall_diff s hne.symm false f
  have h1 : wallAt s true c ≠ wallAt s f a := wall_diff s hne.symm true f
  have hc_ord : wallAt s false c < wallAt s true c := s.ordered c
  have hiff : BetweenWalls (wallAt s false c) (wallAt s true c) (wallAt s f a) ↔ Inner s a c :=
    wall_inside_iff s a c f
  simp only [← hiff]
  unfold BetweenWalls
  split_ifs <;> first | decide | omega

/-- On a column outside the visit, both walls have the same `visitShade`. -/
theorem visitShade_wall_indep (ha : ¬ InVisit jL jR a) :
    visitShade s jL jR (wallAt s false a) = visitShade s jL jR (wallAt s true a) := by
  rw [visitShade_eq_inner_sum ha false, visitShade_eq_inner_sum ha true]

/-- Every column in `visitCols jL jR` has the same zone label `r jL.succ`. -/
theorem inVisit_zone (cc : ConsecutiveCrossings r jL jR) (hc : InVisit jL jR c) :
    r c = r jL.succ := by
  refine (Forest.same_root_of_no_crossing (root := r) ?_ hc.1).symm
  intro m hm1 hm2
  exact cc.2.2.2 m (by simp only [Fin.val_succ] at hm1; omega)
    (by have := hc.2; simp only [Fin.val_castSucc] at this; omega)

/-- Any step exiting `InVisit jL jR` must be one of the two boundary crossings `jL` or `jR`. -/
theorem inVisit_exit_boundary (lt : jL.val < jR.val) (e : Ends k a b)
    (ha : InVisit jL jR a) (hb : ¬ InVisit jL jR b) :
    (k = jL ∧ a = jL.succ ∧ b = jL.castSucc) ∨
    (k = jR ∧ a = jR.castSucc ∧ b = jR.succ) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at ha hb
    have hk : k = jR := Fin.ext (by omega)
    subst hk
    exact ⟨rfl, rfl, rfl⟩
  · left
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at ha hb
    have hk : k = jL := Fin.ext (by omega)
    subst hk
    exact ⟨rfl, rfl, rfl⟩

/-- Any column in a zone different from `r jL.succ` has `visitShade = 0` on both walls. -/
theorem visitShade_outside_zone (F : Zones s r) (cc : ConsecutiveCrossings r jL jR)
    (hdiff : r b ≠ r jL.succ) (f : Bool) :
    visitShade s jL jR (wallAt s f b) = 0 := by
  have hb : ¬ InVisit jL jR b := fun h => hdiff (inVisit_zone cc h)
  rw [visitShade_eq_inner_sum hb f]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hrc : r c = r jL.succ := inVisit_zone cc (Finset.mem_filter.mp hc).2
  have hno : ¬ Inner s b c := fun inn => hdiff ((F.same (.inr inn)).trans hrc)
  simp [hno]

private theorem sum_visitCols_eq_range (lt : jL.val < jR.val) (F : Column w → ZMod 2) :
    ∑ c ∈ visitCols jL jR, F c =
      ∑ m ∈ Finset.range (jR.val - jL.val),
        if h : jL.val + 1 + m < w.length + 1 then F ⟨jL.val + 1 + m, h⟩ else 0 := by
  refine Finset.sum_nbij (fun c => c.val - jL.succ.val) ?_ ?_ ?_ ?_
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
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    have hlt : jL.val + 1 + m < w.length + 1 := by have := jR.isLt; omega
    refine ⟨⟨jL.val + 1 + m, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, visitCols, Finset.mem_filter, Finset.mem_univ, true_and,
        InVisit, Fin.val_succ, Fin.val_castSucc]
      omega
    · simp only [Fin.val_succ]; omega
  · intro c hc
    have hin := (Finset.mem_filter.mp hc).2
    simp only [InVisit, Fin.val_succ, Fin.val_castSucc] at hin
    have hlt : jL.val + 1 + (c.val - jL.succ.val) < w.length + 1 := by
      have := c.isLt; simp only [Fin.val_succ]; omega
    rw [dite_eq_left hlt]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem visitShade_add_eq_between_sum (ha : ¬ InVisit jL jR a) (hb : ¬ InVisit jL jR b)
    (t1 t2 : Nat) (ht1 : t1 = wallAt s f1 a) (ht2 : t2 = wallAt s f2 b) :
    visitShade s jL jR t1 + visitShade s jL jR t2 =
      (∑ c ∈ visitCols jL jR,
        if BetweenWalls t1 t2 (strandWall s false c) then (1 : ZMod 2) else 0) +
      (∑ c ∈ visitCols jL jR,
        if BetweenWalls t1 t2 (strandWall s true c) then (1 : ZMod 2) else 0) := by
  have hstr : ∀ d : Bool,
      shade s (visitCols jL jR) d t1 + shade s (visitCols jL jR) d t2 =
        ∑ c ∈ visitCols jL jR,
          if BetweenWalls t1 t2 (strandWall s d c) then (1 : ZMod 2) else 0 := by
    intro d
    unfold shade
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hin : InVisit jL jR c := (Finset.mem_filter.mp hc).2
    have hca : c ≠ a := fun eq => ha (eq ▸ hin)
    have hcb : c ≠ b := fun eq => hb (eq ▸ hin)
    have hne1 : strandWall s d c ≠ t1 := ht1 ▸ wall_diff s hca _ f1
    have hne2 : strandWall s d c ≠ t2 := ht2 ▸ wall_diff s hcb _ f2
    exact lt_add_lt_eq_between_left hne1 hne2
  rw [visitShade_eq_shade_add s jL jR t1, visitShade_eq_shade_add s jL jR t2,
    ← hstr false, ← hstr true]
  ring

/-- General strand between-walls parity sum over `visitCols jL jR`, valid for
both same-page and opposite-page boundary crossings `jL < jR`. -/
theorem strand_between_sum (lt : jL.val < jR.val)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a) (hb : ¬ InVisit jL jR b) (d f : Bool) :
    ∑ c ∈ visitCols jL jR,
      (if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d c) then (1 : ZMod 2) else 0) =
      (if k.val % 2 = jL.val % 2 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d jL.succ) then (1 : ZMod 2) else 0
       else 0) +
      (if k.val % 2 = jR.val % 2 then
        if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
          (strandWall s d jR.castSucc) then (1 : ZMod 2) else 0
       else 0) := by
  let t1 := wallAt s f a
  let t2 := wallAt s (f ^^ (w.get k).switchWalls) b
  rw [sum_visitCols_eq_range lt]
  let L := jR.val - jL.val - 1
  have hlen : jR.val - jL.val = L + 1 := by omega
  rw [hlen]
  let p' := (jL.val + k.val) % 2
  have hsum := alternating_pair_sum
    (fun m => if h : jL.val + 1 + m < w.length + 1 then
      if BetweenWalls t1 t2 (strandWall s d ⟨jL.val + 1 + m, h⟩) then (1 : ZMod 2) else 0
      else 0) L p' ?_
  · have hlt0 : jL.val + 1 + 0 < w.length + 1 := by have := jR.isLt; omega
    have hltL : jL.val + 1 + L < w.length + 1 := by have := jR.isLt; omega
    have hc0 : (⟨jL.val + 1 + 0, hlt0⟩ : Column w) = jL.succ := Fin.ext (by simp)
    have hcL : (⟨jL.val + 1 + L, hltL⟩ : Column w) = jR.castSucc := Fin.ext (by simp [L]; omega)
    have hp0 : p' % 2 = 0 ↔ k.val % 2 = jL.val % 2 := by dsimp only [p']; omega
    have hpL : L % 2 ≠ p' % 2 ↔ k.val % 2 = jR.val % 2 := by dsimp only [p', L]; omega
    rw [dite_eq_left hlt0, dite_eq_left hltL, hc0, hcL] at hsum
    rw [hsum]
    dsimp only [t1, t2]
    congr 1
    · by_cases h1 : k.val % 2 = jL.val % 2
      · rw [ite_eq_left (hp0.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (mt hp0.mp h1), ite_eq_right h1]
    · by_cases h2 : k.val % 2 = jR.val % 2
      · rw [ite_eq_left (hpL.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hpL.mp h2), ite_eq_right h2]
  · intro m hm hpar
    have hlt0 : jL.val + 1 + m < w.length + 1 := by have := jR.isLt; omega
    have hlt1 : jL.val + 1 + (m + 1) < w.length + 1 := by have := jR.isLt; omega
    rw [dite_eq_left hlt0, dite_eq_left hlt1]
    let u : Fin w.length := ⟨jL.val + 1 + m, by have := jR.isLt; omega⟩
    have hc0 : u.castSucc = ⟨jL.val + 1 + m, hlt0⟩ := Fin.ext rfl
    have hc1 : u.succ = ⟨jL.val + 1 + (m + 1), hlt1⟩ := Fin.ext (by simp [u]; omega)
    have hne : k ≠ u := by
      intro hku
      have hin : InVisit jL jR k.castSucc := by
        have hv : k.val = u.val := congrArg Fin.val hku
        simp only [InVisit, Fin.val_succ, Fin.val_castSucc, u] at *
        omega
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha hin
      · exact hb hin
    have hupage : k.val % 2 = u.val % 2 := by simp only [u, p'] at hpar ⊢; omega
    have hbt := e.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends u u.castSucc u.succ) hne hupage
      f (tunnelPhase d w.get u.castSucc)
    have hs0 : strandWall s d ⟨jL.val + 1 + m, hlt0⟩ = wallAt s (tunnelPhase d w.get u.castSucc) u.castSucc := by
      rw [← hc0]; rfl
    have hs1 : strandWall s d ⟨jL.val + 1 + (m + 1), hlt1⟩ =
        wallAt s (tunnelPhase d w.get u.castSucc ^^ (w.get u).switchWalls) u.succ := by
      rw [← hc1, strandWall, tunnelPhase_succ]
    rw [hs0, hs1]
    simp only [t1, t2, hbt]

private theorem between_comm (u v t : Nat) : BetweenWalls u v t ↔ BetweenWalls v u t := by
  unfold BetweenWalls
  exact or_comm

private theorem ends_exposed_left (F : Zones s r) (cr : RootCrossing r j)
    (e : Ends k a b) (ne : k ≠ j) (page : k.val % 2 = j.val % 2)
    (ra : r a = r j.castSucc) (rb : r b = r j.castSucc) (f l : Bool) :
    ¬ BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
      (wallAt s l j.castSucc) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact F.crossing_exposed_left cr ne page ra rb f l
  · rw [between_comm]
    have h := F.crossing_exposed_left cr ne page rb ra (f ^^ (w.get k).switchWalls) l
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h

private theorem ends_exposed_right (F : Zones s r) (cr : RootCrossing r i)
    (e : Ends k a b) (ne : k ≠ i) (page : k.val % 2 = i.val % 2)
    (ra : r a = r i.succ) (rb : r b = r i.succ) (f l : Bool) :
    ¬ BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b)
      (wallAt s l i.succ) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact F.crossing_exposed_right cr ne page ra rb f l
  · rw [between_comm]
    have h := F.crossing_exposed_right cr ne page rb ra (f ^^ (w.get k).switchWalls) l
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h

/-- Invariance of `visitShade` along any step internal to the visited zone `Y`
whose endpoints both lie outside the visit `V`. Holds for both same-page and
opposite-page consecutive zone crossings `jL < jR`. -/
theorem visitShade_step_internal (F : Zones s r) (cc : ConsecutiveCrossings r jL jR)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a) (hb : ¬ InVisit jL jR b)
    (ra : r a = r jL.succ) (rb : r b = r jL.succ) (f1 f2 : Bool) :
    visitShade s jL jR (wallAt s f1 a) = visitShade s jL jR (wallAt s f2 b) := by
  have hlt := cc.1
  have hsame : r jL.succ = r jR.castSucc :=
    (inVisit_zone cc ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩).symm
  have hneL : k ≠ jL := by
    rintro rfl
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
    · exact ha ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  have hneR : k ≠ jR := by
    rintro rfl
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
    · exact hb ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  have hlink : visitShade s jL jR (wallAt s false a) =
      visitShade s jL jR (wallAt s (false ^^ (w.get k).switchWalls) b) := by
    apply zmod2_eq_of_add_eq_zero
    rw [visitShade_add_eq_between_sum ha hb _ _ rfl rfl,
        strand_between_sum hlt e ha hb false false,
        strand_between_sum hlt e ha hb true false]
    have hL (d : Bool) :
        (if k.val % 2 = jL.val % 2 then
          if BetweenWalls (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b)
            (strandWall s d jL.succ) then (1 : ZMod 2) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact (ends_exposed_right F cc.2.1 e hneL h1 ra rb false (tunnelPhase d w.get jL.succ) h2).elim
      · rfl
      · rfl
    have hR (d : Bool) :
        (if k.val % 2 = jR.val % 2 then
          if BetweenWalls (wallAt s false a) (wallAt s (false ^^ (w.get k).switchWalls) b)
            (strandWall s d jR.castSucc) then (1 : ZMod 2) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact (ends_exposed_left F cc.2.2.1 e hneR h1 (ra.trans hsame) (rb.trans hsame) false
          (tunnelPhase d w.get jR.castSucc) h2).elim
      · rfl
      · rfl
    rw [hL false, hR false, hL true, hR true]
    decide
  have h1 := visitShade_wall_indep (s := s) (jL := jL) (jR := jR) ha
  have h2 := visitShade_wall_indep (s := s) (jL := jL) (jR := jR) hb
  cases f1 <;> cases f2 <;> cases hsw : (w.get k).switchWalls <;>
    simp only [hsw, Bool.false_xor] at hlink <;>
    first | exact hlink | exact hlink.trans h2 | exact hlink.trans h2.symm |
            exact h1.symm.trans hlink | exact h1.symm.trans (hlink.trans h2) |
            exact h1.symm.trans (hlink.trans h2.symm)

private theorem two_walls_between_eq_inner (F : Zones s r) (ha : a ≠ c)
    (hcb : r b ≠ r c) (t1 t2 : Nat) (ht1 : t1 = wallAt s f1 a) (ht2 : t2 = wallAt s f2 b) :
    (if BetweenWalls t1 t2 (wallAt s false c) then (1 : ZMod 2) else 0) +
    (if BetweenWalls t1 t2 (wallAt s true c) then (1 : ZMod 2) else 0) =
      if Inner s a c then (1 : ZMod 2) else 0 := by
  have hbc : b ≠ c := fun eq => hcb (congrArg r eq)
  have h0a : wallAt s false c ≠ t1 := ht1 ▸ wall_diff s ha.symm false f1
  have h1a : wallAt s true c ≠ t1 := ht1 ▸ wall_diff s ha.symm true f1
  have h0b : wallAt s false c ≠ t2 := ht2 ▸ wall_diff s hbc.symm false f2
  have h1b : wallAt s true c ≠ t2 := ht2 ▸ wall_diff s hbc.symm true f2
  rw [← lt_add_lt_eq_between_left h0a h0b, ← lt_add_lt_eq_between_left h1a h1b]
  have hnoB : ¬ Inner s b c := fun inn => hcb (F.same (.inr inn))
  have hord := s.ordered c
  have hbtB : ¬ BetweenWalls (wallAt s false c) (wallAt s true c) t2 := by
    rw [ht2, wall_inside_iff]; exact hnoB
  have hsumB : (if wallAt s false c < t2 then (1 : ZMod 2) else 0) +
      (if wallAt s true c < t2 then (1 : ZMod 2) else 0) = 0 := by
    unfold BetweenWalls at hbtB
    split_ifs <;> first | decide | omega
  have hbtA : BetweenWalls (wallAt s false c) (wallAt s true c) t1 ↔ Inner s a c := by
    rw [ht1, wall_inside_iff]
  have hsumA : (if wallAt s false c < t1 then (1 : ZMod 2) else 0) +
      (if wallAt s true c < t1 then (1 : ZMod 2) else 0) =
      if Inner s a c then (1 : ZMod 2) else 0 := by
    simp only [← hbtA]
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
    _ = (if Inner s a c then (1 : ZMod 2) else 0) + 0 := by rw [hsumA, hsumB]
    _ = if Inner s a c then (1 : ZMod 2) else 0 := add_zero _

/-- General exterior-exit shade formula for any consecutive zone crossings `jL < jR`
(same page or opposite pages): at any `Ends k a b` with `a ∉ V` and `r b ≠ r jL.succ`,
`visitShade` is the sum of `[Inner s a jL.succ]` (when `k` shares `jL`'s page) and
`[Inner s a jR.castSucc]` (when `k` shares `jR`'s page). -/
theorem visitShade_exit (F : Zones s r) (cc : ConsecutiveCrossings r jL jR)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a)
    (rb : r b ≠ r jL.succ) (f : Bool) :
    visitShade s jL jR (wallAt s f a) =
      (if k.val % 2 = jL.val % 2 then
        if Inner s a jL.succ then (1 : ZMod 2) else 0
       else 0) +
      (if k.val % 2 = jR.val % 2 then
        if Inner s a jR.castSucc then (1 : ZMod 2) else 0
       else 0) := by
  have hb : ¬ InVisit jL jR b := fun hin => rb (inVisit_zone cc hin)
  have h0 : visitShade s jL jR (wallAt s (f ^^ (w.get k).switchWalls) b) = 0 :=
    visitShade_outside_zone F cc rb _
  have hLmem : InVisit jL jR jL.succ :=
    ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; have := cc.1; omega⟩
  have hRmem : InVisit jL jR jR.castSucc :=
    ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; have := cc.1; omega, le_rfl⟩
  have haL : a ≠ jL.succ := fun eq => ha (eq ▸ hLmem)
  have haR : a ≠ jR.castSucc := fun eq => ha (eq ▸ hRmem)
  have hrbR : r b ≠ r jR.castSucc := by rw [inVisit_zone cc hRmem]; exact rb
  have hadd := visitShade_add_eq_between_sum ha hb
    (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b) rfl rfl
  rw [h0, add_zero,
      strand_between_sum cc.1 e ha hb false f,
      strand_between_sum cc.1 e ha hb true f] at hadd
  let P : Nat → ZMod 2 := fun x =>
    if BetweenWalls (wallAt s f a) (wallAt s (f ^^ (w.get k).switchWalls) b) x then 1 else 0
  have hsideL :
      (if k.val % 2 = jL.val % 2 then P (strandWall s false jL.succ) else 0) +
      (if k.val % 2 = jL.val % 2 then P (strandWall s true jL.succ) else 0) =
      if k.val % 2 = jL.val % 2 then if Inner s a jL.succ then (1 : ZMod 2) else 0 else 0 := by
    by_cases h1 : k.val % 2 = jL.val % 2
    · simp only [h1, ↓reduceIte]
      rw [← two_walls_eq_strands s jL.succ P]
      exact two_walls_between_eq_inner F haL rb _ _ rfl rfl
    · simp [h1]
  have hsideR :
      (if k.val % 2 = jR.val % 2 then P (strandWall s false jR.castSucc) else 0) +
      (if k.val % 2 = jR.val % 2 then P (strandWall s true jR.castSucc) else 0) =
      if k.val % 2 = jR.val % 2 then if Inner s a jR.castSucc then (1 : ZMod 2) else 0 else 0 := by
    by_cases h2 : k.val % 2 = jR.val % 2
    · simp only [h2, ↓reduceIte]
      rw [← two_walls_eq_strands s jR.castSucc P]
      exact two_walls_between_eq_inner F haR hrbR _ _ rfl rfl
    · simp [h2]
  rw [hadd]
  change ((if k.val % 2 = jL.val % 2 then P (strandWall s false jL.succ) else 0) +
      (if k.val % 2 = jR.val % 2 then P (strandWall s false jR.castSucc) else 0)) +
    ((if k.val % 2 = jL.val % 2 then P (strandWall s true jL.succ) else 0) +
      (if k.val % 2 = jR.val % 2 then P (strandWall s true jR.castSucc) else 0)) = _
  calc
    ((if k.val % 2 = jL.val % 2 then P (strandWall s false jL.succ) else 0) +
        (if k.val % 2 = jR.val % 2 then P (strandWall s false jR.castSucc) else 0)) +
      ((if k.val % 2 = jL.val % 2 then P (strandWall s true jL.succ) else 0) +
        (if k.val % 2 = jR.val % 2 then P (strandWall s true jR.castSucc) else 0))
      = ((if k.val % 2 = jL.val % 2 then P (strandWall s false jL.succ) else 0) +
          (if k.val % 2 = jL.val % 2 then P (strandWall s true jL.succ) else 0)) +
        ((if k.val % 2 = jR.val % 2 then P (strandWall s false jR.castSucc) else 0) +
          (if k.val % 2 = jR.val % 2 then P (strandWall s true jR.castSucc) else 0)) := by ring
    _ = _ := congrArg₂ (· + ·) hsideL hsideR

/-- Specialization for same-page crossings: on the opposite page `1 - p`, `visitShade` is `0`. -/
theorem visitShade_exit_other_page (F : Zones s r) (cc : ConsecutiveCrossings r jL jR)
    (page : jL.val % 2 = jR.val % 2)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a)
    (rb : r b ≠ r jL.succ) (kpage : k.val % 2 ≠ jL.val % 2) (f : Bool) :
    visitShade s jL jR (wallAt s f a) = 0 := by
  rw [visitShade_exit F cc e ha rb f]
  have kpage' : k.val % 2 ≠ jR.val % 2 := by rw [← page]; exact kpage
  simp [kpage, kpage']

/-- Specialization for same-page crossings: on page `p = jL.val % 2`,
`visitShade` equals `[Inner s a jL.succ] + [Inner s a jR.castSucc]` in `ZMod 2`. -/
theorem visitShade_exit_same_page (F : Zones s r) (cc : ConsecutiveCrossings r jL jR)
    (page : jL.val % 2 = jR.val % 2)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a)
    (rb : r b ≠ r jL.succ) (kpage : k.val % 2 = jL.val % 2) (f : Bool) :
    visitShade s jL jR (wallAt s f a) =
      (if Inner s a jL.succ then (1 : ZMod 2) else 0) +
      (if Inner s a jR.castSucc then (1 : ZMod 2) else 0) := by
  rw [visitShade_exit F cc e ha rb f, ite_eq_left kpage, ite_eq_left (kpage.trans page)]

/-- A return visit between consecutive zone crossings `jL < jR`, where one
boundary crossing `i` is terminal and splits across the other crossing `j`.
Order-independent: covers both `j = jL < jR = i` and `i = jL < jR = j`. -/
structure ReturnVisit (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (jL jR j i : Fin w.length) (x y u v : Column w) : Prop where
  cc : ConsecutiveCrossings r jL jR
  split : Split s i j
  term : TerminalRay s i
  endsJ : Ends j x y
  endsI : Ends i u v
  orient : (j = jL ∧ i = jR ∧ x = jL.castSucc ∧ y = jL.succ ∧ v = jR.castSucc ∧ u = jR.succ) ∨
           (j = jR ∧ i = jL ∧ x = jR.succ ∧ y = jR.castSucc ∧ v = jL.succ ∧ u = jL.castSucc)

namespace ReturnVisit

/-- Construct a `ReturnVisit` when `j < i` (`Split s i j`, `i` terminal). -/
theorem of_left (cc : ConsecutiveCrossings r j i) (sp : Split s i j) (term : TerminalRay s i) :
    ReturnVisit s r j i j i j.castSucc j.succ i.succ i.castSucc :=
  ⟨cc, sp, term, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Construct a `ReturnVisit` when `i < j` (`Split s i j`, `i` terminal). -/
theorem of_right (cc : ConsecutiveCrossings r i j) (sp : Split s i j) (term : TerminalRay s i) :
    ReturnVisit s r i j j i j.succ j.castSucc i.castSucc i.succ :=
  ⟨cc, sp, term, .inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem page_eq (h : ReturnVisit s r jL jR j i x y u v) : jL.val % 2 = jR.val % 2 := by
  have hp := h.split.2.2.1
  rcases h.orient with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exact hp.symm
  · exact hp

theorem j_page (h : ReturnVisit s r jL jR j i x y u v) : j.val % 2 = jL.val % 2 := by
  rcases h.orient with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rfl
  · exact h.page_eq.symm

theorem visit_root (h : ReturnVisit s r jL jR j i x y u v) (hc : InVisit jL jR c) :
    r c = r jL.succ :=
  inVisit_zone h.cc hc

theorem y_in (h : ReturnVisit s r jL jR j i x y u v) : InVisit jL jR y := by
  have lt := h.cc.1
  rcases h.orient with ⟨_, _, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _, _⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩

theorem v_in (h : ReturnVisit s r jL jR j i x y u v) : InVisit jL jR v := by
  have lt := h.cc.1
  rcases h.orient with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
  · exact ⟨by simp only [Fin.val_succ, Fin.val_castSucc]; omega, le_rfl⟩
  · exact ⟨le_rfl, by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩

theorem y_root (h : ReturnVisit s r jL jR j i x y u v) : r y = r jL.succ :=
  h.visit_root h.y_in

theorem v_root (h : ReturnVisit s r jL jR j i x y u v) : r v = r jL.succ :=
  h.visit_root h.v_in

theorem x_root_ne (h : ReturnVisit s r jL jR j i x y u v) : r x ≠ r jL.succ := by
  rcases h.orient with ⟨_, _, rfl, _, _, _⟩ | ⟨_, _, rfl, rfl, _, _⟩
  · exact h.cc.2.1
  · rw [← h.y_root]
    exact h.cc.2.2.1.symm

theorem u_root_ne (h : ReturnVisit s r jL jR j i x y u v) : r u ≠ r jL.succ := by
  rcases h.orient with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · rw [← h.v_root]
    exact h.cc.2.2.1.symm
  · exact h.cc.2.1

theorem inner_ends (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r) :
    Inner s v y ∧ Inner s u x := by
  have hy := h.y_root
  have hv := h.v_root
  have hx := h.x_root_ne
  have not_vx : ¬ Inner s v x := fun inn => hx ((F.same (.inr inn)).symm.trans hv)
  rcases h.split.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h.endsI with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact ⟨h2, h1⟩ | exact ⟨h1, h2⟩ | exact (not_vx h1).elim |
                    exact (not_vx h2).elim

/-- No exterior exit on page `p` outside `V` can lie strictly inside the terminal contact `v`. -/
theorem not_inner_v_of_exit (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (rb : r b ≠ r jL.succ) (kpage : k.val % 2 = j.val % 2) :
    ¬ Inner s a v := by
  intro av
  have bv : ¬ Inner s b v := fun inn => rb ((F.same (.inr inn)).trans h.v_root)
  have sp : Split s k i :=
    split_of_exit e av bv h.endsI.reverse (kpage.trans h.split.2.2.1.symm) h.term.1
  exact h.term.2 k sp

/-- At an exterior exit on page `p` outside `V`, `visitShade` reduces to `[Inner s a y]`. -/
theorem shade_exit_same_page (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a)
    (rb : r b ≠ r jL.succ) (kpage : k.val % 2 = j.val % 2) (f : Bool) :
    visitShade s jL jR (wallAt s f a) = if Inner s a y then (1 : ZMod 2) else 0 := by
  rw [visitShade_exit_same_page F h.cc h.page_eq e ha rb (kpage.trans h.j_page) f]
  have hnv := h.not_inner_v_of_exit F e rb kpage
  rcases h.orient with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩
  · simp [hnv]
  · simp [hnv]

/-- At an exterior exit on page `p` outside `V`, `visitShade = 1` iff `k` splits across `j`. -/
theorem shade_exit_same_page_eq_one_iff (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ha : ¬ InVisit jL jR a)
    (rb : r b ≠ r jL.succ) (kpage : k.val % 2 = j.val % 2) (f : Bool) :
    visitShade s jL jR (wallAt s f a) = 1 ↔ Split s k j := by
  rw [h.shade_exit_same_page F e ha rb kpage f]
  constructor
  · intro h1
    have ay : Inner s a y := by
      by_contra hno
      simp [hno] at h1
    have by' : ¬ Inner s b y := fun inn => rb ((F.same (.inr inn)).trans h.y_root)
    exact split_of_exit e ay by' h.endsJ.reverse kpage h.split.2.1
  · intro sp
    have ay : Inner s a y := by
      have one := sp.one_in h.endsJ.reverse
      have by' : ¬ Inner s b y := fun inn => rb ((F.same (.inr inn)).trans h.y_root)
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact one.resolve_right by'
      · exact one.resolve_left by'
    simp [ay]

/-- The return-visit block inside `Y`: all columns of `V` together with all
columns of `Y \ V` whose shade is `1` (automatically on both walls). -/
def block (s : TunnelWallOrder first w.get) (r : Column w → Column w)
    (jL jR : Fin w.length) (a : Column w) : Prop :=
  InVisit jL jR a ∨ (r a = r jL.succ ∧ visitShade s jL jR (wallAt s false a) = 1)

theorem mem_block_of_inVisit (hc : InVisit jL jR c) : block s r jL jR c :=
  .inl hc

theorem mem_block_iff_both_walls (ha : ¬ InVisit jL jR a) :
    block s r jL jR a ↔
      r a = r jL.succ ∧
      visitShade s jL jR (wallAt s false a) = 1 ∧
      visitShade s jL jR (wallAt s true a) = 1 := by
  unfold block
  rw [visitShade_wall_indep ha (s := s)]
  tauto

theorem block_root (h : ReturnVisit s r jL jR j i x y u v) (ma : block s r jL jR a) :
    r a = r jL.succ := by
  rcases ma with hv | ⟨hr, _⟩
  · exact h.visit_root hv
  · exact hr

private theorem inVisit_exit_cases (h : ReturnVisit s r jL jR j i x y u v)
    (e : Ends k a b) (ha : InVisit jL jR a) (hb : ¬ InVisit jL jR b) :
    (k = j ∧ a = y ∧ b = x) ∨ (k = i ∧ a = v ∧ b = u) := by
  have hcases := inVisit_exit_boundary h.cc.1 e ha hb
  rcases h.orient with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hcases
  · exact hcases.symm

/-- Every link leaving `block` is either `j` or a split descendant of `j`,
with its `block` endpoint under `y` and its exterior endpoint under `x`. -/
theorem block_exit (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (ma : block s r jL jR a) (nb : ¬ block s r jL jR b) :
    (k = j ∨ Split s k j) ∧ Under s a y ∧ Under s b x := by
  have hnbV : ¬ InVisit jL jR b := fun hb => nb (.inl hb)
  rcases ma with haV | ⟨hra, hsh⟩
  · rcases h.inVisit_exit_cases e haV hnbV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
    · have ⟨hvy, hux⟩ := h.inner_ends F
      exact ⟨.inr h.split, .inr hvy, .inr hux⟩
  · by_cases haV' : InVisit jL jR a
    · rcases h.inVisit_exit_cases e haV' hnbV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨.inl rfl, .inl rfl, .inl rfl⟩
      · have ⟨hvy, hux⟩ := h.inner_ends F
        exact ⟨.inr h.split, .inr hvy, .inr hux⟩
    · have hrb : r b ≠ r jL.succ := by
        intro hrb
        apply nb
        right
        refine ⟨hrb, ?_⟩
        rw [← visitShade_step_internal F h.cc e haV' hnbV hra hrb false false]
        exact hsh
      have kpage : k.val % 2 = j.val % 2 := by
        by_contra hne
        have h0 := visitShade_exit_other_page F h.cc h.page_eq e haV' hrb
          (by rw [← h.j_page]; exact hne) false
        rw [h0] at hsh
        exact (by decide : (0 : ZMod 2) ≠ 1) hsh
      have sp : Split s k j :=
        (h.shade_exit_same_page_eq_one_iff F e haV' hrb kpage false).mp hsh
      have hay : Inner s a y := by
        have one := sp.one_in h.endsJ.reverse
        have by' : ¬ Inner s b y := fun inn => hrb ((F.same (.inr inn)).trans h.y_root)
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact one.resolve_right by'
        · exact one.resolve_left by'
      have hbx : Inner s b x := by
        have one := sp.one_in h.endsJ
        have ax : ¬ Inner s a x := fun inn => h.x_root_ne ((F.same (.inr inn)).symm.trans hra)
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact one.resolve_left ax
        · exact one.resolve_right ax
      exact ⟨.inr sp, .inr hay, .inr hbx⟩

/-- Conversely, `j` itself and every split descendant of `j` leaves `block`,
with its `y`-side endpoint in `block` and its `x`-side endpoint outside `block`. -/
theorem block_exit_of_split (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) (hk : k = j ∨ Split s k j) (hay : Under s a y) (hbx : Under s b x) :
    block s r jL jR a ∧ ¬ block s r jL jR b := by
  have hrb : r b ≠ r jL.succ := by
    rw [F.same hbx]
    exact h.x_root_ne
  have nb : ¬ block s r jL jR b := fun mb => hrb (h.block_root mb)
  refine ⟨?_, nb⟩
  by_cases haV : InVisit jL jR a
  · exact .inl haV
  · rcases hk with rfl | sp
    · exfalso
      have ay : a = y := by
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.endsJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first | rfl | exact (hrb h.y_root).elim
      exact haV (ay ▸ h.y_in)
    · right
      refine ⟨(F.same hay).trans h.y_root, ?_⟩
      exact (h.shade_exit_same_page_eq_one_iff F e haV hrb sp.2.2.1 false).mpr sp

/-- Exact characterization of links leaving `block`: they are precisely `j`
and its split descendants (oriented from the `y`-side to the `x`-side). -/
theorem block_exit_iff (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r)
    (e : Ends k a b) :
    (block s r jL jR a ∧ ¬ block s r jL jR b) ↔
      (k = j ∨ Split s k j) ∧ Under s a y ∧ Under s b x :=
  ⟨fun ⟨ma, nb⟩ => h.block_exit F e ma nb,
   fun ⟨hk, hay, hbx⟩ => h.block_exit_of_split F e hk hay hbx⟩

/-- Packaged existence of the shade-defined block `A` inside `Y = r y`,
consisting of the visit `V` plus all columns of `Y \ V` whose shade is `1`
on both walls, whose boundary links are precisely `j` and its split descendants. -/
theorem exists_block (h : ReturnVisit s r jL jR j i x y u v) (F : Zones s r) :
    ∃ A : Column w → Prop,
      (∀ ⦃a⦄, A a → r a = r y) ∧
      (∀ ⦃a⦄, InVisit jL jR a → A a) ∧
      (∀ ⦃a⦄, ¬ InVisit jL jR a →
        (A a ↔ r a = r y ∧
          visitShade s jL jR (wallAt s false a) = 1 ∧
          visitShade s jL jR (wallAt s true a) = 1)) ∧
      (∀ ⦃k a b⦄, Ends k a b →
        ((A a ∧ ¬ A b) ↔ (k = j ∨ Split s k j) ∧ Under s a y ∧ Under s b x)) := by
  refine ⟨block s r jL jR, fun _ ma => (h.block_root ma).trans h.y_root.symm,
    fun _ hv => mem_block_of_inVisit hv, ?_, fun _ _ _ e => h.block_exit_iff F e⟩
  intro a ha
  rw [mem_block_iff_both_walls ha, h.y_root]

end ReturnVisit

end MapFolding.RayDiagram.Sweep.Packed
