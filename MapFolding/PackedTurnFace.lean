import MapFolding.PackedTurnSlice

/-! Face preservation for stationary links against bridge links in a `TurnSlice`.

Moving an extreme group `A` of strict contacts inside `v` across the outward
turn `Ends j v u` (`Inner s v u`) to `turnSlot s u D` (just outside `u` on side
`D`) preserves noncrossing between every stationary link `k` and every bridge
link `m` on the same page. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b u v x y : Column w} {j k m : Fin w.length} {D d f la lb : Bool}
    {A : Column w → Prop} {r : NewRank w}

private theorem wall_bounds_of_inner (ax : Inner s a x) (f : Bool) :
    wallAt s false x < wallAt s f a ∧ wallAt s f a < wallAt s true x := by
  have oa := s.ordered a
  cases f <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ax oa ⊢ <;> omega

private theorem inner_of_wall_bounds (hlo : wallAt s false x < wallAt s f a)
    (hhi : wallAt s f a < wallAt s true x) : Inner s a x :=
  (wall_inside_iff s a x f).mp (.inl ⟨hlo, hhi⟩)

private theorem end_ne_of_separated (ek : Ends k x y) (em : Ends m a b)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2) : y ≠ a := by
  obtain ⟨h1, h2, h3, h4⟩ := separated_cuts diff page
  rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h3
  · exact h4
  · exact h1
  · exact h2

private theorem interval_imp_false (h : TurnSlice s j u v false A)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
    (ek : Ends k x y) (nx : ¬ A x) (ny : ¬ A y)
    (em : Ends m a b) (ma : A a) (nb : ¬ A b) (dx la : Bool)
    (hlo : wallAt s false v < wallAt s dx x) (hhi : wallAt s dx x < wallAt s la a) :
    wallAt s false v < wallAt s (dx ^^ (w.get k).switchWalls) y ∧
      wallAt s (dx ^^ (w.get k).switchWalls) y < wallAt s la a := by
  obtain ⟨mp, av, nbu⟩ := h.bridge em ma nb
  have kp : k.val % 2 = j.val % 2 := page.trans mp
  have ba := wall_bounds_of_inner av la
  have ixv : Inner s x v := inner_of_wall_bounds hlo (Nat.lt_trans hhi ba.2)
  have iyv : Inner s y v := by
    by_contra niyv
    have hfl := h.side em ek ma nb nx ny kp ixv niyv
    have oa := s.ordered a
    have ox := s.ordered x
    cases la <;> cases dx <;>
      simp only [Flank, wallAt, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hfl hhi oa ox <;>
      omega
  have byv := wall_bounds_of_inner iyv (dx ^^ (w.get k).switchWalls)
  refine ⟨byv.1, ?_⟩
  by_contra hge
  have hne : wallAt s (dx ^^ (w.get k).switchWalls) y ≠ wallAt s la a :=
    wall_diff s (end_ne_of_separated ek em diff page) _ _
  have hgt : wallAt s la a < wallAt s (dx ^^ (w.get k).switchWalls) y :=
    lt_of_le_of_ne (le_of_not_gt hge) hne.symm
  have hbt_b := (ek.between (s := s) em diff page dx la).mp (.inl ⟨hhi, hgt⟩)
  have hb_in : wallAt s false v < wallAt s (la ^^ (w.get m).switchWalls) b ∧
      wallAt s (la ^^ (w.get m).switchWalls) b < wallAt s true v := by
    unfold BetweenWalls at hbt_b
    omega
  exact nbu (.inr ((inner_of_wall_bounds hb_in.1 hb_in.2).trans h.vu))

private theorem interval_imp_true (h : TurnSlice s j u v true A)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
    (ek : Ends k x y) (nx : ¬ A x) (ny : ¬ A y)
    (em : Ends m a b) (ma : A a) (nb : ¬ A b) (dx la : Bool)
    (hlo : wallAt s la a < wallAt s dx x) (hhi : wallAt s dx x < wallAt s true v) :
    wallAt s la a < wallAt s (dx ^^ (w.get k).switchWalls) y ∧
      wallAt s (dx ^^ (w.get k).switchWalls) y < wallAt s true v := by
  obtain ⟨mp, av, nbu⟩ := h.bridge em ma nb
  have kp : k.val % 2 = j.val % 2 := page.trans mp
  have ba := wall_bounds_of_inner av la
  have ixv : Inner s x v := inner_of_wall_bounds (Nat.lt_trans ba.1 hlo) hhi
  have iyv : Inner s y v := by
    by_contra niyv
    have hfl := h.side em ek ma nb nx ny kp ixv niyv
    have oa := s.ordered a
    have ox := s.ordered x
    cases la <;> cases dx <;>
      simp only [Flank, wallAt, ↓reduceIte, Fin.lt_def] at hfl hlo oa ox <;>
      omega
  have byv := wall_bounds_of_inner iyv (dx ^^ (w.get k).switchWalls)
  refine ⟨?_, byv.2⟩
  by_contra hle
  have hne : wallAt s (dx ^^ (w.get k).switchWalls) y ≠ wallAt s la a :=
    wall_diff s (end_ne_of_separated ek em diff page) _ _
  have hlt : wallAt s (dx ^^ (w.get k).switchWalls) y < wallAt s la a :=
    lt_of_le_of_ne (le_of_not_gt hle) hne
  have hbt_b := (ek.between (s := s) em diff page dx la).mp (.inr ⟨hlt, hlo⟩)
  have hb_in : wallAt s false v < wallAt s (la ^^ (w.get m).switchWalls) b ∧
      wallAt s (la ^^ (w.get m).switchWalls) b < wallAt s true v := by
    unfold BetweenWalls at hbt_b
    omega
  exact nbu (.inr ((inner_of_wall_bounds hb_in.1 hb_in.2).trans h.vu))

private theorem straddle_false_iff {p1 p2 u0 v0 z : Nat}
    (huv : u0 < v0) (hvz : v0 < z)
    (h1u : p1 ≠ u0) (h2u : p2 ≠ u0) (h1v : p1 ≠ v0) (h2v : p2 ≠ v0)
    (h1z : p1 ≠ z) (h2z : p2 ≠ z)
    (hband : BetweenWalls v0 u0 p1 ↔ BetweenWalls v0 u0 p2)
    (hextra : (v0 < p1 ∧ p1 < z) ↔ (v0 < p2 ∧ p2 < z)) :
    ((p1 < u0 ∧ u0 ≤ p2) ∨ (p2 < u0 ∧ u0 ≤ p1)) ↔ BetweenWalls p1 p2 z := by
  unfold BetweenWalls at hband ⊢
  omega

private theorem straddle_true_iff {p1 p2 u1 v1 z : Nat}
    (hvu : v1 < u1) (hzv : z < v1)
    (h1u : p1 ≠ u1) (h2u : p2 ≠ u1) (h1v : p1 ≠ v1) (h2v : p2 ≠ v1)
    (h1z : p1 ≠ z) (h2z : p2 ≠ z)
    (hband : BetweenWalls v1 u1 p1 ↔ BetweenWalls v1 u1 p2)
    (hextra : (z < p1 ∧ p1 < v1) ↔ (z < p2 ∧ p2 < v1)) :
    ((p1 < u1 + 1 ∧ u1 + 1 ≤ p2) ∨ (p2 < u1 + 1 ∧ u1 + 1 ≤ p1)) ↔ BetweenWalls p1 p2 z := by
  unfold BetweenWalls at hband ⊢
  omega

/-- Every stationary link on the turn page preserves its `BetweenWalls`
relation with the two endpoints of any bridge link after inserting `A` at
`turnSlot s u D`. -/
theorem TurnSlice.stationary_bridge_between (h : TurnSlice s j u v D A)
    (ins : BlockInsertion s A (turnSlot s u D) r)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ)
    (em : Ends m a b) (ma : A a) (nb : ¬ A b) (d la lb : Bool)
    (old_iff : BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s la a) ↔
      BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s lb b)) :
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r la a) ↔
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r lb b) := by
  obtain ⟨mp, av, _⟩ := h.bridge em ma nb
  have kp : k.val % 2 = j.val % 2 := page.trans mp
  have jturn : (w.get j).switchWalls = false := outer_turn_switchWalls h.step h.vu
  have ba := wall_bounds_of_inner av la
  have hvu_lo : wallAt s false u < wallAt s false v := h.vu.1
  have hvu_hi : wallAt s true v < wallAt s true u := h.vu.2
  rw [ins.uniform nk1 nk2 ma, ins.fixed nk1 nk2 nb, ← old_iff]
  by_cases kj : k = j
  · subst k
    rw [jturn, Bool.xor_false]
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases D <;> cases d <;>
      simp only [turnSlot, BetweenWalls, Bool.false_eq_true, ↓reduceIte] at hvu_lo hvu_hi ba ⊢ <;>
      constructor <;> omega
  · have h1a : wallAt s d k.castSucc ≠ wallAt s la a :=
      wall_diff s (end_ne_of_separated (.inr ⟨rfl, rfl⟩ : Ends k k.succ k.castSucc) em diff page) _ _
    have h2a : wallAt s (d ^^ (w.get k).switchWalls) k.succ ≠ wallAt s la a :=
      wall_diff s (end_ne_of_separated (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ) em diff page) _ _
    have h1v : wallAt s d k.castSucc ≠ wallAt s D v :=
      wall_diff s (end_ne_of_separated (.inr ⟨rfl, rfl⟩ : Ends k k.succ k.castSucc) h.step kj kp) _ _
    have h2v : wallAt s (d ^^ (w.get k).switchWalls) k.succ ≠ wallAt s D v :=
      wall_diff s (end_ne_of_separated (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ) h.step kj kp) _ _
    have h1u : wallAt s d k.castSucc ≠ wallAt s D u :=
      wall_diff s (end_ne_of_separated (.inr ⟨rfl, rfl⟩ : Ends k k.succ k.castSucc) h.step.reverse kj kp) _ _
    have h2u : wallAt s (d ^^ (w.get k).switchWalls) k.succ ≠ wallAt s D u :=
      wall_diff s (end_ne_of_separated (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ) h.step.reverse kj kp) _ _
    have hband := h.step.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ)
      (Ne.symm kj) kp.symm D d
    rw [jturn, Bool.xor_false] at hband
    have hrev_xor : ((d ^^ (w.get k).switchWalls) ^^ (w.get k).switchWalls) = d := by
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    cases D
    · simp only [turnSlot, Bool.false_eq_true, ↓reduceIte]
      have hextra : (wallAt s false v < wallAt s d k.castSucc ∧
            wallAt s d k.castSucc < wallAt s la a) ↔
          (wallAt s false v < wallAt s (d ^^ (w.get k).switchWalls) k.succ ∧
            wallAt s (d ^^ (w.get k).switchWalls) k.succ < wallAt s la a) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact interval_imp_false h diff page (.inl ⟨rfl, rfl⟩) nk1 nk2 em ma nb d la h1 h2
        · rintro ⟨h1, h2⟩
          have hr := interval_imp_false h diff page (.inr ⟨rfl, rfl⟩) nk2 nk1 em ma nb
            (d ^^ (w.get k).switchWalls) la h1 h2
          rwa [hrev_xor] at hr
      exact straddle_false_iff hvu_lo ba.1 h1u h2u h1v h2v h1a h2a hband hextra
    · simp only [turnSlot, ↓reduceIte]
      have hextra : (wallAt s la a < wallAt s d k.castSucc ∧
            wallAt s d k.castSucc < wallAt s true v) ↔
          (wallAt s la a < wallAt s (d ^^ (w.get k).switchWalls) k.succ ∧
            wallAt s (d ^^ (w.get k).switchWalls) k.succ < wallAt s true v) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact interval_imp_true h diff page (.inl ⟨rfl, rfl⟩) nk1 nk2 em ma nb d la h1 h2
        · rintro ⟨h1, h2⟩
          have hr := interval_imp_true h diff page (.inr ⟨rfl, rfl⟩) nk2 nk1 em ma nb
            (d ^^ (w.get k).switchWalls) la h1 h2
          rwa [hrev_xor] at hr
      exact straddle_true_iff hvu_hi ba.2 h1u h2u h1v h2v h1a h2a hband hextra

/-- Noncrossing between any stationary link `k` and any bridge link `m` on the
same page after inserting `A` at `turnSlot s u D`. -/
theorem TurnSlice.stationary_bridge_noncross (h : TurnSlice s j u v D A)
    (ins : BlockInsertion s A (turnSlot s u D) r)
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ)
    (cross : (¬ A m.castSucc ∧ A m.succ) ∨ (A m.castSucc ∧ ¬ A m.succ)) (d f : Bool) :
    ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ) := by
  obtain ⟨a1, a2, b1, b2⟩ := separated_cuts diff page
  refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
    (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
  have old := s.link_between_iff diff page d f
  rcases cross with ⟨nm1, mm2⟩ | ⟨mm1, nm2⟩
  · exact (h.stationary_bridge_between ins diff page nk1 nk2
      (.inr ⟨rfl, rfl⟩) mm2 nm1 d (f ^^ (w.get m).switchWalls) f old.symm).symm
  · exact h.stationary_bridge_between ins diff page nk1 nk2
      (.inl ⟨rfl, rfl⟩) mm1 nm2 d f (f ^^ (w.get m).switchWalls) old

end MapFolding.RayDiagram.Sweep.Packed
