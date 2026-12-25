import MapFolding.PackedFanImprove

/-! Strict multiple-link cut across a ray `j` where BOTH endpoints `x` and `y`
stay stationary and the moving set `A` lies strictly on `y`'s flank of `x`,
with every step between `¬ A` and `A` being a ray on `j`'s page from the strict
interior of `x` to the strict interior of `y`. Inserting `A` as a single block
immediately inside `x` on `y`'s side preserves all stack axioms, creates no new
split pairs, and destroys every split `Split s i j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length} {d f : Bool}
    {A : Column w → Prop} {r : NewRank w}

/-- Insertion slot immediately inside `x` on `y`'s side. -/
def innerSlot (s : TunnelWallOrder first w.get) (y x : Column w) : Nat :=
  if wallAt s false y < wallAt s false x then wallAt s false x + 1 else wallAt s true x

structure StrictFanCut (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y : Column w) (A : Column w → Prop) : Prop where
  step : Ends j x y
  ray : (w.get j).switchWalls = true
  fixed : ¬ A x
  fixed_y : ¬ A y
  flank : ∀ ⦃a : Column w⦄, A a →
    (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
    (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x)
  bridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
    k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Inner s u x ∧ Inner s v y
  split_cross : ∀ ⦃i : Fin w.length⦄, Split s i j → (A i.castSucc ↔ ¬ A i.succ)

namespace StrictFanCut

theorem xy_ne (h : StrictFanCut s j x y A) : x ≠ y := h.step.different

theorem wall_xy_ne (h : StrictFanCut s j x y A) : wallAt s false x ≠ wallAt s false y :=
  wall_diff s h.xy_ne false false

theorem not_mem_of_under (h : StrictFanCut s j x y A) (ux : Under s u x) : ¬ A u := by
  intro mu
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 ((h.flank mu).1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le ((h.flank mu).2 lt) (ux.bounds false).1)

theorem flank_order (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) r)
    (ux : Inner s u x) (ma : A a) (d f : Bool) :
    (atRank r d u < atRank r f a ↔ wallAt s d u < wallAt s f a) ∧
    (atRank r f a < atRank r d u ↔ wallAt s f a < wallAt s d u) := by
  have nu : ¬ A u := h.not_mem_of_under (.inr ux)
  have ou := s.ordered u
  have oa := s.ordered a
  have ox := s.ordered x
  have bu : wallAt s false x < wallAt s d u ∧ wallAt s d u < wallAt s true x := by
    cases d <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ux ou ⊢ <;> omega
  have c1 := ins.cross nu ma d f
  have c2 := ins.reverse ma nu f d
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · have fa := (h.flank ma).1 lt
    have hslot : innerSlot s y x = wallAt s true x := by
      unfold innerSlot
      have : ¬ wallAt s false y < wallAt s false x := by omega
      simp [this]
    rw [hslot] at c1 c2
    cases f <;> simp only [wallAt, Fin.lt_def] at bu oa ox fa lt c1 c2 ⊢ <;> constructor <;> omega
  · have fa := (h.flank ma).2 lt
    have hslot : innerSlot s y x = wallAt s false x + 1 := by
      unfold innerSlot
      simp [lt]
    rw [hslot] at c1 c2
    cases f <;> simp only [wallAt, Fin.lt_def] at bu oa ox fa lt c1 c2 ⊢ <;> constructor <;> omega

private theorem pair_order (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) r) (keep : Retained s A r)
    (gp : (A a ↔ A b) ∨ (Inner s a x ∧ A b) ∨ (A a ∧ Inner s b x)) (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  rcases gp with eq | ⟨ax, mb⟩ | ⟨ma, bx⟩
  · exact keep eq d f
  · exact (h.flank_order ins ax mb d f).1
  · exact (h.flank_order ins bx ma f d).2

private theorem noncross_of_good {a₁ a₂ b₁ b₂ : Column w} {d₁ d₂ f₁ f₂ : Bool}
    (h : StrictFanCut s j x y A) (ins : BlockInsertion s A (innerSlot s y x) r) (keep : Retained s A r)
    (g1 : (A a₁ ↔ A b₁) ∨ (Inner s a₁ x ∧ A b₁) ∨ (A a₁ ∧ Inner s b₁ x))
    (g2 : (A a₁ ↔ A b₂) ∨ (Inner s a₁ x ∧ A b₂) ∨ (A a₁ ∧ Inner s b₂ x))
    (g3 : (A a₂ ↔ A b₁) ∨ (Inner s a₂ x ∧ A b₁) ∨ (A a₂ ∧ Inner s b₁ x))
    (g4 : (A a₂ ↔ A b₂) ∨ (Inner s a₂ x ∧ A b₂) ∨ (A a₂ ∧ Inner s b₂ x))
    (g5 : (A a₁ ↔ A a₂) ∨ (Inner s a₁ x ∧ A a₂) ∨ (A a₁ ∧ Inner s a₂ x))
    (g6 : (A b₁ ↔ A b₂) ∨ (Inner s b₁ x ∧ A b₂) ∨ (A b₁ ∧ Inner s b₂ x))
    (old : ¬ Alternates (wallAt s d₁ a₁) (wallAt s d₂ a₂) (wallAt s f₁ b₁) (wallAt s f₂ b₂)) :
    ¬ Alternates (atRank r d₁ a₁) (atRank r d₂ a₂) (atRank r f₁ b₁) (atRank r f₂ b₂) := by
  have symm_gp {p q : Column w}
      (g : (A p ↔ A q) ∨ (Inner s p x ∧ A q) ∨ (A p ∧ Inner s q x)) :
      (A q ↔ A p) ∨ (Inner s q x ∧ A p) ∨ (A q ∧ Inner s p x) := by
    rcases g with e | h1 | h2
    · exact .inl e.symm
    · exact .inr (.inr ⟨h1.2, h1.1⟩)
    · exact .inr (.inl ⟨h2.2, h2.1⟩)
  have o1 := h.pair_order ins keep g1 d₁ f₁
  have o1' := h.pair_order ins keep (symm_gp g1) f₁ d₁
  have o2 := h.pair_order ins keep g2 d₁ f₂
  have o2' := h.pair_order ins keep (symm_gp g2) f₂ d₁
  have o3 := h.pair_order ins keep g3 d₂ f₁
  have o3' := h.pair_order ins keep (symm_gp g3) f₁ d₂
  have o4 := h.pair_order ins keep g4 d₂ f₂
  have o4' := h.pair_order ins keep (symm_gp g4) f₂ d₂
  have o5 := h.pair_order ins keep g5 d₁ d₂
  have o5' := h.pair_order ins keep (symm_gp g5) d₂ d₁
  have o6 := h.pair_order ins keep g6 f₁ f₂
  have o6' := h.pair_order ins keep (symm_gp g6) f₂ f₁
  intro alt
  apply old
  unfold Alternates at alt ⊢
  simp only [Nat.min_def, Nat.max_def] at alt ⊢
  split_ifs at alt ⊢ <;> omega

private theorem outside_x_bounds (ne : a ≠ x) (notIn : ¬ Inner s a x) (d : Bool) :
    wallAt s d a < wallAt s false x ∨ wallAt s true x < wallAt s d a := by
  have hlam := s.laminar ne
  have oa := s.ordered a
  have ox := s.ordered x
  cases d <;>
    simp only [wallAt, Inner, InsideTunnel, BelowTunnel, wallInterval, Fin.lt_def]
      at hlam notIn oa ox ⊢ <;> omega

private theorem stationary_bridge_between (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) r)
    (page : k.val % 2 = m.val % 2)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ)
    (em : Ends m u v) (nu : ¬ A u) (mv : A v) (d lu lv : Bool)
    (old_iff : BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s lu u) ↔
      BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s lv v)) :
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r lu u) ↔
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r lv v) := by
  obtain ⟨mp, _, ux, _⟩ := h.bridge em nu mv
  have kp : k.val % 2 = j.val % 2 := page.trans mp
  have ox := s.ordered x
  have oy := s.ordered y
  have ou := s.ordered u
  have bu : wallAt s false x < wallAt s lu u ∧ wallAt s lu u < wallAt s true x := by
    cases lu <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ux ou ⊢ <;> omega
  rw [ins.fixed nk1 nk2 nu, ins.uniform nk1 nk2 mv]
  by_cases kj : k = j
  · subst k
    have sep := h.step.ray_apart h.ray s
    have dis : wallAt s true x < wallAt s false y ∨ wallAt s true y < wallAt s false x := by
      have ne : depth s x ≠ depth s y := wall_diff s sep.ne false false
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact .inl (sep.order (.inl rfl) (.inl rfl) true false lt)
      · exact .inr (sep.symm.order (.inl rfl) (.inl rfl) true false lt)
    rw [h.ray]
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;>
      unfold BetweenWalls innerSlot <;> split <;>
      simp only [wallAt, Bool.false_xor, Bool.true_xor, Bool.not_true, Fin.lt_def] at * <;>
      constructor <;> omega
  · obtain ⟨n1, n2, n3, n4⟩ := separated_cuts kj kp
    have k1x : k.castSucc ≠ x := by
      rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n1
      · exact n2
    have k2x : k.succ ≠ x := by
      rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact n3
      · exact n4
    have sameIn : Inner s k.castSucc x ↔ Inner s k.succ x := by
      constructor
      · intro h1
        by_contra h2
        have sp : Split s k j := split_of_exit (.inl ⟨rfl, rfl⟩) h1 h2 h.step kp h.ray
        exact nk1 ((h.split_cross sp).mpr nk2)
      · intro h2
        by_contra h1
        have sp : Split s k j := split_of_exit (.inr ⟨rfl, rfl⟩) h2 h1 h.step kp h.ray
        exact nk1 ((h.split_cross sp).mpr nk2)
    by_cases in1 : Inner s k.castSucc x
    · have in2 : Inner s k.succ x := sameIn.mp in1
      have b1 : wallAt s false x < wallAt s d k.castSucc ∧
          wallAt s d k.castSucc < wallAt s true x := by
        have ok1 := s.ordered k.castSucc
        cases d <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at in1 ok1 ⊢ <;> omega
      have b2 : wallAt s false x < wallAt s (d ^^ (w.get k).switchWalls) k.succ ∧
          wallAt s (d ^^ (w.get k).switchWalls) k.succ < wallAt s true x := by
        have ok2 := s.ordered k.succ
        cases d ^^ (w.get k).switchWalls <;>
          simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at in2 ok2 ⊢ <;> omega
      have vout : wallAt s lv v < wallAt s false x ∨ wallAt s true x < wallAt s lv v := by
        have ov := s.ordered v
        rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
        · right
          have := (h.flank mv).1 lt
          cases lv <;> simp only [wallAt, Fin.lt_def] at ov this ⊢ <;> omega
        · left
          have := (h.flank mv).2 lt
          cases lv <;> simp only [wallAt, Fin.lt_def] at ov this ⊢ <;> omega
      have lhsF : ¬ BetweenWalls (wallAt s d k.castSucc)
          (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s lu u) := by
        rw [old_iff]
        unfold BetweenWalls
        omega
      have rhsF : ¬ ((wallAt s d k.castSucc < innerSlot s y x ∧
            innerSlot s y x ≤ wallAt s (d ^^ (w.get k).switchWalls) k.succ) ∨
          (wallAt s (d ^^ (w.get k).switchWalls) k.succ < innerSlot s y x ∧
            innerSlot s y x ≤ wallAt s d k.castSucc)) := by
        unfold innerSlot
        split <;> omega
      exact iff_of_false lhsF rhsF
    · have out1 := outside_x_bounds k1x in1 d
      have out2 := outside_x_bounds k2x (mt sameIn.mpr in1) (d ^^ (w.get k).switchWalls)
      unfold BetweenWalls innerSlot
      split <;> simp only [wallAt, Fin.lt_def] at ox bu out1 out2 ⊢ <;> constructor <;> omega

private theorem stationary_bridge_noncross (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) r)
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
  · exact h.stationary_bridge_between ins page nk1 nk2
      (.inl ⟨rfl, rfl⟩) nm1 mm2 d f (f ^^ (w.get m).switchWalls) old
  · exact (h.stationary_bridge_between ins page nk1 nk2
      (.inr ⟨rfl, rfl⟩) nm2 mm1 d (f ^^ (w.get m).switchWalls) f old.symm).symm

/-- Any block insertion of `A` at `innerSlot s y x` retaining the internal
order of both `A` and `¬ A` yields a valid `TunnelWallOrder`. -/
theorem layout (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) r) (keep : Retained s A r) :
    ∃ z : TunnelWallOrder first w.get, z.wallRank = r := by
  have ord : ∀ a : Column w, r (false, a) < r (true, a) := fun a =>
    (keep (iff_of_eq rfl) false true).mpr (s.ordered a)
  have lam : ∀ ⦃a b : Column w⦄, a ≠ b → LaminarTunnels (wallInterval r a) (wallInterval r b) := by
    intro a b ne
    by_cases ma : A a <;> by_cases mb : A b
    · have cmp := keep (iff_of_true ma mb)
      have inn : InsideTunnel (wallInterval r a) (wallInterval r b) ↔ Inner s a b :=
        and_congr (keep (iff_of_true mb ma) false false) (cmp true true)
      have inn' : InsideTunnel (wallInterval r b) (wallInterval r a) ↔ Inner s b a :=
        and_congr (cmp false false) (keep (iff_of_true mb ma) true true)
      exact (s.laminar ne).imp (cmp true false).mpr
        (Or.imp (keep (iff_of_true mb ma) true false).mpr (Or.imp inn.mpr inn'.mpr))
    · exact (ins.crossed ma mb).imp_right (Or.imp_right Or.inl)
    · exact LaminarTunnels.symm ((ins.crossed mb ma).imp_right (Or.imp_right Or.inl))
    · exact (s.laminar ne).imp (ins.same ma mb true false).mpr
        (Or.imp (ins.same mb ma true false).mpr
          (Or.imp (ins.inner ma mb).mpr (ins.inner mb ma).mpr))
  have step : ∀ k : Fin w.length,
      TunnelStep (w.get k) (tunnelPhase first w.get k.castSucc)
        (wallInterval r k.castSucc) (wallInterval r k.succ) := by
    intro k
    by_cases m1 : A k.castSucc <;> by_cases m2 : A k.succ
    · exact step_of_same (keep (iff_of_true m1 m2)) (keep (iff_of_true m2 m1))
    · have u2 : Inner s k.succ x := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact step_of_same (fun d f => (h.flank_order ins u2 m1 f d).2)
        (fun d f => (h.flank_order ins u2 m1 d f).1)
    · have u1 : Inner s k.castSucc x := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact step_of_same (fun d f => (h.flank_order ins u1 m2 d f).1)
        (fun d f => (h.flank_order ins u1 m2 f d).2)
    · exact step_of_same (ins.same m1 m2) (ins.same m2 m1)
  have links : ∀ k m : Fin w.length, k ≠ m → k.val % 2 = m.val % 2 → ∀ d f : Bool,
      ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
        (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ) := by
    intro k m diff page d f
    have stat_mov : ∀ {k m : Fin w.length} {d f : Bool}, k ≠ m → k.val % 2 = m.val % 2 →
        ¬ A k.castSucc → ¬ A k.succ → A m.castSucc → A m.succ →
        ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
          (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ) := by
      intro k m d f diff page nk1 nk2 mm1 mm2
      obtain ⟨a1, a2, b1, b2⟩ := separated_cuts diff page
      refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
        (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
      rw [ins.uniform nk1 nk2 mm1, ins.uniform nk1 nk2 mm2]
    have swapAlt : ∀ {a b c d : Nat}, ¬ Alternates c d a b → ¬ Alternates a b c d :=
      fun h alt => h (Or.symm alt)
    have old := s.links k m diff page d f
    by_cases k1 : A k.castSucc <;> by_cases k2 : A k.succ <;>
      by_cases m1 : A m.castSucc <;> by_cases m2 : A m.succ
    · exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inl (iff_of_true m1 m2)) old
    · have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, um2⟩))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, um2⟩))
        (.inl (iff_of_true k1 k2)) (.inr (.inr ⟨m1, um2⟩)) old
    · have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inr ⟨k1, um1⟩)) (.inl (iff_of_true k1 m2))
        (.inr (.inr ⟨k2, um1⟩)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inr (.inl ⟨um1, m2⟩)) old
    · exact swapAlt (stat_mov diff.symm page.symm m1 m2 k1 k2)
    · have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inr (.inl ⟨uk2, m1⟩)) (.inr (.inl ⟨uk2, m2⟩))
        (.inr (.inr ⟨k1, uk2⟩)) (.inl (iff_of_true m1 m2)) old
    · have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, um2⟩))
        (.inr (.inl ⟨uk2, m1⟩)) (.inl (iff_of_false k2 m2))
        (.inr (.inr ⟨k1, uk2⟩)) (.inr (.inr ⟨m1, um2⟩)) old
    · have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inr ⟨k1, um1⟩)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_false k2 m1)) (.inr (.inl ⟨uk2, m2⟩))
        (.inr (.inr ⟨k1, uk2⟩)) (.inr (.inl ⟨um1, m2⟩)) old
    · exact swapAlt (h.stationary_bridge_noncross ins diff.symm page.symm m1 m2 (.inr ⟨k1, k2⟩) f d)
    · have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inl ⟨uk1, m1⟩)) (.inr (.inl ⟨uk1, m2⟩))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨uk1, k2⟩)) (.inl (iff_of_true m1 m2)) old
    · have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inl ⟨uk1, m1⟩)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, um2⟩))
        (.inr (.inl ⟨uk1, k2⟩)) (.inr (.inr ⟨m1, um2⟩)) old
    · have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_false k1 m1)) (.inr (.inl ⟨uk1, m2⟩))
        (.inr (.inr ⟨k2, um1⟩)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨uk1, k2⟩)) (.inr (.inl ⟨um1, m2⟩)) old
    · exact swapAlt (h.stationary_bridge_noncross ins diff.symm page.symm m1 m2 (.inl ⟨k1, k2⟩) f d)
    · exact stat_mov diff page k1 k2 m1 m2
    · exact h.stationary_bridge_noncross ins diff page k1 k2 (.inr ⟨m1, m2⟩) d f
    · exact h.stationary_bridge_noncross ins diff page k1 k2 (.inl ⟨m1, m2⟩) d f
    · exact h.noncross_of_good ins keep
        (.inl (iff_of_false k1 m1)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_false k2 m1)) (.inl (iff_of_false k2 m2))
        (.inl (iff_of_false k1 k2)) (.inl (iff_of_false m1 m2)) old
  exact ⟨⟨r, ins.inj, ord, fun ne => lam ne, step, links⟩, rfl⟩

/-- Feasibility: inserting `A` immediately inside `x` on `y`'s side yields a
valid `TunnelWallOrder` retaining the internal order of both parts. -/
theorem compact (h : StrictFanCut s j x y A) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s A (innerSlot s y x) z.wallRank ∧ Retained s A z.wallRank := by
  obtain ⟨r, ins, keep⟩ := insert_exists s A (innerSlot s y x)
  obtain ⟨z, eq⟩ := h.layout ins keep
  exact ⟨z, eq.symm ▸ ins, eq.symm ▸ keep⟩

/-- A moving column `a` lies inside a stationary column `b` in the compacted
stack if and only if `x` lies under `b` in `s`. -/
theorem inner_near (ins : BlockInsertion s A (innerSlot s y x) z.wallRank)
    (ma : A a) (nb : ¬ A b) :
    Inner z a b ↔ Under s x b := by
  have step : Inner z a b ↔
      wallAt s false b < innerSlot s y x ∧ innerSlot s y x ≤ wallAt s true b :=
    and_congr (ins.cross nb ma false false) (ins.reverse ma nb true true)
  rw [step]
  have ox := s.ordered x
  by_cases bx : b = x
  · subst b
    refine iff_of_true ?_ (.inl rfl)
    unfold innerSlot
    split <;> simp only [wallAt, Fin.lt_def] at ox ⊢ <;> omega
  · have ob := s.ordered b
    have lam := s.laminar bx
    have hxb : x ≠ b := Ne.symm bx
    unfold innerSlot Under
    split <;>
      simp only [hxb, false_or, wallAt, Inner, InsideTunnel, BelowTunnel, wallInterval, Fin.lt_def]
        at ox ob lam ⊢ <;> omega

theorem new_inner (ins : BlockInsertion s A (innerSlot s y x) z.wallRank)
    (keep : Retained s A z.wallRank) (ab : Inner z a b) :
    Inner s a b ∨ (A a ∧ ¬ A b ∧ Under s x b) := by
  by_cases ma : A a <;> by_cases mb : A b
  · left
    exact ⟨(keep (iff_of_true mb ma) false false).mp ab.1,
      (keep (iff_of_true ma mb) true true).mp ab.2⟩
  · exact .inr ⟨ma, mb, (inner_near ins ma mb).mp ab⟩
  · exact (ma (ins.down ab mb)).elim
  · left
    exact (ins.inner ma mb).mp ab

theorem touch_inner (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) z.wallRank)
    (e : Ends k a c) (ma : A a) (nb : ¬ A b) (ab : Inner z a b) :
    Inner z c b := by
  have xb : Under s x b := (inner_near ins ma nb).mp ab
  by_cases mc : A c
  · exact (inner_near ins mc nb).mpr xb
  · have cx : Inner s c x := (h.bridge e.reverse mc ma).2.2.1
    exact (ins.inner mc nb).mpr (xb.outer cx)

/-- Compacting a `StrictFanCut` creates no new split pairs. -/
theorem split_before (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) z.wallRank)
    (keep : Retained s A z.wallRank) (sp : Split z k m) : Split s k m := by
  have old {a c b u : Column w} (ek : Ends k a c) (em : Ends m b u)
      (ab : Inner z a b) : Inner s a b := by
    rcases new_inner ins keep ab with sab | ⟨ma, nb, _⟩
    · exact sab
    · exfalso
      have cb : Inner z c b := h.touch_inner ins ek ma nb ab
      have no := sp.not_both (em.imp And.left And.left)
      rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no ab cb
      · exact no cb ab
  refine ⟨sp.1, sp.2.1, sp.2.2.1, ?_⟩
  rcases sp.2.2.2 with ⟨l, r⟩ | ⟨l, r⟩
  · exact .inl ⟨old (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) l,
      old (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) r⟩
  · exact .inr ⟨old (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) l,
      old (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) r⟩

/-- After compacting a `StrictFanCut`, no ray splitting across `j` in `s`
still splits across `j` in `z`. -/
theorem not_split_after (h : StrictFanCut s j x y A)
    (ins : BlockInsertion s A (innerSlot s y x) z.wallRank)
    (sp : Split s i j) (spz : Split z i j) : False := by
  have sep := h.step.ray_apart h.ray s
  have no {u v : Column w} (ei : Ends i u v) (nu : ¬ A u) (mv : A v) : False := by
    have ux : Inner s u x := (h.bridge ei nu mv).2.2.1
    have pair : (Inner z u x ∧ Inner z v y) ∨ (Inner z u y ∧ Inner z v x) := by
      rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact spz.2.2.2
        · exact spz.2.2.2.symm.imp And.symm And.symm
      · rcases ei with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact spz.2.2.2.symm
        · exact spz.2.2.2.imp And.symm And.symm
    rcases pair with ⟨_, vy⟩ | ⟨uy, _⟩
    · exact sep.1 ((inner_near ins mv h.fixed_y).mp vy)
    · exact sep.out (.inr ux) (.inr ((ins.inner nu h.fixed_y).mp uy))
  by_cases m1 : A i.castSucc
  · exact no (.inr ⟨rfl, rfl⟩) ((h.split_cross sp).mp m1) m1
  · exact no (.inl ⟨rfl, rfl⟩) m1 (by_contra fun m2 => m1 ((h.split_cross sp).mpr m2))

local instance (s : TunnelWallOrder first w.get) (i j : Fin w.length) :
    Decidable (Split s i j) := by
  unfold Split Inner InsideTunnel
  infer_instance

/-- If `Split s i j` holds in a `StrictFanCut`, compacting `A` strictly
decreases the split count. -/
theorem splits_lt (h : StrictFanCut s j x y A) (sp : Split s i j) :
    ∃ z : TunnelWallOrder first w.get, splits z < splits s := by
  obtain ⟨z, ins, keep⟩ := h.compact
  refine ⟨z, ?_⟩
  unfold splits
  apply Finset.card_lt_card
  refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    h.split_before ins keep (Finset.mem_filter.mp hp).2⟩, ?_⟩
  intro sub
  have after : Split z i j :=
    (Finset.mem_filter.mp (sub (x := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sp⟩))).2
  exact h.not_split_after ins sp after

/-- A `StrictFanCut` across a ray `j` with a split descendant `i` is impossible
in a minimum-split stack. -/
theorem impossible (h : StrictFanCut s j x y A) (minim : FewestSplits s)
    (sp : Split s i j) : False :=
  let ⟨z, lt⟩ := h.splits_lt sp
  (minim z).not_gt lt

end StrictFanCut

end MapFolding.RayDiagram.Sweep.Packed
