import MapFolding.PackedRootReturns

/-! Multiple-link compact insertion across a ray `j` (`FanCut`):
retain the relative wall order inside a moving subset `A` (lying wholly on
`y`'s flank of `x`) and inside its complement, and insert `A` as a single
contiguous block at `slot s y x` immediately beside `x` on `y`'s side. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length} {d f l : Bool}
    {A : Column w → Prop} {r : NewRank w}

/-- A multiple-link cut across a ray `j` with stationary endpoint `x` and
moving endpoint `y`. Every column in `A` lies strictly on `y`'s flank of `x`,
every step between `¬ A` and `A` is a ray on `j`'s page from a stationary
column under `x` to a moving column under `y`, and every ray splitting across
`j` crosses between `A` and its complement. -/
structure FanCut (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y : Column w) (A : Column w → Prop) : Prop where
  step : Ends j x y
  ray : (w.get j).switchWalls = true
  fixed : ¬ A x
  moving : A y
  flank : ∀ ⦃a : Column w⦄, A a →
    (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
    (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x)
  bridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
    k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Under s u x ∧ Under s v y
  split_cross : ∀ ⦃i : Fin w.length⦄, Split s i j → (A i.castSucc ↔ ¬ A i.succ)

namespace FanCut

theorem xy_ne (h : FanCut s j x y A) : x ≠ y := h.step.different

theorem wall_xy_ne (h : FanCut s j x y A) : wallAt s false x ≠ wallAt s false y :=
  wall_diff s h.xy_ne false false

theorem not_mem_of_under (h : FanCut s j x y A) (ux : Under s u x) : ¬ A u := by
  intro mu
  have ou := s.ordered u
  have b1 := (ux.bounds false).1
  have b2 := (ux.bounds true).2
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · have := (h.flank mu).1 lt
    simp only [wallAt, Fin.lt_def] at ou b2 this
    omega
  · have := (h.flank mu).2 lt
    simp only [wallAt, depth, Fin.lt_def] at ou b1 this
    omega

theorem flank_order (h : FanCut s j x y A) (ins : BlockInsertion s A (slot s y x) r)
    (ux : Under s u x) (ma : A a) (d f : Bool) :
    (atRank r d u < atRank r f a ↔ wallAt s d u < wallAt s f a) ∧
    (atRank r f a < atRank r d u ↔ wallAt s f a < wallAt s d u) := by
  have nu : ¬ A u := h.not_mem_of_under ux
  have bu := ux.bounds d
  have oa := s.ordered a
  have ox := s.ordered x
  have c1 := ins.cross nu ma d f
  have c2 := ins.reverse ma nu f d
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · have fa := (h.flank ma).1 lt
    have hslot : slot s y x = wallAt s true x + 1 := by
      unfold slot
      have : ¬ wallAt s false y < wallAt s false x := by omega
      simp [this]
    rw [hslot] at c1 c2
    cases f <;> simp only [wallAt, depth, Fin.lt_def] at bu oa ox fa lt c1 c2 ⊢ <;> constructor <;> omega
  · have fa := (h.flank ma).2 lt
    have hslot : slot s y x = wallAt s false x := by
      unfold slot
      simp [lt]
    rw [hslot] at c1 c2
    cases f <;> simp only [wallAt, depth, Fin.lt_def] at bu oa ox fa lt c1 c2 ⊢ <;> constructor <;> omega

private theorem pair_order (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) r) (keep : Retained s A r)
    (gp : (A a ↔ A b) ∨ (Under s a x ∧ A b) ∨ (A a ∧ Under s b x)) (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  rcases gp with eq | ⟨ax, mb⟩ | ⟨ma, bx⟩
  · exact keep eq d f
  · exact (h.flank_order ins ax mb d f).1
  · exact (h.flank_order ins bx ma f d).2

private theorem noncross_of_good {a₁ a₂ b₁ b₂ : Column w} {d₁ d₂ f₁ f₂ : Bool}
    (h : FanCut s j x y A) (ins : BlockInsertion s A (slot s y x) r) (keep : Retained s A r)
    (g1 : (A a₁ ↔ A b₁) ∨ (Under s a₁ x ∧ A b₁) ∨ (A a₁ ∧ Under s b₁ x))
    (g2 : (A a₁ ↔ A b₂) ∨ (Under s a₁ x ∧ A b₂) ∨ (A a₁ ∧ Under s b₂ x))
    (g3 : (A a₂ ↔ A b₁) ∨ (Under s a₂ x ∧ A b₁) ∨ (A a₂ ∧ Under s b₁ x))
    (g4 : (A a₂ ↔ A b₂) ∨ (Under s a₂ x ∧ A b₂) ∨ (A a₂ ∧ Under s b₂ x))
    (g5 : (A a₁ ↔ A a₂) ∨ (Under s a₁ x ∧ A a₂) ∨ (A a₁ ∧ Under s a₂ x))
    (g6 : (A b₁ ↔ A b₂) ∨ (Under s b₁ x ∧ A b₂) ∨ (A b₁ ∧ Under s b₂ x))
    (old : ¬ Alternates (wallAt s d₁ a₁) (wallAt s d₂ a₂) (wallAt s f₁ b₁) (wallAt s f₂ b₂)) :
    ¬ Alternates (atRank r d₁ a₁) (atRank r d₂ a₂) (atRank r f₁ b₁) (atRank r f₂ b₂) := by
  have symm_gp {p q : Column w}
      (g : (A p ↔ A q) ∨ (Under s p x ∧ A q) ∨ (A p ∧ Under s q x)) :
      (A q ↔ A p) ∨ (Under s q x ∧ A p) ∨ (A q ∧ Under s p x) := by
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

private theorem stationary_bridge_between (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) r)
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
  have kj : k ≠ j := by
    rintro rfl
    rcases h.step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nk2 h.moving
    · exact nk1 h.moving
  obtain ⟨n1, n2, n3, n4⟩ := separated_cuts kj kp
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
  rw [ins.fixed nk1 nk2 nu, ins.uniform nk1 nk2 mv]
  have ox := s.ordered x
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
    have rhsF : ¬ ((wallAt s d k.castSucc < slot s y x ∧
          slot s y x ≤ wallAt s (d ^^ (w.get k).switchWalls) k.succ) ∨
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ < slot s y x ∧
          slot s y x ≤ wallAt s d k.castSucc)) := by
      unfold slot
      split <;> omega
    exact iff_of_false lhsF rhsF
  · have out1 := outside_x_bounds k1x in1 d
    have out2 := outside_x_bounds k2x (mt sameIn.mpr in1) (d ^^ (w.get k).switchWalls)
    have bu := ux.bounds lu
    unfold BetweenWalls slot
    split <;> simp only [wallAt, depth, Fin.lt_def] at ox bu out1 out2 ⊢ <;> constructor <;> omega

private theorem stationary_bridge_noncross (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) r)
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

/-- Any block insertion of `A` at `slot s y x` retaining the internal order
of both `A` and `¬ A` yields a valid `TunnelWallOrder`. -/
theorem layout (h : FanCut s j x y A)
    (ins : BlockInsertion s A (slot s y x) r) (keep : Retained s A r) :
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
    · have u2 : Under s k.succ x := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact step_of_same (fun d f => (h.flank_order ins u2 m1 f d).2)
        (fun d f => (h.flank_order ins u2 m1 d f).1)
    · have u1 : Under s k.castSucc x := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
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
    · -- moving + moving
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inl (iff_of_true m1 m2)) old
    · -- moving + interface (m.succ stationary)
      have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, um2⟩))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, um2⟩))
        (.inl (iff_of_true k1 k2)) (.inr (.inr ⟨m1, um2⟩)) old
    · -- moving + interface (m.castSucc stationary)
      have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inr ⟨k1, um1⟩)) (.inl (iff_of_true k1 m2))
        (.inr (.inr ⟨k2, um1⟩)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inr (.inl ⟨um1, m2⟩)) old
    · -- moving + stationary
      exact swapAlt (stat_mov diff.symm page.symm m1 m2 k1 k2)
    · -- interface (k.succ stationary) + moving
      have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inr (.inl ⟨uk2, m1⟩)) (.inr (.inl ⟨uk2, m2⟩))
        (.inr (.inr ⟨k1, uk2⟩)) (.inl (iff_of_true m1 m2)) old
    · -- interface (k.succ) + interface (m.succ)
      have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, um2⟩))
        (.inr (.inl ⟨uk2, m1⟩)) (.inl (iff_of_false k2 m2))
        (.inr (.inr ⟨k1, uk2⟩)) (.inr (.inr ⟨m1, um2⟩)) old
    · -- interface (k.succ) + interface (m.castSucc)
      have uk2 := (h.bridge (.inr ⟨rfl, rfl⟩) k2 k1).2.2.1
      have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inr ⟨k1, um1⟩)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_false k2 m1)) (.inr (.inl ⟨uk2, m2⟩))
        (.inr (.inr ⟨k1, uk2⟩)) (.inr (.inl ⟨um1, m2⟩)) old
    · -- interface (k.succ) + stationary
      exact swapAlt (h.stationary_bridge_noncross ins diff.symm page.symm m1 m2 (.inr ⟨k1, k2⟩) f d)
    · -- interface (k.castSucc stationary) + moving
      have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inl ⟨uk1, m1⟩)) (.inr (.inl ⟨uk1, m2⟩))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨uk1, k2⟩)) (.inl (iff_of_true m1 m2)) old
    · -- interface (k.castSucc) + interface (m.succ)
      have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      have um2 := (h.bridge (.inr ⟨rfl, rfl⟩) m2 m1).2.2.1
      exact h.noncross_of_good ins keep
        (.inr (.inl ⟨uk1, m1⟩)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, um2⟩))
        (.inr (.inl ⟨uk1, k2⟩)) (.inr (.inr ⟨m1, um2⟩)) old
    · -- interface (k.castSucc) + interface (m.castSucc)
      have uk1 := (h.bridge (.inl ⟨rfl, rfl⟩) k1 k2).2.2.1
      have um1 := (h.bridge (.inl ⟨rfl, rfl⟩) m1 m2).2.2.1
      exact h.noncross_of_good ins keep
        (.inl (iff_of_false k1 m1)) (.inr (.inl ⟨uk1, m2⟩))
        (.inr (.inr ⟨k2, um1⟩)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨uk1, k2⟩)) (.inr (.inl ⟨um1, m2⟩)) old
    · -- interface (k.castSucc) + stationary
      exact swapAlt (h.stationary_bridge_noncross ins diff.symm page.symm m1 m2 (.inl ⟨k1, k2⟩) f d)
    · -- stationary + moving
      exact stat_mov diff page k1 k2 m1 m2
    · -- stationary + interface (m.succ)
      exact h.stationary_bridge_noncross ins diff page k1 k2 (.inr ⟨m1, m2⟩) d f
    · -- stationary + interface (m.castSucc)
      exact h.stationary_bridge_noncross ins diff page k1 k2 (.inl ⟨m1, m2⟩) d f
    · -- stationary + stationary
      exact h.noncross_of_good ins keep
        (.inl (iff_of_false k1 m1)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_false k2 m1)) (.inl (iff_of_false k2 m2))
        (.inl (iff_of_false k1 k2)) (.inl (iff_of_false m1 m2)) old
  exact ⟨⟨r, ins.inj, ord, fun ne => lam ne, step, links⟩, rfl⟩

/-- Feasibility theorem: inserting the moving part `A` of a `FanCut` as a
single contiguous block immediately beside `x` on `y`'s side produces a valid
`TunnelWallOrder` retaining the internal order of both `A` and `¬ A`. -/
theorem compact (h : FanCut s j x y A) :
    ∃ z : TunnelWallOrder first w.get,
      BlockInsertion s A (slot s y x) z.wallRank ∧ Retained s A z.wallRank := by
  obtain ⟨r, ins, keep⟩ := insert_exists s A (slot s y x)
  obtain ⟨z, eq⟩ := h.layout ins keep
  exact ⟨z, eq.symm ▸ ins, eq.symm ▸ keep⟩

end FanCut

end MapFolding.RayDiagram.Sweep.Packed
