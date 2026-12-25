import MapFolding.PackedFanSlice
import MapFolding.PackedRelocate

/-! Feasibility and split-count improvement for a `FanSlice`.
Given a nonempty slice `A` of strict contacts across a ray `j` (`Ends j x y`),
insert `A` as a single contiguous block immediately inside `x` beside the
extreme stationary bridge target `u₀` closest to `y`. The interval condition
of `FanSlice` forces all stationary bridge targets to occupy a single face on
`j`'s page after deleting the bridges, so all three pages remain noncrossing,
and `Relocate.improve` strictly decreases the split count. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v x y : Column w} {i j k m : Fin w.length} {d f l : Bool}
    {A : Column w → Prop} {r : NewRank w} {t : Nat}

/-- Stationary endpoint of a step crossing from `¬ A` into `A`. -/
def SliceTarget (A : Column w → Prop) (u : Column w) : Prop :=
  ∃ (k : Fin w.length) (v : Column w), Ends k u v ∧ ¬ A u ∧ A v

namespace FanSlice

theorem xy_ne (h : FanSlice s j x y A) : x ≠ y := h.step.different

theorem wall_xy_ne (h : FanSlice s j x y A) : wallAt s false x ≠ wallAt s false y :=
  wall_diff s h.xy_ne false false

theorem not_mem_of_under (h : FanSlice s j x y A) (ux : Under s u x) : ¬ A u := by
  intro mu
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 ((h.flank mu).1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le ((h.flank mu).2 lt) (ux.bounds false).1)

/-- Existence of an extreme stationary bridge target `u₀` closest to `y`
together with its adjacent insertion slot `t` inside `x`. -/
theorem extreme_target (h : FanSlice s j x y A) (ma : A a) :
    ∃ (u₀ : Column w) (t : Nat), SliceTarget A u₀ ∧
      wallAt s false x < t ∧ t ≤ wallAt s true x ∧
      (∀ u, SliceTarget A u → ∀ d : Bool,
        (wallAt s false x < wallAt s false y → wallAt s d u < t) ∧
        (wallAt s false y < wallAt s false x → t ≤ wallAt s d u)) ∧
      ((wallAt s false x < wallAt s false y → t = wallAt s true u₀ + 1) ∧
       (wallAt s false y < wallAt s false x → t = wallAt s false u₀)) := by
  classical
  obtain ⟨k0, v0, u0, e0, mv0, nu0⟩ := crossing_step A ma h.fixed
  let S := Finset.univ.filter (SliceTarget A)
  have hne : S.Nonempty :=
    ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k0, v0, e0.reverse, nu0, mv0⟩⟩
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · obtain ⟨u₀, mu₀, best⟩ := Finset.exists_max_image S (wallAt s true) hne
    have tu₀ : SliceTarget A u₀ := (Finset.mem_filter.mp mu₀).2
    have ⟨_, _, e, nu, mv⟩ := tu₀
    have u₀x : Inner s u₀ x := (h.bridge e nu mv).2.1
    have ou₀ := s.ordered u₀
    refine ⟨u₀, wallAt s true u₀ + 1, tu₀, ?_, ?_, ?_,
      ⟨fun _ => rfl, fun h' => (Nat.lt_asymm lt h').elim⟩⟩
    · simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at u₀x ou₀ ⊢; omega
    · simp only [wallAt, Inner, InsideTunnel, wallInterval] at u₀x ⊢; omega
    · intro u tu d
      have hle : wallAt s true u ≤ wallAt s true u₀ :=
        best u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tu⟩)
      have ou := s.ordered u
      refine ⟨fun _ => ?_, fun h' => (Nat.lt_asymm lt h').elim⟩
      cases d <;> simp only [wallAt, Fin.lt_def] at ou hle ⊢ <;> omega
  · obtain ⟨u₀, mu₀, best⟩ := Finset.exists_min_image S (wallAt s false) hne
    have tu₀ : SliceTarget A u₀ := (Finset.mem_filter.mp mu₀).2
    have ⟨_, _, e, nu, mv⟩ := tu₀
    have u₀x : Inner s u₀ x := (h.bridge e nu mv).2.1
    have ou₀ := s.ordered u₀
    refine ⟨u₀, wallAt s false u₀, tu₀, ?_, ?_, ?_,
      ⟨fun h' => (Nat.lt_asymm lt h').elim, fun _ => rfl⟩⟩
    · simp only [wallAt, Inner, InsideTunnel, wallInterval] at u₀x ⊢; omega
    · simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at u₀x ou₀ ⊢; omega
    · intro u tu d
      have hle : wallAt s false u₀ ≤ wallAt s false u :=
        best u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tu⟩)
      have ou := s.ordered u
      refine ⟨fun h' => (Nat.lt_asymm lt h').elim, fun _ => ?_⟩
      cases d <;> simp only [wallAt, Fin.lt_def] at ou hle ⊢ <;> omega

private theorem between_split_lt {xL xH yL yH u1 u2 v1 v2 lo hi : Nat}
    (hxy : xH < yL)
    (hu1 : xL < u1 ∧ u1 < xH) (hu2 : xL < u2 ∧ u2 < xH)
    (hv1 : yL < v1 ∧ v1 < yH) (hv2 : yL < v2 ∧ v2 < yH)
    (hlo : lo < hi)
    (inU1 : BetweenWalls lo hi u1) (inV1 : BetweenWalls lo hi v1)
    (outU2 : ¬ BetweenWalls lo hi u2) (outV2 : ¬ BetweenWalls lo hi v2)
    (nu : u2 ≠ lo) (nv : v2 ≠ hi) :
    (xL < lo ∧ lo < xH) ∧ (yL < hi ∧ hi < yH) ∧ BetweenWalls v1 v2 hi := by
  unfold BetweenWalls at inU1 inV1 outU2 outV2 ⊢
  omega

private theorem between_split_gt {xL xH yL yH u1 u2 v1 v2 lo hi : Nat}
    (hyx : yH < xL)
    (hu1 : xL < u1 ∧ u1 < xH) (hu2 : xL < u2 ∧ u2 < xH)
    (hv1 : yL < v1 ∧ v1 < yH) (hv2 : yL < v2 ∧ v2 < yH)
    (hlo : lo < hi)
    (inU1 : BetweenWalls lo hi u1) (inV1 : BetweenWalls lo hi v1)
    (outU2 : ¬ BetweenWalls lo hi u2) (outV2 : ¬ BetweenWalls lo hi v2)
    (nu : u2 ≠ hi) (nv : v2 ≠ lo) :
    (xL < hi ∧ hi < xH) ∧ (yL < lo ∧ lo < yH) ∧ BetweenWalls v1 v2 lo := by
  unfold BetweenWalls at inU1 inV1 outU2 outV2 ⊢
  omega

/-- Same-face lemma: no stationary link on `j`'s page separates any two
stationary bridge-target walls. Otherwise noncrossing transfers the separation
to the corresponding moving contacts inside `y`, making the stationary link an
omitted strict descendant contradicting `h.interval`. -/
theorem same_face (h : FanSlice s j x y A)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ) (kp : k.val % 2 = j.val % 2)
    {m₁ m₂ : Fin w.length} {u₁ v₁ u₂ v₂ : Column w}
    (e₁ : Ends m₁ u₁ v₁) (nu₁ : ¬ A u₁) (mv₁ : A v₁)
    (e₂ : Ends m₂ u₂ v₂) (nu₂ : ¬ A u₂) (mv₂ : A v₂)
    (d l₁ l₂ : Bool) :
    BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s l₁ u₁) ↔
    BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
      (wallAt s l₂ u₂) := by
  have one : ∀ {m₁ m₂ : Fin w.length} {u₁ v₁ u₂ v₂ : Column w} {l₁ l₂ : Bool},
      Ends m₁ u₁ v₁ → ¬ A u₁ → A v₁ → Ends m₂ u₂ v₂ → ¬ A u₂ → A v₂ →
      BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s l₁ u₁) →
      BetweenWalls (wallAt s d k.castSucc) (wallAt s (d ^^ (w.get k).switchWalls) k.succ)
        (wallAt s l₂ u₂) := by
    intro m₁ m₂ u₁ v₁ u₂ v₂ l₁ l₂ e₁ nu₁ mv₁ e₂ nu₂ mv₂ hbt1
    by_contra hbt2
    obtain ⟨sp₁, u₁x, v₁y⟩ := h.bridge e₁ nu₁ mv₁
    obtain ⟨sp₂, u₂x, v₂y⟩ := h.bridge e₂ nu₂ mv₂
    have km₁ : k ≠ m₁ := by
      rintro rfl
      rcases e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact nk2 mv₁
      · exact nk1 mv₁
    have km₂ : k ≠ m₂ := by
      rintro rfl
      rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact nk2 mv₂
      · exact nk1 mv₂
    have hlink₁ := Ends.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ)
      e₁ km₁ (kp.trans sp₁.2.2.1.symm) d l₁
    have hlink₂ := Ends.between (s := s) (.inl ⟨rfl, rfl⟩ : Ends k k.castSucc k.succ)
      e₂ km₂ (kp.trans sp₂.2.2.1.symm) d l₂
    rw [sp₁.1, Bool.xor_true] at hlink₁
    rw [sp₂.1, Bool.xor_true] at hlink₂
    have hv₁ : BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s (!l₁) v₁) := hlink₁.mp hbt1
    have hv₂ : ¬ BetweenWalls (wallAt s d k.castSucc)
        (wallAt s (d ^^ (w.get k).switchWalls) k.succ) (wallAt s (!l₂) v₂) := mt hlink₂.mpr hbt2
    have c₁ : StrictFanContact s j x y v₁ := ⟨v₁y, m₁, u₁, sp₁, e₁, u₁x⟩
    have c₂ : StrictFanContact s j x y v₂ := ⟨v₂y, m₂, u₂, sp₂, e₂, u₂x⟩
    have sep := h.step.ray_apart h.ray s
    have bu₁ : wallAt s false x < wallAt s l₁ u₁ ∧ wallAt s l₁ u₁ < wallAt s true x := by
      have o := s.ordered u₁
      cases l₁ <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at u₁x o ⊢ <;> omega
    have bu₂ : wallAt s false x < wallAt s l₂ u₂ ∧ wallAt s l₂ u₂ < wallAt s true x := by
      have o := s.ordered u₂
      cases l₂ <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at u₂x o ⊢ <;> omega
    have bv₁ : wallAt s false y < wallAt s (!l₁) v₁ ∧ wallAt s (!l₁) v₁ < wallAt s true y := by
      have o := s.ordered v₁
      cases !l₁ <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at v₁y o ⊢ <;> omega
    have bv₂ : wallAt s false y < wallAt s (!l₂) v₂ ∧ wallAt s (!l₂) v₂ < wallAt s true y := by
      have o := s.ordered v₂
      cases !l₂ <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at v₂y o ⊢ <;> omega
    have contradict : ∀ {cx cy : Column w} {dx dy : Bool}, Ends k cx cy → ¬ A cy →
        wallAt s false x < wallAt s dx cx → wallAt s dx cx < wallAt s true x →
        wallAt s false y < wallAt s dy cy → wallAt s dy cy < wallAt s true y →
        BetweenWalls (wallAt s (!l₁) v₁) (wallAt s (!l₂) v₂) (wallAt s dy cy) → False := by
      intro cx cy dx dy ek ncy hx1 hx2 hy1 hy2 hmid
      have inX : Inner s cx x := (wall_inside_iff s cx x dx).mp (.inl ⟨hx1, hx2⟩)
      have inY : Inner s cy y := (wall_inside_iff s cy y dy).mp (.inl ⟨hy1, hy2⟩)
      have notInX : ¬ Inner s cy x := fun h' => sep.out (.inr h') (.inr inY)
      have spk : Split s k j := split_of_exit ek inX notInX h.step kp h.ray
      have ccy : StrictFanContact s j x y cy := ⟨inY, k, cx, spk, ek, inX⟩
      exact h.interval c₁ mv₁ c₂ mv₂ ccy ncy (!l₁) (!l₂) dy hmid
    have kdiff : wallAt s d k.castSucc ≠ wallAt s (d ^^ (w.get k).switchWalls) k.succ :=
      wall_diff s (Ends.different (j := k) (.inl ⟨rfl, rfl⟩)) _ _
    obtain ⟨a1, a2, a3, a4⟩ := separated_cuts km₂ (kp.trans sp₂.2.2.1.symm)
    have wne_u₂_1 : wallAt s l₂ u₂ ≠ wallAt s d k.castSucc := by
      have hne : u₂ ≠ k.castSucc := by
        rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a1.symm
        · exact a2.symm
      exact wall_diff s hne _ _
    have wne_u₂_2 : wallAt s l₂ u₂ ≠ wallAt s (d ^^ (w.get k).switchWalls) k.succ := by
      have hne : u₂ ≠ k.succ := by
        rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a3.symm
        · exact a4.symm
      exact wall_diff s hne _ _
    have wne_v₂_1 : wallAt s (!l₂) v₂ ≠ wallAt s d k.castSucc := by
      have hne : v₂ ≠ k.castSucc := by
        rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a2.symm
        · exact a1.symm
      exact wall_diff s hne _ _
    have wne_v₂_2 : wallAt s (!l₂) v₂ ≠ wallAt s (d ^^ (w.get k).switchWalls) k.succ := by
      have hne : v₂ ≠ k.succ := by
        rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact a4.symm
        · exact a3.symm
      exact wall_diff s hne _ _
    have bw_comm : ∀ {p q z : Nat}, BetweenWalls p q z ↔ BetweenWalls q p z := fun {_ _ _} => or_comm
    rcases lt_or_gt_of_ne h.wall_xy_ne with xy_lt | yx_lt
    · have dis : wallAt s true x < wallAt s false y :=
        sep.order (.inl rfl) (.inl rfl) true false xy_lt
      rcases lt_or_gt_of_ne kdiff with kw | kw
      · obtain ⟨hx, hy, hm⟩ :=
          between_split_lt dis bu₁ bu₂ bv₁ bv₂ kw hbt1 hv₁ hbt2 hv₂ wne_u₂_1 wne_v₂_2
        exact contradict (dx := d) (dy := d ^^ (w.get k).switchWalls)
          (.inl ⟨rfl, rfl⟩) nk2 hx.1 hx.2 hy.1 hy.2 hm
      · obtain ⟨hx, hy, hm⟩ :=
          between_split_lt dis bu₁ bu₂ bv₁ bv₂ kw (bw_comm.mp hbt1) (bw_comm.mp hv₁)
            (mt bw_comm.mpr hbt2) (mt bw_comm.mpr hv₂) wne_u₂_2 wne_v₂_1
        exact contradict (dx := d ^^ (w.get k).switchWalls) (dy := d)
          (.inr ⟨rfl, rfl⟩) nk1 hx.1 hx.2 hy.1 hy.2 hm
    · have dis : wallAt s true y < wallAt s false x :=
        sep.symm.order (.inl rfl) (.inl rfl) true false yx_lt
      rcases lt_or_gt_of_ne kdiff with kw | kw
      · obtain ⟨hx, hy, hm⟩ :=
          between_split_gt dis bu₁ bu₂ bv₁ bv₂ kw hbt1 hv₁ hbt2 hv₂ wne_u₂_2 wne_v₂_1
        exact contradict (dx := d ^^ (w.get k).switchWalls) (dy := d)
          (.inr ⟨rfl, rfl⟩) nk1 hx.1 hx.2 hy.1 hy.2 hm
      · obtain ⟨hx, hy, hm⟩ :=
          between_split_gt dis bu₁ bu₂ bv₁ bv₂ kw (bw_comm.mp hbt1) (bw_comm.mp hv₁)
            (mt bw_comm.mpr hbt2) (mt bw_comm.mpr hv₂) wne_u₂_1 wne_v₂_2
        exact contradict (dx := d) (dy := d ^^ (w.get k).switchWalls)
          (.inl ⟨rfl, rfl⟩) nk2 hx.1 hx.2 hy.1 hy.2 hm
  exact ⟨one e₁ nu₁ mv₁ e₂ nu₂ mv₂, one e₂ nu₂ mv₂ e₁ nu₁ mv₁⟩

private theorem target_flank_order (h : FanSlice s j x y A)
    (ins : BlockInsertion s A t r)
    (ht : ∀ u, SliceTarget A u → ∀ d : Bool,
      (wallAt s false x < wallAt s false y → wallAt s d u < t) ∧
      (wallAt s false y < wallAt s false x → t ≤ wallAt s d u))
    (tu : SliceTarget A u) (ma : A a) (d f : Bool) :
    (atRank r d u < atRank r f a ↔ wallAt s d u < wallAt s f a) ∧
    (atRank r f a < atRank r d u ↔ wallAt s f a < wallAt s d u) := by
  have ⟨_, _, eu, nu, mv⟩ := tu
  have ux : Inner s u x := (h.bridge eu nu mv).2.1
  have ou := s.ordered u
  have oa := s.ordered a
  have bu : wallAt s false x < wallAt s d u ∧ wallAt s d u < wallAt s true x := by
    cases d <;> simp only [wallAt, Inner, InsideTunnel, wallInterval, Fin.lt_def] at ux ou ⊢ <;> omega
  have c1 := ins.cross nu ma d f
  have c2 := ins.reverse ma nu f d
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · have fa := (h.flank ma).1 lt
    have htu := (ht u tu d).1 lt
    cases f <;> simp only [wallAt, Fin.lt_def] at bu oa fa htu c1 c2 ⊢ <;> constructor <;> omega
  · have fa := (h.flank ma).2 lt
    have htu := (ht u tu d).2 lt
    cases f <;> simp only [wallAt, Fin.lt_def] at bu oa fa htu c1 c2 ⊢ <;> constructor <;> omega

private theorem pair_order (h : FanSlice s j x y A)
    (ins : BlockInsertion s A t r) (keep : Retained s A r)
    (ht : ∀ u, SliceTarget A u → ∀ d : Bool,
      (wallAt s false x < wallAt s false y → wallAt s d u < t) ∧
      (wallAt s false y < wallAt s false x → t ≤ wallAt s d u))
    (gp : (A a ↔ A b) ∨ (SliceTarget A a ∧ A b) ∨ (A a ∧ SliceTarget A b)) (d f : Bool) :
    atRank r d a < atRank r f b ↔ wallAt s d a < wallAt s f b := by
  rcases gp with eq | ⟨ta, mb⟩ | ⟨ma, tb⟩
  · exact keep eq d f
  · exact (h.target_flank_order ins ht ta mb d f).1
  · exact (h.target_flank_order ins ht tb ma f d).2

private theorem noncross_of_good {a₁ a₂ b₁ b₂ : Column w} {d₁ d₂ f₁ f₂ : Bool}
    (h : FanSlice s j x y A) (ins : BlockInsertion s A t r) (keep : Retained s A r)
    (ht : ∀ u, SliceTarget A u → ∀ d : Bool,
      (wallAt s false x < wallAt s false y → wallAt s d u < t) ∧
      (wallAt s false y < wallAt s false x → t ≤ wallAt s d u))
    (g1 : (A a₁ ↔ A b₁) ∨ (SliceTarget A a₁ ∧ A b₁) ∨ (A a₁ ∧ SliceTarget A b₁))
    (g2 : (A a₁ ↔ A b₂) ∨ (SliceTarget A a₁ ∧ A b₂) ∨ (A a₁ ∧ SliceTarget A b₂))
    (g3 : (A a₂ ↔ A b₁) ∨ (SliceTarget A a₂ ∧ A b₁) ∨ (A a₂ ∧ SliceTarget A b₁))
    (g4 : (A a₂ ↔ A b₂) ∨ (SliceTarget A a₂ ∧ A b₂) ∨ (A a₂ ∧ SliceTarget A b₂))
    (g5 : (A a₁ ↔ A a₂) ∨ (SliceTarget A a₁ ∧ A a₂) ∨ (A a₁ ∧ SliceTarget A a₂))
    (g6 : (A b₁ ↔ A b₂) ∨ (SliceTarget A b₁ ∧ A b₂) ∨ (A b₁ ∧ SliceTarget A b₂))
    (old : ¬ Alternates (wallAt s d₁ a₁) (wallAt s d₂ a₂) (wallAt s f₁ b₁) (wallAt s f₂ b₂)) :
    ¬ Alternates (atRank r d₁ a₁) (atRank r d₂ a₂) (atRank r f₁ b₁) (atRank r f₂ b₂) := by
  have symm_gp {p q : Column w}
      (g : (A p ↔ A q) ∨ (SliceTarget A p ∧ A q) ∨ (A p ∧ SliceTarget A q)) :
      (A q ↔ A p) ∨ (SliceTarget A q ∧ A p) ∨ (A q ∧ SliceTarget A p) := by
    rcases g with e | h1 | h2
    · exact .inl e.symm
    · exact .inr (.inr ⟨h1.2, h1.1⟩)
    · exact .inr (.inl ⟨h2.2, h2.1⟩)
  have o1 := h.pair_order ins keep ht g1 d₁ f₁
  have o1' := h.pair_order ins keep ht (symm_gp g1) f₁ d₁
  have o2 := h.pair_order ins keep ht g2 d₁ f₂
  have o2' := h.pair_order ins keep ht (symm_gp g2) f₂ d₁
  have o3 := h.pair_order ins keep ht g3 d₂ f₁
  have o3' := h.pair_order ins keep ht (symm_gp g3) f₁ d₂
  have o4 := h.pair_order ins keep ht g4 d₂ f₂
  have o4' := h.pair_order ins keep ht (symm_gp g4) f₂ d₂
  have o5 := h.pair_order ins keep ht g5 d₁ d₂
  have o5' := h.pair_order ins keep ht (symm_gp g5) d₂ d₁
  have o6 := h.pair_order ins keep ht g6 f₁ f₂
  have o6' := h.pair_order ins keep ht (symm_gp g6) f₂ f₁
  intro alt
  apply old
  unfold Alternates at alt ⊢
  simp only [Nat.min_def, Nat.max_def] at alt ⊢
  split_ifs at alt ⊢ <;> omega

private theorem stationary_bridge_between (h : FanSlice s j x y A)
    (ins : BlockInsertion s A t r)
    {u₀ : Column w} (tu₀ : SliceTarget A u₀)
    (ht_eq : (wallAt s false x < wallAt s false y → t = wallAt s true u₀ + 1) ∧
             (wallAt s false y < wallAt s false x → t = wallAt s false u₀))
    (page : k.val % 2 = m.val % 2)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ)
    (em : Ends m u v) (nu : ¬ A u) (mv : A v) (d lu : Bool) :
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r lu u) ↔
    BetweenWalls (atRank r d k.castSucc)
      (atRank r (d ^^ (w.get k).switchWalls) k.succ) (atRank r (lu ^^ (w.get m).switchWalls) v) := by
  obtain ⟨sp, _, _⟩ := h.bridge em nu mv
  have kp : k.val % 2 = j.val % 2 := page.trans sp.2.2.1
  obtain ⟨m₀, v₀, em₀, nu₀, mv₀⟩ := tu₀
  obtain ⟨sp₀, _, _⟩ := h.bridge em₀ nu₀ mv₀
  have km₀ : k ≠ m₀ := by
    rintro rfl
    rcases em₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nk2 mv₀
    · exact nk1 mv₀
  obtain ⟨n1, n2, n3, n4⟩ := separated_cuts km₀ (kp.trans sp₀.2.2.1.symm)
  have k1u₀ : k.castSucc ≠ u₀ := by
    rcases em₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact n1
    · exact n2
  have k2u₀ : k.succ ≠ u₀ := by
    rcases em₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact n3
    · exact n4
  rw [ins.fixed nk1 nk2 nu, ins.uniform nk1 nk2 mv]
  rcases lt_or_gt_of_ne h.wall_xy_ne with lt | lt
  · rw [ht_eq.1 lt, h.same_face nk1 nk2 kp em nu mv em₀ nu₀ mv₀ d lu true]
    have w1 : wallAt s d k.castSucc ≠ wallAt s true u₀ := wall_diff s k1u₀ _ _
    have w2 : wallAt s (d ^^ (w.get k).switchWalls) k.succ ≠ wallAt s true u₀ := wall_diff s k2u₀ _ _
    unfold BetweenWalls
    omega
  · rw [ht_eq.2 lt, h.same_face nk1 nk2 kp em nu mv em₀ nu₀ mv₀ d lu false]
    have w1 : wallAt s d k.castSucc ≠ wallAt s false u₀ := wall_diff s k1u₀ _ _
    have w2 : wallAt s (d ^^ (w.get k).switchWalls) k.succ ≠ wallAt s false u₀ := wall_diff s k2u₀ _ _
    unfold BetweenWalls
    omega

private theorem stationary_bridge_noncross (h : FanSlice s j x y A)
    (ins : BlockInsertion s A t r)
    {u₀ : Column w} (tu₀ : SliceTarget A u₀)
    (ht_eq : (wallAt s false x < wallAt s false y → t = wallAt s true u₀ + 1) ∧
             (wallAt s false y < wallAt s false x → t = wallAt s false u₀))
    (diff : k ≠ m) (page : k.val % 2 = m.val % 2)
    (nk1 : ¬ A k.castSucc) (nk2 : ¬ A k.succ)
    (cross : (¬ A m.castSucc ∧ A m.succ) ∨ (A m.castSucc ∧ ¬ A m.succ)) (d f : Bool) :
    ¬ Alternates (atRank r d k.castSucc) (atRank r (d ^^ (w.get k).switchWalls) k.succ)
      (atRank r f m.castSucc) (atRank r (f ^^ (w.get m).switchWalls) m.succ) := by
  obtain ⟨a1, a2, b1, b2⟩ := separated_cuts diff page
  refine (not_alternates_iff_between_walls (ins.wall_ne a1 _ _) (ins.wall_ne a2 _ _)
    (ins.wall_ne b1 _ _) (ins.wall_ne b2 _ _)).mpr ?_
  rcases cross with ⟨nm1, mm2⟩ | ⟨mm1, nm2⟩
  · exact h.stationary_bridge_between ins tu₀ ht_eq page nk1 nk2 (.inl ⟨rfl, rfl⟩) nm1 mm2 d f
  · have h' := h.stationary_bridge_between ins tu₀ ht_eq page nk1 nk2
      (.inr ⟨rfl, rfl⟩) nm2 mm1 d (f ^^ (w.get m).switchWalls)
    simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using h'.symm

/-- Feasibility: inserting `A` as a single contiguous block at the extreme
slot `t` inside `x` produces a valid `TunnelWallOrder` retaining the internal
order of both `A` and `¬ A`. -/
theorem compact (h : FanSlice s j x y A) (ma : A a) :
    ∃ (t : Nat) (z : TunnelWallOrder first w.get),
      wallAt s false x < t ∧ t ≤ wallAt s true x ∧
      BlockInsertion s A t z.wallRank ∧ Retained s A z.wallRank := by
  obtain ⟨u₀, t, tu₀, htx1, htx2, ht, ht_eq⟩ := h.extreme_target ma
  obtain ⟨r, ins, keep⟩ := insert_exists s A t
  have ord : ∀ c : Column w, r (false, c) < r (true, c) := fun c =>
    (keep (iff_of_eq rfl) false true).mpr (s.ordered c)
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
    · have t2 : SliceTarget A k.succ := ⟨k, k.castSucc, .inr ⟨rfl, rfl⟩, m2, m1⟩
      exact step_of_same (fun d f => (h.target_flank_order ins ht t2 m1 f d).2)
        (fun d f => (h.target_flank_order ins ht t2 m1 d f).1)
    · have t1 : SliceTarget A k.castSucc := ⟨k, k.succ, .inl ⟨rfl, rfl⟩, m1, m2⟩
      exact step_of_same (fun d f => (h.target_flank_order ins ht t1 m2 d f).1)
        (fun d f => (h.target_flank_order ins ht t1 m2 f d).2)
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
    · exact h.noncross_of_good ins keep ht
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inl (iff_of_true m1 m2)) old
    · have tm2 : SliceTarget A m.succ := ⟨m, m.castSucc, .inr ⟨rfl, rfl⟩, m2, m1⟩
      exact h.noncross_of_good ins keep ht
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, tm2⟩))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, tm2⟩))
        (.inl (iff_of_true k1 k2)) (.inr (.inr ⟨m1, tm2⟩)) old
    · have tm1 : SliceTarget A m.castSucc := ⟨m, m.succ, .inl ⟨rfl, rfl⟩, m1, m2⟩
      exact h.noncross_of_good ins keep ht
        (.inr (.inr ⟨k1, tm1⟩)) (.inl (iff_of_true k1 m2))
        (.inr (.inr ⟨k2, tm1⟩)) (.inl (iff_of_true k2 m2))
        (.inl (iff_of_true k1 k2)) (.inr (.inl ⟨tm1, m2⟩)) old
    · exact swapAlt (stat_mov diff.symm page.symm m1 m2 k1 k2)
    · have tk2 : SliceTarget A k.succ := ⟨k, k.castSucc, .inr ⟨rfl, rfl⟩, k2, k1⟩
      exact h.noncross_of_good ins keep ht
        (.inl (iff_of_true k1 m1)) (.inl (iff_of_true k1 m2))
        (.inr (.inl ⟨tk2, m1⟩)) (.inr (.inl ⟨tk2, m2⟩))
        (.inr (.inr ⟨k1, tk2⟩)) (.inl (iff_of_true m1 m2)) old
    · have tk2 : SliceTarget A k.succ := ⟨k, k.castSucc, .inr ⟨rfl, rfl⟩, k2, k1⟩
      have tm2 : SliceTarget A m.succ := ⟨m, m.castSucc, .inr ⟨rfl, rfl⟩, m2, m1⟩
      exact h.noncross_of_good ins keep ht
        (.inl (iff_of_true k1 m1)) (.inr (.inr ⟨k1, tm2⟩))
        (.inr (.inl ⟨tk2, m1⟩)) (.inl (iff_of_false k2 m2))
        (.inr (.inr ⟨k1, tk2⟩)) (.inr (.inr ⟨m1, tm2⟩)) old
    · have tk2 : SliceTarget A k.succ := ⟨k, k.castSucc, .inr ⟨rfl, rfl⟩, k2, k1⟩
      have tm1 : SliceTarget A m.castSucc := ⟨m, m.succ, .inl ⟨rfl, rfl⟩, m1, m2⟩
      exact h.noncross_of_good ins keep ht
        (.inr (.inr ⟨k1, tm1⟩)) (.inl (iff_of_true k1 m2))
        (.inl (iff_of_false k2 m1)) (.inr (.inl ⟨tk2, m2⟩))
        (.inr (.inr ⟨k1, tk2⟩)) (.inr (.inl ⟨tm1, m2⟩)) old
    · exact swapAlt (h.stationary_bridge_noncross ins tu₀ ht_eq diff.symm page.symm m1 m2 (.inr ⟨k1, k2⟩) f d)
    · have tk1 : SliceTarget A k.castSucc := ⟨k, k.succ, .inl ⟨rfl, rfl⟩, k1, k2⟩
      exact h.noncross_of_good ins keep ht
        (.inr (.inl ⟨tk1, m1⟩)) (.inr (.inl ⟨tk1, m2⟩))
        (.inl (iff_of_true k2 m1)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨tk1, k2⟩)) (.inl (iff_of_true m1 m2)) old
    · have tk1 : SliceTarget A k.castSucc := ⟨k, k.succ, .inl ⟨rfl, rfl⟩, k1, k2⟩
      have tm2 : SliceTarget A m.succ := ⟨m, m.castSucc, .inr ⟨rfl, rfl⟩, m2, m1⟩
      exact h.noncross_of_good ins keep ht
        (.inr (.inl ⟨tk1, m1⟩)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_true k2 m1)) (.inr (.inr ⟨k2, tm2⟩))
        (.inr (.inl ⟨tk1, k2⟩)) (.inr (.inr ⟨m1, tm2⟩)) old
    · have tk1 : SliceTarget A k.castSucc := ⟨k, k.succ, .inl ⟨rfl, rfl⟩, k1, k2⟩
      have tm1 : SliceTarget A m.castSucc := ⟨m, m.succ, .inl ⟨rfl, rfl⟩, m1, m2⟩
      exact h.noncross_of_good ins keep ht
        (.inl (iff_of_false k1 m1)) (.inr (.inl ⟨tk1, m2⟩))
        (.inr (.inr ⟨k2, tm1⟩)) (.inl (iff_of_true k2 m2))
        (.inr (.inl ⟨tk1, k2⟩)) (.inr (.inl ⟨tm1, m2⟩)) old
    · exact swapAlt (h.stationary_bridge_noncross ins tu₀ ht_eq diff.symm page.symm m1 m2 (.inl ⟨k1, k2⟩) f d)
    · exact stat_mov diff page k1 k2 m1 m2
    · exact h.stationary_bridge_noncross ins tu₀ ht_eq diff page k1 k2 (.inr ⟨m1, m2⟩) d f
    · exact h.stationary_bridge_noncross ins tu₀ ht_eq diff page k1 k2 (.inl ⟨m1, m2⟩) d f
    · exact h.noncross_of_good ins keep ht
        (.inl (iff_of_false k1 m1)) (.inl (iff_of_false k1 m2))
        (.inl (iff_of_false k2 m1)) (.inl (iff_of_false k2 m2))
        (.inl (iff_of_false k1 k2)) (.inl (iff_of_false m1 m2)) old
  exact ⟨t, ⟨r, ins.inj, ord, fun ne => lam ne, step, links⟩, htx1, htx2, ins, keep⟩

/-- The compacted stack satisfies `Relocate s z A x`. -/
theorem relocate (h : FanSlice s j x y A)
    (htx1 : wallAt s false x < t) (htx2 : t ≤ wallAt s true x)
    (ins : BlockInsertion s A t z.wallRank) (keep : Retained s A z.wallRank) :
    Relocate s z A x := by
  have away : ∀ ⦃a⦄, A a → ¬ Inner s a x := fun _ ma ax => h.not_mem_of_under (.inr ax) ma
  have mem_in : ∀ ⦃a⦄, A a → Inner z a x := fun _ ma =>
    ⟨(ins.cross h.fixed ma false false).mpr htx1,
     (ins.reverse ma h.fixed true true).mpr htx2⟩
  have lands : Lands z A x := by
    intro k _ touch
    have side : ∀ {u v : Column w}, Ends k u v → A u → Inner z v x := by
      intro u v ek mu
      by_cases mv : A v
      · exact mem_in mv
      · have vx : Inner s v x := (h.bridge ek.reverse mv mu).2.1
        exact (ins.inner mv h.fixed).mpr vx
    rcases touch with m1 | m2
    · exact ⟨mem_in m1, side (.inl ⟨rfl, rfl⟩) m1⟩
    · exact ⟨side (.inr ⟨rfl, rfl⟩) m2, mem_in m2⟩
  have gain : ∀ ⦃a b⦄, Inner z a b → Inner s a b ∨ (A a ∧ ¬ A b) := by
    intro a b ab
    by_cases ma : A a <;> by_cases mb : A b
    · left
      exact ⟨(keep (iff_of_true mb ma) false false).mp ab.1,
        (keep (iff_of_true ma mb) true true).mp ab.2⟩
    · exact .inr ⟨ma, mb⟩
    · exact (ma (ins.down ab mb)).elim
    · left
      exact (ins.inner ma mb).mp ab
  have together : ∀ ⦃a b c⦄, A a → A c → ¬ A b → Inner z a b → Inner z c b := by
    intro a b c ma mc nb ab
    have h1 : wallAt s false b < t := (ins.cross nb ma false false).mp ab.1
    have h2 : t ≤ wallAt s true b := (ins.reverse ma nb true true).mp ab.2
    exact ⟨(ins.cross nb mc false false).mpr h1, (ins.reverse mc nb true true).mpr h2⟩
  exact ⟨away, lands, gain, fun _ _ ab mb => ins.down ab mb, together⟩

/-- Any nonempty `FanSlice` strictly reduces the split count. -/
theorem splits_lt (h : FanSlice s j x y A) (ma : A a) :
    ∃ z : TunnelWallOrder first w.get, splits z < splits s := by
  obtain ⟨t, z, htx1, htx2, ins, keep⟩ := h.compact ma
  obtain ⟨k, v, u, ek, mv, nu⟩ := crossing_step A ma h.fixed
  have sp : Split s k j := (h.bridge ek.reverse nu mv).1
  have touch : Touches A k := by
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl mv
    · exact .inr mv
  exact ⟨z, (h.relocate htx1 htx2 ins keep).improve sp touch h.step.reverse⟩

/-- A nonempty `FanSlice` is impossible in a minimum-split stack. -/
theorem impossible (h : FanSlice s j x y A) (minim : FewestSplits s) (ma : A a) : False :=
  let ⟨z, lt⟩ := h.splits_lt ma
  (minim z).not_gt lt

end FanSlice

end MapFolding.RayDiagram.Sweep.Packed
