import MapFolding.PackedFanImprove

/-! Escape theorem for a `FanCut` in a minimum-split stack.
Whenever `Split s j m` holds (`Ends j x y`) and `B` is any region containing
`y` and its interior while lying wholly on `y`'s flank of `x`, there is a
contiguous word segment wholly in `B` from a `y`-side contact of `j` (or a
split descendant of `j`) to a column exiting `B` via a step that is neither
`j` nor a split across `j`. Specializing to `B = Under s · h` (and in
particular to the root `r y` when `r x ≠ r y`) forces the escaping exit either
to use the opposite page or to leave from outside `Under s · y`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c h u v x y : Column w} {i j k m : Fin w.length}
    {B : Column w → Prop} {r : Column w → Column w}

/-- Every column in the closed index interval between `a` and `b` lies in `B`. -/
def InRegionSegment (B : Column w → Prop) (a b : Column w) : Prop :=
  ∀ c : Column w, min a.val b.val ≤ c.val → c.val ≤ max a.val b.val → B c

namespace InRegionSegment

theorem refl (ha : B a) : InRegionSegment B a a := by
  intro c lo hi
  rw [min_self] at lo
  rw [max_self] at hi
  exact (Fin.ext (le_antisymm hi lo) : c = a) ▸ ha

theorem symm (h : InRegionSegment B a b) : InRegionSegment B b a := by
  intro c lo hi
  rw [min_comm] at lo
  rw [max_comm] at hi
  exact h c lo hi

theorem trans (hab : InRegionSegment B a b) (hbc : InRegionSegment B b c) :
    InRegionSegment B a c := by
  intro d lo hi
  rcases le_total d.val b.val with db | bd
  · rcases min_le_iff.mp lo with ad | cd
    · exact hab d (min_le_of_left_le ad) (db.trans (le_max_right _ _))
    · exact hbc d (min_le_of_right_le cd) (db.trans (le_max_left _ _))
  · rcases le_max_iff.mp hi with da | dc
    · exact hab d (min_le_of_right_le bd) (da.trans (le_max_left _ _))
    · exact hbc d (min_le_of_left_le bd) (dc.trans (le_max_right _ _))

theorem left_mem (h : InRegionSegment B a b) : B a :=
  h a (min_le_left _ _) (le_max_left _ _)

theorem right_mem (h : InRegionSegment B a b) : B b :=
  h b (min_le_right _ _) (le_max_right _ _)

theorem of_ends (e : Ends k a b) (ha : B a) (hb : B b) : InRegionSegment B a b := by
  intro c lo hi
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hle : k.castSucc.val ≤ k.succ.val := Nat.le_succ k.val
    rw [min_eq_left hle] at lo
    rw [max_eq_right hle] at hi
    simp only [Fin.val_castSucc, Fin.val_succ] at lo hi
    rcases Nat.le_or_eq_of_le_succ hi with h1 | h2
    · exact (Fin.ext (le_antisymm h1 lo) : c = k.castSucc) ▸ ha
    · exact (Fin.ext h2 : c = k.succ) ▸ hb
  · have hle : k.castSucc.val ≤ k.succ.val := Nat.le_succ k.val
    rw [min_eq_right hle] at lo
    rw [max_eq_left hle] at hi
    simp only [Fin.val_castSucc, Fin.val_succ] at lo hi
    rcases Nat.le_or_eq_of_le_succ hi with h1 | h2
    · exact (Fin.ext (le_antisymm h1 lo) : c = k.castSucc) ▸ hb
    · exact (Fin.ext h2 : c = k.succ) ▸ ha

end InRegionSegment

/-- Column `a` lies under `y` and is attached to a column under `x` by `j`
or by a ray splitting across `j`. -/
def FanContact (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y a : Column w) : Prop :=
  Under s a y ∧ ∃ (i : Fin w.length) (u : Column w),
    (i = j ∨ Split s i j) ∧ Ends i u a ∧ Under s u x

theorem FanContact.self (ej : Ends j x y) : FanContact s j x y y :=
  ⟨.inl rfl, j, x, .inl rfl, ej, .inl rfl⟩

private theorem not_region_of_under (ej : Ends j x y)
    (flankB : ∀ ⦃a : Column w⦄, B a →
      (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
      (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x))
    (ux : Under s u x) : ¬ B u := by
  intro bu
  have ne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 ((flankB bu).1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le ((flankB bu).2 lt) (ux.bounds false).1)

/-- Arbitrary-region escape theorem: if `Split s j m` in a minimum-split stack
(`Ends j x y`) and `B` contains `Under s · y` while lying wholly on `y`'s flank
of `x`, then some contiguous segment in `B` connects a `FanContact` to a step
exiting `B` that is neither `j` nor a split across `j`. -/
theorem FewestSplits.fan_escape (minim : FewestSplits s) (sp : Split s j m)
    (ej : Ends j x y) {B : Column w → Prop}
    (hy : ∀ ⦃a : Column w⦄, Under s a y → B a)
    (flankB : ∀ ⦃a : Column w⦄, B a →
      (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
      (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x)) :
    ∃ (a b u : Column w) (k : Fin w.length),
      FanContact s j x y a ∧ InRegionSegment B a b ∧ Ends k u b ∧ ¬ B u ∧
      k ≠ j ∧ ¬ Split s k j := by
  by_contra no
  let A : Column w → Prop := fun c => ∃ a, FanContact s j x y a ∧ InRegionSegment B a c
  have subB : ∀ ⦃c⦄, A c → B c := fun _ ⟨_, _, seg⟩ => seg.right_mem
  have notA_underX : ∀ ⦃u⦄, Under s u x → ¬ A u :=
    fun _ ux au => not_region_of_under ej flankB ux (subB au)
  have hfixed : ¬ A x := notA_underX (.inl rfl)
  have hmoving : A y := ⟨y, FanContact.self ej, InRegionSegment.refl (hy (.inl rfl))⟩
  have hflank : ∀ ⦃a : Column w⦄, A a →
      (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
      (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x) :=
    fun _ ma => flankB (subB ma)
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Under s u x ∧ Under s v y := by
    intro k u v ek nu ⟨a, ca, seg⟩
    have nbu : ¬ B u := fun bu =>
      nu ⟨a, ca, seg.trans (InRegionSegment.of_ends ek.reverse seg.right_mem bu)⟩
    have hor : k = j ∨ Split s k j := by
      by_contra hnot
      exact no ⟨a, v, u, k, ca, seg, ek, nbu, fun h => hnot (.inl h), fun h => hnot (.inr h)⟩
    rcases hor with rfl | spk
    · rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, sp.1, .inl rfl, .inl rfl⟩
        · exact (nbu (hy (.inl rfl))).elim
      · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (nbu (hy (.inl rfl))).elim
        · exact ⟨rfl, sp.1, .inl rfl, .inl rfl⟩
    · refine ⟨spk.2.2.1, spk.1, ?_⟩
      have pair : (Inner s u x ∧ Inner s v y) ∨ (Inner s u y ∧ Inner s v x) := by
        rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact spk.2.2.2
          · exact spk.2.2.2.symm.imp And.symm And.symm
        · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact spk.2.2.2.symm
          · exact spk.2.2.2.imp And.symm And.symm
      rcases pair with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨.inr h1, .inr h2⟩
      · exact (nbu (hy (.inr h1))).elim
  have hsplit : ∀ ⦃i : Fin w.length⦄, Split s i j → (A i.castSucc ↔ ¬ A i.succ) := by
    intro i spi
    have mk {u v : Column w} (ei : Ends i u v) (ux : Inner s u x) (vy : Inner s v y) :
        ¬ A u ∧ A v :=
      ⟨notA_underX (.inr ux),
       ⟨v, ⟨.inr vy, i, u, .inr spi, ei, .inr ux⟩, InRegionSegment.refl (hy (.inr vy))⟩⟩
    have pair : (Inner s i.castSucc x ∧ Inner s i.succ y) ∨
        (Inner s i.castSucc y ∧ Inner s i.succ x) := by
      rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact spi.2.2.2
      · exact spi.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n1, m2⟩ := mk (.inl ⟨rfl, rfl⟩) h1 h2
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨n2, m1⟩ := mk (.inr ⟨rfl, rfl⟩) h2 h1
      exact iff_of_true m1 n2
  have fan : FanCut s j x y A := ⟨ej, sp.1, hfixed, hmoving, hflank, hbridge, hsplit⟩
  exact fan.impossible_of_split minim sp

/-- Specialization to `B = Under s · h` for any `h` at or above `y` and disjoint
from `x`: the escaping exit either uses the opposite page from `j` or leaves
from a column not under `y`. -/
theorem FewestSplits.fan_escape_scope (minim : FewestSplits s) (sp : Split s j m)
    (ej : Ends j x y) {h : Column w} (yh : Under s y h) (sep : Separate s x h) :
    ∃ (a b u : Column w) (k : Fin w.length),
      FanContact s j x y a ∧ InRegionSegment (fun c => Under s c h) a b ∧
      Ends k u b ∧ ¬ Under s u h ∧ k ≠ j ∧ ¬ Split s k j ∧
      (k.val % 2 ≠ j.val % 2 ∨ ¬ Under s b y) := by
  have flankH : ∀ ⦃a : Column w⦄, Under s a h →
      (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
      (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x) := by
    intro a ah
    have ne : depth s x ≠ depth s h := wall_diff s sep.ne false false
    rcases lt_or_gt_of_ne ne with lt | lt
    · have xy : wallAt s false x < wallAt s false y := sep.order (.inl rfl) yh false false lt
      exact ⟨fun _ => sep.order (.inl rfl) ah true false lt, fun h' => (Nat.lt_asymm xy h').elim⟩
    · have yx : wallAt s false y < wallAt s false x := sep.symm.order yh (.inl rfl) false false lt
      exact ⟨fun h' => (Nat.lt_asymm yx h').elim, fun _ => sep.symm.order ah (.inl rfl) true false lt⟩
  obtain ⟨a, b, u, k, ca, seg, ek, nu, hkj, hnsp⟩ :=
    minim.fan_escape sp ej (B := fun c => Under s c h) (fun _ ay => Under.trans ay yh) flankH
  refine ⟨a, b, u, k, ca, seg, ek, nu, hkj, hnsp, ?_⟩
  by_contra hbad
  have hpage : k.val % 2 = j.val % 2 := by_contra fun h' => hbad (.inl h')
  have by_ : Under s b y := by_contra fun h' => hbad (.inr h')
  rcases by_ with rfl | inY
  · exact hkj (ek.unique hpage (ej.reverse.imp And.left And.left)).symm
  · have outY : ¬ Inner s u y := fun h' => nu (Under.trans (.inr h') yh)
    exact hnsp (split_of_exit ek.reverse inY outY ej.reverse hpage sp.1)

/-- Specialization to the root `r y` when `j` connects distinct roots (`r x ≠ r y`):
some contiguous segment inside root `r y` connects a `FanContact` to a root crossing
`k` (neither `j` nor splitting across `j`) exiting `r y`, either on the opposite page
from `j` or from a column not under `y`. -/
theorem FewestSplits.fan_escape_root (minim : FewestSplits s) (F : Forest s r)
    (sp : Split s j m) (ej : Ends j x y) (ne : r x ≠ r y) :
    ∃ (a b u : Column w) (k : Fin w.length),
      FanContact s j x y a ∧ InRegionSegment (fun c => r c = r y) a b ∧
      Ends k u b ∧ r u ≠ r y ∧ RootCrossing r k ∧ RootEdge r (k.val % 2) (r y) (r u) ∧
      k ≠ j ∧ ¬ Split s k j ∧ (k.val % 2 ≠ j.val % 2 ∨ ¬ Under s b y) := by
  have sep : Separate s x (r y) := (F.apart ne).sub (F.under x) (.inl rfl)
  obtain ⟨a, b, u, k, ca, seg, ek, nu, hkj, hnsp, hcond⟩ :=
    minim.fan_escape_scope sp ej (F.under y) sep
  have segR : InRegionSegment (fun c => r c = r y) a b := fun c lo hi =>
    (F.same (seg c lo hi)).trans (F.fixed y)
  have rne : r u ≠ r y := fun eq => nu (eq ▸ F.under u)
  have rb : r b = r y := segR.right_mem
  have crk : RootCrossing r k := by
    unfold RootCrossing
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [rb]; exact rne
    · rw [rb]; exact rne.symm
  have edge : RootEdge r (k.val % 2) (r y) (r u) :=
    ⟨rne.symm, k, b, u, rfl, ek.reverse, rb, rfl⟩
  exact ⟨a, b, u, k, ca, segR, ek, rne, crk, edge, hkj, hnsp, hcond⟩

end MapFolding.RayDiagram.Sweep.Packed
