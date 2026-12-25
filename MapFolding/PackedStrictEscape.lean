import MapFolding.PackedStrictFan
import MapFolding.PackedFanEscape

/-! Escape consequences of `StrictFanCut` in a minimum-split stack.
For any nonterminal ray `j` (`Split s i j`, `Ends j x y`) and any region `B`
containing `Inner s · y`, excluding `y`, and lying wholly on `y`'s flank of `x`,
some contiguous word segment in `B` links a strict `y`-side split contact of `j`
to an exit `Ends m v b` leaving `B` along a step `m` not splitting across `j`.
Specializations cover the full flank excluding `y`, any scope `Under s · h \ {y}`
disjoint from `x`, and the root `r y \ {y}` when `r x ≠ r y`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {a b c h u v x y : Column w} {i j k m : Fin w.length}
    {B : Column w → Prop} {r : Column w → Column w}

/-- Column `a` lies strictly on `y`'s flank of `x`. -/
def OnFlank (s : TunnelWallOrder first w.get) (x y a : Column w) : Prop :=
  (wallAt s false x < wallAt s false y → wallAt s true x < wallAt s false a) ∧
  (wallAt s false y < wallAt s false x → wallAt s true a < wallAt s false x)

/-- Column `a` lies strictly inside `y` and is attached to a column strictly
inside `x` by a ray `k` splitting across `j`. -/
def StrictFanContact (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y a : Column w) : Prop :=
  Inner s a y ∧ ∃ (k : Fin w.length) (u : Column w),
    Split s k j ∧ Ends k u a ∧ Inner s u x

theorem not_onFlank_iff (ne : x ≠ y) :
    ¬ OnFlank s x y v ↔
      (wallAt s false x < wallAt s false y → wallAt s false v ≤ wallAt s true x) ∧
      (wallAt s false y < wallAt s false x → wallAt s false x ≤ wallAt s true v) := by
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ne false false
  unfold OnFlank
  rcases lt_or_gt_of_ne wne with lt | lt
  · constructor
    · intro h
      refine ⟨fun _ => ?_, fun h' => (Nat.lt_asymm lt h').elim⟩
      by_contra hgt
      exact h ⟨fun _ => Nat.lt_of_not_ge hgt, fun h' => (Nat.lt_asymm lt h').elim⟩
    · intro h hf
      exact Nat.not_le_of_gt (hf.1 lt) (h.1 lt)
  · constructor
    · intro h
      refine ⟨fun h' => (Nat.lt_asymm lt h').elim, fun _ => ?_⟩
      by_contra hgt
      exact h ⟨fun h' => (Nat.lt_asymm lt h').elim, fun _ => Nat.lt_of_not_ge hgt⟩
    · intro h hf
      exact Nat.not_le_of_gt (hf.2 lt) (h.2 lt)

private theorem not_flank_of_under (ne : x ≠ y) (flankB : ∀ ⦃a : Column w⦄, B a → OnFlank s x y a)
    (ux : Under s u x) : ¬ B u := by
  intro bu
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ne false false
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 ((flankB bu).1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le ((flankB bu).2 lt) (ux.bounds false).1)

/-- Arbitrary-region strict escape: for a nonterminal ray `j` (`Split s i j`,
`Ends j x y`) in a minimum-split stack and any region `B` containing `Inner s · y`,
excluding `y`, and lying on `y`'s flank of `x`, some contiguous segment in `B`
connects a `StrictFanContact` to an exit `Ends m v b` with `¬ B v` and `¬ Split s m j`. -/
theorem FewestSplits.strict_escape (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) {B : Column w → Prop}
    (hy : ∀ ⦃a : Column w⦄, Inner s a y → B a)
    (nby : ¬ B y)
    (flankB : ∀ ⦃a : Column w⦄, B a → OnFlank s x y a) :
    ∃ (a b v : Column w) (m : Fin w.length),
      StrictFanContact s j x y a ∧ InRegionSegment B a b ∧ Ends m v b ∧
      ¬ B v ∧ ¬ Split s m j := by
  by_contra no
  let A : Column w → Prop := fun c => ∃ a, StrictFanContact s j x y a ∧ InRegionSegment B a c
  have subB : ∀ ⦃c⦄, A c → B c := fun _ ⟨_, _, seg⟩ => seg.right_mem
  have notA_underX : ∀ ⦃u⦄, Under s u x → ¬ A u :=
    fun _ ux au => not_flank_of_under ej.different flankB ux (subB au)
  have hfixed : ¬ A x := notA_underX (.inl rfl)
  have hfixed_y : ¬ A y := fun ay => nby (subB ay)
  have hflank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a := fun _ ma => flankB (subB ma)
  have hbridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
      k.val % 2 = j.val % 2 ∧ (w.get k).switchWalls = true ∧ Inner s u x ∧ Inner s v y := by
    intro k u v ek nu ⟨a, ca, seg⟩
    have nbu : ¬ B u := fun bu =>
      nu ⟨a, ca, seg.trans (InRegionSegment.of_ends ek.reverse seg.right_mem bu)⟩
    have spk : Split s k j := by
      by_contra hnot
      exact no ⟨a, v, u, k, ca, seg, ek, nbu, hnot⟩
    refine ⟨spk.2.2.1, spk.1, ?_⟩
    have pair : (Inner s u x ∧ Inner s v y) ∨ (Inner s u y ∧ Inner s v x) := by
      rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact spk.2.2.2
        · exact spk.2.2.2.symm.imp And.symm And.symm
      · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact spk.2.2.2.symm
        · exact spk.2.2.2.imp And.symm And.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2⟩
    · exact (nbu (hy h1)).elim
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have mk {u v : Column w} (ek : Ends k u v) (ux : Inner s u x) (vy : Inner s v y) :
        ¬ A u ∧ A v :=
      ⟨notA_underX (.inr ux),
       ⟨v, ⟨vy, k, u, spk, ek, ux⟩, InRegionSegment.refl (hy vy)⟩⟩
    have pair : (Inner s k.castSucc x ∧ Inner s k.succ y) ∨
        (Inner s k.castSucc y ∧ Inner s k.succ x) := by
      rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact spk.2.2.2
      · exact spk.2.2.2.symm
    rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n1, m2⟩ := mk (.inl ⟨rfl, rfl⟩) h1 h2
      exact iff_of_false n1 (not_not.mpr m2)
    · obtain ⟨n2, m1⟩ := mk (.inr ⟨rfl, rfl⟩) h2 h1
      exact iff_of_true m1 n2
  have sfan : StrictFanCut s j x y A := ⟨ej, sp.2.1, hfixed, hfixed_y, hflank, hbridge, hsplit⟩
  exact sfan.impossible minim sp

/-- Largest-region specialization: taking `B` to be all columns strictly on `y`'s
flank of `x` except `y`, some contiguous segment in `B` connects a strict contact
to an exit `Ends m v b` (`¬ Split s m j`, `m ≠ j`) whose outside endpoint `v`
either equals `y` or fails `OnFlank s x y` (lies on the other side of `x` or
meets/straddles `x`). -/
theorem FewestSplits.strict_escape_flank (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) :
    ∃ (a b v : Column w) (m : Fin w.length),
      StrictFanContact s j x y a ∧
      InRegionSegment (fun c => OnFlank s x y c ∧ c ≠ y) a b ∧
      Ends m v b ∧ m ≠ j ∧ ¬ Split s m j ∧
      (v = y ∨ ¬ OnFlank s x y v) := by
  have sep := ej.ray_apart sp.2.1 s
  have hy : ∀ ⦃a : Column w⦄, Inner s a y → OnFlank s x y a ∧ a ≠ y := by
    intro a ay
    refine ⟨?_, fun eq => ay.asymm (eq ▸ ay)⟩
    have ne : depth s x ≠ depth s y := wall_diff s sep.ne false false
    rcases lt_or_gt_of_ne ne with lt | lt
    · have xy : wallAt s false x < wallAt s false y := sep.order (.inl rfl) (.inl rfl) false false lt
      exact ⟨fun _ => sep.order (.inl rfl) (.inr ay) true false lt, fun h' => (Nat.lt_asymm xy h').elim⟩
    · have yx : wallAt s false y < wallAt s false x := sep.symm.order (.inl rfl) (.inl rfl) false false lt
      exact ⟨fun h' => (Nat.lt_asymm yx h').elim, fun _ => sep.symm.order (.inr ay) (.inl rfl) true false lt⟩
  obtain ⟨a, b, v, m, ca, seg, em, nv, hnsp⟩ :=
    minim.strict_escape sp ej (B := fun c => OnFlank s x y c ∧ c ≠ y) hy (fun h => h.2 rfl) (fun _ h => h.1)
  have hmj : m ≠ j := by
    rintro rfl
    have hb := seg.right_mem
    have nbx : ¬ (OnFlank s x y x ∧ x ≠ y) :=
      not_flank_of_under (B := fun c => OnFlank s x y c ∧ c ≠ y) ej.different (fun _ h => h.1) (.inl rfl)
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb.2 rfl
    · exact nbx hb
    · exact nbx hb
    · exact hb.2 rfl
  refine ⟨a, b, v, m, ca, seg, em, hmj, hnsp, ?_⟩
  by_cases hvy : v = y
  · exact .inl hvy
  · exact .inr fun hf => nv ⟨hf, hvy⟩

/-- Scope specialization: taking `B = Under s · h \ {y}` for any `h` at or above `y`
and disjoint from `x`, some contiguous segment in `B` connects a strict contact
to an exit `Ends m v b` (`m ≠ j`, `¬ Split s m j`) that either contacts `y`
(necessarily on the opposite page) or leaves `Under s · h` (either on the opposite
page or from outside `Under s · y`). -/
theorem FewestSplits.strict_escape_scope (minim : FewestSplits s) (sp : Split s i j)
    (ej : Ends j x y) {h : Column w} (yh : Under s y h) (sep : Separate s x h) :
    ∃ (a b v : Column w) (m : Fin w.length),
      StrictFanContact s j x y a ∧
      InRegionSegment (fun c => Under s c h ∧ c ≠ y) a b ∧
      Ends m v b ∧ m ≠ j ∧ ¬ Split s m j ∧
      (v = y ∨ ¬ Under s v h) ∧
      (m.val % 2 ≠ j.val % 2 ∨ ¬ Under s b y) := by
  have flankH : ∀ ⦃a : Column w⦄, Under s a h ∧ a ≠ y → OnFlank s x y a := by
    intro a ⟨ah, _⟩
    have ne : depth s x ≠ depth s h := wall_diff s sep.ne false false
    rcases lt_or_gt_of_ne ne with lt | lt
    · have xy : wallAt s false x < wallAt s false y := sep.order (.inl rfl) yh false false lt
      exact ⟨fun _ => sep.order (.inl rfl) ah true false lt, fun h' => (Nat.lt_asymm xy h').elim⟩
    · have yx : wallAt s false y < wallAt s false x := sep.symm.order yh (.inl rfl) false false lt
      exact ⟨fun h' => (Nat.lt_asymm yx h').elim, fun _ => sep.symm.order ah (.inl rfl) true false lt⟩
  have hy : ∀ ⦃a : Column w⦄, Inner s a y → Under s a h ∧ a ≠ y :=
    fun _ ay => ⟨Under.trans (.inr ay) yh, fun eq => ay.asymm (eq ▸ ay)⟩
  obtain ⟨a, b, v, m, ca, seg, em, nv, hnsp⟩ :=
    minim.strict_escape sp ej (B := fun c => Under s c h ∧ c ≠ y) hy (fun h => h.2 rfl) flankH
  have hmj : m ≠ j := by
    rintro rfl
    have hb := seg.right_mem
    have nbx : ¬ Under s x h := fun xh => sep.1 xh
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb.2 rfl
    · exact nbx hb.1
    · exact nbx hb.1
    · exact hb.2 rfl
  have hside : v = y ∨ ¬ Under s v h := by
    by_cases hvy : v = y
    · exact .inl hvy
    · exact .inr fun vh => nv ⟨vh, hvy⟩
  have hcond : m.val % 2 ≠ j.val % 2 ∨ ¬ Under s b y := by
    by_contra hbad
    have hpage : m.val % 2 = j.val % 2 := by_contra fun h' => hbad (.inl h')
    have by_ : Under s b y := by_contra fun h' => hbad (.inr h')
    have inY : Inner s b y := by_.resolve_left seg.right_mem.2
    rcases hside with rfl | nvh
    · exact hmj (ej.unique hpage.symm (em.imp And.left And.left))
    · have outY : ¬ Inner s v y := fun h' => nvh (Under.trans (.inr h') yh)
      exact hnsp (split_of_exit em.reverse inY outY ej.reverse hpage sp.2.1)
  exact ⟨a, b, v, m, ca, seg, em, hmj, hnsp, hside, hcond⟩

/-- Root specialization when `j` connects distinct roots (`r x ≠ r y`): taking
`h = r y`, some contiguous segment inside `r y` avoiding `y` connects a strict
contact to an exit `Ends m v b` (`m ≠ j`, `¬ Split s m j`) that either contacts
`y` or exits root `r y` along a `RootCrossing`/`RootEdge`. -/
theorem FewestSplits.strict_escape_root (minim : FewestSplits s) (F : Forest s r)
    (sp : Split s i j) (ej : Ends j x y) (ne : r x ≠ r y) :
    ∃ (a b v : Column w) (m : Fin w.length),
      StrictFanContact s j x y a ∧
      InRegionSegment (fun c => r c = r y ∧ c ≠ y) a b ∧
      Ends m v b ∧ m ≠ j ∧ ¬ Split s m j ∧
      (v = y ∨ (r v ≠ r y ∧ RootCrossing r m ∧ RootEdge r (m.val % 2) (r y) (r v))) ∧
      (m.val % 2 ≠ j.val % 2 ∨ ¬ Under s b y) := by
  have sep : Separate s x (r y) := (F.apart ne).sub (F.under x) (.inl rfl)
  obtain ⟨a, b, v, m, ca, seg, em, hmj, hnsp, hside, hcond⟩ :=
    minim.strict_escape_scope sp ej (F.under y) sep
  have segR : InRegionSegment (fun c => r c = r y ∧ c ≠ y) a b := fun c lo hi =>
    ⟨(F.same (seg c lo hi).1).trans (F.fixed y), (seg c lo hi).2⟩
  have rb : r b = r y := segR.right_mem.1
  refine ⟨a, b, v, m, ca, segR, em, hmj, hnsp, ?_, hcond⟩
  rcases hside with rfl | nvh
  · exact .inl rfl
  · right
    have rne : r v ≠ r y := fun eq => nvh (eq ▸ F.under v)
    have crm : RootCrossing r m := by
      unfold RootCrossing
      rcases em with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [rb]; exact rne
      · rw [rb]; exact rne.symm
    have edge : RootEdge r (m.val % 2) (r y) (r v) :=
      ⟨rne.symm, m, b, v, rfl, em.reverse, rb, rfl⟩
    exact ⟨rne, crm, edge⟩

end MapFolding.RayDiagram.Sweep.Packed
