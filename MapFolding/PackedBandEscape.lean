import MapFolding.PackedBand

/-! Band escape theorems at a deepest fork `j`.

For a `WallBand s B` containing `y` (with `Ends j x y`, `¬ B x`, and `B`
lying wholly on `y`'s flank of `x`):
1. `StrictFanContact s j x y a ↔ ∃ k, BandChild s B k a j y`.
2. By `DeepFork.left_split_obstruction` and `DeepFork.right_split_obstruction`,
   no `B`-segment can join a strict contact `a` directly to `y`
   (`DeepFork.no_contact_segment_to_y`), so the union of `B`-visits through
   contacts automatically omits `y` without needing an extra guard on `y`'s
   visit.
3. Consequently, `StrictFanCut.impossible` yields `DeepFork.band_escape`, and
   `FanSlice.impossible` (via `DeepFork.contact_interval`) yields the
   side-restricted `DeepFork.band_escape_side`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k l m : Fin w.length} {B : Column w → Prop}
    {a b c u v x y : Column w} {d : Bool}

private theorem not_onFlank_of_under_be (ej : Ends j x y) (ux : Under s u x) :
    ¬ OnFlank s x y u := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le (hf.2 lt) (ux.bounds false).1)

/-- A boundary step `k` has a unique inside column in `B`. -/
theorem BandGate.unique_col (g₁ : BandGate B k a) (g₂ : BandGate B k b) : a = b := by
  obtain ⟨u, e₁, nu⟩ := g₁.exit
  obtain ⟨v, e₂, _⟩ := g₂.exit
  rcases e₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (nu g₂.mem).elim
  · exact (nu g₂.mem).elim
  · rfl

/-- A `BandChild` step exiting `B` at `u` splits across `j` with `u` strictly
inside `x` and `a` strictly inside `y`. -/
theorem BandChild.split_ends (h : BandChild s B k a j y) (ej : Ends j x y)
    (ray : (w.get j).switchWalls = true) (band : WallBand s B) (hy : B y)
    (ek : Ends k u a) (nu : ¬ B u) :
    Split s k j ∧ Inner s u x ∧ Inner s a y := by
  have nuy : ¬ Inner s u y := fun uy => nu (band.under hy (.inr uy))
  have spk : Split s k j := split_of_exit ek.reverse h.2.2 nuy ej.reverse h.2.1 ray
  have ux : Inner s u x := by
    have one := spk.one_in ej
    have no := (ej.ray_apart ray s).symm.out (.inr h.2.2)
    rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact one.resolve_right (fun t => no (.inr t))
    · exact one.resolve_left (fun t => no (.inr t))
  exact ⟨spk, ux, h.2.2⟩

/-- Every `BandChild` contact is a `StrictFanContact`. -/
theorem BandChild.strictFanContact (h : BandChild s B k a j y) (ej : Ends j x y)
    (ray : (w.get j).switchWalls = true) (band : WallBand s B) (hy : B y) :
    StrictFanContact s j x y a := by
  obtain ⟨u, ek, nu⟩ := h.1.exit
  obtain ⟨spk, ux, ay⟩ := h.split_ends ej ray band hy ek.reverse nu
  exact ⟨ay, k, u, spk, ek.reverse, ux⟩

/-- Inside a `WallBand s B` containing `y` on `y`'s flank of `x`, strict fan
contacts of `j` coincide with columns admitting a `BandChild` gate. -/
theorem strictFanContact_iff_exists_bandChild (ej : Ends j x y)
    (ray : (w.get j).switchWalls = true) (band : WallBand s B)
    (hy : B y) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c) :
    StrictFanContact s j x y a ↔ ∃ k, BandChild s B k a j y := by
  constructor
  · rintro ⟨ay, k, u, spk, ek, ux⟩
    have nu : ¬ B u := fun bu => not_onFlank_of_under_be ej (.inr ux) (fl bu)
    exact ⟨k, ⟨band.under hy (.inr ay), u, ek.reverse, nu⟩, spk.2.2.1, ay⟩
  · rintro ⟨_, ch⟩
    exact ch.strictFanContact ej ray band hy

/-- At a deepest fork `j`, no segment wholly in a flank region `B` (avoiding
`x`) can join a `StrictFanContact s j x y a` directly to `y`. -/
theorem DeepFork.no_contact_segment_to_y (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (ca : StrictFanContact s j x y a) (seg : InRegionSegment B a y) : False := by
  rcases ca with ⟨ay, k, u, spk, ek, ux⟩
  have nu : ¬ B u := fun bu => not_onFlank_of_under_be ej (.inr ux) (fl bu)
  have hne : k ≠ j := by
    rintro rfl
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact Nat.lt_irrefl _ ay.1 | exact Nat.lt_asymm ux.1 ay.1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | lt
  · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine nx (seg j.castSucc ?_ ?_)
        · exact min_le_of_left_le (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        · exact le_max_of_le_right (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      · obtain ⟨c, hcV, hnc⟩ := fork.left_split_obstruction minim lt spk
        exact hnc (fl (seg c (min_le_of_left_le hcV.1) (le_max_of_le_right hcV.2)))
    · refine nu (seg k.succ ?_ ?_)
      · exact min_le_of_left_le (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      · rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact le_max_of_le_right (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  · rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine nu (seg k.castSucc ?_ ?_)
        · exact min_le_of_right_le (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        · exact le_max_of_le_left (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      · obtain ⟨c, hcV, hnc⟩ := fork.right_split_obstruction minim lt spk
        exact hnc (fl (seg c (min_le_of_right_le hcV.1) (le_max_of_le_left hcV.2)))
    · refine nx (seg j.succ ?_ ?_)
      · exact min_le_of_right_le (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      · rcases ek with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact le_max_of_le_left (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)

/-- At a deepest fork `j`, some `B`-visit starting at a `BandChild` gate exits
`B` at a gate that is not `BandUnder` `(j, y)`. -/
theorem DeepFork.band_escape (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (gj : BandGate B j y)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c) :
    ∃ k a l b, BandChild s B k a j y ∧ BandPair B k l a b ∧ ¬ BandUnder s l b j y := by
  by_contra no
  let A : Column w → Prop := fun q => ∃ a, StrictFanContact s j x y a ∧ InRegionSegment B a q
  have subB : ∀ ⦃q⦄, A q → B q := fun _ ⟨_, _, seg⟩ => seg.right_mem
  have hfixed : ¬ A x := fun mx => nx (subB mx)
  have hfixed_y : ¬ A y := fun ⟨_, ca, seg⟩ =>
    fork.no_contact_segment_to_y minim ej nx fl ca seg
  have hflank : ∀ ⦃q⦄, A q → OnFlank s x y q := fun _ mq => fl (subB mq)
  have hbridge : ∀ ⦃l : Fin w.length⦄ ⦃u' b : Column w⦄, Ends l u' b → ¬ A u' → A b →
      l.val % 2 = j.val % 2 ∧ (w.get l).switchWalls = true ∧ Inner s u' x ∧ Inner s b y := by
    intro l u' b el nu ⟨a, ca, seg⟩
    have nbu' : ¬ B u' := fun bu' =>
      nu ⟨a, ca, seg.trans (InRegionSegment.of_ends el.reverse seg.right_mem bu')⟩
    have gl : BandGate B l b := ⟨seg.right_mem, u', el.reverse, nbu'⟩
    obtain ⟨k, chk⟩ := (strictFanContact_iff_exists_bandChild ej fork.ray band gj.mem fl).mp ca
    have hbu : BandUnder s l b j y := by
      by_contra hnot
      have hne : k ≠ l := by
        rintro rfl
        exact hnot (chk.1.unique_col gl ▸ chk.2)
      exact no ⟨k, a, l, b, chk, ⟨chk.1, gl, hne, seg⟩, hnot⟩
    have chl : BandChild s B l b j y := ⟨gl, hbu⟩
    obtain ⟨spl, hu'x, hby⟩ := chl.split_ends ej fork.ray band gj.mem el nbu'
    exact ⟨spl.2.2.1, spl.1, hu'x, hby⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have mk {u' v' : Column w} (ek : Ends k u' v') (hu'x : Inner s u' x) (hv'y : Inner s v' y) :
        ¬ A u' ∧ A v' :=
      ⟨fun mu' => not_onFlank_of_under_be ej (.inr hu'x) (hflank mu'),
       ⟨v', ⟨hv'y, k, u', spk, ek, hu'x⟩, InRegionSegment.refl (band.under gj.mem (.inr hv'y))⟩⟩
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
  obtain ⟨_, sp⟩ := fork.has_split
  exact (StrictFanCut.mk ej fork.ray hfixed hfixed_y hflank hbridge hsplit).impossible minim sp

/-- Side-restricted band escape at a deepest fork `j`: given a `BandChild`
contact `(k, a)` and a flank `d` of `a` containing at least one `BandChild`
contact, some `B`-visit starting at a `BandChild` contact on `Flank s d a`
exits `B` at a gate failing `BandUnder s m z j y ∧ Flank s d a z`. -/
theorem DeepFork.band_escape_side (fork : DeepFork s j) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (gj : BandGate B j y)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (ca : BandChild s B k a j y) (d : Bool)
    (nonempty : ∃ l c, BandChild s B l c j y ∧ Flank s d a c) :
    ∃ i c m z, BandChild s B i c j y ∧ Flank s d a c ∧ BandPair B i m c z ∧
      ¬ (BandUnder s m z j y ∧ Flank s d a z) := by
  by_contra no
  let A : Column w → Prop := fun q =>
    ∃ c, StrictFanContact s j x y c ∧ Flank s d a c ∧ InRegionSegment B c q
  have subB : ∀ ⦃q⦄, A q → B q := fun _ ⟨_, _, _, seg⟩ => seg.right_mem
  have hfixed : ¬ A x := fun mx => nx (subB mx)
  have hfixed_y : ¬ A y := fun ⟨_, cc, _, seg⟩ =>
    fork.no_contact_segment_to_y minim ej nx fl cc seg
  have hflank : ∀ ⦃q⦄, A q → OnFlank s x y q := fun _ mq => fl (subB mq)
  have hbridge : ∀ ⦃m : Fin w.length⦄ ⦃u' z : Column w⦄, Ends m u' z → ¬ A u' → A z →
      Split s m j ∧ Inner s u' x ∧ Inner s z y := by
    intro m u' z em nu ⟨c, cc, hflc, seg⟩
    have nbu' : ¬ B u' := fun bu' =>
      nu ⟨c, cc, hflc, seg.trans (InRegionSegment.of_ends em.reverse seg.right_mem bu')⟩
    have gm : BandGate B m z := ⟨seg.right_mem, u', em.reverse, nbu'⟩
    obtain ⟨i, chi⟩ := (strictFanContact_iff_exists_bandChild ej fork.ray band gj.mem fl).mp cc
    have hgood : BandUnder s m z j y ∧ Flank s d a z := by
      by_contra hnot
      have hne : i ≠ m := by
        rintro rfl
        have eq := chi.1.unique_col gm
        exact hnot ⟨eq ▸ chi.2, eq ▸ hflc⟩
      exact no ⟨i, c, m, z, chi, hflc, ⟨chi.1, gm, hne, seg⟩, hnot⟩
    have chm : BandChild s B m z j y := ⟨gm, hgood.1⟩
    exact chm.split_ends ej fork.ray band gj.mem em nbu'
  have hside : ∀ ⦃c⦄, StrictFanContact s j x y c → (A c ↔ Flank s d a c) := by
    intro c cc
    constructor
    · rintro ⟨c₀, cc₀, hfl₀, seg⟩
      obtain ⟨i, chi⟩ := (strictFanContact_iff_exists_bandChild ej fork.ray band gj.mem fl).mp cc₀
      obtain ⟨m, chm⟩ := (strictFanContact_iff_exists_bandChild ej fork.ray band gj.mem fl).mp cc
      by_cases him : i = m
      · subst him
        exact chi.1.unique_col chm.1 ▸ hfl₀
      · by_contra hnfl
        exact no ⟨i, c₀, m, c, chi, hfl₀, ⟨chi.1, chm.1, him, seg⟩, fun h => hnfl h.2⟩
    · intro hflc
      exact ⟨c, cc, hflc, InRegionSegment.refl (band.under gj.mem (.inr cc.1))⟩
  have hinterval : ∀ ⦃c₁ c₂ c₃ : Column w⦄,
      StrictFanContact s j x y c₁ → A c₁ →
      StrictFanContact s j x y c₂ → A c₂ →
      StrictFanContact s j x y c₃ → ¬ A c₃ →
      ∀ f₁ f₂ f₃, ¬ BetweenWalls (wallAt s f₁ c₁) (wallAt s f₂ c₂) (wallAt s f₃ c₃) := by
    intro c₁ c₂ c₃ cc₁ m₁ cc₂ m₂ cc₃ n₃
    have cva : StrictFanContact s j x y a := ca.strictFanContact ej fork.ray band gj.mem
    exact fork.contact_interval ej cva cc₁ cc₂ cc₃ ((hside cc₁).mp m₁) ((hside cc₂).mp m₂)
      (mt (hside cc₃).mpr n₃)
  obtain ⟨_, c₀, chc₀, hfl₀⟩ := nonempty
  have cc₀ : StrictFanContact s j x y c₀ := chc₀.strictFanContact ej fork.ray band gj.mem
  exact (FanSlice.mk ej fork.ray hfixed hfixed_y hflank hbridge hinterval).impossible minim
    ((hside cc₀).mpr hfl₀)

end MapFolding.RayDiagram.Sweep.Packed
