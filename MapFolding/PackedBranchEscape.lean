import MapFolding.PackedBandTree

/-! Generalize `DeepFork.band_escape` and `DeepFork.band_escape_side` to
arbitrary rays `j` without `DeepFork`:
1. `branch_band_escape`: for any nonterminal ray `j`, if a `B`-visit reaches `y`
   from a `BandChild` contact, then `y` itself supplies an escaping gate
   (`¬ BandUnder s j y j y`), so `StrictFanCut.impossible` yields an escaping
   `BandPair` without needing `DeepFork.no_contact_segment_to_y`.
2. `branch_band_escape_side`: for any ray `j` and any **maximal** `BandChild`
   contact `(k, a)` (no other `BandChild` strictly encloses `a`), any `BandChild`
   not on `Flank s d a` has both walls on the opposite side of `a`'s flank
   boundary, yielding `FanSlice.interval` directly without `DeepFork`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k l m : Fin w.length} {B : Column w → Prop}
    {a b c u v x y : Column w} {d : Bool}

private theorem not_onFlank_of_under_bre (ej : Ends j x y) (ux : Under s u x) :
    ¬ OnFlank s x y u := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le (hf.2 lt) (ux.bounds false).1)

private theorem not_between_of_maximal_flank
    (hf₁ : Flank s d a b) (hf₂ : Flank s d a c)
    (hnf₃ : ¬ Flank s d a u) (hnot : ¬ Inner s a u)
    (f₁ f₂ f₃ : Bool) :
    ¬ BetweenWalls (wallAt s f₁ b) (wallAt s f₂ c) (wallAt s f₃ u) := by
  have oa := s.ordered a
  have ob := s.ordered b
  have oc := s.ordered c
  have ou := s.ordered u
  by_cases heq : u = a
  · subst u
    cases d <;> cases f₁ <;> cases f₂ <;> cases f₃ <;>
      simp only [Flank, BetweenWalls, wallAt, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
        at oa ob oc hf₁ hf₂ ⊢ <;> omega
  · have hlam := s.laminar heq
    cases d <;> cases f₁ <;> cases f₂ <;> cases f₃ <;>
      simp only [Flank, BetweenWalls, Inner, InsideTunnel, BelowTunnel, wallInterval, wallAt,
        Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at oa ob oc ou hf₁ hf₂ hnf₃ hnot hlam ⊢ <;>
      omega

/-- Band escape for any nonterminal ray `j` (without `DeepFork`): some `B`-visit
starting at a `BandChild` gate exits `B` at a gate that is not `BandUnder (j, y)`. -/
theorem branch_band_escape (ray : (w.get j).switchWalls = true) (nontriv : ∃ i, Split s i j)
    (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (gj : BandGate B j y)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c) :
    ∃ k a l b, BandChild s B k a j y ∧ BandPair B k l a b ∧ ¬ BandUnder s l b j y := by
  by_contra no
  let A : Column w → Prop := fun q => ∃ a, StrictFanContact s j x y a ∧ InRegionSegment B a q
  have subB : ∀ ⦃q⦄, A q → B q := fun _ ⟨_, _, seg⟩ => seg.right_mem
  have hfixed : ¬ A x := fun mx => nx (subB mx)
  have hfixed_y : ¬ A y := by
    rintro ⟨a, ca, seg⟩
    obtain ⟨k, chk⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp ca
    have hkj : k ≠ j := by
      rintro rfl
      have eq : a = y := chk.1.unique_col gj
      exact chk.2.2.asymm (eq ▸ chk.2.2)
    exact no ⟨k, a, j, y, chk, ⟨chk.1, gj, hkj, seg⟩, fun h => h.2.asymm h.2⟩
  have hflank : ∀ ⦃q⦄, A q → OnFlank s x y q := fun _ mq => fl (subB mq)
  have hbridge : ∀ ⦃l : Fin w.length⦄ ⦃u' b : Column w⦄, Ends l u' b → ¬ A u' → A b →
      l.val % 2 = j.val % 2 ∧ (w.get l).switchWalls = true ∧ Inner s u' x ∧ Inner s b y := by
    intro l u' b el nu ⟨a, ca, seg⟩
    have nbu' : ¬ B u' := fun bu' =>
      nu ⟨a, ca, seg.trans (InRegionSegment.of_ends el.reverse seg.right_mem bu')⟩
    have gl : BandGate B l b := ⟨seg.right_mem, u', el.reverse, nbu'⟩
    obtain ⟨k, chk⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp ca
    have hbu : BandUnder s l b j y := by
      by_contra hnot
      have hne : k ≠ l := by
        rintro rfl
        exact hnot (chk.1.unique_col gl ▸ chk.2)
      exact no ⟨k, a, l, b, chk, ⟨chk.1, gl, hne, seg⟩, hnot⟩
    have chl : BandChild s B l b j y := ⟨gl, hbu⟩
    obtain ⟨spl, hu'x, hby⟩ := chl.split_ends ej ray band gj.mem el nbu'
    exact ⟨spl.2.2.1, spl.1, hu'x, hby⟩
  have hsplit : ∀ ⦃k : Fin w.length⦄, Split s k j → (A k.castSucc ↔ ¬ A k.succ) := by
    intro k spk
    have mk {u' v' : Column w} (ek : Ends k u' v') (hu'x : Inner s u' x) (hv'y : Inner s v' y) :
        ¬ A u' ∧ A v' :=
      ⟨fun mu' => not_onFlank_of_under_bre ej (.inr hu'x) (hflank mu'),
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
  obtain ⟨_, sp⟩ := nontriv
  exact (StrictFanCut.mk ej ray hfixed hfixed_y hflank hbridge hsplit).impossible minim sp

/-- Side-restricted band escape for any ray `j` and any maximal `BandChild`
contact `(k, a)` (without `DeepFork`): some `B`-visit starting at a `BandChild`
contact on `Flank s d a` exits `B` at a gate failing
`BandUnder s m z j y ∧ Flank s d a z`. -/
theorem branch_band_escape_side (ray : (w.get j).switchWalls = true) (minim : FewestSplits s)
    (ej : Ends j x y) (band : WallBand s B) (gj : BandGate B j y)
    (nx : ¬ B x) (fl : ∀ ⦃c⦄, B c → OnFlank s x y c)
    (ca : BandChild s B k a j y)
    (maximal : ∀ ⦃l c⦄, BandChild s B l c j y → ¬ Inner s a c) (d : Bool)
    (nonempty : ∃ l c, BandChild s B l c j y ∧ Flank s d a c) :
    ∃ i c m z, BandChild s B i c j y ∧ Flank s d a c ∧ BandPair B i m c z ∧
      ¬ (BandUnder s m z j y ∧ Flank s d a z) := by
  by_contra no
  let A : Column w → Prop := fun q =>
    ∃ c, StrictFanContact s j x y c ∧ Flank s d a c ∧ InRegionSegment B c q
  have subB : ∀ ⦃q⦄, A q → B q := fun _ ⟨_, _, _, seg⟩ => seg.right_mem
  have hfixed : ¬ A x := fun mx => nx (subB mx)
  have hfixed_y : ¬ A y := by
    rintro ⟨c, cc, hflc, seg⟩
    obtain ⟨i, chi⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp cc
    have hij : i ≠ j := by
      rintro rfl
      have eq : c = y := chi.1.unique_col gj
      exact chi.2.2.asymm (eq ▸ chi.2.2)
    exact no ⟨i, c, j, y, chi, hflc, ⟨chi.1, gj, hij, seg⟩, fun h => h.1.2.asymm h.1.2⟩
  have hflank : ∀ ⦃q⦄, A q → OnFlank s x y q := fun _ mq => fl (subB mq)
  have hbridge : ∀ ⦃m : Fin w.length⦄ ⦃u' z : Column w⦄, Ends m u' z → ¬ A u' → A z →
      Split s m j ∧ Inner s u' x ∧ Inner s z y := by
    intro m u' z em nu ⟨c, cc, hflc, seg⟩
    have nbu' : ¬ B u' := fun bu' =>
      nu ⟨c, cc, hflc, seg.trans (InRegionSegment.of_ends em.reverse seg.right_mem bu')⟩
    have gm : BandGate B m z := ⟨seg.right_mem, u', em.reverse, nbu'⟩
    obtain ⟨i, chi⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp cc
    have hgood : BandUnder s m z j y ∧ Flank s d a z := by
      by_contra hnot
      have hne : i ≠ m := by
        rintro rfl
        have eq := chi.1.unique_col gm
        exact hnot ⟨eq ▸ chi.2, eq ▸ hflc⟩
      exact no ⟨i, c, m, z, chi, hflc, ⟨chi.1, gm, hne, seg⟩, hnot⟩
    have chm : BandChild s B m z j y := ⟨gm, hgood.1⟩
    exact chm.split_ends ej ray band gj.mem em nbu'
  have hside : ∀ ⦃c⦄, StrictFanContact s j x y c → (A c ↔ Flank s d a c) := by
    intro c cc
    constructor
    · rintro ⟨c₀, cc₀, hfl₀, seg⟩
      obtain ⟨i, chi⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp cc₀
      obtain ⟨m, chm⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp cc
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
    intro c₁ c₂ c₃ cc₁ m₁ cc₂ m₂ cc₃ n₃ f₁ f₂ f₃
    obtain ⟨l, chl⟩ := (strictFanContact_iff_exists_bandChild ej ray band gj.mem fl).mp cc₃
    exact not_between_of_maximal_flank ((hside cc₁).mp m₁) ((hside cc₂).mp m₂)
      (mt (hside cc₃).mpr n₃) (maximal chl) f₁ f₂ f₃
  obtain ⟨_, c₀, chc₀, hfl₀⟩ := nonempty
  have cc₀ : StrictFanContact s j x y c₀ := chc₀.strictFanContact ej ray band gj.mem
  exact (FanSlice.mk ej ray hfixed hfixed_y hflank hbridge hinterval).impossible minim
    ((hside cc₀).mpr hfl₀)

end MapFolding.RayDiagram.Sweep.Packed
