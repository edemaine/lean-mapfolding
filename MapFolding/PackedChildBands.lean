import MapFolding.PackedChildSeries

/-! Partitioning the strict interior of a tunnel `g` into two complementary
`WallBand`s separating the endpoints of a `CrossChild s g j` ray. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {j : Fin w.length} {g x y : Column w} {B : Bool → Column w → Prop}

/-- A partition of the strict interior `Inner s · g` into two disjoint
`WallBand`s indexed by `Bool`. -/
structure ChildBands (s : TunnelWallOrder first w.get) (g : Column w)
    (B : Bool → Column w → Prop) : Prop where
  band : ∀ d, WallBand s (B d)
  disjoint : ∀ d c, B d c → ¬ B (!d) c
  cover : ∀ c, Inner s c g ↔ ∃ d, B d c

theorem ChildBands.flip (h : ChildBands s g B) :
    ChildBands s g (fun d c => B (!d) c) where
  band d := h.band (!d)
  disjoint d c hc := by
    rw [Bool.not_not]
    have hd := h.disjoint (!d) c hc
    rwa [Bool.not_not] at hd
  cover c := (h.cover c).trans
    ⟨fun ⟨d, hd⟩ => ⟨!d, by rwa [Bool.not_not]⟩, fun ⟨d, hd⟩ => ⟨!d, hd⟩⟩

private theorem wall_bounds_self (c : Column w) (l : Bool) :
    wallAt s false c ≤ wallAt s l c ∧ wallAt s l c ≤ wallAt s true c := by
  have hc := (show Under s c c from .inl rfl).bounds l
  change wallAt s false c ≤ wallAt s l c ∧ wallAt s l c ≤ wallAt s true c at hc
  exact hc

/-- Any wall-rank threshold `cut` that no column strictly inside `g` straddles
splits `Inner s · g` into a `ChildBands s g`. -/
private theorem childBands_of_cut (cut : Nat)
    (hsplit : ∀ c : Column w, Inner s c g →
      wallAt s true c ≤ cut ∨ cut < wallAt s false c) :
    ChildBands s g (fun d c =>
      Inner s c g ∧ if d then cut < wallAt s false c else wallAt s true c ≤ cut) := by
  let B : Bool → Column w → Prop := fun d c =>
    Inner s c g ∧ if d then cut < wallAt s false c else wallAt s true c ≤ cut
  have hdisj : ∀ d c, B d c → ¬ B (!d) c := by
    intro d c h1 h2
    have oc : wallAt s false c < wallAt s true c := s.ordered c
    cases d <;> simp only [B, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      at h1 h2 <;> omega
  have hcov : ∀ c, Inner s c g ↔ ∃ d, B d c := by
    intro c
    constructor
    · intro cg
      rcases hsplit c cg with hle | hgt
      · exact ⟨false, cg, hle⟩
      · exact ⟨true, cg, hgt⟩
    · rintro ⟨_, cg, _⟩
      exact cg
  have hband : ∀ d, WallBand s (B d) := by
    intro d a b c ha hb hnc f1 f2 l hbt
    have cg : Inner s c g := by
      by_contra hng
      exact wallBand_inner s g ha.1 hb.1 hng f1 f2 l hbt
    have haB := wall_bounds_self (s := s) a f1
    have hbB := wall_bounds_self (s := s) b f2
    have hcB := wall_bounds_self (s := s) c l
    have hother : B (!d) c := by
      rcases hsplit c cg with hle | hgt
      · cases d
        · exact (hnc ⟨cg, hle⟩).elim
        · exact ⟨cg, hle⟩
      · cases d
        · exact ⟨cg, hgt⟩
        · exact (hnc ⟨cg, hgt⟩).elim
    cases d <;>
      simp only [B, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        at ha hb hother
    · rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact ⟨hband, hdisj, hcov⟩

/-- Any `CrossChild s g j` ray (`Ends j x y`) admits a `ChildBands s g`
partition placing `x` in `B false` and `y` in `B true`. -/
theorem CrossChild.exists_bands (h : CrossChild s g j) (ej : Ends j x y) :
    ∃ B : Bool → Column w → Prop, ChildBands s g B ∧ B false x ∧ B true y := by
  obtain ⟨cx, cy, hcx, hcy, hne, hxcx, hycy, _, _⟩ := h.children ej
  have ⟨xg, yg⟩ := h.ends_inner ej
  have hsep : Separate s cx cy :=
    (hcx.apart hcy.1 fun hyx => hne (hcy.unique hcx (.inl rfl) hyx).symm).symm
  have hneW : wallAt s false cx ≠ wallAt s false cy := wall_diff s hsep.ne false false
  have hxB0 : wallAt s false cx ≤ wallAt s false x := (hxcx.bounds false).1
  have hxB1 : wallAt s true x ≤ wallAt s true cx := (hxcx.bounds true).2
  have hyB0 : wallAt s false cy ≤ wallAt s false y := (hycy.bounds false).1
  have hyB1 : wallAt s true y ≤ wallAt s true cy := (hycy.bounds true).2
  rcases lt_or_gt_of_ne hneW with lt | lt
  · have hxy : wallAt s true cx < wallAt s false cy :=
      hsep.order (.inl rfl) (.inl rfl) true false lt
    have hsplit : ∀ c : Column w, Inner s c g →
        wallAt s true c ≤ wallAt s true cx ∨ wallAt s true cx < wallAt s false c := by
      intro c cg
      by_cases huc : Under s c cx
      · exact .inl (huc.bounds true).2
      · have sepC : Separate s c cx := hcx.apart cg huc
        have hneC : wallAt s false c ≠ wallAt s false cx := wall_diff s sepC.ne false false
        rcases lt_or_gt_of_ne hneC with ltC | ltC
        · have h1 : wallAt s true c < wallAt s false cx :=
            sepC.order (.inl rfl) (.inl rfl) true false ltC
          have ocx : wallAt s false cx < wallAt s true cx := s.ordered cx
          exact .inl (by omega)
        · exact .inr (sepC.symm.order (.inl rfl) (.inl rfl) true false ltC)
    exact ⟨_, childBands_of_cut (s := s) (g := g) (wallAt s true cx) hsplit,
      ⟨xg, hxB1⟩, ⟨yg, by show wallAt s true cx < wallAt s false y; omega⟩⟩
  · have hyx : wallAt s true cy < wallAt s false cx :=
      hsep.symm.order (.inl rfl) (.inl rfl) true false lt
    have hcxPos : 0 < wallAt s false cx := by
      have h1 : wallAt s false g < wallAt s false cx := hcx.1.1
      omega
    have hsplit : ∀ c : Column w, Inner s c g →
        wallAt s true c ≤ wallAt s false cx - 1 ∨ wallAt s false cx - 1 < wallAt s false c := by
      intro c cg
      by_cases huc : Under s c cx
      · have h0 : wallAt s false cx ≤ wallAt s false c := (huc.bounds false).1
        exact .inr (by omega)
      · have sepC : Separate s c cx := hcx.apart cg huc
        have hneC : wallAt s false c ≠ wallAt s false cx := wall_diff s sepC.ne false false
        rcases lt_or_gt_of_ne hneC with ltC | ltC
        · have h1 : wallAt s true c < wallAt s false cx :=
            sepC.order (.inl rfl) (.inl rfl) true false ltC
          exact .inl (by omega)
        · exact .inr (by omega)
    exact ⟨_, (childBands_of_cut (s := s) (g := g) (wallAt s false cx - 1) hsplit).flip,
      ⟨xg, by show wallAt s false cx - 1 < wallAt s false x; omega⟩,
      ⟨yg, by show wallAt s true y ≤ wallAt s false cx - 1; omega⟩⟩

end MapFolding.RayDiagram.Sweep.Packed
