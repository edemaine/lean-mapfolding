import MapFolding.PackedBandTree

/-! Order isomorphism between the `WallBand.tree` descendants of a ray gate `j`
and the split-forest descendants of `j.step`, yielding
`band.tree.branch j ↔ SplitBranch s j.step`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {B : Column w → Prop} {i : Fin w.length} {x : Column w}

/-- Immediate child relation in the split order: `i` splits across `j` with no
intermediate split ray strictly between them. -/
def SplitChild (s : TunnelWallOrder first w.get) (i j : Fin w.length) : Prop :=
  Split s i j ∧ ∀ k, Split s i k → ¬ Split s k j

/-- A ray `j` branches in the split order if it has at least two distinct
immediate split children. -/
def SplitBranch (s : TunnelWallOrder first w.get) (j : Fin w.length) : Prop :=
  ∃ k l, SplitChild s k j ∧ SplitChild s l j ∧ k ≠ l

private theorem not_onFlank_of_under_bb {j : Fin w.length} {u x y : Column w}
    (ej : Ends j x y) (ux : Under s u x) : ¬ OnFlank s x y u := by
  intro hf
  have wne : wallAt s false x ≠ wallAt s false y := wall_diff s ej.different false false
  have ou : wallAt s false u < wallAt s true u := s.ordered u
  rcases lt_or_gt_of_ne wne with lt | lt
  · exact Nat.lt_asymm ou (Nat.lt_of_le_of_lt (ux.bounds true).2 (hf.1 lt))
  · exact Nat.lt_asymm ou (Nat.lt_of_lt_of_le (hf.2 lt) (ux.bounds false).1)

/-- Every split descendant `i` of `j.step` is represented by a `Site B`
strictly below `j` in `band.tree`. -/
theorem WallBand.site_of_split (band : WallBand s B) (j : Site B)
    (ej : Ends j.step x j.col) (fl : ∀ ⦃c⦄, B c → OnFlank s x j.col c)
    (sp : Split s i j.step) :
    ∃ a : Site B, a.step = i ∧ band.tree.below a j := by
  have pair : (Inner s i.castSucc x ∧ Inner s i.succ j.col) ∨
      (Inner s i.castSucc j.col ∧ Inner s i.succ x) := by
    rcases ej with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · rw [hy]; exact sp.2.2.2
    · rw [hy]; exact sp.2.2.2.symm
  have mk {u v : Column w} (ei : Ends i v u) (ux : Inner s u x) (vy : Inner s v j.col) :
      ∃ a : Site B, a.step = i ∧ band.tree.below a j := by
    have hvB : B v := band.under j.gate.mem (.inr vy)
    have huB : ¬ B u := fun bu => not_onFlank_of_under_bb ej (.inr ux) (fl bu)
    exact ⟨⟨i, v, ⟨hvB, u, ei, huB⟩⟩, rfl, ⟨sp.2.2.1, vy⟩⟩
  rcases pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mk (.inr ⟨rfl, rfl⟩) h1 h2
  · exact mk (.inl ⟨rfl, rfl⟩) h2 h1

/-- For any ray site `b : Site B` (`(w.get b.step).switchWalls = true`), strict
containment `band.tree.below a b` is equivalent to `Split s a.step b.step`. -/
theorem WallBand.below_iff_split_of_ray (band : WallBand s B) (a b : Site B)
    (rayb : (w.get b.step).switchWalls = true) :
    band.tree.below a b ↔ Split s a.step b.step := by
  obtain ⟨ua, ea, nua⟩ := a.gate.exit
  obtain ⟨ub, eb, _⟩ := b.gate.exit
  have nuab : ¬ Inner s ua b.col := fun h => nua (band.under b.gate.mem (.inr h))
  constructor
  · intro hab
    exact split_of_exit ea hab.2 nuab eb hab.1 rayb
  · intro sp
    refine ⟨sp.2.2.1, ?_⟩
    have one := sp.one_in eb
    rcases ea with ⟨ha, hu⟩ | ⟨ha, hu⟩
    · rw [ha]; exact one.resolve_right (hu ▸ nuab)
    · rw [ha]; exact one.resolve_left (hu ▸ nuab)

/-- For any site `b` strictly below a ray site `j`, strict containment
`band.tree.below a b` is equivalent to `Split s a.step b.step`. -/
theorem WallBand.below_iff_split (band : WallBand s B) (j : Site B)
    (ray : (w.get j.step).switchWalls = true) (a b : Site B)
    (hb : band.tree.below b j) :
    band.tree.below a b ↔ Split s a.step b.step :=
  band.below_iff_split_of_ray a b ((band.below_iff_split_of_ray b j ray).mp hb).1

/-- Immediate children of a ray site `j` in `band.tree` correspond exactly to
immediate split children of `j.step`. -/
theorem WallBand.child_iff (band : WallBand s B) (j : Site B)
    (ej : Ends j.step x j.col) (ray : (w.get j.step).switchWalls = true)
    (fl : ∀ ⦃c⦄, B c → OnFlank s x j.col c) (a : Site B) :
    band.tree.child a j ↔ SplitChild s a.step j.step := by
  constructor
  · intro hch
    refine ⟨(band.below_iff_split_of_ray a j ray).mp hch.1, ?_⟩
    intro k hak hkj
    obtain ⟨c, rfl, hcj⟩ := band.site_of_split j ej fl hkj
    exact hch.2 c ((band.below_iff_split j ray a c hcj).mpr hak) hcj
  · intro hch
    refine ⟨(band.below_iff_split_of_ray a j ray).mpr hch.1, ?_⟩
    intro c hac hcj
    have hkj : Split s c.step j.step := (band.below_iff_split_of_ray c j ray).mp hcj
    have hak : Split s a.step c.step := (band.below_iff_split j ray a c hcj).mp hac
    exact hch.2 c.step hak hkj

/-- Branching at a ray site `j` in `band.tree` is equivalent to `SplitBranch`
at `j.step`. -/
theorem WallBand.branch_iff (band : WallBand s B) (j : Site B)
    (ej : Ends j.step x j.col) (ray : (w.get j.step).switchWalls = true)
    (fl : ∀ ⦃c⦄, B c → OnFlank s x j.col c) :
    band.tree.branch j ↔ SplitBranch s j.step := by
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩
    exact ⟨a.step, b.step,
      (band.child_iff j ej ray fl a).mp ha,
      (band.child_iff j ej ray fl b).mp hb,
      Site.step_injective.ne hne⟩
  · rintro ⟨k, l, hk, hl, hne⟩
    obtain ⟨a, rfl, _⟩ := band.site_of_split j ej fl hk.1
    obtain ⟨b, rfl, _⟩ := band.site_of_split j ej fl hl.1
    exact ⟨a, b,
      (band.child_iff j ej ray fl a).mpr hk,
      (band.child_iff j ej ray fl b).mpr hl,
      fun eq => hne (congrArg Site.step eq)⟩

end MapFolding.RayDiagram.Sweep.Packed
