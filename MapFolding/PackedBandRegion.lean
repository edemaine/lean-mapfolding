import MapFolding.PackedBand

/-! Geometric corollaries for `WallBand` and `BandGate`:
1. `Under s · g` and `Inner s · g` each form a `WallBand`.
2. Any `WallBand` entered across a ray `Ends j x y` (`B y`, `¬ B x`) lies
   wholly on `OnFlank s x y`.
3. Leaving a `WallBand` via a turn `Ends m v u` satisfies `Inner s v u`.
4. If every column of `B` lies strictly inside a forest root `g` (`r g = g`),
   any exterior turn `Ends m v u` from a gate of `B` still satisfies `Under s u g`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {j m : Fin w.length} {B : Column w → Prop} {r : Column w → Column w}
    {a b c g u v x y : Column w}

/-- Every subtree `Under s · g` forms a `WallBand`. -/
theorem wallBand_under (s : TunnelWallOrder first w.get) (g : Column w) :
    WallBand s (fun a => Under s a g) := by
  intro a b c ha hb hc d f l hbt
  have ha0 : wallAt s false g ≤ wallAt s d a := (ha.bounds d).1
  have ha1 : wallAt s d a ≤ wallAt s true g := (ha.bounds d).2
  have hb0 : wallAt s false g ≤ wallAt s f b := (hb.bounds f).1
  have hb1 : wallAt s f b ≤ wallAt s true g := (hb.bounds f).2
  have hcg : BetweenWalls (wallAt s false g) (wallAt s true g) (wallAt s l c) := by
    rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨Nat.lt_of_le_of_lt ha0 h1, Nat.lt_of_lt_of_le h2 hb1⟩
    · exact .inl ⟨Nat.lt_of_le_of_lt hb0 h1, Nat.lt_of_lt_of_le h2 ha1⟩
  exact hc (.inr ((wall_inside_iff s c g l).mp hcg))

/-- Every strict interior `Inner s · g` forms a `WallBand`. -/
theorem wallBand_inner (s : TunnelWallOrder first w.get) (g : Column w) :
    WallBand s (fun a => Inner s a g) := by
  intro a b c ha hb hc d f l hbt
  have ha' : Under s a g := .inr ha
  have hb' : Under s b g := .inr hb
  have ha0 : wallAt s false g ≤ wallAt s d a := (ha'.bounds d).1
  have ha1 : wallAt s d a ≤ wallAt s true g := (ha'.bounds d).2
  have hb0 : wallAt s false g ≤ wallAt s f b := (hb'.bounds f).1
  have hb1 : wallAt s f b ≤ wallAt s true g := (hb'.bounds f).2
  have hcg : BetweenWalls (wallAt s false g) (wallAt s true g) (wallAt s l c) := by
    rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨Nat.lt_of_le_of_lt ha0 h1, Nat.lt_of_lt_of_le h2 hb1⟩
    · exact .inl ⟨Nat.lt_of_le_of_lt hb0 h1, Nat.lt_of_lt_of_le h2 ha1⟩
  exact hc ((wall_inside_iff s c g l).mp hcg)

/-- The opposite endpoint `x` of a `BandGate B j y` (`Ends j x y`) lies outside `B`. -/
theorem BandGate.not_mem_other (gate : BandGate B j y) (ej : Ends j x y) : ¬ B x := by
  obtain ⟨x', ej', hnx'⟩ := gate.exit
  have hxx' : x = x' := by
    have hdiff := ej.different
    rcases ej with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ej' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (hdiff h1.symm).elim
    · rfl
    · rfl
    · exact (hdiff h1.symm).elim
  exact hxx' ▸ hnx'

/-- If a `WallBand` contains `y` and excludes `x` across a ray `Ends j x y`,
then every column of `B` lies on `OnFlank s x y`. -/
theorem WallBand.onFlank (band : WallBand s B) (ej : Ends j x y)
    (hray : (w.get j).switchWalls = true) (hy : B y) (hx : ¬ B x) :
    ∀ ⦃a : Column w⦄, B a → OnFlank s x y a := by
  have sep := ej.ray_apart hray s
  intro a ha
  have hax : a ≠ x := fun eq => hx (eq ▸ ha)
  constructor
  · intro lt
    have hxy : wallAt s true x < wallAt s false y := sep.order (.inl rfl) (.inl rfl) true false lt
    have hne : wallAt s true x ≠ wallAt s false a := wall_diff s hax.symm true false
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact (band ha hy hx false false true (.inl ⟨h, hxy⟩)).elim
  · intro lt
    have hyx : wallAt s true y < wallAt s false x :=
      sep.symm.order (.inl rfl) (.inl rfl) true false lt
    have hne : wallAt s true a ≠ wallAt s false x := wall_diff s hax true false
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact (band hy ha hx true true false (.inl ⟨hyx, h⟩)).elim

/-- Specialization of `WallBand.onFlank` for a `BandGate B j y` across a ray
`Ends j x y`. -/
theorem BandGate.onFlank (gate : BandGate B j y) (band : WallBand s B)
    (ej : Ends j x y) (hray : (w.get j).switchWalls = true) :
    ∀ ⦃a : Column w⦄, B a → OnFlank s x y a :=
  band.onFlank ej hray gate.mem (gate.not_mem_other ej)

/-- Leaving a `WallBand` across a turn `Ends m v u` encloses `v` strictly
inside `u`. -/
theorem BandGate.turn_inner (gate : BandGate B m v) (band : WallBand s B)
    (em : Ends m v u) (hturn : (w.get m).switchWalls = false) :
    Inner s v u := by
  have hnu : ¬ B u := gate.not_mem_other em.reverse
  have nsep : ¬ Separate s v u := fun sep =>
    Bool.false_ne_true (hturn.symm.trans (em.is_ray sep))
  have nuv : ¬ Under s u v := fun uv => hnu (band.under gate.mem uv)
  have hvu : Under s v u := by
    by_contra hnv
    exact nsep ⟨hnv, nuv⟩
  exact hvu.resolve_left em.different

/-- If every column of `B` lies strictly inside a forest root `g` (`r g = g`),
then the outside endpoint `u` of any turn gate `Ends m v u` of `B` still lies
under `g`. -/
theorem BandGate.turn_under_root (gate : BandGate B m v) (F : Forest s r)
    (rg : r g = g) (sub : ∀ ⦃a : Column w⦄, B a → Inner s a g)
    (em : Ends m v u) (hturn : (w.get m).switchWalls = false) :
    Under s u g := by
  have hrv : r v = g := (F.same (.inr (sub gate.mem))).trans rg
  have hru : r u = r v := by
    by_contra hne
    exact Bool.false_ne_true
      (hturn.symm.trans (em.reverse.is_ray ((F.apart hne).sub (F.under u) (F.under v))))
  have hu : Under s u (r u) := F.under u
  rw [hru, hrv] at hu
  exact hu

end MapFolding.RayDiagram.Sweep.Packed
