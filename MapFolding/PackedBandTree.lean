import MapFolding.PackedBandParity
import MapFolding.PackedContactVertex

/-! Instantiate `ContactTree` on the boundary gates (`Site B`) of a `WallBand`:
the strict order is `BandUnder` and the visit pairing is `BandPair`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {B : Column w → Prop}

/-- A boundary gate of band `B`, packaged as a vertex of the contact tree. -/
structure Site (B : Column w → Prop) where
  step : Fin w.length
  col : Column w
  gate : BandGate B step col

namespace Site

theorem ext_step {a b : Site B} (h : a.step = b.step) : a = b := by
  cases a with
  | mk s1 c1 g1 =>
    cases b with
    | mk s2 c2 g2 =>
      subst h
      obtain rfl := g1.unique_col g2
      rfl

theorem step_injective : Function.Injective (Site.step (B := B)) :=
  fun _ _ h => Site.ext_step h

open Classical in
noncomputable instance fintype (B : Column w → Prop) : Fintype (Site B) :=
  Fintype.ofInjective Site.step Site.step_injective

end Site

private theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  revert x hx
  decide

private theorem zmod2_eq_bit₂_of_iff {x : ZMod 2} {p : Prop} (h : x = 1 ↔ p) :
    x = bit₂ p := by
  by_cases hp : p
  · rw [bit₂_true _ hp]
    exact h.mpr hp
  · rw [bit₂_false _ hp]
    exact zmod2_eq_zero_of_ne_one fun h1 => hp (h.mp h1)

/-- The `ContactTree` on boundary sites of a `WallBand`, ordered by `BandUnder`
and paired by `BandPair`. -/
def WallBand.tree (band : WallBand s B) : ContactTree (Site B) where
  below a b := BandUnder s a.step a.col b.step b.col
  irr a h := h.2.asymm h.2
  trans {_ _ _} h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  chain {a b c} h1 h2 hne := by
    have hpg : b.step.val % 2 = c.step.val % 2 := h1.1.symm.trans h2.1
    have hstep : b.step ≠ c.step := fun eq => hne (Site.ext_step eq)
    have hcol : b.col ≠ c.col := b.gate.distinct c.gate hstep hpg
    rcases Under.compare (.inr h1.2) (.inr h2.2) with le | le
    · exact .inl ⟨hpg, le.resolve_left hcol⟩
    · exact .inr ⟨hpg.symm, le.resolve_left hcol.symm⟩
  mate a b := BandPair B a.step b.step a.col b.col
  rev {_ _} h := h.symm
  diff {_ _} h eq := h.ne (congrArg Site.step eq)
  unique {_ _ _} h1 h2 := Site.ext_step (h1.same_stop h2)
  square {a b c d} hab hcd hac had hbc hbd := by
    have hca : c.step ≠ a.step := Site.step_injective.ne hac.symm
    have hcb : c.step ≠ b.step := Site.step_injective.ne hbc.symm
    have hda : d.step ≠ a.step := Site.step_injective.ne had.symm
    have hdb : d.step ≠ b.step := Site.step_injective.ne hbd.symm
    have eq0 := hcd.strands hab band hca hcb hda hdb false false
    have eq1 := hcd.strands hab band hca hcb hda hdb true false
    have hsum :
        (bandBit s c.step c.col a.step a.col false false +
          bandBit s c.step c.col a.step a.col true false) +
        (bandBit s d.step d.col a.step a.col false false +
          bandBit s d.step d.col a.step a.col true false) =
        (bandBit s c.step c.col b.step b.col false false +
          bandBit s c.step c.col b.step b.col true false) +
        (bandBit s d.step d.col b.step b.col false false +
          bandBit s d.step d.col b.step b.col true false) := by
      rw [add_add_add_comm, eq0, eq1, add_add_add_comm]
    rw [zmod2_eq_bit₂_of_iff (sum_bits_iff c.gate a.gate hca false),
        zmod2_eq_bit₂_of_iff (sum_bits_iff d.gate a.gate hda false),
        zmod2_eq_bit₂_of_iff (sum_bits_iff c.gate b.gate hcb false),
        zmod2_eq_bit₂_of_iff (sum_bits_iff d.gate b.gate hdb false)] at hsum
    exact hsum

/-- Weak containment in `band.tree` is same-page `Under` on columns. -/
theorem WallBand.tree_under_iff (band : WallBand s B) (a b : Site B) :
    band.tree.under a b ↔ a.step.val % 2 = b.step.val % 2 ∧ Under s a.col b.col := by
  constructor
  · rintro (rfl | h)
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨h.1, .inr h.2⟩
  · rintro ⟨hp, eq | inn⟩
    · left
      by_contra hne
      exact a.gate.distinct b.gate (Site.step_injective.ne hne) hp eq
    · exact .inr ⟨hp, inn⟩

end MapFolding.RayDiagram.Sweep.Packed
