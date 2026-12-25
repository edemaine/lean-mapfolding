import MapFolding.PackedQuietVisit
import MapFolding.PackedNestedVisit
import MapFolding.PackedOuterTurn

/-! A band is a consecutive set of wall ranks consisting of whole
columns. Its complement can contain columns surrounding the band.
Following the word through the band pairs two boundary steps. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k m l : Fin w.length} {B : Column w → Prop}
    {a b c x y u v : Column w}

/-- All walls between walls in the band belong to it. -/
def WallBand (s : TunnelWallOrder first w.get) (B : Column w → Prop) : Prop :=
  ∀ ⦃a b c⦄, B a → B b → ¬ B c → ∀ d f g,
    ¬ BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s g c)

/-- Record a boundary step by its inside column. -/
structure BandGate (B : Column w → Prop) (j : Fin w.length) (y : Column w) : Prop where
  mem : B y
  exit : ∃ x, Ends j y x ∧ ¬ B x

/-- The two stops of a single visit, in either order. -/
structure BandPair (B : Column w → Prop) (j m : Fin w.length) (y v : Column w) : Prop where
  left : BandGate B j y
  right : BandGate B m v
  ne : j ≠ m
  seg : InRegionSegment B y v

theorem BandPair.symm (h : BandPair B j m y v) : BandPair B m j v y :=
  ⟨h.right, h.left, h.ne.symm, h.seg.symm⟩

def BandUnder (s : TunnelWallOrder first w.get) (k : Fin w.length) (a : Column w)
    (j : Fin w.length) (y : Column w) : Prop :=
  k.val % 2 = j.val % 2 ∧ Inner s a y

/-- A contact on the same page strictly inside the contact of a gate. -/
def BandChild (s : TunnelWallOrder first w.get) (B : Column w → Prop)
    (k : Fin w.length) (a : Column w) (j : Fin w.length) (y : Column w) : Prop :=
  BandGate B k a ∧ BandUnder s k a j y

theorem WallBand.under (h : WallBand s B) (hb : B b) (ab : Under s a b) : B a := by
  rcases ab with rfl | ab
  · exact hb
  by_contra na
  exact h hb hb na false true false ((wall_inside_iff s a b false).mpr ab)

theorem BandChild.outlet (h : BandChild s B k a j y) (band : WallBand s B)
    (g : BandGate B j y) : Outlet s y (j.val % 2) a := by
  obtain ⟨b, e, nb⟩ := h.1.exit
  exact ⟨h.2.2, k, b, h.2.1, e, fun by' => nb (band.under g.mem (.inr by'))⟩

end MapFolding.RayDiagram.Sweep.Packed
