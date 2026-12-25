import MapFolding.PackedStrictEscape

/-! A portion of a family of split rays occupying a consecutive interval
among the contacts on the moving side. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k : Fin w.length} {r : Column w → Column w}

/-- Contacts may be nested. Both walls of every omitted contact must be
outside the interval spanned by the selected contact walls. -/
structure FanSlice (s : TunnelWallOrder first w.get) (j : Fin w.length)
    (x y : Column w) (A : Column w → Prop) : Prop where
  step : Ends j x y
  ray : (w.get j).switchWalls = true
  fixed : ¬ A x
  fixed_y : ¬ A y
  flank : ∀ ⦃a : Column w⦄, A a → OnFlank s x y a
  bridge : ∀ ⦃k : Fin w.length⦄ ⦃u v : Column w⦄, Ends k u v → ¬ A u → A v →
    Split s k j ∧ Inner s u x ∧ Inner s v y
  interval : ∀ ⦃a b c : Column w⦄, StrictFanContact s j x y a → A a →
    StrictFanContact s j x y b → A b → StrictFanContact s j x y c → ¬ A c →
    ∀ d f l, ¬ BetweenWalls (wallAt s d a) (wallAt s f b) (wallAt s l c)

end MapFolding.RayDiagram.Sweep.Packed
