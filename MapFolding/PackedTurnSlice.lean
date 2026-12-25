import MapFolding.PackedBandRegion
import MapFolding.PackedBranch

/-! An extreme group of strict contacts at an inward turn. Inserting
the group immediately outside the large column on the same side
removes at least one containment. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {u v : Column w} {m : Fin w.length} {A : Column w → Prop} {d : Bool}

def turnSlot (s : TunnelWallOrder first w.get) (u : Column w) (d : Bool) : Nat :=
  if d then wallAt s true u + 1 else wallAt s false u

/-- Every selected visit leaves the strict interior of `u` only at
strict contacts below `v`, at the low (`false`) or high (`true`) end
of their order on the turn page. -/
structure TurnSlice (s : TunnelWallOrder first w.get) (m : Fin w.length)
    (u v : Column w) (d : Bool) (A : Column w → Prop) : Prop where
  step : Ends m v u
  vu : Inner s v u
  fixed : ¬ A v
  inside : ∀ ⦃a⦄, A a → Inner s a u
  bridge : ∀ ⦃k a b⦄, Ends k a b → A a → ¬ A b →
    k.val % 2 = m.val % 2 ∧ Inner s a v ∧ ¬ Under s b u
  side : ∀ ⦃i j a b x y⦄, Ends i a b → Ends j x y → A a → ¬ A b →
    ¬ A x → ¬ A y → j.val % 2 = m.val % 2 → Inner s x v → ¬ Inner s y v →
    Flank s d x a

theorem TurnSlice.out (h : TurnSlice s m u v d A) : ¬ A u :=
  fun hu => (h.inside hu).asymm (h.inside hu)

end MapFolding.RayDiagram.Sweep.Packed
