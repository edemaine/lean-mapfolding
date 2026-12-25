import MapFolding.PackedRootReturns

/-! Crossing and return lemmas for a partition into convex sets of walls. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s z : TunnelWallOrder first w.get}
    {a b c u v g x y : Column w} {i j k : Fin w.length} {d f : Bool}
    {A : Column w → Prop}
    {r : Column w → Column w}

/-- A split pair preserves zone crossings: the inner ray crosses zones
if and only if the outer ray does. -/
theorem Zones.split_crossing_iff (F : Zones s r) (sp : Split s k j) :
    RootCrossing r k ↔ RootCrossing r j := by
  have eqs : (r k.castSucc = r j.castSucc ∧ r k.succ = r j.succ) ∨
      (r k.castSucc = r j.succ ∧ r k.succ = r j.castSucc) :=
    sp.2.2.2.imp (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
      (And.imp (fun h => F.same (.inr h)) (fun h => F.same (.inr h)))
  unfold RootCrossing
  rcases eqs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact ne_comm

end MapFolding.RayDiagram.Sweep.Packed
