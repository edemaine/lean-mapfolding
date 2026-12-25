import MapFolding.SweepBook
import MapFolding.SweepSides

/-! Geometry recorded by a partial sweep. A turn uses the outgoing
page of its tunnels at a death, and the other page at a birth. -/

namespace MapFolding.RayDiagram.Sweep.Book

open GluingCandidate RayMatching

variable {w : List Junction} {B C : Pages} {f g : Frame} {p : Bool} {r : Ray}

def Fresh (B C : Pages) (f : Frame) :=
  C.seam f.lo f.hi ∧ ∀ d, f.tip d ∉ B.pins

structure Turned (B : Pages) (f g : Frame) (p : Bool) : Prop where
  inner : Inset g f
  page : g.page = f.page
  links : ∀ d, Drawn (B.link p) (f.tip d) (g.tip d)

structure Shifted (B : Pages) (r : Ray) (f g : Frame) : Prop where
  page : g.page = !f.page
  side : if highSide f.page r then f.hi < g.lo else g.hi < f.lo
  links : ∀ d, Drawn (B.link f.page) (f.tip d) (g.tip (!d))

def Recorded (B : Pages) (F : Column w → Frame) (i : Fin w.length) : Prop :=
  (∃ r, toRay (w.get i) = some r ∧
    Shifted B r (F (leftTunnelColumn w i)) (F (rightTunnelColumn w i))) ∨
  (∃ a b, TurnPair i a b ∧ Turned B (F a) (F b)
    (if goingRight w i.val then (F a).page else !(F a).page))

structure Complete (B : Pages) (F : Column w → Frame) : Prop where
  seam : ∀ g, B.seam (F g).lo (F g).hi
  inj : Function.Injective (fun x : Bool × Column w => (F x.2).tip x.1)
  step : ∀ i, Recorded B F i

theorem Grows.drawn (e : Grows B C) {x y : ℚ} (h : Drawn (B.link p) x y) :
    Drawn (C.link p) x y := h.imp (fun k => e.link p k) (fun k => e.link p k)

theorem Turned.grow (t : Turned B f g p) (e : Grows B C) : Turned C f g p :=
  ⟨t.inner, t.page, fun d => e.drawn (t.links d)⟩

theorem Shifted.grow (t : Shifted B r f g) (e : Grows B C) : Shifted C r f g :=
  ⟨t.page, t.side, fun d => e.drawn (t.links d)⟩

end MapFolding.RayDiagram.Sweep.Book
