import MapFolding.PackedFanPartner
import MapFolding.PackedFanSide
import MapFolding.PackedForkSide
import MapFolding.PackedSliceMove

/-! At a deepest fork, neither side can be separated along the outer
ray and its descendants. Following a separated side to its next contact
would isolate a nonempty movable set away from that contact. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {i j k : Fin w.length} {r : Column w → Column w}
    {x y u v : Column w} {A : Column w → Prop} {jL jR : Fin w.length}

theorem DeepFork.has_split (fork : DeepFork s j) : ∃ k, Split s k j := by
  by_contra no
  exact fork.fork fun k _ kj => (no ⟨k,kj⟩).elim

/-- A fan cut at a deepest fork always contains a nonempty smaller cut
which leaves the outer ray fixed. -/
theorem DeepFork.exists_slice (fork : DeepFork s j) (minim : FewestSplits s)
    (fan : FanCut s j x y A) :
    ∃ B : Column w → Prop, FanSlice s j x y B ∧ ∃ a, B a := by
  obtain ⟨_,kj⟩ := fork.has_split
  obtain ⟨jL,jR,i,u,v,ei,ij,vy,ux,lt,ori,sub⟩ := fan.partner minim kj
  have cv : StrictFanContact s j x y v := ⟨vy,i,u,ij,ei,ux⟩
  obtain ⟨d,a,ca,flank⟩ := fork.other_contact fan.step cv
  obtain ⟨B,ba,ny,closed,side⟩ :=
    fan_side_selection fan fan.step ei ij vy ux lt ori sub d
  exact ⟨B,fan.slice_of_side fork cv ba ny closed side,a,(side ca).mpr flank⟩

theorem DeepFork.no_fan (fork : DeepFork s j) (minim : FewestSplits s) :
    ¬ FanCut s j x y A := by
  intro fan
  obtain ⟨B,slice,a,ma⟩ := fork.exists_slice minim fan
  exact slice.impossible minim ma

/-- On leaving a flank entered at a deepest fork, one cannot take a terminal
ray. This holds in either direction of traversal and on either page. -/
theorem DeepFork.no_flank_visit (fork : DeepFork s j) (minim : FewestSplits s) :
    ¬ FlankVisit s jL jR j i x y u v := by
  intro h
  obtain ⟨_,kj⟩ := fork.has_split
  obtain ⟨A,fan,_⟩ := h.fanCut (h.split minim kj)
  exact fork.no_fan minim fan

/-- A terminal descendant on the right requires an intervening column
that goes back to or beyond the fixed side of the fork. -/
theorem DeepFork.right_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : j.val < i.val) (term : TerminalRay s i)
    (out : ¬ OnFlank s j.castSucc j.succ i.succ) :
    ∃ a, InVisit j i a ∧ ¬ OnFlank s j.castSucc j.succ a := by
  by_contra no
  exact fork.no_flank_visit minim (FlankVisit.of_left lt fork.ray term
    (fun a ha => by_contra fun na => no ⟨a,ha,na⟩) out)

theorem DeepFork.left_obstruction (fork : DeepFork s j) (minim : FewestSplits s)
    (lt : i.val < j.val) (term : TerminalRay s i)
    (out : ¬ OnFlank s j.succ j.castSucc i.castSucc) :
    ∃ a, InVisit i j a ∧ ¬ OnFlank s j.succ j.castSucc a := by
  by_contra no
  exact fork.no_flank_visit minim (FlankVisit.of_right lt fork.ray term
    (fun a ha => by_contra fun na => no ⟨a,ha,na⟩) out)

end MapFolding.RayDiagram.Sweep.Packed
