import MapFolding.PackedContactCollision
import MapFolding.PackedCutParity
import MapFolding.PackedBranchEvent

/-! Every cut with a branching internal ray must communicate with a branch
at the exterior. Both branches see the same pair of visits diverging. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g : Column w} {B : Bool → Column w → Prop} {d : Bool} {i : Fin w.length}

structure CutCollision (h : ChildBands s g B) (j m : Site (B d)) : Prop where
  inside : InsideStep B j.step
  outside : ¬ InsideStep B m.step
  nz : (h.band d).tree.label j ≠ 0
  eq : (h.band d).tree.label j = (h.band d).tree.label m
  events : ∃ P Q : Site (B d) × Site (B d),
    (h.band d).tree.mate P.1 P.2 ∧ (h.band d).tree.mate Q.1 Q.2 ∧
    (h.band d).tree.event j P Q ≠ 0 ∧ (h.band d).tree.event m P Q ≠ 0

theorem CutCollision.external_branch {h : ChildBands s g B} {j m : Site (B d)}
    (col : CutCollision h j m) : (h.band d).tree.branch m := by
  obtain ⟨_, _, _, _, _, ev⟩ := col.events
  exact (h.band d).tree.event_branch ev

theorem ChildBands.collision (h : ChildBands s g B) (minim : FewestSplits s)
    (hi : InsideStep B i) (bad : ¬ LinearBelow s i) :
    ∃ d, ∃ j m : Site (B d), CutCollision h j m := by
  obtain ⟨k, ok, br⟩ := exists_splitBranch_of_nonLinear bad
  have hk : InsideStep B k := ok.elim (fun e => e ▸ hi) (hi.descend h)
  obtain ⟨d, l, il, bl, nz, uniq⟩ := h.unique_label hk br
  obtain ⟨j, rfl⟩ := il.site h d
  have ray := il.ray h
  obtain ⟨x, ex, _⟩ := j.gate.exit
  have branch := ((h.band d).branch_iff j ex.reverse ray
    (j.gate.onFlank (h.band d) ex.reverse ray)).mpr bl
  obtain ⟨P, Q, p, q, ev⟩ := (h.band d).branch_event j ray branch minim
  have ne := h.stepLabel_ne (j := j) il nz
  obtain ⟨m, diff, eq, evm⟩ := (h.band d).tree.event_collision p q ne ev
  refine ⟨d, j, m, il, ?_, ne, eq.symm, P, Q, p, q, ev, evm⟩
  intro im
  obtain ⟨y, ey, _⟩ := m.gate.exit
  have raym := im.ray h
  have bm := ((h.band d).branch_iff m ey.reverse raym
    (m.gate.onFlank (h.band d) ey.reverse raym)).mp ((h.band d).tree.event_branch evm)
  exact diff (Site.ext_step (uniq m.step im bm (h.stepLabel_eq il im eq.symm)).symm)

theorem CrossChild.collision (hi : CrossChild s g i) (minim : FewestSplits s)
    (bad : ¬ LinearBelow s i) :
    ∃ B : Bool → Column w → Prop, ∃ h : ChildBands s g B, ∃ d,
      ∃ j m : Site (B d), CutCollision h j m := by
  obtain ⟨B, h, hx, hy⟩ := hi.exists_bands (.inl ⟨rfl, rfl⟩)
  exact ⟨B, h, h.collision minim (i := i) ⟨false, hx, hy⟩ bad⟩

end MapFolding.RayDiagram.Sweep.Packed
