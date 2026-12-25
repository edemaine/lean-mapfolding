import MapFolding.PackedCutCollision
import MapFolding.PackedContactLink
import MapFolding.PackedBandOuter

/-! A collision persists at a visit joining an internal ancestor to an
external ancestor. If the latter is a turn, a split interval of the
internal ancestor must leave even the column at the far end of the turn. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate TunnelWallOrder RayParity

variable {w : List Junction} {first : Bool} {s : TunnelWallOrder first w.get}
    {g u : Column w} {B : Bool → Column w → Prop} {d : Bool}
    {h : ChildBands s g B} {j m a b : Site (B d)}

theorem ChildBands.inside_of_below (r : ChildBands s g B) {x y : Site (B d)}
    (hy : InsideStep B y.step) (xy : (r.band d).tree.under x y) :
    InsideStep B x.step := by
  rcases xy with rfl | xy
  · exact hy
  · exact hy.descend r (((r.band d).below_iff_split_of_ray x y (hy.ray r)).mp xy)

namespace CutCollision

theorem link (col : CutCollision h j m) :
    ∃ a b : Site (B d), (h.band d).tree.under j a ∧ (h.band d).tree.under m b ∧
      (h.band d).tree.mate a b := by
  rcases (h.band d).tree.shared_ancestor_pair col.nz col.eq with ex | ⟨v, jv, mv⟩
  · exact ex
  · exact (col.outside (h.inside_of_below (h.inside_of_under col.inside jv) mv)).elim

theorem not_covered (col : CutCollision h j m)
    (ja : (h.band d).tree.under j a) (mb : (h.band d).tree.under m b)
    (ab : (h.band d).tree.mate a b)
    (eb : Ends b.step b.col u) (turn : (w.get b.step).switchWalls = false) :
    ¬ CoversSplits s u a.step a.col := by
  intro cover
  have gu := h.turn_above eb turn
  have bu := b.gate.turn_inner (h.band d) eb turn
  have bridge {p q : Site (B d)} (pair : (h.band d).tree.mate p q)
      (split : Split s p.step j.step) :
      InRegionSegment (fun z => Under s z u) q.col u := by
    obtain ⟨x, ep, _⟩ := p.gate.exit
    have pa : Split s p.step a.step := by
      rcases (h.under_iff col.inside a).mp ja with eq | sp
      · exact eq ▸ split
      · exact split.trans sp
    exact bandPair_under_segment (B := B d) (k := p.step) (l := q.step) (j := a.step)
      pair ab eb (fun _ hz => gu.outer (h.inner hz)) (cover pa ep)
  obtain ⟨P, Q, pm, qm, ej, em⟩ := col.events
  obtain ⟨p, q, x, y, pq, xy, pj, xj, qme, yme, sep⟩ :=
    h.external_contacts col.inside col.outside pm qm ej em
  have qb : BandChild s (B d) q.step q.col b.step b.col :=
    ⟨q.gate, (h.band d).tree.below_under_of_below qme mb⟩
  have yb : BandChild s (B d) y.step y.col b.step b.col :=
    ⟨y.gate, (h.band d).tree.below_under_of_below yme mb⟩
  obtain ⟨o, eq, no⟩ := q.gate.exit
  obtain ⟨z, ey, nz⟩ := y.gate.exit
  have diff : q.step ≠ y.step := fun e => sep.ne (congrArg Site.col (Site.ext_step e))
  exact same_page_visit_not_separate eq ey diff (qb.2.1.trans yb.2.1.symm)
    (qb.above_turn (h.band d) b.gate eb bu eq no)
    (yb.above_turn (h.band d) b.gate eb bu ey nz)
    (bridge pq pj) (bridge xy xj) sep

end CutCollision
end MapFolding.RayDiagram.Sweep.Packed
