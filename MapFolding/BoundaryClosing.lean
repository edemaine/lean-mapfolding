import MapFolding.BoundaryOpening
import MapFolding.BoundaryExterior

/-! Every word point apart from the closing station has an eastward
successor along a run, facing strip, or finite cap. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

/-- The word point incident to the two closing exterior contacts. -/
def ExteriorEnds.station (ends : ExteriorEnds trace) : WordPoint word :=
  ((Prepared.all word exterior).get ends.lower.1).candidate.station

theorem ExteriorEnds.candidate_eq_closing (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    {v : Fin (Prepared.all word exterior).length} (mem : (HiddenTree.Tree.node root child).Contains v)
    (away : ((Prepared.all word exterior).get v).candidate.station ≠ exterior)
    (top : ((Prepared.all word exterior).get v).candidate.gluing.topGap = none)
    (bottom : ((Prepared.all word exterior).get v).candidate.gluing.bottomGap = none) :
    v = ends.lower.1 := by
  have lower := ends.lower_contact
  have upper := ends.upper_contact
  have closingTop : ((Prepared.all word exterior).get ends.lower.1).candidate.gluing.topGap = none := by
    rw [ends.same_station]
    exact upper.unbounded
  exact accepted_unique_outer_extreme caps valid mem ((trace.covers _).mp lower.mem)
    away lower.away top bottom closingTop lower.unbounded

private theorem boundarySuccessor_at_station (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {v : Fin (Prepared.all word exterior).length} (mem : (HiddenTree.Tree.node root child).Contains v)
    (away : ((Prepared.all word exterior).get v).candidate.station ≠ ends.station) :
    ∃ s, BoundaryPrecedes valid trace opened ((Prepared.all word exterior).get v).candidate.station s := by
  let a := (Prepared.all word exterior).get v
  obtain ⟨⟨dir, up, down⟩, incident⟩ := a.incidentGaps_some
  cases dir
  · obtain ⟨p, opposite⟩ := a.port_surjective .opposite
    let port : TreePort (HiddenTree.Tree.node root child) := (⟨v, mem⟩, p)
    let m := port.openedMouth
    have read : mouth word a.state.gluing (a.port p) = some m := port.openedMouth_read
    have faces : stationFacesRight word a.candidate.station = false := by
      change stationFacesRight word a.state.gluing.station = false
      simp [stationFacesRight, incident]
    have rightward : m.rightward = true := by
      simpa [opposite, faces] using a.mouth_direction p read
    cases active : a.active p
    · rcases a.checked_cap_cases p (accepted_inactive_cap caps valid mem p active) with finite | exteriorCap | openingCap
      · cases closed : finiteCap word m with
        | none => simp [checkFiniteCap, read, closed] at finite
        | some terminal =>
          obtain ⟨g, _, upper, _, _⟩ := finiteCap_target closed
          exact ⟨(runEnd word g m.rightward).station, by
            simpa only [rightward, ↓reduceIte] using boundaryPrecedes_cap valid trace opened mem p read upper⟩
      · obtain ⟨top, bottom, _⟩ := exteriorCap
        have notOpening : a.candidate.station ≠ exterior := by
          intro opening
          rw [opening, (accepted_root caps valid).2] at faces
          contradiction
        have same := ends.candidate_eq_closing valid mem notOpening top bottom
        exact (away (congrArg (fun u => ((Prepared.all word exterior).get u).candidate.station) same)).elim
      · have leftward := (opening_tip_fields read openingCap).1
        rw [rightward] at leftward
        contradiction
    · have on : (searchOracles word exterior caps).active v p = true := by
        rw [searchOracles_active_eq]
        exact active
      obtain ⟨u, q, joined, connection⟩ := valid.neighbor mem p on
      obtain ⟨strip⟩ := connection_portStrip caps connection
      rcases strip.mouths with forward | backward
      · exact ⟨((Prepared.all word exterior).get u).candidate.station,
          boundaryPrecedes_strip valid trace opened joined connection.out connection.back strip forward.1⟩
      · have ⟨_, dirR, _, _⟩ := readStrip_fields strip.read
        have eq := Option.some.inj (read.symm.trans backward.1)
        rw [← eq, rightward] at dirR
        contradiction
  · have station : a.candidate.station = gapLeft word up := incident_gap_station incident true
    refine ⟨gapRight word up, ?_⟩
    rw [station]
    exact .single (boundaryLess_gap valid trace opened up)

theorem boundarySuccessor (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} (away : s ≠ ends.station) :
    ∃ t, BoundaryPrecedes valid trace opened s t := by
  by_cases sta : IsStation word s
  · have atOpening := stationOnBoundary_exists.mpr ⟨_, opened⟩
    obtain ⟨v, mem, label⟩ := accepted_covers caps valid ((openStation_exists atOpening).mp sta)
    change ((Prepared.all word exterior).get v).candidate.station = s at label
    exact label ▸ boundarySuccessor_at_station ends valid opened mem (label.symm ▸ away)
  · exact (boundaryNeighbors_at_nonstation valid trace opened sta).2

/-- The projection of every word point apart from the opening has
an incoming strict edge in the perimeter quotient. -/
theorem wordPerimeterVertex_has_incoming
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} (away : s ≠ exterior) :
    ∃ a, PerimeterLess valid opened a (wordPerimeterVertex valid trace opened s) := by
  obtain ⟨t, before⟩ := boundaryPredecessor valid trace opened away
  obtain ⟨a, _, incoming⟩ := Relation.TransGen.tail'_iff.mp (boundaryToPerimeter_path valid opened before)
  exact ⟨a, incoming⟩

/-- The projection of every word point apart from the closing station
has an outgoing strict edge in the perimeter quotient. -/
theorem wordPerimeterVertex_has_outgoing (ends : ExteriorEnds trace)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} (away : s ≠ ends.station) :
    ∃ b, PerimeterLess valid opened (wordPerimeterVertex valid trace opened s) b := by
  obtain ⟨t, after⟩ := boundarySuccessor ends valid opened away
  obtain ⟨b, outgoing, _⟩ := Relation.TransGen.head'_iff.mp (boundaryToPerimeter_path valid opened after)
  exact ⟨b, outgoing⟩

end MapFolding.GluingCandidate.AcceptedGap
