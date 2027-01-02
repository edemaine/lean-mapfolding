import MapFolding.BoundaryStrip

/-! In an acyclic boundary, the only word point with no predecessor
is the designated opening. This gives the global opening inequalities. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {origin : Nat}

private theorem boundaryPredecessor_at_station
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v)
    (away : ((Prepared.all word exterior).get v).candidate.station ≠ exterior) :
    ∃ s, BoundaryPrecedes valid trace opened s ((Prepared.all word exterior).get v).candidate.station := by
  let a := (Prepared.all word exterior).get v
  obtain ⟨⟨dir, up, down⟩, incident⟩ := a.incidentGaps_some
  cases dir
  · have station : a.candidate.station = gapRight word up := incident_gap_station incident true
    exact ⟨gapLeft word up, station.symm ▸ .single (boundaryLess_gap valid trace opened up)⟩
  · obtain ⟨p, opposite⟩ := a.port_surjective .opposite
    let port : TreePort (.node root child) := (⟨v, mem⟩, p)
    let m := port.openedMouth
    have read : mouth word a.state.gluing (a.port p) = some m := port.openedMouth_read
    have faces : stationFacesRight word a.candidate.station = true := by
      change stationFacesRight word a.state.gluing.station = true
      simp [stationFacesRight, incident]
    have rightward : m.rightward = false := by
      simpa [opposite, faces] using a.mouth_direction p read
    cases active : a.active p
    · rcases a.checked_cap_cases p (accepted_inactive_cap caps valid mem p active) with finite | exteriorCap | lowerOpening
      · cases closed : finiteCap word m with
        | none => simp [checkFiniteCap, read, closed] at finite
        | some terminal =>
          obtain ⟨g, _, upper, _, _⟩ := finiteCap_target closed
          exact ⟨(runEnd word g m.rightward).station, by
            simpa only [rightward, Bool.false_eq_true, ↓reduceIte] using
              boundaryPrecedes_cap valid trace opened mem p read upper⟩
      · obtain ⟨top, bottom, _⟩ := exteriorCap
        have cap : port.ClosingOpposite := ⟨away, opposite, top, bottom⟩
        have dir := cap.direction valid
        change m.rightward = true at dir
        rw [rightward] at dir
        contradiction
      · have missing := (opening_tip_fields read lowerOpening).2.1
        have bottom : a.candidate.gluing.bottomGap = none := by
          have code := read
          simp [mouth, opposite, incident] at code
          rwa [← code] at missing
        obtain ⟨q, contact, _⟩ := existsUnique_exteriorContact trace mem true away bottom
        exact ⟨exterior, .single (boundaryLess_opening_exterior (trace := trace) (b := (v, q)) valid opened contact)⟩
    · have on : (searchOracles word exterior caps).active v p = true := by
        rw [searchOracles_active_eq]
        exact active
      obtain ⟨u, q, joined, connection⟩ := valid.neighbor mem p on
      obtain ⟨strip⟩ := connection_portStrip caps connection
      obtain ⟨dirL, _, _, _⟩ := readStrip_fields strip.read
      rcases strip.mouths with forward | backward
      · have left : mouth word a.state.gluing (a.port p) = some strip.left := forward.1
        have eq := Option.some.inj (read.symm.trans left)
        rw [← eq, rightward] at dirL
        contradiction
      · exact ⟨((Prepared.all word exterior).get u).candidate.station,
          boundaryPrecedes_strip valid trace opened joined.symm connection.back connection.out strip.swap backward.2.1⟩

theorem boundaryNeighbors_at_nonstation
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} (station : ¬ IsStation word s) :
    (∃ t, BoundaryPrecedes valid trace opened t s) ∧ (∃ t, BoundaryPrecedes valid trace opened s t) := by
  have first : s.val ≠ 0 := fun eq => station (Or.inl (Fin.ext eq))
  have last : s.val ≠ word.length + 1 := fun eq => station (Or.inr (Or.inl eq))
  have bound := s.isLt
  let j : Fin word.length := ⟨s.val - 1, by omega⟩
  have atMarker : s = markerPoint j := Fin.ext (by dsimp [markerPoint, j]; omega)
  have letter : word[s.val - 1]? = some word[j.val] := List.getElem?_eq_getElem j.isLt
  have ray : (toRay word[j.val]).isSome = true := by
    cases kind : word[j.val] with
    | north => simp [toRay]
    | south => simp [toRay]
    | east => exact (station (Or.inr (Or.inr (Or.inl (letter.trans (congrArg some kind)))))).elim
    | west => exact (station (Or.inr (Or.inr (Or.inr (letter.trans (congrArg some kind)))))).elim
  have same : goingRight word j.succ.val = goingRight word j.castSucc.val := by
    have step := runNumber_step j.isLt
    rw [ite_eq_left ray, Nat.add_zero] at step
    exact congrArg (fun n : Nat => n % 2 == 0) step
  cases dir : goingRight word j.castSucc.val
  · have target : gapRight word j.succ = s := by
      rw [gapRight, same, dir]
      exact atMarker.symm
    have source : gapLeft word j.castSucc = s := by
      rw [gapLeft, dir]
      exact atMarker.symm
    refine ⟨⟨gapLeft word j.succ, ?_⟩, ⟨gapRight word j.castSucc, ?_⟩⟩
    · rw [← target]
      exact .single (boundaryLess_gap valid trace opened j.succ)
    · rw [← source]
      exact .single (boundaryLess_gap valid trace opened j.castSucc)
  · have target : gapRight word j.castSucc = s := by
      rw [gapRight, dir]
      exact atMarker.symm
    have source : gapLeft word j.succ = s := by
      rw [gapLeft, same, dir]
      exact atMarker.symm
    refine ⟨⟨gapLeft word j.castSucc, ?_⟩, ⟨gapRight word j.succ, ?_⟩⟩
    · rw [← target]
      exact .single (boundaryLess_gap valid trace opened j.castSucc)
    · rw [← source]
      exact .single (boundaryLess_gap valid trace opened j.succ)

theorem boundaryPredecessor
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} (away : s ≠ exterior) :
    ∃ t, BoundaryPrecedes valid trace opened t s := by
  by_cases station : IsStation word s
  · have atOpening := stationOnBoundary_exists.mpr ⟨_, opened⟩
    obtain ⟨v, mem, label⟩ := accepted_covers caps valid ((openStation_exists atOpening).mp station)
    change ((Prepared.all word exterior).get v).candidate.station = s at label
    exact label ▸ boundaryPredecessor_at_station valid trace opened mem (label.symm ▸ away)
  · exact (boundaryNeighbors_at_nonstation valid trace opened station).1

/-- If the directed boundary has no cycle, repeatedly taking a
predecessor reaches the opening. -/
theorem boundaryPrecedes_from_opening
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    (acyclic : Relation.Acyclic (BoundaryLess valid trace opened))
    {s : WordPoint word} (away : s ≠ exterior) : BoundaryPrecedes valid trace opened exterior s := by
  classical
  let _ : Fintype (BoundaryVertex (boundaryArrangement valid trace opened)) := Fintype.ofFinite _
  obtain ⟨rank, _, increasing⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_rank acyclic Finset.univ (by simp)
  have path_increases {a b} (path : Relation.TransGen (BoundaryLess valid trace opened) a b) : rank a < rank b := by
    induction path with
    | single edge => exact increasing _ _ edge
    | tail _ edge earlier => exact earlier.trans (increasing _ _ edge)
  let key (v : WordPoint word) := rank (wordBoundaryVertex valid trace opened v)
  have reaches (n : Nat) (v : WordPoint word) (hn : key v = n) :
      v = exterior ∨ BoundaryPrecedes valid trace opened exterior v := by
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases atOpening : v = exterior
      · exact Or.inl atOpening
      obtain ⟨u, path⟩ := boundaryPredecessor valid trace opened atOpening
      have smaller : key u < n := hn ▸ path_increases path
      rcases ih (key u) smaller u rfl with root | earlier
      · exact Or.inr (root ▸ path)
      · exact Or.inr (earlier.trans path)
  exact (reaches (key s) s rfl).resolve_left away

end MapFolding.GluingCandidate.AcceptedGap
