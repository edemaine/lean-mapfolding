import MapFolding.BoundaryPaths

/-! An active strip gives eastward travel along a finite wall, including
when its two contacts use the same marker gap. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {origin : Nat}

private abbrev CandidateIndex (word : List Junction) (exterior : WordPoint word) :=
  Fin (Prepared.all word exterior).length

private abbrev candidate (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).get

def wallVisit (v : CandidateIndex word exterior) (p : Fin 3) (rightward above : Bool) :
    Visit word exterior :=
  (v, if above = rightward then p else nextPort p)

private theorem coordinate_stop (v : CandidateIndex word exterior) (p : Fin 3) :
    coordinate word exterior (v, nextPort p) = (candidate word exterior v).cut.stop p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rfl

theorem wallVisit_coordinate {v : CandidateIndex word exterior} {p : Fin 3}
    {m : Mouth word.length} (read : let a := candidate word exterior v
      mouth word a.state.gluing (a.port p) = some m)
    (oriented : (candidate word exterior v).Oriented) (above : Bool) :
    coordinate word exterior (wallVisit v p m.rightward above) =
      (candidate word exterior v).contacts.wallFoot ((candidate word exterior v).port p) above := by
  obtain ⟨start, stop⟩ := (candidate word exterior v).oriented_mouth_bounds p oriented read
  cases above <;> cases dir : m.rightward <;>
    simp only [wallVisit, dir, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at start stop ⊢
  · exact start
  · exact (coordinate_stop v p).trans stop
  · exact (coordinate_stop v p).trans stop
  · exact start

private theorem wall_incidence (a : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word a.state.gluing (a.port p) = some m)
    (above : Bool) {g : Fin (word.length + 1)} (wall : m.wallGap above = some g) :
    if (a.port p).incidentWall above then
      a.candidate.station = (if m.rightward then gapLeft word g else gapRight word g)
    else (if above then a.candidate.gluing.bottomGap else a.candidate.gluing.topGap) = some g ∧
      a.contacts.wallFoot (a.port p) above = (if above then a.contacts.lower else a.contacts.upper) := by
  obtain ⟨⟨d, up, down⟩, incident⟩ := a.incidentGaps_some
  have hi := incident_gap_station incident true
  have lo := incident_gap_station incident false
  cases kind : a.port p <;> cases above <;>
    simp [mouth, incident, kind] at read <;> rw [← read] at wall ⊢ <;>
    simp only [Mouth.wallGap, Port.incidentWall, Bool.false_eq_true, ↓reduceIte] at wall ⊢
  · exact ⟨wall, rfl⟩
  · cases Option.some.inj wall
    exact hi
  · cases Option.some.inj wall
    exact lo
  · exact ⟨wall, rfl⟩
  · exact ⟨wall, rfl⟩
  · exact ⟨wall, rfl⟩

private theorem finite_wall_endpoint
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    {v : CandidateIndex word exterior} (mem : (Tree.node root child).Contains v) (p : Fin 3)
    {m : Mouth word.length} (read : let a := candidate word exterior v
      mouth word a.state.gluing (a.port p) = some m)
    (above : Bool) {g : Fin (word.length + 1)} (wall : m.wallGap above = some g) :
    (candidate word exterior v).candidate.station =
        (if m.rightward then gapLeft word g else gapRight word g) ∨
      FiniteContact trace (wallVisit v p m.rightward above) g above := by
  let a := candidate word exterior v
  have atWall := wall_incidence a p read above wall
  by_cases incident : (a.port p).incidentWall above = true
  · exact Or.inl (by simpa only [incident, ↓reduceIte] using atWall)
  · rw [ite_eq_right incident] at atWall
    have code := wallVisit_coordinate read (accepted_cut_orientation caps valid v mem) above
    exact Or.inr ⟨(trace.covers _).mpr mem, atWall.1, code.trans atWall.2⟩

private theorem trace_connection_order
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    {v u : CandidateIndex word exterior} {p q : Fin 3}
    (joined : (Tree.node root child).Edge v p u ∨ (Tree.node root child).Edge u q v)
    (connection : Connection (searchOracles word exterior caps) v p u q) :
    trace.refinedFoot (v, p) < trace.refinedFoot (u, nextPort q) := by
  have step : Step (searchOracles word exterior caps) (.node root child) (v, p) (u, nextPort q) :=
    joined.elim (fun h => .descend h connection) (fun h => .ascend h connection.symm)
  have mem := joined.elim (fun h => h.endpoints.1) (fun h => h.endpoints.2)
  have back : (separation (candidate word exterior)).portOf u v = some q := connection.back
  have stopPos : 0 < coordinate word exterior (u, nextPort q) := by
    rw [coordinate_stop]
    exact (separating_port_positive (candidate word exterior) back).2
  have notClosing : (u, nextPort q) ≠ (root, 0) := by
    intro eq
    rw [eq, root_coordinate caps valid] at stopPos
    simp at stopPos
  obtain ⟨i, eq⟩ := trace.segment_of_step valid mem step notClosing
  have first : (trace.segment i).1 ∈ trace.visits := List.getElem_mem _
  have last : (trace.segment i).2 ∈ trace.visits := List.getElem_mem _
  have departEq : (trace.segment i).1 = (v, p) := congrArg Prod.fst eq
  have arriveEq : (trace.segment i).2 = (u, nextPort q) := congrArg Prod.snd eq
  rw [← departEq, ← arriveEq]
  apply (trace.refinedFoot_lt_iff first last).mpr
  rw [show trace.footOrdinal (trace.segment i).1 = i.val from trace.distinct.idxOf_getElem _ _,
    show trace.footOrdinal (trace.segment i).2 = i.val + 1 from trace.distinct.idxOf_getElem _ _]
  omega

private theorem reach_between_wall_gaps
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {l r : Fin (word.length + 1)} (span : WallSpan word (some l) (some r)) (different : l ≠ r) :
    BoundaryReaches valid trace opened (gapRight word l) (gapLeft word r) := by
  have heading : goingRight word l.val = goingRight word r.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  cases dir : goingRight word l.val
  · have reverse : r.val < l.val := lt_of_le_of_ne
      (by simpa [dir] using span.2) (fun eq => different (Fin.ext eq.symm))
    have path := boundaryReaches_run valid trace opened span.1.symm
      (s := r.succ) (t := l.castSucc) (by simp) (by simp) (by exact reverse)
    simpa [gapRight, gapLeft, ← heading, dir] using path
  · have forward : l.val < r.val := lt_of_le_of_ne
      (by simpa [dir] using span.2) (fun eq => different (Fin.ext eq))
    have path := boundaryReaches_run valid trace opened span.1
      (s := l.succ) (t := r.castSucc) (by simp) (by simp) (by exact forward)
    simpa [gapRight, gapLeft, ← heading, dir] using path

private theorem strip_finite_wall_path
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {v u : CandidateIndex word exterior} {p q : Fin 3}
    (joined : (Tree.node root child).Edge v p u ∨ (Tree.node root child).Edge u q v)
    (connection : Connection (searchOracles word exterior caps) v p u q)
    (strip : PortStrip word (candidate word exterior v).state (candidate word exterior u).state
      ((candidate word exterior v).port p) ((candidate word exterior u).port q))
    (readV : mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some strip.left)
    (readU : mouth word (candidate word exterior u).state.gluing ((candidate word exterior u).port q) = some strip.right)
    (above : Bool) {l r : Fin (word.length + 1)}
    (wallV : strip.left.wallGap above = some l) (wallU : strip.right.wallGap above = some r) :
    BoundaryPrecedes valid trace opened (candidate word exterior v).candidate.station
      (candidate word exterior u).candidate.station := by
  let s := (candidate word exterior v).candidate.station
  let t := (candidate word exterior u).candidate.station
  change BoundaryPrecedes valid trace opened s t
  obtain ⟨dirV, dirU, _, _⟩ := readStrip_fields strip.read
  have atV := joined.elim (fun h => h.endpoints.1) (fun h => h.endpoints.2)
  have atU := joined.elim (fun h => h.endpoints.2) (fun h => h.endpoints.1)
  have locV := finite_wall_endpoint valid trace atV p readV above wallV
  have locU := finite_wall_endpoint valid trace atU q readU above wallU
  have leftEdge : BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened s)
      (wordBoundaryVertex valid trace opened (gapRight word l)) := by
    rcases locV with incident | contact
    · change s = _ at incident
      rw [dirV] at incident
      rw [incident]
      exact boundaryLess_gap valid trace opened l
    · exact (boundaryLess_contact valid trace opened atV above contact.gap).2
  have rightEdge : BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened (gapLeft word r))
      (wordBoundaryVertex valid trace opened t) := by
    rcases locU with incident | contact
    · change t = _ at incident
      rw [dirU] at incident
      rw [incident]
      exact boundaryLess_gap valid trace opened r
    · exact (boundaryLess_contact valid trace opened atU above contact.gap).1
  by_cases same : l = r
  · subst r
    rcases locV with incident | contactV
    · change s = _ at incident
      rw [dirV] at incident
      rw [incident]
      exact .single rightEdge
    rcases locU with incident | contactU
    · change t = _ at incident
      rw [dirU] at incident
      rw [incident]
      exact .single leftEdge
    · let a := wallVisit v p strip.left.rightward above
      let b := wallVisit u q strip.right.rightward above
      let x : Fin trace.boundarySize := ⟨trace.refinedFoot a, trace.refinedFoot_lt_boundarySize valid contactV.mem⟩
      let y : Fin trace.boundarySize := ⟨trace.refinedFoot b, trace.refinedFoot_lt_boundarySize valid contactU.mem⟩
      have cmp : if above then x < y else y < x := by
        change if above then trace.refinedFoot a < trace.refinedFoot b else trace.refinedFoot b < trace.refinedFoot a
        cases above
        · simpa only [a, b, wallVisit, dirV, dirU, Bool.false_eq_true, ↓reduceIte] using
            trace_connection_order valid trace joined.symm connection.symm
        · simpa only [a, b, wallVisit, dirV, dirU, Bool.true_eq_false, ↓reduceIte] using
            trace_connection_order valid trace joined connection
      have arc : BoundaryArc trace origin x y := .finite l above (.contact contactV) (.contact contactU) cmp
      exact .single (arc.on_wordVertices valid opened
        (identified_of_cutFoot valid opened contactV.mem) (identified_of_cutFoot valid opened contactU.mem))
  · have span : WallSpan word (some l) (some r) := by
      rw [← wallV, ← wallU]
      cases above
      · exact strip.wall_spans.1
      · exact strip.wall_spans.2
    exact (Relation.TransGen.head' leftEdge (reach_between_wall_gaps valid trace opened span same)).tail rightEdge

private theorem mouth_without_finite_walls (v : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (upper : m.upper = none) (lower : m.lower = none) :
    v.port p = .opposite ∧ v.candidate.gluing.topGap = none ∧ v.candidate.gluing.bottomGap = none := by
  obtain ⟨⟨_, _, _⟩, incident⟩ := v.incidentGaps_some
  cases port : v.port p <;> simp [mouth, port, incident] at read
  · rw [← read] at lower
    cases lower
  · rw [← read] at upper
    cases upper
  · rw [← read] at upper lower
    exact ⟨rfl, upper, lower⟩

/-- The station inequality of an active strip is realized by an
eastward path between its endpoints. -/
theorem boundaryPrecedes_strip
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    {v u : CandidateIndex word exterior} {p q : Fin 3}
    (joined : (Tree.node root child).Edge v p u ∨ (Tree.node root child).Edge u q v)
    (out : (separation (candidate word exterior)).portOf v u = some p)
    (back : (separation (candidate word exterior)).portOf u v = some q)
    (strip : PortStrip word (candidate word exterior v).state (candidate word exterior u).state
      ((candidate word exterior v).port p) ((candidate word exterior u).port q))
    (readV : mouth word (candidate word exterior v).state.gluing ((candidate word exterior v).port p) = some strip.left) :
    BoundaryPrecedes valid trace opened (candidate word exterior v).candidate.station
      (candidate word exterior u).candidate.station := by
  have connection : Connection (searchOracles word exterior caps) v p u q := by
    rcases joined with forward | backward
    · obtain ⟨r, conn⟩ := valid.edge_connection forward
      have atReturn : (separation (candidate word exterior)).portOf u v = some r := conn.back
      have eq := Option.some.inj (atReturn.symm.trans back)
      subst r
      exact conn
    · obtain ⟨r, conn⟩ := valid.edge_connection backward
      have atReturn : (separation (candidate word exterior)).portOf v u = some r := conn.back
      have eq := Option.some.inj (atReturn.symm.trans out)
      subst r
      exact conn.symm
  have readU : mouth word (candidate word exterior u).state.gluing ((candidate word exterior u).port q) = some strip.right := by
    rcases strip.mouths with forward | backward
    · exact forward.2.1
    · have eq := Option.some.inj (readV.symm.trans backward.1)
      obtain ⟨dirL, dirR, _, _⟩ := readStrip_fields strip.read
      rw [eq, dirR] at dirL
      contradiction
  obtain ⟨top, bottom⟩ := strip.wall_spans
  cases leftTop : strip.left.upper with
  | some l =>
    cases rightTop : strip.right.upper with
    | none => simp [WallSpan, leftTop, rightTop] at top
    | some r => exact strip_finite_wall_path valid trace opened joined connection strip readV readU false leftTop rightTop
  | none =>
    cases leftBottom : strip.left.lower with
    | some l =>
      cases rightBottom : strip.right.lower with
      | none => simp [WallSpan, leftBottom, rightBottom] at bottom
      | some r => exact strip_finite_wall_path valid trace opened joined connection strip readV readU true leftBottom rightBottom
    | none =>
      have rightTop : strip.right.upper = none := by cases h : strip.right.upper <;> simp_all [WallSpan]
      have rightBottom : strip.right.lower = none := by cases h : strip.right.lower <;> simp_all [WallSpan]
      obtain ⟨atP, vTop, vBottom⟩ := mouth_without_finite_walls (candidate word exterior v) p readV leftTop leftBottom
      obtain ⟨atQ, uTop, uBottom⟩ := mouth_without_finite_walls (candidate word exterior u) q readU rightTop rightBottom
      have vOther : (candidate word exterior v).candidate.station ≠ exterior := by
        intro opening
        have kind := separation_at_opening (candidate word exterior) opening out
        rw [atP] at kind
        contradiction
      have uOther : (candidate word exterior u).candidate.station ≠ exterior := by
        intro opening
        have kind := separation_at_opening (candidate word exterior) opening back
        rw [atQ] at kind
        contradiction
      have atV := joined.elim (fun h => h.endpoints.1) (fun h => h.endpoints.2)
      have atU := joined.elim (fun h => h.endpoints.2) (fun h => h.endpoints.1)
      have eq := accepted_unique_outer_extreme caps valid atV atU vOther uOther vTop vBottom uTop uBottom
      subst u
      rw [(separation (candidate word exterior)).noSelf] at out
      contradiction

set_option maxHeartbeats 800000 in
/-- All horizontal constraints except the global inequalities from the
opening follow explicit eastward paths. -/
theorem boundaryPrecedes_of_before
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) (trace : Trace caps root child)
    (opened : stationOnBoundary word exterior = some origin)
    (opening : ∀ {s}, IsStation word s → s ≠ exterior → BoundaryPrecedes valid trace opened exterior s)
    {a b : WordPoint word} (before : Horizontal.Before (Tree.node root child) a b) :
    BoundaryPrecedes valid trace opened a b := by
  cases before with
  | gap g => exact .single (boundaryLess_gap valid trace opened g)
  | opening station other => exact opening station other
  | contactLeft mem contact =>
    rcases contact with top | bottom
    · exact .single (boundaryLess_contact valid trace opened mem false top).1
    · exact .single (boundaryLess_contact valid trace opened mem true bottom).1
  | contactRight mem contact =>
    rcases contact with top | bottom
    · exact .single (boundaryLess_contact valid trace opened mem false top).2
    · exact .single (boundaryLess_contact valid trace opened mem true bottom).2
  | exteriorOrder atV atU sameFace rankV rankU order =>
    rcases sameFace with ⟨upperV, upperU⟩ | ⟨lowerV, lowerU⟩
    · exact .single (boundaryLess_exteriorOrder valid trace opened atV atU false upperV upperU rankV rankU order)
    · exact .single (boundaryLess_exteriorOrder valid trace opened atV atU true lowerV lowerU rankV rankU order)
  | @strip v u p q joined out back strip read =>
    exact boundaryPrecedes_strip valid trace opened (v := v) (u := u) (p := p) (q := q) joined out back strip read
  | @cap v mem p _ m _ g read _ top =>
    have walk := boundaryPrecedes_cap valid trace opened mem p read top
    cases dir : m.rightward <;> simpa [dir] using walk

end MapFolding.GluingCandidate.AcceptedGap
