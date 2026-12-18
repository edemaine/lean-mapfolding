import MapFolding.GapSweep

/-! The strips found by the sweep pair two facing ports, or terminate at
a cap. A port has at most one neighbouring port. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- Two station ports joined by a single strip in the ray diagram. -/
structure StripJoins (runs : List Run) (p q : Site) (a b : Port) : Prop where
  direction : q.portRightward b = !p.portRightward a
  top : q.portTop runs b = p.portTop runs a
  bottom : q.portBottom runs b = p.portBottom runs a
  range : if p.portRightward a then
    GapRange runs (p.portTop runs a) (p.portBottom runs a) p.x q.x
    else GapRange runs (p.portTop runs a) (p.portBottom runs a) q.x p.x

namespace StripJoins

variable {runs : List Run} {p q : Site} {a b : Port}

theorem symm (strip : StripJoins runs p q a b) : StripJoins runs q p b a := by
  refine ⟨by simp [strip.direction], strip.top.symm, strip.bottom.symm, ?_⟩
  rw [strip.top, strip.bottom, strip.direction]
  cases h : p.portRightward a <;> simpa [h] using strip.range

theorem distinct (strip : StripJoins runs p q a b) : p.x ≠ q.x := by
  by_cases right : p.portRightward a = true
  · have range := strip.range
    simp only [right, ↓reduceIte] at range
    exact Nat.ne_of_lt range.width
  · have range := strip.range
    simp only [right] at range
    exact Nat.ne_of_gt range.width

theorem check (valid : RayDiagram.check runs = true) (p q : {p // p ∈ indexedSites runs}) (a b : Port)
    (strip : StripJoins runs p.val.1 q.val.1 a b) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b = true := by
  cases dir : p.val.1.portRightward a
  · have qRight : q.val.1.portRightward b = true := by simpa [dir] using strip.direction
    rw [checkEncodedPorts_reverse valid q p b a qRight dir]
    have range := strip.symm.range
    simp only [qRight, ↓reduceIte] at range
    exact range.checkEncodedPorts valid q p b a qRight dir strip.top.symm strip.bottom.symm
  · have qLeft : q.val.1.portRightward b = false := by simpa [dir] using strip.direction
    have range := strip.range
    simp only [dir, ↓reduceIte] at range
    exact range.checkEncodedPorts valid p q a b dir qLeft strip.top strip.bottom

/-- When the separation oracle has identified the incident ports, the
full edge test accepts a traced strip on its prepared candidates. -/
theorem edge_of_separated {vertices : Nat} {runs : List Run} (valid : RayDiagram.check runs = true)
    {exterior : Fin ((word runs).length + 2)}
    (candidate : Fin vertices → Prepared (word runs) exterior) {i j : Fin vertices}
    (p q : {p // p ∈ indexedSites runs}) {k l : Fin 3}
    (pCandidate : (candidate i).candidate = encodeExteriorSite runs p)
    (qCandidate : (candidate j).candidate = encodeExteriorSite runs q)
    (pCovered : (candidate i).covered = p.val.1.cutCovered runs)
    (qCovered : (candidate j).covered = q.val.1.cutCovered runs)
    (out : (separation candidate).portOf i j = some k)
    (back : (separation candidate).portOf j i = some l)
    (strip : StripJoins runs p.val.1 q.val.1 ((candidate i).port k) ((candidate j).port l)) :
    edge candidate i j = true := by
  let a := (candidate i).port k
  let b := (candidate j).port l
  have pState : (candidate i).state = encodeSiteState runs p := by
    simp [Prepared.state, pCandidate, pCovered, encodeSiteState]
  have qState : (candidate j).state = encodeSiteState runs q := by
    simp [Prepared.state, qCandidate, qCovered, encodeSiteState]
  obtain ⟨pm, pCode, pEnc⟩ := encodeSite_mouth valid p a
  change mouth (word runs) (encodeSiteState runs p).gluing ((candidate i).port k) = some pm at pCode
  have checked := strip.check valid p q a b
  change checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q)
    ((candidate i).port k) ((candidate j).port l) = true at checked
  simp only [edge, out, back, pState, qState, pCandidate, qCandidate, pCode, checked, Bool.and_true]
  cases hp : (encodeExteriorSite runs p).rank? with
  | none => rfl
  | some u =>
    cases hq : (encodeExteriorSite runs q).rank? with
    | none => rfl
    | some v =>
      rw [encodeExteriorSite_rank] at hp hq
      have hu : stationRank runs p.val.1.x = u := by split at hp <;> simp_all
      have hv : stationRank runs q.val.1.x = v := by split at hq <;> simp_all
      cases h : p.val.1.portRightward a
      · have range := strip.range
        change (if p.val.1.portRightward a then _ else _) at range
        simp only [h, Bool.false_eq_true, ↓reduceIte] at range
        have ranks := stationRank_lt_of_lt q.property range.width
        simpa [pEnc.direction, h, ← hu, ← hv] using ranks
      · have range := strip.range
        change (if p.val.1.portRightward a then _ else _) at range
        simp only [h, ↓reduceIte] at range
        have ranks := stationRank_lt_of_lt p.property range.width
        simpa [pEnc.direction, h, ← hu, ← hv] using ranks

end StripJoins

private theorem Site.above_ne_lower (s : Site) (runs : List Run) : s.above runs ≠ some s.lowerIncident := by
  intro h
  have spec := s.above_spec runs
  rw [h] at spec
  have hi : s.high < s.low := by simpa using spec.2.1
  cases s <;> simp [Site.low, Site.high] at hi

theorem Site.port_eq_of_direction_top {runs : List Run} {s : Site} {a b : Port}
    (dir : s.portRightward a = s.portRightward b) (top : s.portTop runs a = s.portTop runs b) :
    a = b := by
  cases a <;> cases b <;> try rfl
  · exact (s.above_ne_lower runs top).elim
  · cases h : s.incidentRightward <;> simp [Site.portRightward, h] at dir
  · exact (s.above_ne_lower runs top.symm).elim
  · cases h : s.incidentRightward <;> simp [Site.portRightward, h] at dir
  · cases h : s.incidentRightward <;> simp [Site.portRightward, h] at dir
  · cases h : s.incidentRightward <;> simp [Site.portRightward, h] at dir

/-- A traced strip has at most one station port at its other end. -/
theorem StripJoins.unique {runs : List Run} (valid : RayDiagram.check runs = true)
    (p q r : {p // p ∈ indexedSites runs}) {a b c : Port}
    (first : StripJoins runs p.val.1 q.val.1 a b)
    (second : StripJoins runs p.val.1 r.val.1 a c) : q.val.1 = r.val.1 ∧ b = c := by
  have same := Site.tracePort_sameSite valid p q r a
    (.port b first.direction.symm first.top.symm first.bottom.symm)
    (.port c second.direction.symm second.top.symm second.bottom.symm) first.range second.range
  rw [← same] at second
  exact ⟨same, Site.port_eq_of_direction_top (first.direction.trans second.direction.symm)
    (first.top.trans second.top.symm)⟩

/-- A port whose two walls lead to the inside of a turn. -/
structure StripEndsAtCap (runs : List Run) (p : Site) (port : Port) (a b : Run) : Prop where
  direction : p.portRightward port = a.forward
  top : p.portTop runs port = some (Site.turn a b).upperIncident
  bottom : p.portBottom runs port = some (Site.turn a b).lowerIncident
  range : if a.forward then GapRange runs (p.portTop runs port) (p.portBottom runs port) p.x a.finish
    else GapRange runs (p.portTop runs port) (p.portBottom runs port) a.finish p.x

namespace StripEndsAtCap

theorem distinct {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) : p.x ≠ a.finish := by
  have range := cap.range
  cases direction : a.forward <;> simp [direction] at range
  · exact range.width.ne'
  · exact range.width.ne

private theorem turn_runs_ne {runs : List Run} (valid : RayDiagram.check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs) : a ≠ b := by
  have height := Site.turn_height_lt valid turn
  intro eq
  subst b
  simp [Site.upperIncident, Site.lowerIncident] at height

private theorem incoming_index_lt_outgoing {runs : List Run} (valid : RayDiagram.check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs) :
    runs.idxOf a < runs.idxOf b := by
  obtain ⟨pre, post, eq, _⟩ := indexedSites_shape turn
  have different := turn_runs_ne valid turn
  have nodup := (heights_nodup_of_check valid).of_map
  rw [eq] at nodup ⊢
  have disjoint := (List.nodup_append.mp nodup).2.2
  have aAbsent : a ∉ pre := fun h => disjoint a h a (by simp) rfl
  have bAbsent : b ∉ pre := fun h => disjoint b h b (by simp) rfl
  rw [List.idxOf_append_of_notMem aAbsent, List.idxOf_append_of_notMem bAbsent]
  rw [List.idxOf_cons_self, List.idxOf_cons_ne _ different, List.idxOf_cons_self]
  omega

private theorem turn_eq_of_walls {runs : List Run} (valid : RayDiagram.check runs = true)
    {a b c d : Run} {i j : Nat}
    (left : (.turn a b, i) ∈ indexedSites runs) (right : (.turn c d, j) ∈ indexedSites runs)
    (upper : (Site.turn a b).upperIncident = (Site.turn c d).upperIncident)
    (lower : (Site.turn a b).lowerIncident = (Site.turn c d).lowerIncident) :
    a = c ∧ b = d := by
  have ab := incoming_index_lt_outgoing valid left
  have cd := incoming_index_lt_outgoing valid right
  by_cases ha : b.height < a.height <;> by_cases hc : d.height < c.height <;>
    simp [Site.upperIncident, Site.lowerIncident, ha, hc] at upper lower
  · exact ⟨upper, lower⟩
  · rw [upper, lower] at ab
    exact (ab.asymm cd).elim
  · rw [upper, lower] at ab
    exact (ab.asymm cd).elim
  · exact ⟨lower, upper⟩

/-- Starting inside a turn and following its gap reaches a station port.
Two caps cannot face each other because their two runs would have to
be consecutive in the centerline at both ends. -/
theorem exists_at_turn {runs : List Run} (valid : RayDiagram.check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs) :
    ∃ p : {p // p ∈ indexedSites runs}, ∃ port, StripEndsAtCap runs p.val.1 port a b := by
  let s := Site.turn a b
  have active : ActiveGap (activeOn runs s.x s.incidentRightward)
      (some s.upperIncident) (some s.lowerIncident) := Site.turn_activeGap valid turn
  obtain ⟨p, endpoint, range⟩ := GapRange.trace valid active (Or.inl (by simp))
  obtain ⟨⟨t, k⟩, tm⟩ := p
  dsimp only at endpoint range
  cases endpoint with
  | port port dir top bottom =>
    have facing : t.portRightward port = a.forward := by
      simpa [s, Site.incidentRightward] using dir.symm
    have geometry : if a.forward then GapRange runs (t.portTop runs port) (t.portBottom runs port) t.x a.finish
        else GapRange runs (t.portTop runs port) (t.portBottom runs port) a.finish t.x := by
      rw [← top, ← bottom]
      cases h : a.forward <;> simpa [s, Site.x, Site.incidentRightward, h] using range
    exact ⟨⟨⟨t, k⟩, tm⟩, port, ⟨facing, top.symm, bottom.symm, geometry⟩⟩
  | @cap c d _ top bottom =>
    obtain ⟨rfl, rfl⟩ := turn_eq_of_walls valid turn tm (Option.some.inj top) (Option.some.inj bottom)
    cases h : a.forward <;> simp [s, Site.x, Site.incidentRightward, h] at range <;> exact (range.width.ne rfl).elim

private theorem port_end {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) :
    p.GapEnd runs (!(Site.turn a b).incidentRightward)
      (some (Site.turn a b).upperIncident) (some (Site.turn a b).lowerIncident) :=
  .port port (by simp [Site.incidentRightward, cap.direction]) cap.top.symm cap.bottom.symm

private theorem range_from_turn {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) :
    let s := Site.turn a b
    let top := some s.upperIncident
    let bottom := some s.lowerIncident
    if s.incidentRightward then GapRange runs top bottom s.x p.x else GapRange runs top bottom p.x s.x := by
  have range := cap.range
  rw [cap.top, cap.bottom] at range
  cases h : a.forward <;> simpa [Site.incidentRightward, Site.x, h] using range

private theorem turn_end {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) :
    (Site.turn a b).GapEnd runs (!p.portRightward port) (p.portTop runs port) (p.portBottom runs port) :=
  .cap (by simp [Site.incidentRightward, cap.direction]) cap.top cap.bottom

private theorem range_from_port {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) :
    if p.portRightward port then GapRange runs (p.portTop runs port) (p.portBottom runs port) p.x (Site.turn a b).x
    else GapRange runs (p.portTop runs port) (p.portBottom runs port) (Site.turn a b).x p.x := by
  rw [cap.direction]
  exact cap.range

/-- A turn connector cannot cap two distinct station ports. -/
theorem unique_at_turn {runs : List Run} (valid : RayDiagram.check runs = true)
    (p q : {p // p ∈ indexedSites runs}) {u v : Port} {a b : Run}
    (first : StripEndsAtCap runs p.val.1 u a b) (second : StripEndsAtCap runs q.val.1 v a b) :
    p = q ∧ u = v := by
  have same := GapRange.trace_same_site valid p q first.port_end second.port_end
    first.range_from_turn second.range_from_turn
  have eq : p = q := indexedSite_x_injective valid (congrArg Site.x same)
  subst q
  exact ⟨rfl, Site.port_eq_of_direction_top (first.direction.trans second.direction.symm)
    (first.top.trans second.top.symm)⟩

/-- A finite cap seen from a port has a unique turn connector. -/
theorem unique_turn {runs : List Run} (valid : RayDiagram.check runs = true)
    (p : {p // p ∈ indexedSites runs}) {u : Port} {a b c d : Run} {i j : Nat}
    (left : (.turn a b, i) ∈ indexedSites runs) (right : (.turn c d, j) ∈ indexedSites runs)
    (first : StripEndsAtCap runs p.val.1 u a b) (second : StripEndsAtCap runs p.val.1 u c d) :
    (Site.turn a b, i) = (Site.turn c d, j) := by
  let q : {q // q ∈ indexedSites runs} := ⟨_, left⟩
  let r : {r // r ∈ indexedSites runs} := ⟨_, right⟩
  have same := Site.tracePort_sameSite valid p q r u first.turn_end second.turn_end
    first.range_from_port second.range_from_port
  exact congrArg Subtype.val (indexedSite_x_injective valid (congrArg Site.x same) : q = r)

/-- A port traced to a finite cap cannot also join a station port. -/
theorem not_strip {runs : List Run} (valid : RayDiagram.check runs = true)
    (p q : {p // p ∈ indexedSites runs}) {u v : Port} {a b : Run} {i : Nat}
    (turn : (.turn a b, i) ∈ indexedSites runs) (cap : StripEndsAtCap runs p.val.1 u a b) :
    ¬ StripJoins runs p.val.1 q.val.1 u v := by
  intro strip
  let t : {t // t ∈ indexedSites runs} := ⟨_, turn⟩
  have tEnd := cap.turn_end
  have qEnd : q.val.1.GapEnd runs (!p.val.1.portRightward u)
      (p.val.1.portTop runs u) (p.val.1.portBottom runs u) :=
    .port v strip.direction.symm strip.top.symm strip.bottom.symm
  have same := Site.tracePort_sameSite valid p t q u tEnd qEnd cap.range_from_port strip.range
  change Site.turn a b = q.val.1 at same
  have h := Site.turn_height_lt valid turn
  have top := strip.top.trans cap.top
  have bottom := strip.bottom.trans cap.bottom
  rw [← same] at top bottom
  cases v with
  | upper =>
    exact h.ne (congrArg Run.height (Option.some.inj bottom).symm)
  | lower =>
    exact h.ne (congrArg Run.height (Option.some.inj top))
  | opposite =>
    have direction := strip.direction
    rw [← same, cap.direction] at direction
    cases d : a.forward <;> simp [Site.portRightward, Site.incidentRightward, d] at direction

end StripEndsAtCap

/-- The sweep classifies a station port by what is at the far end of
its strip, including the port facing outwards at an extreme station. -/
theorem Site.tracePort_cases {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) :
    (∃ a b i, (.turn a b, i) ∈ indexedSites runs ∧ StripEndsAtCap runs p.val.1 port a b) ∨
      (∃ q : {p // p ∈ indexedSites runs}, ∃ other, StripJoins runs p.val.1 q.val.1 port other) ∨
      (p.val.1.portTop runs port = none ∧ p.val.1.portBottom runs port = none) := by
  by_cases bounded : p.val.1.portTop runs port ≠ none ∨ p.val.1.portBottom runs port ≠ none
  · obtain ⟨⟨⟨s, i⟩, sm⟩, endpoint, range⟩ := Site.tracePort valid p port bounded
    dsimp only at endpoint range
    cases endpoint with
    | port other dir top bottom =>
      exact Or.inr (Or.inl ⟨⟨⟨s, i⟩, sm⟩, other, dir.symm, top.symm, bottom.symm, range⟩)
    | @cap a b dir top bottom =>
      have direction : p.val.1.portRightward port = a.forward := by
        simpa [Site.incidentRightward] using congrArg Bool.not dir
      rw [direction] at range
      exact Or.inl ⟨a, b, i, sm, direction, top, bottom, range⟩
  · simpa only [not_or, not_ne_iff] using Or.inr (Or.inr bounded)

theorem StripEndsAtCap.geometry {runs : List Run} {p : Site} {port : Port} {a b : Run}
    (cap : StripEndsAtCap runs p port a b) :
    let top := (Site.turn a b).upperIncident
    let bottom := (Site.turn a b).lowerIncident
    if a.forward then GapRange runs (some top) (some bottom) p.x a.finish
      else GapRange runs (some top) (some bottom) a.finish p.x := by
  have range := cap.range
  rwa [cap.top, cap.bottom] at range

/-- Every port of a valid ray diagram has either a verified cap or
a strip to another station port. -/
theorem Site.cap_or_strip {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (a : Port) (exterior : Fin ((word runs).length + 2)) :
    checkCap (word runs) exterior (encodeSiteState runs p) a = true ∨
      ∃ q : {p // p ∈ indexedSites runs}, ∃ b, StripJoins runs p.val.1 q.val.1 a b := by
  rcases Site.tracePort_cases valid p a with ⟨r, t, i, turn, cap⟩ | strip | ⟨top, bottom⟩
  · have accepted := GapRange.checkEncodedCap valid p a turn cap.direction cap.top cap.bottom cap.geometry
    exact Or.inl (by simp [checkCap, accepted])
  · exact Or.inr strip
  · exact Or.inl (Site.checkPort_unbounded valid p a exterior top bottom)

/-- The lower slit at the designated leftmost station leads to a port
that passes the opening cap test. Both ends can omit this strip from the
gluing tree. -/
theorem Site.opening_strip {runs : List Run} (valid : check runs = true)
    (root : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) :
    ∃ q : {p // p ∈ indexedSites runs}, ∃ b,
      StripJoins runs root.val.1 q.val.1 .lower b ∧
      checkCap (word runs) (encodeSite runs root).station (encodeSiteState runs root) .lower = true ∧
      checkCap (word runs) (encodeSite runs root).station (encodeSiteState runs q) b = true := by
  have rootMem : root.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem root.property
  have minimum := (stationRank_zero_iff runs _).mp leftmost
  have unbounded := (Site.unbounded_iff_extreme rootMem valid).mpr (Or.inl minimum)
  have lower : root.val.1.portBottom runs .lower = none := unbounded.2
  have upper : root.val.1.portTop runs .lower = some root.val.1.lowerIncident := rfl
  obtain ⟨u, l, incident, _, _⟩ := encodeSite_incidentGaps valid root
  have faces := stationFacesRight_of_leftmost valid root leftmost
  have right : root.val.1.portRightward .lower = true := by
    simpa [stationFacesRight, incident, Site.portRightward] using faces
  have rootCap := checkCap_of_extreme valid root (encodeSite runs root).station .lower
    (Or.inl minimum) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨⟨⟨s, i⟩, sm⟩, endpoint, range⟩ := Site.tracePort valid root .lower
    (Or.inl (by simp [upper]))
  dsimp only at endpoint range
  cases endpoint with
  | port b direction top bottom =>
    let q : {p // p ∈ indexedSites runs} := ⟨⟨s, i⟩, sm⟩
    have face : GapRange runs (some root.val.1.lowerIncident) none root.val.1.x q.val.1.x := by
      simpa only [upper, lower, right, ↓reduceIte] using range
    have qLeft : q.val.1.portRightward b = false := by simpa [right] using direction.symm
    have qTop : q.val.1.portTop runs b = some root.val.1.lowerIncident := top.symm.trans upper
    have qBottom : q.val.1.portBottom runs b = none := bottom.symm.trans lower
    exact ⟨q, b, ⟨direction.symm, top.symm, bottom.symm, range⟩, rootCap,
      face.exposed.checkCapAtOpening valid root q b leftmost face.width qLeft qTop qBottom⟩
  | cap _ _ bottom => simp [lower] at bottom

end MapFolding.RayDiagram
