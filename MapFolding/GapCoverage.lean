import MapFolding.StationSweep
import MapFolding.AcceptedBoundary

/-! The two junctions between the doubled centerline and the two exterior
faces of the opened boundary detect omissions at the opening and the
opposite exterior extreme. -/

namespace MapFolding.GluingCandidate

open HiddenTree

variable {word : List Junction} {exterior : WordPoint word}

/-- End of the doubled-centerline portion of the opened boundary. -/
def centerlineEnd (word : List Junction) : Nat := 4 * (word.length + 1)

/-- Last possible coordinate of a foot on the lower exterior face. -/
def exteriorMiddle (word : List Junction) : Nat := centerlineEnd word + (word.length + 2)

theorem Prepared.incidentGaps_some (v : Prepared word exterior) :
    ∃ data, incidentGaps word v.state.gluing.station = some data := by
  have station := (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).2
  let s := v.candidate.station
  change IsStation word s at station
  change ∃ data, incidentGaps word s = some data
  by_cases start : s.val = 0
  · simp [incidentGaps, start]
  by_cases finish : s.val = word.length + 1
  · simp [incidentGaps, finish]
  have nonzero : s ≠ 0 := fun eq => start (congrArg Fin.val eq)
  rcases station with h | h | h | h
  · exact (nonzero h).elim
  · exact (finish h).elim
  · simp [incidentGaps, start, finish, h]
  · simp [incidentGaps, start, finish, h]

private theorem Prepared.missing_wallFoot (v : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (above : Bool) (missing : m.wallGap above = none) :
    v.contacts.wallFoot (v.port p) above = if above then v.contacts.lower else v.contacts.upper := by
  obtain ⟨⟨side, up, down⟩, incident⟩ := v.incidentGaps_some
  cases port : v.port p <;> cases above <;>
    simp [mouth, incident, port] at read <;> subst m <;>
    simp [Mouth.wallGap] at missing <;> simp [OpenCut.wallFoot, OpenCut.portFeet]

theorem Prepared.wallFoot_bands (v : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (above : Bool) (positive : 0 < v.contacts.wallFoot (v.port p) above) :
    (v.contacts.wallFoot (v.port p) above ≤ centerlineEnd word ↔ (m.wallGap above).isSome = true) ∧
    (v.contacts.wallFoot (v.port p) above ≤ exteriorMiddle word ↔
      (m.wallGap above).isSome = true ∨ above = true) := by
  obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp
    (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).1
  cases gap : m.wallGap above with
  | some g =>
    have bound := v.finite_foot_le_period p opened read above gap
    simp [centerlineEnd, exteriorMiddle, bound, show v.contacts.wallFoot (v.port p) above ≤
      4 * (word.length + 1) + (word.length + 2) by omega]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_or, iff_false]
    by_cases root : v.candidate.station = exterior
    · have feet := v.missing_wallFoot p read above gap
      have code : (if above then v.contacts.lower else v.contacts.upper) =
          (if above then 0 else 4 * (word.length + 1) + 2 * (word.length + 2)) := by
        rw [ExteriorCandidate.openContacts_at_opening v.contacts_eq root]
      rw [code] at feet
      cases above <;> simp [centerlineEnd, exteriorMiddle] at feet ⊢ <;> omega
    · obtain ⟨rank, _, bound, foot⟩ := v.exterior_foot_coordinate p opened root read above gap
      cases above <;> simp [centerlineEnd, exteriorMiddle] at foot ⊢ <;> omega

theorem Prepared.mouth_direction (v : Prepared word exterior) (p : Fin 3)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m) :
    m.rightward = if v.port p = .opposite then !stationFacesRight word v.candidate.station
      else stationFacesRight word v.candidate.station := by
  obtain ⟨⟨dir, up, down⟩, incident⟩ := v.incidentGaps_some
  have faces : stationFacesRight word v.candidate.station = dir := by
    change stationFacesRight word v.state.gluing.station = dir
    simp [stationFacesRight, incident]
  cases port : v.port p <;> simp [mouth, incident, port] at read <;> simp [← read, faces]

theorem Prepared.oriented_mouth_bounds (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) {m : Mouth word.length}
    (read : mouth word v.state.gluing (v.port p) = some m) :
    v.cut.start p = v.contacts.wallFoot (v.port p) m.rightward ∧
      v.cut.stop p = v.contacts.wallFoot (v.port p) (!m.rightward) := by
  have first := (v.oriented_iff_mouth p read).mp orientation
  have ne := v.cut.start_ne_stop p
  rcases v.port_feet p with ⟨a, b⟩ | ⟨a, b⟩ <;> cases dir : m.rightward <;>
    simp_all [OpenCut.wallFoot]

/-- Traversing a checked connection stays within one of the three parts
of the opened boundary. In particular, neither exterior seam lies in a
wall interval of a checked connection. -/
theorem accepted_connection_stays_in_band (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : Tree (Prepared.all word exterior).length 3}
    (valid : ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (vMem : t.Contains v) (uMem : t.Contains u)
    (connection : Connection (searchOracles word exterior capOK) v p u q) :
    let a := ((Prepared.all word exterior).get v).cut.start p
    let b := ((Prepared.all word exterior).get u).cut.stop q
    (a ≤ centerlineEnd word ↔ b ≤ centerlineEnd word) ∧
    (a ≤ exteriorMiddle word ↔ b ≤ exteriorMiddle word) := by
  let cs := (Prepared.all word exterior).get
  have out : (separation cs).portOf v u = some p := connection.out
  have back : (separation cs).portOf u v = some q := connection.back
  obtain ⟨strip⟩ := connection_portStrip capOK connection
  have vOrient := accepted_cut_orientation capOK valid v vMem
  have uOrient := accepted_cut_orientation capOK valid u uMem
  have vPos := (separating_port_positive cs out).1
  have uPos := (separating_port_positive cs back).2
  obtain ⟨dl, dr, _, _⟩ := readStrip_fields strip.read
  obtain ⟨up, down⟩ := strip.wall_spans
  have finite_agrees {a b : Option (Fin (word.length + 1))} (span : WallSpan word a b) :
      a.isSome = b.isSome := by cases a <;> cases b <;> simp_all [WallSpan]
  have top := finite_agrees up
  have bottom := finite_agrees down
  rcases strip.mouths with left | right
  · have first := ((cs v).oriented_mouth_bounds p vOrient left.1).1
    have last := ((cs u).oriented_mouth_bounds q uOrient left.2.1).2
    rw [dl] at first
    rw [dr] at last
    rw [first] at vPos
    rw [last] at uPos
    have a := (cs v).wallFoot_bands p left.1 true vPos
    have b := (cs u).wallFoot_bands q left.2.1 true uPos
    change (_ ≤ _ ↔ _ ≤ _) ∧ (_ ≤ _ ↔ _ ≤ _)
    rw [first, last]
    simpa [Mouth.wallGap, bottom, b.1, b.2] using a
  · have first := ((cs v).oriented_mouth_bounds p vOrient right.1).1
    have last := ((cs u).oriented_mouth_bounds q uOrient right.2.1).2
    rw [dr] at first
    rw [dl] at last
    rw [first] at vPos
    rw [last] at uPos
    have a := (cs v).wallFoot_bands p right.1 false vPos
    have b := (cs u).wallFoot_bands q right.2.1 false uPos
    change (_ ≤ _ ↔ _ ≤ _) ∧ (_ ≤ _ ↔ _ ≤ _)
    rw [first, last]
    refine ⟨a.1.trans ?_, a.2.trans ?_⟩
    · simpa [Mouth.wallGap, top] using b.1.symm
    · simpa [Mouth.wallGap, top] using b.2.symm


/-- The lower opening check provides the ordinary strip read from the
opening's lower incident run to the accepting port. -/
theorem opening_strip_read {v : CandidateState word.length} {p : Port}
    {tip : Mouth word.length} (read : mouth word v.gluing p = some tip)
    (checked : checkOpeningStrip word exterior v p = true) :
    ∃ (up down : Fin (word.length + 1)) (rays : Option (List RayMatching.Ray) × Option (List RayMatching.Ray)),
      incidentGaps word exterior = some (true, up, down) ∧
      readStrip word ⟨true, some down, none, 0⟩ tip = some rays := by
  cases incident : incidentGaps word exterior with
  | none => simp [checkOpeningStrip, incident] at checked
  | some data =>
    obtain ⟨side, up, down⟩ := data
    cases side
    case false => simp [checkOpeningStrip, incident] at checked
    case true =>
      let slit : Mouth word.length := ⟨true, some down, none, 0⟩
      have facing : checkFacingWithCoverage word slit tip none (endpointState v p) = true := by
        simp only [checkOpeningStrip, incident, read, Bool.and_eq_true] at checked
        exact checked.2
      cases fr : readStrip word slit tip with
      | none => simp [checkFacingWithCoverage, fr] at facing
      | some rays => exact ⟨up, down, rays, rfl, fr⟩

theorem opening_tip_fields {v : CandidateState word.length} {p : Port}
    {tip : Mouth word.length} (read : mouth word v.gluing p = some tip)
    (checked : checkOpeningStrip word exterior v p = true) :
    tip.rightward = false ∧ tip.lower = none ∧ ∃ g, tip.upper = some g := by
  obtain ⟨_, down, ⟨top, bottom⟩, _, span⟩ := opening_strip_read read checked
  have ⟨upperSpan, lowerSpan⟩ := readStrip_wall_spans span
  refine ⟨(readStrip_fields span).2.1, ?_, ?_⟩
  · cases actual : tip.lower <;> simp [WallSpan, actual] at lowerSpan ⊢
  · cases actual : tip.upper with
    | none => simp [WallSpan, actual] at upperSpan
    | some g => exact ⟨g, rfl⟩

theorem Prepared.opening_tip_bounds (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) (checked : checkOpeningStrip word exterior v.state (v.port p) = true) :
    v.candidate.station ≠ exterior ∧ v.cut.start p ≤ centerlineEnd word ∧
      centerlineEnd word < v.cut.stop p ∧ v.cut.stop p ≤ exteriorMiddle word := by
  obtain ⟨data, incident⟩ := v.incidentGaps_some
  have someMouth : ∃ m, mouth word v.state.gluing (v.port p) = some m := by
    obtain ⟨dir, up, down⟩ := data
    cases v.port p <;> simp [mouth, incident]
  obtain ⟨m, read⟩ := someMouth
  obtain ⟨dir, lower, top, upper⟩ := opening_tip_fields read checked
  obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp
    (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).1
  have other : v.candidate.station ≠ exterior := by
    intro root
    obtain ⟨noTop, noBot⟩ := ExteriorCandidate.openContacts_opening_no_finite v.contacts_eq opened root
    have incidentRoot : incidentGaps word exterior = some data := by
      rwa [show v.state.gluing.station = exterior from root] at incident
    have trueSide : data.1 = true := by
      obtain ⟨side, incTop, incBot⟩ := data
      cases side
      · simp [checkOpeningStrip, incidentRoot] at checked
      · rfl
    obtain ⟨side, incTop, incBot⟩ := data
    have hg : side = true := trueSide
    subst side
    cases p' : v.port p <;> simp only [p', mouth, incident] at read <;>
      cases read <;> simp_all
    change v.candidate.gluing.topGap = some top at upper
    rw [noTop] at upper
    contradiction
  obtain ⟨start, stop⟩ := v.oriented_mouth_bounds p orientation read
  rw [dir] at start stop
  have finite : m.wallGap false = some top := upper
  have infinite : m.wallGap true = none := lower
  have left := v.finite_foot_le_period p opened read false finite
  obtain ⟨rank, _, bound, foot⟩ := v.exterior_foot_coordinate p opened other read true infinite
  change v.contacts.wallFoot (v.port p) true = 4 * (word.length + 1) + 1 + rank at foot
  rw [start, stop]
  change v.candidate.station ≠ exterior ∧ v.contacts.wallFoot (v.port p) false ≤ _ ∧
    _ < v.contacts.wallFoot (v.port p) true ∧ v.contacts.wallFoot (v.port p) true ≤ _
  exact ⟨other, left, by unfold centerlineEnd; omega, by unfold exteriorMiddle centerlineEnd; omega⟩

private theorem Prepared.finite_cap_end (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) (checked : checkFiniteCap word v.state (v.port p) = true) :
    v.cut.stop p ≤ centerlineEnd word := by
  cases read : mouth word v.state.gluing (v.port p) with
  | none => simp [checkFiniteCap, read] at checked
  | some m =>
    cases cap : finiteCap word m with
    | none => simp [checkFiniteCap, read, cap] at checked
    | some terminal =>
      obtain ⟨up, down, hm, hn, _⟩ := finiteCap_target cap
      obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp
        (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).1
      rw [(v.oriented_mouth_bounds p orientation read).2]
      cases dir : m.rightward
      · exact v.finite_foot_le_period p opened read true hn
      · exact v.finite_foot_le_period p opened read false hm

theorem Prepared.oriented_opening_facesRight (v : Prepared word exterior)
    (orientation : v.Oriented) (root : v.candidate.station = exterior) :
    stationFacesRight word v.candidate.station = true := by
  have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq root
  cases h : stationFacesRight word v.candidate.station
  · have order : ¬ v.contacts.rightwardOrder := by simpa [Prepared.Oriented, h] using orientation
    exact (order (by rw [coords]; unfold OpenCut.rightwardOrder; simp; omega)).elim
  · rfl

theorem Prepared.exterior_cap_at_opening_end (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) (root : v.candidate.station = exterior)
    (kind : v.port p = .opposite ∨ v.port p = .lower) :
    v.cut.stop p ≤ 1 := by
  have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq root
  have right := v.oriented_opening_facesRight orientation root
  have stop := (v.port_directed p _ orientation).2
  rcases kind with opposite | lower
  · rw [opposite, right, coords] at stop
    change v.cut.stop p = 0 at stop
    rw [stop]
    exact Nat.zero_le _
  · rw [lower, right, coords] at stop
    change v.cut.stop p = 1 at stop
    rw [stop]

theorem Prepared.nonopening_exterior_cap_start (v : Prepared word exterior) (p : Fin 3)
    (other : v.candidate.station ≠ exterior) (opposite : v.port p = .opposite)
    (top : v.candidate.gluing.topGap = none) (bottom : v.candidate.gluing.bottomGap = none) :
    centerlineEnd word < v.cut.start p := by
  obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp
    (openStation_isStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).1
  have upper := (ExteriorCandidate.openContacts_upper_last v.contacts_eq opened other top).1
  have lower := ExteriorCandidate.openContacts_lowerExterior v.contacts_eq opened other bottom
  rcases v.port_feet p with ⟨start, _⟩ | ⟨start, _⟩ <;>
    rw [opposite, OpenCut.portFeet] at start <;> rw [start]
  · exact upper
  · exact lower

/-- The inactive-port check accepts a finite cap, an exterior cap, or
the strip that ends at the lower opening. -/
theorem Prepared.checked_cap_cases (v : Prepared word exterior) (p : Fin 3)
    (checked : checkCap word exterior v.state (v.port p) = true) :
    checkFiniteCap word v.state (v.port p) = true ∨
      (v.candidate.gluing.topGap = none ∧ v.candidate.gluing.bottomGap = none ∧
        (v.port p = .opposite ∨ v.port p = .lower ∧ v.candidate.station = exterior)) ∨
      checkOpeningStrip word exterior v.state (v.port p) = true := by
  simpa [checkCap, Prepared.state, or_assoc, and_assoc,
    show v.candidate.gluing.station = v.candidate.station from rfl] using checked

private theorem Prepared.cap_crossings (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) (checked : checkCap word exterior v.state (v.port p) = true) :
    (v.cut.start p ≤ centerlineEnd word → centerlineEnd word < v.cut.stop p →
      checkOpeningStrip word exterior v.state (v.port p) = true) ∧
    (v.cut.start p ≤ exteriorMiddle word → exteriorMiddle word < v.cut.stop p →
      v.candidate.station ≠ exterior ∧ v.port p = .opposite ∧
        v.candidate.gluing.topGap = none ∧ v.candidate.gluing.bottomGap = none) := by
  have middle : centerlineEnd word ≤ exteriorMiddle word := Nat.le_add_right _ _
  have alternatives := v.checked_cap_cases p checked
  rcases alternatives with finite | ⟨top, bottom, kind⟩ | opening
  · have bound := v.finite_cap_end p orientation finite
    exact ⟨fun _ travel => (not_lt_of_ge bound travel).elim,
      fun _ travel => (not_lt_of_ge (bound.trans middle) travel).elim⟩
  · by_cases root : v.candidate.station = exterior
    · have stop := v.exterior_cap_at_opening_end p orientation root (kind.imp_right And.left)
      have stopBound : v.cut.stop p ≤ centerlineEnd word := by unfold centerlineEnd; omega
      exact ⟨fun _ travel => (not_lt_of_ge stopBound travel).elim,
        fun _ travel => (not_lt_of_ge (stopBound.trans middle) travel).elim⟩
    · have opp : v.port p = .opposite := kind.resolve_right (fun h => root h.2)
      have start := v.nonopening_exterior_cap_start p root opp top bottom
      exact ⟨fun h _ => (not_lt_of_ge h start).elim, fun _ _ => ⟨root, opp, top, bottom⟩⟩
  · have bounds := v.opening_tip_bounds p orientation opening
    exact ⟨fun _ _ => opening, fun _ travel => (not_lt_of_ge bounds.2.2.2 travel).elim⟩


namespace AcceptedBoundary

open HiddenTree.Boundary

private abbrev Candidates (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).length

variable {capOK : Prepared word exterior → Fin 3 → Bool}
variable {root : Fin (Candidates word exterior)}
variable {child : Fin 3 → Option (Tree (Candidates word exterior) 3)}

private theorem coordinate_arrival (v : Fin (Candidates word exterior)) (p : Fin 3) :
    coordinate word exterior (v, nextPort p) = ((Prepared.all word exterior).get v).cut.stop p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rfl

/-- Every listed boundary interval follows one checked transition. -/
theorem Trace.segment_step (trace : Trace capOK root child) (i : Fin trace.beforeLast.length) :
    Step (searchOracles word exterior capOK) (.node root child) (trace.segment i).1 (trace.segment i).2 := by
  have bound : i.val + 1 < trace.visits.length := by
    have hi := i.isLt
    simp only [Trace.visits, List.length_append, List.length_singleton]
    omega
  exact (List.isChain_iff_getElem.mp trace.path.isChain.1) _ bound

private theorem Trace.segment_of_departure (trace : Trace capOK root child) {a : Visit word exterior}
    (mem : a ∈ trace.beforeLast) :
    ∃ i : Fin trace.beforeLast.length, (trace.segment i).1 = a := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨i, hi⟩, by simpa only [Trace.segment, Trace.visits, List.getElem_append_left hi] using eq⟩

private theorem same_step_arrival
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {v : Fin (Candidates word exterior)} {p : Fin 3} {a b : Visit word exterior}
    (first : Step (searchOracles word exterior capOK) (.node root child) (v, p) a)
    (second : Step (searchOracles word exterior capOK) (.node root child) (v, p) b) : a = b := by
  let o := searchOracles word exterior capOK
  have classify {x : Visit word exterior} (step : Step o (.node root child) (v, p) x) :
      (o.active v p = false ∧ x = (v, nextPort p)) ∨
      ∃ u q, ((Tree.node root child).Edge v p u ∨ (Tree.node root child).Edge u q v) ∧
        Connection o v p u q ∧ x = (u, nextPort q) := by
    cases step with
    | cap _ off => exact Or.inl ⟨off, rfl⟩
    | descend edge conn => exact Or.inr ⟨_, _, Or.inl edge, conn, rfl⟩
    | ascend edge conn => exact Or.inr ⟨_, _, Or.inr edge, conn.symm, rfl⟩
  rcases classify first with ⟨off, rfl⟩ | ⟨u, q, joined, conn, rfl⟩
  · rcases classify second with ⟨_, rfl⟩ | ⟨_, _, _, on, _⟩
    · rfl
    · have active := on.active
      simp [off] at active
  · rcases classify second with ⟨off, _⟩ | ⟨w, k, another, checked, rfl⟩
    · have active := conn.active
      simp [off] at active
    have mem := joined.elim (fun edge => edge.endpoints.1) (fun edge => edge.endpoints.2)
    have on := conn.active
    rw [searchOracles_active_eq] at on
    have same : (u, q) = (w, k) :=
      (accepted_unique_port_neighbor capOK valid mem p on).unique ⟨joined, conn⟩ ⟨another, checked⟩
    exact congrArg (fun s : Visit word exterior => (s.1, nextPort s.2)) same

/-- A checked transition with its departure before the closing foot is a
segment of the accepted trace, including its exact visits. -/
theorem Trace.segment_of_step (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {v : Fin (Candidates word exterior)} {p : Fin 3} {b : Visit word exterior}
    (mem : (Tree.node root child).Contains v)
    (step : Step (searchOracles word exterior capOK) (.node root child) (v, p) b)
    (notClosing : b ≠ (root, 0)) :
    ∃ i : Fin trace.beforeLast.length, trace.segment i = ((v, p), b) := by
  have occurs := (trace.covers (v, p)).mpr mem
  rcases List.mem_append.mp occurs with before | last
  · obtain ⟨i, depart⟩ := trace.segment_of_departure before
    have actual := trace.segment_step i
    rw [depart] at actual
    exact ⟨i, Prod.ext depart (same_step_arrival valid actual step)⟩
  · have eq := List.mem_singleton.mp last
    have closes := trace.closes
    rw [← eq] at closes
    exact (notClosing (same_step_arrival valid step closes)).elim

/-- The half-open interval of a checked transition places a boundary coordinate
in a trace segment with the exact departure and arrival visits. -/
theorem Trace.covers_step (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {v u : Fin (Candidates word exterior)} {p q : Fin 3}
    (mem : (Tree.node root child).Contains v)
    (step : Step (searchOracles word exterior capOK) (.node root child) (v, p) (u, nextPort q))
    {x : Nat} (lo : ((Prepared.all word exterior).get v).cut.start p ≤ x)
    (hi : x < ((Prepared.all word exterior).get u).cut.stop q) :
    ∃ i : Fin trace.beforeLast.length, trace.segment i = ((v, p), (u, nextPort q)) ∧ trace.Covers i x := by
  rw [← coordinate_arrival] at hi
  have notClosing : (u, nextPort q) ≠ (root, (0 : Fin 3)) := by
    intro eq
    rw [eq, root_coordinate capOK valid] at hi
    simp at hi
  obtain ⟨i, atSegment⟩ := trace.segment_of_step valid mem step notClosing
  refine ⟨i, atSegment, ?_⟩
  rw [Trace.Covers, atSegment]
  exact ⟨lo, hi⟩

theorem Trace.inactive_arrival (trace : Trace capOK root child) (i : Fin trace.beforeLast.length)
    {v : Fin (Candidates word exterior)} {p : Fin 3}
    (depart : (trace.segment i).1 = (v, p)) (off : ((Prepared.all word exterior).get v).active p = false) :
    (trace.segment i).2 = (v, nextPort p) := by
  have next_of_inactive {b : Visit word exterior}
      (step : Step (searchOracles word exterior capOK) (.node root child) (v, p) b) :
      b = (v, nextPort p) := by
    cases step with
    | cap => rfl
    | descend _ checked =>
      have active := checked.active
      rw [searchOracles_active_eq, off] at active
      contradiction
    | ascend _ checked =>
      have active := checked.otherActive
      rw [searchOracles_active_eq, off] at active
      contradiction
  have step := trace.segment_step i
  rw [depart] at step
  exact next_of_inactive step

/-- Two inactive ports cannot both cover the same coordinate of the
opened trace. Their endpoints may have tied codes elsewhere. -/
theorem Trace.inactive_port_covering_injective (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {x : Nat} (beforeEnd : x < endCoordinate word) {a b : Visit word exterior}
    (aMem : a ∈ trace.beforeLast) (bMem : b ∈ trace.beforeLast)
    (aOff : ((Prepared.all word exterior).get a.1).active a.2 = false)
    (bOff : ((Prepared.all word exterior).get b.1).active b.2 = false)
    (aCovers : ((Prepared.all word exterior).get a.1).cut.start a.2 ≤ x ∧
      x < ((Prepared.all word exterior).get a.1).cut.stop a.2)
    (bCovers : ((Prepared.all word exterior).get b.1).cut.start b.2 ≤ x ∧
      x < ((Prepared.all word exterior).get b.1).cut.stop b.2) : a = b := by
  obtain ⟨i, ai⟩ := trace.segment_of_departure aMem
  obtain ⟨j, bj⟩ := trace.segment_of_departure bMem
  have atIndex {k : Fin trace.beforeLast.length} {v : Visit word exterior}
      (depart : (trace.segment k).1 = v)
      (off : ((Prepared.all word exterior).get v.1).active v.2 = false)
      (bounds : ((Prepared.all word exterior).get v.1).cut.start v.2 ≤ x ∧
        x < ((Prepared.all word exterior).get v.1).cut.stop v.2) : trace.Covers k x := by
    rw [Trace.Covers, depart, trace.inactive_arrival k depart off, coordinate_arrival]
    exact bounds
  obtain ⟨k, _, unique⟩ := trace.unique_covering_segment valid beforeEnd
  have same : i = j := (unique i (atIndex ai aOff aCovers)).trans (unique j (atIndex bj bOff bCovers)).symm
  exact ai.symm.trans (same ▸ bj)

private theorem Trace.exterior_seam_cap (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {seam : Nat} (kind : seam = centerlineEnd word ∨ seam = exteriorMiddle word) :
    ∃ (v : Fin (Candidates word exterior)) (p : Fin 3), (Tree.node root child).Contains v ∧
      ((Prepared.all word exterior).get v).active p = false ∧
      ((Prepared.all word exterior).get v).cut.start p ≤ seam ∧
      seam < ((Prepared.all word exterior).get v).cut.stop p := by
  have bound : seam < endCoordinate word := by
    rcases kind with rfl | rfl <;> simp only [centerlineEnd, exteriorMiddle, endCoordinate] <;> omega
  obtain ⟨a, b, step, _, lo, hi⟩ := trace.covers_coordinate valid bound
  cases step with
  | @cap v p mem inactive =>
    exact ⟨v, p, mem, (searchOracles_active_eq capOK v p) ▸ inactive, lo, by rwa [coordinate_arrival] at hi⟩
  | @descend v u p q edge connection =>
    have stays := accepted_connection_stays_in_band capOK valid edge.endpoints.1 edge.endpoints.2 connection
    rw [coordinate_arrival] at hi
    rcases kind with rfl | rfl
    · exact (not_lt_of_ge (stays.1.mp lo) hi).elim
    · exact (not_lt_of_ge (stays.2.mp lo) hi).elim
  | @ascend v u p q edge connection =>
    have stays := accepted_connection_stays_in_band capOK valid edge.endpoints.2 edge.endpoints.1 connection.symm
    rw [coordinate_arrival] at hi
    rcases kind with rfl | rfl
    · exact (not_lt_of_ge (stays.1.mp lo) hi).elim
    · exact (not_lt_of_ge (stays.2.mp lo) hi).elim


private abbrev checkedCap (word : List Junction) (exterior : WordPoint word) :
    Prepared word exterior → Fin 3 → Bool :=
  fun v p => checkCap word exterior v.state (v.port p)

/-- The lower slit omitted at the opening has exactly one checked tip
in an accepted tree. Its cap crosses the end of the doubled centerline. -/
theorem Trace.existsUnique_opening_tip (trace : Trace (checkedCap word exterior) root child)
    (valid : ValidTree (searchOracles word exterior (checkedCap word exterior)) (.node root child)) :
    let cs := (Prepared.all word exterior).get
    ∃! a : Visit word exterior, (Tree.node root child).Contains a.1 ∧ (cs a.1).active a.2 = false ∧
      checkOpeningStrip word exterior (cs a.1).state ((cs a.1).port a.2) = true := by
  let cs := (Prepared.all word exterior).get
  let caps := checkedCap word exterior
  obtain ⟨v, p, mem, off, lo, hi⟩ := trace.exterior_seam_cap valid (Or.inl rfl)
  have cap := accepted_inactive_cap caps valid mem p off
  have orient := accepted_cut_orientation caps valid v mem
  have opening := ((cs v).cap_crossings p orient cap).1 lo hi
  refine ⟨(v, p), ⟨mem, off, opening⟩, ?_⟩
  rintro ⟨u, q⟩ ⟨uMem, inactive, checked⟩
  have onTrace (a : Visit word exterior) (aMem : (Tree.node root child).Contains a.1)
      (whereFrom : (cs a.1).candidate.station ≠ exterior) : a ∈ trace.beforeLast := by
    rcases List.mem_append.mp ((trace.covers a).mpr aMem) with earlier | last
    · exact earlier
    · have atRoot : a.1 = root := congrArg Prod.fst (List.mem_singleton.mp last)
      exact (whereFrom (atRoot.symm ▸ (accepted_root caps valid).1)).elim
  obtain ⟨vOther, _, _, _⟩ := (cs v).opening_tip_bounds p orient opening
  obtain ⟨uOther, alo, ahi, _⟩ := (cs u).opening_tip_bounds q (accepted_cut_orientation caps valid u uMem) checked
  have bound : centerlineEnd word < endCoordinate word := by
    unfold centerlineEnd endCoordinate
    omega
  exact trace.inactive_port_covering_injective valid bound
    (onTrace _ uMem uOther) (onTrace _ mem vOther) inactive off ⟨alo, ahi⟩ ⟨lo, hi⟩

/-- The right exterior cap is a single trace segment, from the closing
station's lower exterior foot to its upper exterior foot. -/
theorem Trace.right_exterior_segment (trace : Trace (checkedCap word exterior) root child)
    (valid : ValidTree (searchOracles word exterior (checkedCap word exterior)) (.node root child)) :
    ∃ i : Fin trace.beforeLast.length,
      let s := (trace.segment i).1
      let t := (trace.segment i).2
      let v := (Prepared.all word exterior).get s.1
      s.1 = t.1 ∧ v.candidate.station ≠ exterior ∧ v.candidate.gluing.topGap = none ∧
        v.candidate.gluing.bottomGap = none ∧ coordinate word exterior s = v.contacts.lower ∧
        coordinate word exterior t = v.contacts.upper := by
  let cs := (Prepared.all word exterior).get
  let caps := checkedCap word exterior
  obtain ⟨v, p, mem, off, lo, hi⟩ := trace.exterior_seam_cap valid (Or.inr rfl)
  have cap := accepted_inactive_cap caps valid mem p off
  have orient := accepted_cut_orientation caps valid v mem
  obtain ⟨other, opposite, top, bottom⟩ := ((cs v).cap_crossings p orient cap).2 lo hi
  have step : Step (searchOracles word exterior caps) (.node root child) (v, p) (v, nextPort p) :=
    .cap mem ((searchOracles_active_eq caps v p).trans off)
  obtain ⟨i, atSegment, _⟩ := trace.covers_step valid mem step lo hi
  obtain ⟨_, opened⟩ := stationOnBoundary_exists.mp
    (openStation_isStation (ExteriorCandidate.openContacts_station_eq (cs v).contacts_eq)).1
  have order := (ExteriorCandidate.openContacts_upper_last (cs v).contacts_eq opened other top).2.2
  have feet : (cs v).cut.start p = (cs v).contacts.lower ∧ (cs v).cut.stop p = (cs v).contacts.upper := by
    rcases (cs v).port_feet p with ⟨start, stop⟩ | ⟨start, stop⟩
    · simp only [opposite, OpenCut.portFeet] at start stop
      have reversed : (cs v).contacts.upper ≤ (cs v).contacts.lower := by
        rw [← start, ← stop]
        exact lo.trans hi.le
      exact (order.not_ge reversed).elim
    · simpa only [opposite, OpenCut.portFeet] using And.intro start stop
  refine ⟨i, ?_⟩
  dsimp only
  rw [atSegment]
  exact ⟨rfl, other, top, bottom, feet.1, (coordinate_arrival v p).trans feet.2⟩

/-- Every accepted tree has precisely one station other than the opening
with two exterior contacts. Its opposite port caps the right exterior. -/
theorem Trace.existsUnique_right_exterior (trace : Trace (checkedCap word exterior) root child)
    (valid : ValidTree (searchOracles word exterior (checkedCap word exterior)) (.node root child)) :
    let cs := (Prepared.all word exterior).get
    ∃! v : Fin (Candidates word exterior), (Tree.node root child).Contains v ∧
      (cs v).candidate.station ≠ exterior ∧ (cs v).candidate.gluing.topGap = none ∧
      (cs v).candidate.gluing.bottomGap = none := by
  obtain ⟨i, _, other, top, bottom, _, _⟩ := trace.right_exterior_segment valid
  let s := (trace.segment i).1
  have mem : (Tree.node root child).Contains s.1 := (trace.covers s).mp (List.getElem_mem _)
  refine ⟨s.1, ⟨mem, other, top, bottom⟩, ?_⟩
  rintro u ⟨uMem, uOther, uTop, uBottom⟩
  exact accepted_unique_outer_extreme (checkedCap word exterior) valid uMem mem uOther other uTop uBottom top bottom

end AcceptedBoundary

end MapFolding.GluingCandidate
