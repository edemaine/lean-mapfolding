import MapFolding.BoundarySweep
import MapFolding.StripOrder

/-! The upper strip leaving the opening uses the upper face of one run.
Its boundary order identifies the port at the far end of the strip. -/

namespace MapFolding.GluingCandidate

/-- A point earlier than an unwrapped endpoint on the opened boundary
is between the origin and the endpoint, unless it is the origin itself. -/
theorem raw_between_of_rotated_lt {period origin a b : Nat} (originLt : origin < b)
    (bBound : b < period)
    (positive : 1 < rotated period origin a)
    (less : rotated period origin a < rotated period origin b) : a ∈ Set.Ioo origin b := by
  change origin < a ∧ a < b
  unfold rotated at positive less
  simp only [Nat.not_lt_of_ge (Nat.le_of_lt originLt), ↓reduceIte] at less
  by_cases h : a < origin <;> simp [h] at positive less <;> omega

theorem Prepared.cut_ends_of_upper_last {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (upper : v.contacts.station < v.contacts.upper)
    (lower : v.contacts.lower < v.contacts.upper) :
    v.cut.first = min v.contacts.station v.contacts.lower ∧ v.cut.last = v.contacts.upper := by
  have sorted := v.cut_eq
  dsimp only [OpenCut.boundaryCut] at sorted
  split at sorted
  · have eq := Option.some.inj sorted
    exact ⟨by simpa only [Nat.min_eq_right (Nat.le_of_lt lower)] using (congrArg BoundaryCut.first eq).symm,
      by simpa only [Nat.max_eq_left (Nat.le_of_lt lower), Nat.max_eq_right (Nat.le_of_lt upper)]
        using (congrArg BoundaryCut.last eq).symm⟩
  · contradiction

/-- When the upper contact is last, the arc through zero uses the upper
port if the station comes first, and the opposite port otherwise. -/
theorem Prepared.wrap_port_of_upper_last {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (upper : v.contacts.station < v.contacts.upper)
    (lower : v.contacts.lower < v.contacts.upper) (distinct : v.contacts.station ≠ v.contacts.lower) :
    v.port 2 = if v.contacts.station < v.contacts.lower then .upper else .opposite := by
  obtain ⟨first, last⟩ := v.cut_ends_of_upper_last upper lower
  rcases Nat.lt_or_gt_of_ne distinct with h | h
  · simp [Prepared.port, first, last, h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [Prepared.port, first, last, Nat.min_eq_right (Nat.le_of_lt h), not_lt_of_ge h.le,
      ne_of_gt upper, ne_of_lt h]

end MapFolding.GluingCandidate

namespace MapFolding.RayDiagram

open GluingCandidate

/-- The first and last marker gaps of a run describe its whole upper face
on the unopened boundary. -/
structure UpperRunFace (runs : List Run) (r : Run) where
  start : Fin ((word runs).length + 1)
  finish : Fin ((word runs).length + 1)
  startGap : gapIndex r r.start runs = some start.val
  finishGap : gapIndex r r.finish runs = some finish.val

namespace UpperRunFace

variable {runs : List Run} {r : Run}

theorem exists_of_mem (mem : r ∈ runs) : Nonempty (UpperRunFace runs r) := by
  obtain ⟨i, hi⟩ := gapIndex_exists mem r.start
  obtain ⟨j, hj⟩ := gapIndex_exists mem r.finish
  exact ⟨⟨⟨i, Nat.lt_succ_of_le (gapIndex_bound hi)⟩,
    ⟨j, Nat.lt_succ_of_le (gapIndex_bound hj)⟩, hi, hj⟩⟩

def left (face : UpperRunFace runs r) : Nat :=
  onFace (word runs).length (if r.forward then 2 * face.start.val else 2 * (face.finish.val + 1)) r.forward

def right (face : UpperRunFace runs r) : Nat :=
  onFace (word runs).length (if r.forward then 2 * (face.finish.val + 1) else 2 * face.start.val) r.forward

theorem right_lt_period (face : UpperRunFace runs r) (valid : check runs = true) (mem : r ∈ runs) :
    face.right < 4 * ((word runs).length + 1) := by
  cases d : r.forward
  · have head := goingRight_of_gapIndex valid mem face.startGap
    have pos : 0 < face.start.val := by
      by_contra! h
      have zero : face.start.val = 0 := by omega
      simp [d, zero, goingRight] at head
    simp only [right, d, Bool.false_eq_true, ↓reduceIte, onFace]
    exact Nat.sub_lt (by omega) (by omega)
  · have bound := face.finish.isLt
    simp [right, d, onFace]
    omega

theorem index_bounds (face : UpperRunFace runs r) (valid : check runs = true) (mem : r ∈ runs)
    {x : Nat} (covers : r.covers x = true) {i : Nat} (gap : gapIndex r x runs = some i) :
    face.start.val ≤ i ∧ i ≤ face.finish.val := by
  obtain ⟨lo, hi⟩ : r.left ≤ x ∧ x ≤ r.right := by simpa [Run.covers] using covers
  cases d : r.forward
  · have order : r.finish ≤ r.start := by simpa [Run.forward] using d
    simp only [Run.left, Run.right, Nat.min_eq_right order, Nat.max_eq_left order] at lo hi
    exact ⟨by simpa [d] using gapIndex_order valid mem hi gap face.startGap,
      by simpa [d] using gapIndex_order valid mem lo face.finishGap gap⟩
  · have order : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using d)
    simp only [Run.left, Run.right, Nat.min_eq_left order, Nat.max_eq_right order] at lo hi
    exact ⟨by simpa [d] using gapIndex_order valid mem lo face.startGap gap,
      by simpa [d] using gapIndex_order valid mem hi gap face.finishGap⟩

theorem gap_inside (face : UpperRunFace runs r) (valid : check runs = true) (mem : r ∈ runs)
    {x : Nat} (covers : r.covers x = true) {g : Fin ((word runs).length + 1)}
    (gap : gapIndex r x runs = some g.val) :
    gapOnBoundary (word runs) g true ∈ Set.Ioo face.left face.right := by
  obtain ⟨lo, hi⟩ := face.index_bounds valid mem covers gap
  have heading := goingRight_of_gapIndex valid mem gap
  have bound := face.finish.isLt
  cases d : r.forward <;> simp [Set.mem_Ioo, left, right, gapOnBoundary, heading, onFace, d] <;> omega

theorem width (face : UpperRunFace runs r) (valid : check runs = true) (mem : r ∈ runs) :
    face.left < face.right := by
  have covers : r.covers r.start = true := by
    simp [Run.covers, Run.left, Run.right]
  obtain ⟨lo, hi⟩ := face.gap_inside valid mem covers face.startGap
  exact lo.trans hi

private theorem between_traversal (face : UpperRunFace runs r) {c : Nat} {f : Bool}
    (bound : c ≤ 2 * ((word runs).length + 1))
    (inside : onFace (word runs).length c f ∈ Set.Ioo face.left face.right) :
    f = r.forward ∧ 2 * face.start.val < c ∧ c < 2 * (face.finish.val + 1) := by
  have aBound := face.start.isLt
  have bBound := face.finish.isLt
  cases rf : r.forward <;> cases f <;>
    simp [left, right, onFace, rf] at inside ⊢ <;> omega

/-- The interior of one run face contains no station. -/
theorem no_station_inside (face : UpperRunFace runs r) (valid : check runs = true) (mem : r ∈ runs)
    {s : Fin ((word runs).length + 2)} {c : Nat} (coord : stationOnBoundary (word runs) s = some c) :
    c ∉ Set.Ioo face.left face.right := by
  intro inside
  obtain ⟨f, eq⟩ := stationOnBoundary_onFace coord
  rw [eq] at inside
  have bound := s.isLt
  obtain ⟨_, lo, hi⟩ := face.between_traversal (by omega : 2 * s.val ≤ 2 * ((word runs).length + 1)) inside
  exact no_station_between_gapIndices valid mem face.startGap face.finishGap
    (stationOnBoundary_exists.mpr ⟨c, coord⟩) (by omega) (by omega)

/-- Any encoded gap strictly inside the upper face belongs to the run
whose face it is. -/
theorem run_of_gap_inside (face : UpperRunFace runs r) {t : Run}
    {x : Nat} {g : Fin ((word runs).length + 1)} (gap : gapIndex t x runs = some g.val)
    (above : Bool) (inside : gapOnBoundary (word runs) g above ∈ Set.Ioo face.left face.right) : t = r := by
  have bound := g.isLt
  obtain ⟨_, lo, hi⟩ := face.between_traversal
    (by omega : 2 * g.val + 1 ≤ 2 * ((word runs).length + 1)) inside
  exact (gapIndex_run_of_between face.startGap face.finishGap gap (by omega) (by omega)).symm

/-- At a station incident to its upper run, the boundary coordinate is the
endpoint of that run's upper face on the same side as the station. -/
theorem at_site (face : UpperRunFace runs r) (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (inc : p.val.1.upperIncident = r) :
    stationOnBoundary (word runs) (encodeSite runs p).station =
      some (if p.val.1.incidentRightward then face.left else face.right) := by
  obtain ⟨raw, gap⟩ := encodeSite_upperBoundary valid p
  rw [inc] at raw gap
  obtain ⟨endpoint, _⟩ := Site.incident_endpoints valid p.property
  rw [inc] at endpoint
  have mem := inc ▸ (Site.incident_runs p.property).1
  have ordered := List.all_eq_true.mp (ordered_of_check valid) r mem
  have ne := r.start_ne_finish ordered
  have rawStart (h : p.val.1.x = r.start) :
      stationOnBoundary (word runs) (encodeSite runs p).station =
        some (onFace (word runs).length (2 * face.start.val) r.forward) := by
    rw [h] at gap
    simp only [ite_true, face.startGap] at gap
    simpa [Option.some.inj gap] using raw
  have rawFinish (h : p.val.1.x = r.finish) :
      stationOnBoundary (word runs) (encodeSite runs p).station =
        some (onFace (word runs).length (2 * (face.finish.val + 1)) r.forward) := by
    rw [h, face.finishGap] at gap
    simp only [ne.symm, ↓reduceIte, Option.some.injEq] at gap
    have pos : 0 < (encodeSite runs p).station.val := by
      rw [encodeSite_station]
      obtain ⟨⟨s, i⟩, sm⟩ := p
      change 0 < i
      cases s with
      | start a =>
        change a = r at inc
        have e : a.start = r.finish := h
        rw [inc] at e
        exact (ne e).elim
      | turn a b =>
        obtain ⟨pre, rest, eq, idx⟩ := indexedSites_shape sm
        omega
      | finish a =>
        obtain ⟨pre, eq, idx⟩ := indexedSites_shape sm
        omega
    have index : (encodeSite runs p).station.val = face.finish.val + 1 := by omega
    rwa [index] at raw
  cases side : p.val.1.incidentRightward <;> cases direction : r.forward
  · have le : r.finish ≤ r.start := by simpa [Run.forward] using direction
    have x : p.val.1.x = r.start := by simpa [side, Run.right, Nat.max_eq_left le] using endpoint
    simpa [right, direction] using rawStart x
  · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using direction)
    have x : p.val.1.x = r.finish := by simpa [side, Run.right, Nat.max_eq_right le] using endpoint
    simpa [right, direction] using rawFinish x
  · have le : r.finish ≤ r.start := by simpa [Run.forward] using direction
    have x : p.val.1.x = r.finish := by simpa [side, Run.left, Nat.min_eq_right le] using endpoint
    simpa [left, direction] using rawFinish x
  · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using direction)
    have x : p.val.1.x = r.start := by simpa [side, Run.left, Nat.min_eq_left le] using endpoint
    simpa [left, direction] using rawStart x

end UpperRunFace

theorem Site.contacts_at_opening {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs p.val.1.x = 0) :
    p.val.1.above runs = none ∧ p.val.1.below runs = none := by
  have mem : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  exact (Site.unbounded_iff_extreme mem valid).mpr
    (Or.inl ((stationRank_zero_iff runs _).mp leftmost))

theorem Site.incidentRightward_at_opening {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs p.val.1.x = 0) :
    p.val.1.incidentRightward = true := by
  obtain ⟨_, _, code, _, _⟩ := encodeSite_incidentGaps valid p
  simpa [stationFacesRight, code] using stationFacesRight_of_leftmost valid p leftmost

/-- The upper side of the opening has a neighbouring station port.
This is the strip retained at the root of the gluing tree. -/
theorem Site.opening_upper_strip {runs : List Run} (valid : check runs = true)
    (root : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) :
    ∃ q : {p // p ∈ indexedSites runs}, ∃ b, StripJoins runs root.val.1 q.val.1 .upper b := by
  have upper : root.val.1.portTop runs .upper = none := (Site.contacts_at_opening valid root leftmost).1
  obtain ⟨⟨⟨s, i⟩, sm⟩, endpoint, range⟩ := Site.tracePort valid root .upper
    (Or.inr (by simp [Site.portBottom]))
  dsimp only at endpoint range
  cases endpoint with
  | port b direction top bottom =>
    exact ⟨⟨⟨s, i⟩, sm⟩, b, direction.symm, top.symm, bottom.symm, range⟩
  | cap _ top _ => simp [upper] at top

/-- The return arc selected at the far end of the opening's upper
strip is the geometric port of that strip. The arc contains no other
station besides the opening station. -/
theorem StripJoins.opening_return {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .upper b)
    (v : Prepared (word runs) (encodeSite runs root).station) (encoded : v.candidate = encodeExteriorSite runs q) :
    v.port 2 = b ∧
      ∀ {s x}, openStation (word runs) (encodeSite runs root).station s = some x →
        1 < x → ¬ v.cut.Interior 2 x := by
  let r := root.val.1.upperIncident
  let period := 4 * ((word runs).length + 1)
  let exterior := (encodeSite runs root).station
  let c := v.contacts
  have rootRight := Site.incidentRightward_at_opening valid root leftmost
  have qLeft : q.val.1.portRightward b = false := by simpa [Site.portRightward, rootRight] using strip.direction
  have top : q.val.1.portTop runs b = none := strip.top.trans (Site.contacts_at_opening valid root leftmost).1
  have bottom : q.val.1.portBottom runs b = some r := strip.bottom
  have above : q.val.1.above runs = none := by
    cases b <;> simp [Site.portTop] at top ⊢ <;> assumption
  have topGap : (encodeSite runs q).topGap = none := by
    simpa [above] using encodeSite_topGap runs q
  have mem : r ∈ runs := (Site.incident_runs root.property).1
  obtain ⟨face⟩ := UpperRunFace.exists_of_mem mem
  have upperRight : face.right < period := face.right_lt_period valid mem
  have width := face.width valid mem
  have origin : stationOnBoundary (word runs) exterior = some face.left := by
    simpa only [rootRight, ↓reduceIte] using face.at_site valid root rfl
  have other : (encodeExteriorSite runs q).station ≠ exterior := fun same =>
    strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs same.symm))
  have opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some c := by
    simpa only [encoded] using v.contacts_eq
  have distinct := (ExteriorCandidate.openContacts_distinct opened (by
    intro a b ha hb
    simp [topGap] at ha)).2.1
  obtain ⟨upperExterior, upperStation, upperLower⟩ := ExteriorCandidate.openContacts_upper_last opened origin other
    (by simpa using topGap)
  obtain ⟨posStation, _, posLower⟩ := ExteriorCandidate.openContacts_other_bounds opened other
  have openStation := ExteriorCandidate.openContacts_station_eq opened
  change GluingCandidate.openStation (word runs) exterior (encodeSite runs q).station = some c.station at openStation
  rw [v.wrap_port_of_upper_last upperStation upperLower distinct]
  change (if c.station < c.lower then Port.upper else .opposite) = b ∧ _
  obtain ⟨first, last⟩ := v.cut_ends_of_upper_last upperStation upperLower
  have noEarlier {y : Nat} (firstCode : v.cut.first = rotated period face.left y)
      (yInside : y ∈ Set.Ioc face.left face.right) {s x}
      (hs : GluingCandidate.openStation (word runs) exterior s = some x)
      (pos : 1 < x) (back : v.cut.Interior 2 x) : False := by
    have bounded := (openStation_bounds hs).2
    have late : ¬ v.cut.last < x := by
      rw [last]
      change ¬ c.upper < x
      exact Nat.not_lt_of_ge (bounded.trans (Nat.le_of_lt upperExterior))
    have bridge : x < v.cut.first := (show v.cut.last < x ∨ x < v.cut.first by
      simpa [BoundaryCut.Interior] using back).resolve_left late
    cases observed : stationOnBoundary (word runs) s with
    | none => simp [GluingCandidate.openStation, exterior, origin, observed] at hs
    | some raw =>
      have xCode : x = rotated period face.left raw := by
        simpa [GluingCandidate.openStation, exterior, origin, observed, period] using hs.symm
      rw [xCode, firstCode] at bridge
      rw [xCode] at pos
      have inside := raw_between_of_rotated_lt yInside.1 (yInside.2.trans_lt upperRight) pos bridge
      exact face.no_station_inside valid mem observed ⟨inside.1, inside.2.trans_le yInside.2⟩
  cases b with
  | lower => simp [Site.portTop] at top
  | upper =>
    have qInc : q.val.1.upperIncident = r := Option.some.inj bottom
    have rawRight : stationOnBoundary (word runs) (encodeSite runs q).station = some face.right := by
      have side : q.val.1.incidentRightward = false := qLeft
      simpa only [side, Bool.false_eq_true, ↓reduceIte] using face.at_site valid q qInc
    have stationCode : c.station = rotated period face.left face.right := by
      simpa [GluingCandidate.openStation, origin, rawRight, exterior, period] using openStation.symm
    have order : c.station < c.lower := by
      cases below : q.val.1.below runs with
      | none =>
        have bottomGap : (encodeSite runs q).bottomGap = none := by
          simpa [below] using encodeSite_bottomGap runs q
        have lo := ExteriorCandidate.openContacts_lowerExterior opened origin other (by simpa using bottomGap)
        have hi := (openStation_bounds openStation).2
        exact hi.trans_lt lo
      | some t =>
        obtain ⟨g, loGap, code⟩ := openContacts_wallCoordinate q origin opened true below
        have lowerCode : c.lower = rotated period face.left (gapOnBoundary (word runs) g true) := code
        by_contra! wrong
        have reversed : c.lower < c.station := Nat.lt_of_le_of_ne wrong distinct.symm
        rw [stationCode, lowerCode] at reversed
        rw [lowerCode] at posLower
        have inside := raw_between_of_rotated_lt width upperRight posLower.1 reversed
        have same := face.run_of_gap_inside loGap true inside
        have spec := q.val.1.below_spec runs
        rw [below, same] at spec
        have low : q.val.1.low ≤ q.val.1.upperIncident.height :=
          (Site.incident_runs q.property).2.2.1.height_bounds.1
        rw [qInc] at low
        exact Nat.not_lt_of_ge low spec.2.1
    have firstCode : v.cut.first = rotated period face.left face.right := by
      rw [first, Nat.min_eq_left order.le]
      exact stationCode
    exact ⟨by simp [order], noEarlier firstCode ⟨width, Nat.le_refl _⟩⟩
  | opposite =>
    have below : q.val.1.below runs = some r := bottom
    obtain ⟨g, loGap, code⟩ := openContacts_wallCoordinate q origin opened true below
    have lowerCode : c.lower = rotated period face.left (gapOnBoundary (word runs) g true) := code
    have spec := q.val.1.below_spec runs
    rw [below] at spec
    have inside := face.gap_inside valid mem spec.2.2.1 loGap
    have gapRight := (gapOnBoundary_bounds (word runs) g true).1
    have isSite : IsStation (word runs) (encodeSite runs q).station := indexedSites_isStation runs q
    obtain ⟨raw, station⟩ := stationOnBoundary_exists.mp isSite
    have stationCode : c.station = rotated period face.left raw := by
      simpa [GluingCandidate.openStation, origin, station, exterior, period] using openStation.symm
    have order : ¬ c.station < c.lower := by
      intro lt
      rw [stationCode, lowerCode] at lt
      rw [stationCode] at posStation
      have middle := raw_between_of_rotated_lt inside.1 gapRight posStation.1 lt
      exact face.no_station_inside valid mem station ⟨middle.1, middle.2.trans inside.2⟩
    have firstCode : v.cut.first = rotated period face.left (gapOnBoundary (word runs) g true) := by
      rw [first, Nat.min_eq_right (Nat.le_of_not_gt order)]
      exact lowerCode
    exact ⟨by simp [order], noEarlier firstCode ⟨inside.1, inside.2.le⟩⟩

/-- The retained strip at the opening passes the executable edge oracle
on the prepared candidates read from a valid diagram. -/
theorem StripJoins.opening_edge {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .upper b) {vertices : Nat}
    (candidate : Fin vertices → Prepared (word runs) (encodeSite runs root).station) {i j : Fin vertices}
    (pCandidate : (candidate i).candidate = encodeExteriorSite runs root)
    (qCandidate : (candidate j).candidate = encodeExteriorSite runs q)
    (pCovered : (candidate i).covered = root.val.1.cutCovered runs)
    (qCovered : (candidate j).covered = q.val.1.cutCovered runs) : edge candidate i j = true := by
  have atRoot : (candidate i).candidate.station = (encodeSite runs root).station := by
    rw [pCandidate]
    rfl
  have other : (candidate j).candidate.station ≠ (encodeSite runs root).station := by
    rw [qCandidate]
    intro same
    exact strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs same.symm))
  obtain ⟨out, back⟩ := separation_opening_pair candidate atRoot other
  have forward := separation_at_opening candidate atRoot out
  have backward := (strip.opening_return valid root q leftmost (candidate j) qCandidate).1
  exact StripJoins.edge_of_separated valid candidate root q pCandidate qCandidate pCovered qCovered out back
    (by simpa only [forward, backward] using strip)

/-- The opening edge passes station accounting when each other port of
its neighbour is active if it contains a station. Its return arc cannot
hide a station of the opening's upper port. -/
theorem StripJoins.opening_edge_accounts {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .upper b) {vertices : Nat}
    (candidate : Fin vertices → Prepared (word runs) (encodeSite runs root).station) {i j : Fin vertices}
    (pCandidate : (candidate i).candidate = encodeExteriorSite runs root)
    (qCandidate : (candidate j).candidate = encodeExteriorSite runs q)
    (active : ∀ {s x r}, openStation (word runs) (encodeSite runs root).station s = some x →
      r ≠ 2 → (candidate j).cut.Interior r x → (candidate j).active r = true) :
    edgeAccounts candidate (BoundaryCut.StationCounts.build
      ((stationEntries (word runs) (encodeSite runs root).station).map Prod.snd)) i j = true := by
  have atRoot : (candidate i).candidate.station = (encodeSite runs root).station := by
    rw [pCandidate]
    rfl
  have other : (candidate j).candidate.station ≠ (encodeSite runs root).station := by
    rw [qCandidate]
    intro same
    exact strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs same.symm))
  obtain ⟨out, back⟩ := separation_opening_pair candidate atRoot other
  have coords := ExteriorCandidate.openContacts_at_opening (candidate i).contacts_eq atRoot
  apply (edgeAccounts_coverage_iff candidate out back).mpr
  intro s x station inside
  have notOne : x ≠ 1 := by
    intro same
    have notOn := BoundaryCut.interior_not_onCut inside
    have on := OpenCut.station_on_cut (candidate i).cut_eq
    rw [coords] at on
    exact notOn (same.symm ▸ on)
  have oneLt : 1 < x := by have h := (openStation_bounds station).1; omega
  rcases (candidate j).cut.onCut_or_interior x with on | ⟨r, port⟩
  · exact Or.inl ((candidate j).station_of_onCut station on).symm
  · have ne : r ≠ 2 := fun same =>
      (strip.opening_return valid root q leftmost (candidate j) qCandidate).2 station oneLt (same ▸ port)
    exact Or.inr ⟨r, ne, active station ne port, port⟩

/-- The return arc of the opening edge accounts for the opening
station itself. All other stations are outside that arc. -/
theorem StripJoins.opening_return_accounts {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .upper b) {vertices : Nat}
    (candidate : Fin vertices → Prepared (word runs) (encodeSite runs root).station) {i j : Fin vertices}
    (pCandidate : (candidate i).candidate = encodeExteriorSite runs root)
    (qCandidate : (candidate j).candidate = encodeExteriorSite runs q) :
    edgeAccounts candidate (BoundaryCut.StationCounts.build
      ((stationEntries (word runs) (encodeSite runs root).station).map Prod.snd)) j i = true := by
  have atRoot : (candidate i).candidate.station = (encodeSite runs root).station := pCandidate ▸ rfl
  have other : (candidate j).candidate.station ≠ (encodeSite runs root).station := by
    rw [qCandidate]
    intro same
    exact strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs same.symm))
  obtain ⟨out, back⟩ := separation_opening_pair candidate atRoot other
  have rootCoords := ExteriorCandidate.openContacts_at_opening (candidate i).contacts_eq atRoot
  have rootStation := ExteriorCandidate.openContacts_station_eq (candidate i).contacts_eq
  rw [rootCoords] at rootStation
  apply (edgeAccounts_coverage_iff candidate back out).mpr
  intro s x coordinate inside
  have onlyOpening : ¬ 1 < x := fun h =>
    (strip.opening_return valid root q leftmost (candidate j) qCandidate).2 coordinate h inside
  have positive := (openStation_bounds coordinate).1
  have eq : x = 1 := by omega
  rw [eq] at coordinate
  exact Or.inl (openStation_injective rootStation coordinate)

/-- In the return direction the same physical strip passes the
executable edge check with the two opening ports interchanged. -/
theorem StripJoins.opening_return_edge {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .upper b) {vertices : Nat}
    (candidate : Fin vertices → Prepared (word runs) (encodeSite runs root).station) {i j : Fin vertices}
    (pCandidate : (candidate i).candidate = encodeExteriorSite runs root)
    (qCandidate : (candidate j).candidate = encodeExteriorSite runs q)
    (pCovered : (candidate i).covered = root.val.1.cutCovered runs)
    (qCovered : (candidate j).covered = q.val.1.cutCovered runs) : edge candidate j i = true := by
  have atRoot : (candidate i).candidate.station = (encodeSite runs root).station := pCandidate ▸ rfl
  have other : (candidate j).candidate.station ≠ (encodeSite runs root).station := by
    rw [qCandidate]
    intro same
    exact strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs same.symm))
  obtain ⟨out, back⟩ := separation_opening_pair candidate atRoot other
  have forward := separation_at_opening candidate atRoot out
  have backward := (strip.opening_return valid root q leftmost (candidate j) qCandidate).1
  exact StripJoins.edge_of_separated valid candidate q root qCandidate pCandidate qCovered pCovered back out
    (by simpa only [forward, backward] using strip.symm)

/-- The leftmost station with just its upper port active passes the
executable root oracle when read from a valid diagram. -/
theorem opening_rootOK {runs : List Run} (valid : check runs = true)
    (root : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0)
    (candidates : Array (Prepared (word runs) (encodeSite runs root).station)) (i : Fin candidates.size)
    (encoded : candidates[i.val].candidate = encodeExteriorSite runs root)
    (covered : candidates[i.val].covered = root.val.1.cutCovered runs)
    (mask : candidates[i.val].mask = 2) : (selectedOracles candidates).rootOK i = true := by
  let v := candidates[i.val]
  let exterior := (encodeSite runs root).station
  let high := 4 * ((word runs).length + 1) + 2 * ((word runs).length + 2)
  have atRoot : v.candidate.station = exterior := by
    change candidates[i.val].candidate.station = exterior
    rw [encoded]
    rfl
  have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq atRoot
  have highBound : 1 < high := by dsimp [high]; omega
  have sorted : (OpenCut.mk 1 high 0).boundaryCut =
      some ⟨0, 1, high, by decide, highBound⟩ := by
    simp [OpenCut.boundaryCut, highBound, highBound.le]
  have cutEq := v.cut_eq
  rw [coords] at cutEq
  change (OpenCut.mk 1 high 0).boundaryCut = _ at cutEq
  rw [sorted] at cutEq
  have cut := (Option.some.inj cutEq).symm
  have xRoot : openStation (word runs) exterior exterior = some 1 := by
    have h := ExteriorCandidate.openContacts_station_eq v.contacts_eq
    simpa [atRoot, coords] using h
  have extreme := (stationRank_zero_iff runs _).mp leftmost
  have capLower := checkCap_of_extreme valid root exterior .lower (Or.inl extreme) (Or.inr ⟨rfl, rfl⟩)
  have capOpposite := checkCap_of_extreme valid root exterior .opposite (Or.inl extreme) (Or.inl rfl)
  have state : v.state = encodeSiteState runs root := by
    simp [v, Prepared.state, encoded, covered, encodeSiteState]
  have activeUpper : v.active 1 = true := by
    simp only [v, Prepared.active, mask]
    decide
  apply selectedOracles_rootOK_of_coverage candidates i atRoot (stationFacesRight_of_leftmost valid root leftmost)
  · intro port
    change v.active port = true ∨ checkCap (word runs) exterior v.state (v.port port) = true
    rcases BoundaryCut.cases_port port with rfl | rfl | rfl
    · have isLower : v.port 0 = .lower := by
        simp [Prepared.port, coords, cut]
        omega
      exact Or.inr (by simpa [state, isLower] using capLower)
    · exact Or.inl activeUpper
    · have isOpposite : v.port 2 = .opposite := by
        simp [Prepared.port, coords, cut, high]
        omega
      exact Or.inr (by simpa [state, isOpposite] using capOpposite)
  · intro s x hs
    by_cases same : exterior = s
    · exact Or.inl same
    · have bounds := openStation_bounds hs
      have ne : x ≠ 1 := fun h => same (openStation_injective xRoot (h ▸ hs))
      refine Or.inr ⟨1, activeUpper, ?_⟩
      change v.cut.Interior 1 x
      simp [cut, BoundaryCut.Interior, high]
      omega

/-- The retained opening edge occurs in the candidate array read from
a valid diagram. It passes the edge oracle for every choice of endpoint
masks. -/
theorem diagramCandidates_has_opening_edge {runs : List Run} (valid : check runs = true) :
    ∃ root : {p // p ∈ indexedSites runs}, stationRank runs root.val.1.x = 0 ∧
      let exterior := (encodeSite runs root).station
      let candidates := diagramCandidates runs exterior
      ∀ pMask qMask : Fin 8, ∃ i j : Fin candidates.size,
        candidates[i.val].candidate.station = exterior ∧
        candidates[i.val].mask = pMask ∧ candidates[j.val].mask = qMask ∧
        edge (fun k : Fin candidates.size => candidates[k.val]) i j = true ∧
        (pMask = 2 → (selectedOracles candidates).rootOK i = true) := by
  obtain ⟨root, leftmost, complete⟩ := diagramCandidates_complete valid
  obtain ⟨q, b, strip⟩ := Site.opening_upper_strip valid root leftmost
  let exterior := (encodeSite runs root).station
  let candidates := diagramCandidates runs exterior
  let read : Fin candidates.size → Prepared (word runs) exterior := fun i => candidates[i.val]
  have lookup (p : {p // p ∈ indexedSites runs}) (mask : Fin 8) :
      ∃ i, (read i).candidate = encodeExteriorSite runs p ∧
        (read i).covered = p.val.1.cutCovered runs ∧ (read i).mask = mask := by
    obtain ⟨v, mem, prepared⟩ := complete p mask
    obtain ⟨j, bound, same⟩ := List.mem_iff_getElem.mp mem
    let i : Fin candidates.size := ⟨j, by simpa [candidates, exterior] using bound⟩
    have eq : read i = v := by simpa [read, i, candidates, exterior] using same
    exact ⟨i, eq.symm ▸ Prepared.withMask_fields prepared⟩
  refine ⟨root, leftmost, fun pMask qMask => ?_⟩
  obtain ⟨i, pCandidate, pCovered, pi⟩ := lookup root pMask
  obtain ⟨j, qCandidate, qCovered, qj⟩ := lookup q qMask
  refine ⟨i, j, ?_, pi, qj,
    strip.opening_edge valid root q leftmost read pCandidate qCandidate pCovered qCovered, ?_⟩
  · change (read i).candidate.station = exterior
    rw [pCandidate]
    rfl
  · intro mask
    exact opening_rootOK valid root leftmost candidates i pCandidate pCovered (pi.trans mask)

end MapFolding.RayDiagram
