import MapFolding.CapBoundary
import MapFolding.OpeningEdge

/-! The lower slit is omitted from the gluing tree. Its far port still
requires a cap check and an empty boundary arc. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- The part of the opened boundary just before the slit comes from the
raw coordinates immediately before its endpoint, with the period itself
allowed as a representative for zero. -/
private theorem raw_before_opening {period origin endpoint a b : Nat}
    (endBound : endpoint ≤ period) (originBound : origin < period)
    (originEq : endpoint % period = origin) (aBefore : a < endpoint)
    (bBound : b < period) (order : rotated period origin a < rotated period origin b) :
    a < b ∧ b < endpoint := by
  by_cases h : endpoint < period
  · rw [Nat.mod_eq_of_lt h] at originEq
    subst origin
    simp only [rotated, aBefore, ↓reduceIte] at order
    split at order <;> omega
  · have eq : endpoint = period := by omega
    subst endpoint
    simp only [Nat.mod_self] at originEq
    subst origin
    simp [rotated] at order
    omega

private theorem lowerOpening_raw_order {runs : List Run} (valid : check runs = true)
    {r : Run} (mem : r ∈ runs) {x y a b : Nat} (left : r.TraversalPosition runs x a)
    (right : r.TraversalPosition runs y b) (even : a % 2 = 0) (endpoint : x = r.left)
    (order : x < y) :
    onFace (word runs).length b (!r.forward) < onFace (word runs).length a (!r.forward) := by
  obtain ⟨first, start⟩ := gapIndex_exists mem r.start
  obtain ⟨last, finish⟩ := gapIndex_exists mem r.finish
  have firstBound := gapIndex_bound start
  have lastBound := gapIndex_bound finish
  have nonempty := r.start_ne_finish (List.all_eq_true.mp (ordered_of_check valid) r mem)
  obtain ⟨_, hi, past, before⟩ := right.bounds valid mem start finish
  cases direction : r.forward
  · have le : r.finish ≤ r.start := by simpa [Run.forward] using direction
    have leftEnd : x = r.finish := by simpa [Run.left, Nat.min_eq_right le] using endpoint
    have endCode := (leftEnd ▸ left).at_finish even nonempty finish
    have bBefore := before (by omega)
    simpa [direction, onFace, endCode] using bBefore
  · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using direction)
    have leftEnd : x = r.start := by simpa [Run.left, Nat.min_eq_left le] using endpoint
    have startCode := (leftEnd ▸ left).at_start even nonempty start
    have bAfter := past (by omega)
    simp [onFace, startCode]
    omega

/-- The far end of the lower slit has an empty port arc. The finite wall
lies on the lower face of the opening's lower incident run. -/
private theorem StripJoins.opening_lower_arc {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .lower b)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs q) (port : Fin 3) (kind : v.port port = b) :
    (v.contacts.portFeet b).1 < (v.contacts.portFeet b).2 ∧
    (if q.val.1.incidentRightward then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder) ∧
    (∀ {s x}, openStation (word runs) (encodeSite runs root).station s = some x →
      ¬ v.cut.Interior port x) := by
  let r := root.val.1.lowerIncident
  let n := (word runs).length
  let period := 4 * (n + 1)
  let k := 2 * (encodeSite runs root).station.val
  let endpoint := onFace n k (!r.forward)
  let o := endpoint % period
  let exterior := (encodeSite runs root).station
  let c := v.contacts
  have origin : stationOnBoundary (word runs) exterior = some o := (encodeSite_lowerBoundary valid root).1
  have originBound := (stationOnBoundary_bounds origin).1
  have opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some c := by
    simpa only [encoded] using v.contacts_eq
  have other : (encodeExteriorSite runs q).station ≠ exterior := fun h =>
    strip.distinct (congrArg (fun p : {p // p ∈ indexedSites runs} => p.val.1.x)
      (encodeSite_station_injective runs h.symm))
  have right := Site.incidentRightward_at_opening valid root leftmost
  have qLeft : q.val.1.portRightward b = false := by simpa [Site.portRightward, right] using strip.direction
  have bottom : q.val.1.portBottom runs b = none := strip.bottom.trans (Site.contacts_at_opening valid root leftmost).2
  have top : q.val.1.portTop runs b = some r := strip.top
  have bottomNone : q.val.1.below runs = none := by
    cases b <;> simp [Site.portBottom] at bottom ⊢ <;> assumption
  have range : GapRange runs (some r) none root.val.1.x q.val.1.x := by
    simpa [Site.portRightward, Site.portTop, Site.portBottom,
      (Site.contacts_at_opening valid root leftmost).2, right, r] using strip.range
  have mem : r ∈ runs := (Site.incident_runs root.property).2.1
  have rootPoint : r.TraversalPosition runs root.val.1.x k := encodeSite_traversalPosition valid root false
  have leftEndpoint : root.val.1.x = r.left := by
    simpa only [right, ↓reduceIte] using (Site.incident_endpoints valid root.property).2
  have rootIndexBound : (encodeSite runs root).station.val < n + 2 := (encodeSite runs root).station.isLt
  have kBound : k ≤ 2 * (n + 1) := by
    change 2 * (encodeSite runs root).station.val ≤ 2 * (n + 1)
    omega
  have endBound : endpoint ≤ period := by
    cases d : r.forward
    · simp [endpoint, onFace, d, period]
      omega
    · simp [endpoint, onFace, d, period]
  have bottomGap : (encodeExteriorSite runs q).gluing.bottomGap = none := by
    simpa [bottomNone] using encodeSite_bottomGap runs q
  have exteriorLow := ExteriorCandidate.openContacts_lowerExterior opened origin other bottomGap
  have upperPoint : Nonempty (OpenWallPoint runs r q.val.1.x false o (c.portFeet b).1) := by
    cases b with
    | upper => simp [Site.portBottom] at bottom
    | lower =>
      have eq : q.val.1.lowerIncident = r := Option.some.inj top
      exact eq ▸ incidentWall_position valid q origin opened other false
    | opposite => exact finiteContact_position valid q origin opened false top
  have lowerFoot : (c.portFeet b).2 = c.lower := by
    cases b <;> simp [OpenCut.portFeet, Site.portBottom] at bottom ⊢
  obtain ⟨foot⟩ := upperPoint
  let rawFoot := onFace n foot.position (!r.forward)
  have footBefore : rawFoot < endpoint :=
    lowerOpening_raw_order valid mem rootPoint foot.located (by dsimp [k]; omega) leftEndpoint range.width
  have footCode : (c.portFeet b).1 = rotated period o rawFoot := foot.coordinate
  have footLt : (c.portFeet b).1 < c.lower := foot.openedBound.trans_lt exteriorLow
  have noStation {s x} (hs : openStation (word runs) exterior s = some x) :
      x ∉ Set.uIoo (c.portFeet b).1 c.lower := by
    rw [Set.uIoo_of_lt footLt]
    intro inside
    cases absolute : stationOnBoundary (word runs) s with
    | none => simp [openStation, exterior, origin, absolute] at hs
    | some raw =>
      have code : x = rotated period o raw := by simpa [openStation, exterior, origin, absolute, period, n] using hs.symm
      have order := inside.1
      rw [footCode, code] at order
      have belowEnd := raw_before_opening endBound originBound rfl footBefore (stationOnBoundary_bounds absolute).1 order
      exact foot.located.no_station_between valid mem rootPoint _ absolute
        (Set.mem_uIoo_of_lt belowEnd.1 belowEnd.2)
  have outside : c.portOther b ∉ Set.uIoo (c.portFeet b).1 (c.portFeet b).2 := by
    rw [lowerFoot]
    cases b with
    | upper => simp [Site.portBottom] at bottom
    | opposite => exact noStation (ExteriorCandidate.openContacts_station_eq opened)
    | lower =>
      cases above : q.val.1.above runs with
      | none =>
        have topGap : (encodeExteriorSite runs q).gluing.topGap = none := by
          simpa [above] using encodeSite_topGap runs q
        have outside := (ExteriorCandidate.openContacts_upper_last opened origin other topGap).2.2
        intro inside
        rw [Set.uIoo_of_lt footLt] at inside
        exact Nat.not_lt_of_ge outside.le inside.2
      | some t =>
        obtain ⟨g, gap, coord⟩ := openContacts_wallCoordinate q origin opened false above
        have spec := q.val.1.above_spec runs
        rw [above] at spec
        have aboveHeight : q.val.1.high < t.height := spec.2.1
        have sameRun : q.val.1.lowerIncident = r := Option.some.inj top
        have belowHeight := (Site.incident_runs q.property).2.2.2.height_bounds.2
        rw [sameRun] at belowHeight
        intro inside
        rw [Set.uIoo_of_lt footLt] at inside
        have order : (c.portFeet Port.lower).1 < c.upper := inside.1
        change c.upper = _ at coord
        rw [footCode, coord] at order
        have insideFace := raw_before_opening endBound originBound rfl footBefore
          (gapOnBoundary_bounds (word runs) g false).1 order
        have eq := foot.located.gap_run_between valid mem rootPoint _ gap
          (Set.mem_uIoo_of_lt insideFace.1 insideFace.2)
        exact Nat.not_lt_of_ge belowHeight (eq ▸ aboveHeight)
  have ordered : (c.portFeet b).1 < (c.portFeet b).2 := lowerFoot ▸ footLt
  have order : if q.val.1.incidentRightward then c.rightwardOrder else ¬ c.rightwardOrder := by
    apply v.rightwardOrder_of_feet b q.val.1.incidentRightward _ outside
    have direction : (if b = .opposite then !q.val.1.incidentRightward else q.val.1.incidentRightward) = false := by
      cases b <;> simpa [Site.portRightward] using qLeft
    simpa only [direction, Bool.false_eq_true, ↓reduceIte] using ordered
  refine ⟨ordered, order, ?_⟩
  intro s x hs inside
  have outside' : c.portOther (v.port port) ∉
      Set.uIoo (c.portFeet (v.port port)).1 (c.portFeet (v.port port)).2 := by
    simpa only [kind] using outside
  have hit := v.interior_between_feet outside' inside
  change x ∈ Set.uIoo (c.portFeet (v.port port)).1 (c.portFeet (v.port port)).2 at hit
  rw [kind, lowerFoot] at hit
  exact noStation hs hit

/-- The far port of the lower slit has an empty boundary arc. -/
theorem StripJoins.opening_lower_no_stations {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .lower b)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs q) (port : Fin 3) (kind : v.port port = b) :
    ∀ {s x}, openStation (word runs) (encodeSite runs root).station s = some x →
      ¬ v.cut.Interior port x :=
  (strip.opening_lower_arc valid root q leftmost v encoded port kind).2.2

/-- The far port of the lower slit determines the cyclic order at its station. -/
theorem StripJoins.opening_lower_cut_order {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .lower b)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs q) :
    if q.val.1.incidentRightward then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder := by
  obtain ⟨port, kind⟩ := v.port_surjective b
  exact (strip.opening_lower_arc valid root q leftmost v encoded port kind).2.1

/-- The far port of the lower slit starts at its upper foot on the
opened boundary and ends at its lower foot. -/
theorem StripJoins.opening_lower_feet_order {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .lower b)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs q) :
    (v.contacts.portFeet b).1 < (v.contacts.portFeet b).2 := by
  obtain ⟨port, kind⟩ := v.port_surjective b
  exact (strip.opening_lower_arc valid root q leftmost v encoded port kind).1

/-- The far port of the omitted lower strip passes both its cap test
and the empty-arc check used for station accounting. -/
theorem StripJoins.opening_lower_verified {runs : List Run} (valid : RayDiagram.check runs = true)
    (root q : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0) {b : Port}
    (strip : StripJoins runs root.val.1 q.val.1 .lower b)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs q) (covered : v.covered = q.val.1.cutCovered runs)
    (port : Fin 3) (kind : v.port port = b) :
    checkCap (word runs) (encodeSite runs root).station v.state (v.port port) = true ∧
      ∀ {s x}, openStation (word runs) (encodeSite runs root).station s = some x →
        ¬ v.cut.Interior port x := by
  have right := Site.incidentRightward_at_opening valid root leftmost
  have left : q.val.1.portRightward b = false := by simpa [Site.portRightward, right] using strip.direction
  have lower := (Site.contacts_at_opening valid root leftmost).2
  have range : GapRange runs (some root.val.1.lowerIncident) none root.val.1.x q.val.1.x := by
    simpa [Site.portRightward, Site.portTop, Site.portBottom, lower, right] using strip.range
  have checked := range.exposed.checkCapAtOpening valid root q b leftmost range.width left
    strip.top (strip.bottom.trans lower)
  have state : v.state = encodeSiteState runs q := by simp [Prepared.state, encoded, covered, encodeSiteState]
  exact ⟨by simpa [state, kind] using checked, strip.opening_lower_no_stations valid root q leftmost v encoded port kind⟩

/-- After discarding the lower opening strip, each prepared diagram port
either passes its cap and empty-arc checks or has a retained geometric
strip to a neighbouring station port. -/
theorem preparedPort_cap_or_retainedStrip {runs : List Run} (valid : check runs = true)
    (root p : {p // p ∈ indexedSites runs}) (leftmost : stationRank runs root.val.1.x = 0)
    (v : Prepared (word runs) (encodeSite runs root).station)
    (encoded : v.candidate = encodeExteriorSite runs p) (covered : v.covered = p.val.1.cutCovered runs)
    (port : Fin 3) :
    (checkCap (word runs) (encodeSite runs root).station v.state (v.port port) = true ∧
      ∀ {s x}, openStation (word runs) (encodeSite runs root).station s = some x → ¬ v.cut.Interior port x) ∨
      ∃ q : {p // p ∈ indexedSites runs}, ∃ b,
        StripJoins runs p.val.1 q.val.1 (v.port port) b ∧
          ¬ (p = root ∧ v.port port = .lower) ∧ ¬ (q = root ∧ b = .lower) := by
  by_cases fromSlit : p = root ∧ v.port port = .lower
  · obtain ⟨same, lowerPort⟩ := fromSlit
    subst p
    have exterior := (stationRank_zero_iff runs _).mp leftmost
    have checked := checkCap_of_extreme valid root (encodeSite runs root).station .lower
      (Or.inl exterior) (Or.inr ⟨rfl, rfl⟩)
    have state : v.state = encodeSiteState runs root := by simp [Prepared.state, encoded, covered, encodeSiteState]
    obtain ⟨above, below⟩ := Site.contacts_at_opening valid root leftmost
    have top : v.candidate.gluing.topGap = none := by simpa [encoded, above] using encodeSite_topGap runs root
    have bottom : v.candidate.gluing.bottomGap = none := by simpa [encoded, below] using encodeSite_bottomGap runs root
    have station : v.candidate.station = (encodeSite runs root).station := by rw [encoded]; rfl
    exact Or.inl ⟨by simpa [state, lowerPort] using checked,
      v.exteriorCap_no_stations top bottom (Or.inr ⟨lowerPort, station⟩)⟩
  · rcases preparedPort_cap_or_strip valid p v encoded covered port with cap | ⟨q, b, strip⟩
    · exact Or.inl cap
    · by_cases toSlit : q = root ∧ b = .lower
      · obtain ⟨same, lowerPort⟩ := toSlit
        subst q
        subst b
        exact Or.inl (strip.symm.opening_lower_verified valid root p leftmost v encoded covered port rfl)
      · exact Or.inr ⟨q, b, strip, fromSlit, toSlit⟩

end MapFolding.RayDiagram
