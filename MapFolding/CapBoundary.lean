import MapFolding.BoundaryPosition
import MapFolding.StripOrder

/-! The inside face of a turn contributes an empty boundary interval
to the finite cap that terminates there. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- A window over the inside face of two runs joined at a turn. Its
endpoints can be marker gaps or the outer endpoints of those runs. -/
private structure InnerTurnWindow (runs : List Run) (a b : Run) (i l r : Nat) : Prop where
  incoming : ∃ first, gapIndex a a.start runs = some first ∧ 2 * first ≤ l
  outgoing : ∃ last, gapIndex b b.finish runs = some last ∧ r ≤ 2 * (last + 1)
  across : l < 2 * i ∧ 2 * i < r

private theorem InnerTurnWindow.of_positions {runs : List Run} (valid : check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    {x y l r : Nat} (left : a.TraversalPosition runs x l) (right : b.TraversalPosition runs y r)
    (before : x ≠ a.finish) (after : y ≠ a.finish) : InnerTurnWindow runs a b i l r := by
  obtain ⟨pre, post, eq, index⟩ := indexedSites_shape turn
  have joined := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, post, eq⟩)
  have equal : a.finish = b.start := by simp [joins] at joined; exact joined.1.1
  obtain ⟨finishA, startB, _⟩ := indexedTurn_word_gaps valid turn
  have memA : a ∈ runs := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  have memB : b ∈ runs := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨first, startA⟩ := gapIndex_exists memA a.start
  obtain ⟨last, finishB⟩ := gapIndex_exists memB b.finish
  have lo := left.bounds valid memA startA finishA
  have hi := right.bounds valid memB (equal ▸ startB) finishB
  have lEnds := lo.2.2.2 before
  have rStarts := hi.2.2.1 (by simpa [← equal] using after)
  exact ⟨⟨first, startA, lo.1⟩, ⟨last, finishB, hi.2.1⟩, by omega, rStarts⟩

private theorem InnerTurnWindow.inside_coordinates {runs : List Run} {a b : Run} {i l r k : Nat}
    (w : InnerTurnWindow runs a b i l r) {inner f : Bool} (bound : k ≤ 2 * ((word runs).length + 1))
    (inside : onFace (word runs).length k f ∈
      Set.uIoo (onFace (word runs).length l inner) (onFace (word runs).length r inner)) :
    inner = f ∧ l < k ∧ k < r := by
  obtain ⟨last, finish, hi⟩ := w.outgoing
  have lastBound := gapIndex_bound finish
  have ⟨lo, h⟩ := w.across
  obtain ⟨side, directed⟩ := onFace_between
    (by omega : l ≤ 2 * ((word runs).length + 1))
    (by omega : r ≤ 2 * ((word runs).length + 1)) bound inside
  rw [Set.uIoo_of_lt (show l < r by omega), Set.mem_Ioo] at directed
  exact ⟨side, directed⟩

private theorem InnerTurnWindow.no_station {runs : List Run} (valid : check runs = true)
    {a b : Run} {i l r : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (w : InnerTurnWindow runs a b i l r)
    {s : Fin ((word runs).length + 2)} {raw : Nat} (station : stationOnBoundary (word runs) s = some raw) :
    let inner := if b.height < a.height then !a.forward else a.forward
    raw ∉ Set.uIoo (onFace (word runs).length l inner) (onFace (word runs).length r inner) := by
  let n := (word runs).length
  let inner := if b.height < a.height then !a.forward else a.forward
  change raw ∉ Set.uIoo (onFace n l inner) (onFace n r inner)
  intro inside
  obtain ⟨pre, post, eq, indexed⟩ := indexedSites_shape turn
  obtain ⟨finishA, startB, wordTurn⟩ := indexedTurn_word_gaps valid turn
  have memA : a ∈ runs := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  have memB : b ∈ runs := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨first, startA, lower⟩ := w.incoming
  obtain ⟨last, finishB, upper⟩ := w.outgoing
  have sBound := s.isLt
  have coordBound : 2 * s.val ≤ 2 * (n + 1) := by omega
  obtain ⟨f, rawEq⟩ := stationOnBoundary_onFace station
  have ⟨_, after, before⟩ := w.inside_coordinates coordBound (rawEq ▸ inside)
  have site := stationOnBoundary_exists.mpr ⟨raw, station⟩
  have index : s.val = i := by
    rcases Nat.lt_trichotomy s.val i with left | same | right
    · exact (no_station_between_gapIndices valid memA startA finishA site (by omega) (by omega)).elim
    · exact same
    · exact (no_station_between_gapIndices valid memB startB finishB site right (by omega)).elim
  have notFirst : s ≠ 0 := by
    intro first
    have zero : s.val = 0 := by simp [first]
    omega
  have iNotLast : i ≠ (word runs).length + 1 := by
    have bounded := gapIndex_bound startB
    omega
  have heading := goingRight_of_gapIndex valid memA finishA
  have otherFace : raw = onFace n (2 * s.val) (!inner) := by
    by_cases east : b.height < a.height <;>
      simpa [stationOnBoundary, notFirst, iNotLast, index, wordTurn, heading, inner, n, east] using station.symm
  have same := (w.inside_coordinates coordBound (otherFace ▸ inside)).1
  cases d : inner <;> simp [d] at same

private theorem InnerTurnWindow.gap_run {runs : List Run} (valid : check runs = true)
    {a b : Run} {i l r : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (w : InnerTurnWindow runs a b i l r)
    {t : Run} {x : Nat} {g : Fin ((word runs).length + 1)} (gap : gapIndex t x runs = some g.val)
    {inner f : Bool} (inside : onFace (word runs).length (2 * g.val + 1) f ∈
      Set.uIoo (onFace (word runs).length l inner) (onFace (word runs).length r inner)) :
    t = a ∨ t = b := by
  have bound := g.isLt
  have ⟨_, after, before⟩ := w.inside_coordinates
    (by omega : 2 * g.val + 1 ≤ 2 * ((word runs).length + 1)) inside
  obtain ⟨first, startA, lower⟩ := w.incoming
  obtain ⟨last, finishB, upper⟩ := w.outgoing
  obtain ⟨finishA, startB, _⟩ := indexedTurn_word_gaps valid turn
  by_cases left : g.val < i
  · exact Or.inl (gapIndex_run_of_between startA finishA gap (by omega) (by omega)).symm
  · exact Or.inr (gapIndex_run_of_between startB finishB gap (by omega) (by omega)).symm

private theorem finiteCap_wall_interval {runs : List Run} (valid : check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs) {x u l : Nat}
    {exterior : Fin ((word runs).length + 2)} {o : Nat}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (up : OpenWallPoint runs (Site.turn a b).upperIncident x false o u)
    (low : OpenWallPoint runs (Site.turn a b).lowerIncident x true o l)
    (upPos : 1 < u) (lowPos : 1 < l) (notAtTurn : x ≠ a.finish) :
    (if a.forward then l < u else u < l) ∧
    (∀ {s y}, openStation (word runs) exterior s = some y → y ∉ Set.uIoo u l) ∧
    (∀ {t y} {g : Fin ((word runs).length + 1)}, gapIndex t y runs = some g.val → ∀ above,
      rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) g above) ∈ Set.uIoo u l →
        t = a ∨ t = b) := by
  let n := (word runs).length
  let period := 4 * (n + 1)
  let before := if b.height < a.height then up.position else low.position
  let after := if b.height < a.height then low.position else up.position
  let inner := if b.height < a.height then !a.forward else a.forward
  let rawUp := onFace n up.position (!(Site.turn a b).upperIncident.forward)
  let rawLow := onFace n low.position (Site.turn a b).lowerIncident.forward
  obtain ⟨pre, post, eq, _⟩ := indexedSites_shape turn
  have adjacent := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, post, eq⟩)
  have different : a.forward ≠ b.forward := by simp [joins] at adjacent; exact adjacent.1.2
  have reverse : b.forward = !a.forward := by
    cases ha : a.forward <;> cases hb : b.forward <;> simp [ha, hb] at different ⊢
  have win : InnerTurnWindow runs a b i before after := by
    by_cases east : b.height < a.height
    · have hA : a.TraversalPosition runs x before := by simpa [before, Site.upperIncident, east] using up.located
      have hB : b.TraversalPosition runs x after := by simpa [after, Site.lowerIncident, east] using low.located
      exact InnerTurnWindow.of_positions valid turn hA hB notAtTurn notAtTurn
    · have hA : a.TraversalPosition runs x before := by simpa [before, Site.lowerIncident, east] using low.located
      have hB : b.TraversalPosition runs x after := by simpa [after, Site.upperIncident, east] using up.located
      exact InnerTurnWindow.of_positions valid turn hA hB notAtTurn notAtTurn
  have interval : Set.uIoo rawUp rawLow =
      Set.uIoo (onFace n before inner) (onFace n after inner) := by
    by_cases east : b.height < a.height
    · simp [rawUp, rawLow, Site.upperIncident, Site.lowerIncident, before, after, inner, east, reverse]
    · simp [rawUp, rawLow, Site.upperIncident, Site.lowerIncident, before, after, inner, east, reverse, Set.uIoo_comm]
  have upCode : u = rotated period o rawUp := up.coordinate
  have lowCode : l = rotated period o rawLow := low.coordinate
  have upBound : rawUp ≤ period := up.bounded
  have lowBound : rawLow ≤ period := low.bounded
  have upNe : o ≠ rawUp := fun h => by simp [upCode, ← h, rotated] at upPos
  have lowNe : o ≠ rawLow := fun h => by simp [lowCode, ← h, rotated] at lowPos
  have outside : o ∉ Set.uIoo rawUp rawLow := by
    rw [interval]
    exact win.no_station valid turn origin
  have unrotate {y : Nat} (bound : y ≤ period) :
      rotated period o y ∈ Set.uIoo u l ↔ y ∈ Set.uIoo (onFace n before inner) (onFace n after inner) := by
    rw [upCode, lowCode, rotated_uIoo_iff upBound lowBound bound (stationOnBoundary_bounds origin).1 upNe lowNe outside,
      interval]
  have step := win.across.1.trans win.across.2
  have rawOrder : if a.forward then rawLow < rawUp else rawUp < rawLow := by
    have upBound := up.located.position_le
    have lowBound := low.located.position_le
    by_cases east : b.height < a.height <;> cases d : a.forward <;>
      simp [before, after, east] at step <;>
      simp [rawUp, rawLow, n, Site.upperIncident, Site.lowerIncident, onFace, east, reverse, d] <;>
      omega
  have originBound := (stationOnBoundary_bounds origin).1
  have forward := rotated_le_iff originBound upNe lowNe outside
  have backward := rotated_le_iff originBound lowNe upNe (by rwa [Set.uIoo_comm])
  rw [← upCode, ← lowCode] at forward backward
  refine ⟨?_, ?_, ?_⟩
  · cases dir : a.forward
    · have lt : rawUp < rawLow := by simpa [dir] using rawOrder
      exact lt_of_not_ge (fun h => (not_le_of_gt lt) (backward.mp h))
    · have lt : rawLow < rawUp := by simpa [dir] using rawOrder
      exact lt_of_not_ge (fun h => (not_le_of_gt lt) (forward.mp h))
  · intro s y opened inside
    cases absolute : stationOnBoundary (word runs) s with
    | none => simp [openStation, origin, absolute] at opened
    | some raw =>
      have code : y = rotated period o raw := by simpa [openStation, period, n, origin, absolute] using opened.symm
      exact win.no_station valid turn absolute ((unrotate (stationOnBoundary_bounds absolute).1.le).mp (code ▸ inside))
  · intro t y g gap above inside
    have position := (unrotate (gapOnBoundary_bounds (word runs) g above).1.le).mp inside
    exact win.gap_run valid turn gap position

/-- No station lies between two points on the inside face of consecutive
runs at a turn. The turn itself belongs to the other face. -/
theorem station_notMem_innerTurnArc {runs : List Run} (valid : check runs = true)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    {x y : Nat} {ga gb : Fin ((word runs).length + 1)}
    (gapA : gapIndex a x runs = some ga.val) (gapB : gapIndex b y runs = some gb.val)
    {s : Fin ((word runs).length + 2)} {raw : Nat} (station : stationOnBoundary (word runs) s = some raw) :
    let inner := if b.height < a.height then !a.forward else a.forward
    raw ∉ Set.uIoo (onFace (word runs).length (2 * ga.val + 1) inner)
      (onFace (word runs).length (2 * gb.val + 1) inner) := by
  obtain ⟨pre, post, eq, indexed⟩ := indexedSites_shape turn
  obtain ⟨finishA, startB, _⟩ := indexedTurn_word_gaps valid turn
  have memA : a ∈ runs := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  have memB : b ∈ runs := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have adjacent := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, post, eq⟩)
  have join : a.finish = b.start := by simp [joins] at adjacent; exact adjacent.1.1
  have startB' := join ▸ startB
  obtain ⟨first, startA⟩ := gapIndex_exists memA a.start
  obtain ⟨last, finishB⟩ := gapIndex_exists memB b.finish
  obtain ⟨loA, hiA⟩ := gapIndex_traversal_bounds valid memA gapA startA finishA
  obtain ⟨loB, hiB⟩ := gapIndex_traversal_bounds valid memB gapB startB' finishB
  have w : InnerTurnWindow runs a b i (2 * ga.val + 1) (2 * gb.val + 1) :=
    ⟨⟨first, startA, by omega⟩, ⟨last, finishB, by omega⟩, by omega, by omega⟩
  exact w.no_station valid turn station

private theorem finiteContact_not_opening {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (above : Bool) {r : Run}
    (contact : (if above then p.val.1.below runs else p.val.1.above runs) = some r) :
    (encodeExteriorSite runs p).station ≠ exterior := by
  intro atRoot
  obtain ⟨point⟩ := finiteContact_position valid p origin opened above contact
  have coords := ExteriorCandidate.openContacts_at_opening opened atRoot
  cases above
  · have bound := point.openedBound
    simp [coords, OpenCut.wallContact] at bound
  · have nonzero : 0 < c.wallContact true := by
      rw [point.coordinate]
      unfold rotated
      split <;> omega
    simp [coords, OpenCut.wallContact] at nonzero

private theorem otherContact_outside_window {runs : List Run}
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (other : (encodeExteriorSite runs p).station ≠ exterior)
    (above : Bool) {a b : Run} {u l : Nat}
    (upBound : u ≤ 4 * ((word runs).length + 1)) (lowBound : l ≤ 4 * ((word runs).length + 1))
    (foreign : ∀ {t}, (if above then p.val.1.below runs else p.val.1.above runs) = some t →
      t ≠ a ∧ t ≠ b)
    (inWindow : ∀ {t y} {g : Fin ((word runs).length + 1)}, gapIndex t y runs = some g.val → ∀ side,
      rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) g side) ∈ Set.uIoo u l →
        t = a ∨ t = b) : c.wallContact above ∉ Set.uIoo u l := by
  intro inside
  cases contact : (if above then p.val.1.below runs else p.val.1.above runs) with
  | none =>
    have outside : 4 * ((word runs).length + 1) < c.wallContact above := by
      cases above
      · change p.val.1.above runs = none at contact
        have absent : (encodeSite runs p).topGap = none := by
          simpa [contact] using encodeSite_topGap runs p
        exact (ExteriorCandidate.openContacts_upper_last opened origin other (by simpa using absent)).1
      · change p.val.1.below runs = none at contact
        have absent : (encodeSite runs p).bottomGap = none := by
          simpa [contact] using encodeSite_bottomGap runs p
        exact ExteriorCandidate.openContacts_lowerExterior opened origin other (by simpa using absent)
    rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at inside
    omega
  | some t =>
    obtain ⟨g, gap, coord⟩ := openContacts_wallCoordinate p origin opened above contact
    have ⟨na, nb⟩ := foreign contact
    rw [coord] at inside
    exact (inWindow gap above inside).elim na nb

private theorem finiteCap_wall_points {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (port : Port) {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (top : p.val.1.portTop runs port = some (Site.turn a b).upperIncident)
    (bottom : p.val.1.portBottom runs port = some (Site.turn a b).lowerIncident)
    (notAtTurn : p.val.1.x ≠ a.finish) :
    (let feet := c.portFeet port
      if a.forward then feet.2 < feet.1 else feet.1 < feet.2) ∧
    (∀ {s y}, openStation (word runs) exterior s = some y →
      y ∉ Set.uIoo (c.portFeet port).1 (c.portFeet port).2) ∧
    c.portOther port ∉ Set.uIoo (c.portFeet port).1 (c.portFeet port).2 := by
  let upper := (Site.turn a b).upperIncident
  let lower := (Site.turn a b).lowerIncident
  have capOrder : lower.height < upper.height := Site.turn_height_lt valid turn
  have points : Nonempty (OpenWallPoint runs upper p.val.1.x false o (c.portFeet port).1 ×
      OpenWallPoint runs lower p.val.1.x true o (c.portFeet port).2) ∧
      (encodeExteriorSite runs p).station ≠ exterior := by
    cases port with
    | upper =>
      have contact : p.val.1.above runs = some upper := top
      have incident : p.val.1.upperIncident = lower := Option.some.inj bottom
      have other := finiteContact_not_opening valid p origin opened false contact
      obtain ⟨up⟩ := finiteContact_position valid p origin opened false contact
      obtain ⟨lo⟩ := incidentWall_position valid p origin opened other true
      exact ⟨⟨⟨up, incident ▸ lo⟩⟩, other⟩
    | lower =>
      have contact : p.val.1.below runs = some lower := bottom
      have incident : p.val.1.lowerIncident = upper := Option.some.inj top
      have other := finiteContact_not_opening valid p origin opened true contact
      obtain ⟨lo⟩ := finiteContact_position valid p origin opened true contact
      obtain ⟨up⟩ := incidentWall_position valid p origin opened other false
      exact ⟨⟨⟨incident ▸ up, lo⟩⟩, other⟩
    | opposite =>
      have highContact : p.val.1.above runs = some upper := top
      have lowContact : p.val.1.below runs = some lower := bottom
      obtain ⟨up⟩ := finiteContact_position valid p origin opened false highContact
      obtain ⟨lo⟩ := finiteContact_position valid p origin opened true lowContact
      exact ⟨⟨⟨up, lo⟩⟩, finiteContact_not_opening valid p origin opened false highContact⟩
  obtain ⟨⟨up, low⟩, other⟩ := points
  obtain ⟨stationPos, upperPos, lowerPos⟩ := ExteriorCandidate.openContacts_other_bounds opened other
  have uPos : 1 < (c.portFeet port).1 := by cases port <;> first | exact upperPos.1 | exact stationPos.1
  have lPos : 1 < (c.portFeet port).2 := by cases port <;> first | exact lowerPos.1 | exact stationPos.1
  obtain ⟨order, noStations, gapOwners⟩ := finiteCap_wall_interval valid turn origin up low uPos lPos notAtTurn
  refine ⟨order, fun hs => noStations hs, ?_⟩
  have aboveForeign {t : Run} (h : p.val.1.above runs = some t) (same : p.val.1.lowerIncident = upper) :
      t ≠ a ∧ t ≠ b := by
    have spec := p.val.1.above_spec runs
    rw [h] at spec
    have elevated := spec.2.1
    have atLower := (Site.incident_runs p.property).2.2.2.height_bounds.2
    rw [same] at atLower
    have aboveUpper : upper.height < t.height := atLower.trans_lt elevated
    have aboveLower := capOrder.trans aboveUpper
    by_cases east : b.height < a.height <;>
      simp [upper, lower, Site.upperIncident, Site.lowerIncident, east] at aboveUpper aboveLower <;>
      exact ⟨fun eq => by simp [eq] at aboveUpper aboveLower, fun eq => by simp [eq] at aboveUpper aboveLower⟩
  have belowForeign {t : Run} (h : p.val.1.below runs = some t) (same : p.val.1.upperIncident = lower) :
      t ≠ a ∧ t ≠ b := by
    have spec := p.val.1.below_spec runs
    rw [h] at spec
    have depressed := spec.2.1
    have atUpper := (Site.incident_runs p.property).2.2.1.height_bounds.1
    rw [same] at atUpper
    have belowLower : t.height < lower.height := depressed.trans_le atUpper
    have belowUpper := belowLower.trans capOrder
    by_cases east : b.height < a.height <;>
      simp [upper, lower, Site.upperIncident, Site.lowerIncident, east] at belowUpper belowLower <;>
      exact ⟨fun eq => by simp [eq] at belowUpper belowLower, fun eq => by simp [eq] at belowUpper belowLower⟩
  cases port with
  | upper =>
    have incident : p.val.1.upperIncident = lower := Option.some.inj bottom
    exact otherContact_outside_window p origin opened other true up.openedBound low.openedBound
      (fun h => belowForeign h incident) gapOwners
  | lower =>
    have incident : p.val.1.lowerIncident = upper := Option.some.inj top
    exact otherContact_outside_window p origin opened other false up.openedBound low.openedBound
      (fun h => aboveForeign h incident) gapOwners
  | opposite => exact noStations (ExteriorCandidate.openContacts_station_eq opened)

/-- An opposite port facing a finite cap has no station to account for.
Its two finite contacts enclose only the inside face of the cap's turn. -/
theorem oppositeCap_no_stations {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    {port : Fin 3} (opposite : v.port port = .opposite)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (above : p.val.1.above runs = some (Site.turn a b).upperIncident)
    (below : p.val.1.below runs = some (Site.turn a b).lowerIncident) :
    ∀ {s x}, openStation (word runs) exterior s = some x → ¬ v.cut.Interior port x := by
  have notAtTurn : p.val.1.x ≠ a.finish := by
    intro x
    have pMem : p.val.1 ∈ Site.ofRuns runs := by
      rw [← indexedSites_sites]
      exact List.mem_map_of_mem p.property
    have turnMem : Site.turn a b ∈ Site.ofRuns runs := by
      rw [← indexedSites_sites]
      exact List.mem_map_of_mem turn
    have same := Site.eq_of_x_eq valid pMem turnMem x
    have spec := p.val.1.above_spec runs
    rw [above, ← same] at spec
    have height := spec.2.1
    rw [Site.height_upperIncident] at height
    exact Nat.lt_irrefl _ height
  have opened := v.contacts_eq
  rw [encoded] at opened
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at opened
  | some o =>
    obtain ⟨_, empty, outside⟩ := finiteCap_wall_points valid p origin opened .opposite turn above below notAtTurn
    intro s x hs interior
    have h : v.contacts.portOther (v.port port) ∉
        Set.uIoo (v.contacts.portFeet (v.port port)).1 (v.contacts.portFeet (v.port port)).2 := by
      simpa only [opposite] using outside
    exact empty hs (by simpa only [opposite] using v.interior_between_feet h interior)

/-- A traced finite cap at an opposite port passes the cap check and
leaves no station for that inactive port to account for. -/
theorem oppositeCap_verified {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    (covered : v.covered = p.val.1.cutCovered runs)
    {port : Fin 3} (opposite : v.port port = .opposite)
    {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (direction : p.val.1.portRightward .opposite = a.forward)
    (above : p.val.1.above runs = some (Site.turn a b).upperIncident)
    (below : p.val.1.below runs = some (Site.turn a b).lowerIncident)
    (range : let t := (Site.turn a b).upperIncident
      let r := (Site.turn a b).lowerIncident
      if a.forward then GapRange runs (some t) (some r) p.val.1.x a.finish
      else GapRange runs (some t) (some r) a.finish p.val.1.x) :
    checkCap (word runs) exterior v.state (v.port port) = true ∧
      ∀ {s x}, openStation (word runs) exterior s = some x → ¬ v.cut.Interior port x := by
  have checked := GapRange.checkEncodedCap valid p .opposite turn direction above below range
  have state : v.state = encodeSiteState runs p := by simp [Prepared.state, encoded, covered, encodeSiteState]
  exact ⟨by simp [state, opposite, checkCap, checked],
    oppositeCap_no_stations valid p v encoded opposite turn above below⟩

/-- The inside face of a finite cap traverses its port from the
departure foot to the arrival foot. -/
theorem finiteCap_feet_order {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    (port : Port) {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (cap : StripEndsAtCap runs p.val.1 port a b) :
    let feet := v.contacts.portFeet port
    if p.val.1.portRightward port then feet.2 < feet.1 else feet.1 < feet.2 := by
  have opened := v.contacts_eq
  rw [encoded] at opened
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at opened
  | some o =>
    rw [cap.direction]
    exact (finiteCap_wall_points valid p origin opened port turn cap.top cap.bottom cap.distinct).1

/-- Any finite cap fixes the cyclic order of its station's three cut
points. Its directed port follows the inner face of the far turn. -/
theorem finiteCap_cut_order {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    (port : Port) {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (direction : p.val.1.portRightward port = a.forward)
    (top : p.val.1.portTop runs port = some (Site.turn a b).upperIncident)
    (bottom : p.val.1.portBottom runs port = some (Site.turn a b).lowerIncident)
    (notAtTurn : p.val.1.x ≠ a.finish) :
    if p.val.1.incidentRightward then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder := by
  have opened := v.contacts_eq
  rw [encoded] at opened
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at opened
  | some o =>
    obtain ⟨order, _, outside⟩ := finiteCap_wall_points valid p origin opened port turn top bottom notAtTurn
    apply v.rightwardOrder_of_feet port p.val.1.incidentRightward _ outside
    rw [← direction] at order
    cases port <;> exact order

/-- A traced finite cap passes its cap test and its port contains no
station. A wall may start at a finite contact or at the station itself. -/
theorem finiteCap_verified {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    (covered : v.covered = p.val.1.cutCovered runs)
    (port : Fin 3) {a b : Run} {i : Nat} (turn : (.turn a b, i) ∈ indexedSites runs)
    (direction : p.val.1.portRightward (v.port port) = a.forward)
    (top : p.val.1.portTop runs (v.port port) = some (Site.turn a b).upperIncident)
    (bottom : p.val.1.portBottom runs (v.port port) = some (Site.turn a b).lowerIncident)
    (range : let t := (Site.turn a b).upperIncident
      let r := (Site.turn a b).lowerIncident
      if a.forward then GapRange runs (some t) (some r) p.val.1.x a.finish
      else GapRange runs (some t) (some r) a.finish p.val.1.x) :
    checkCap (word runs) exterior v.state (v.port port) = true ∧
      ∀ {s x}, openStation (word runs) exterior s = some x → ¬ v.cut.Interior port x := by
  have checked := GapRange.checkEncodedCap valid p (v.port port) turn direction top bottom range
  have state : v.state = encodeSiteState runs p := by simp [Prepared.state, encoded, covered, encodeSiteState]
  refine ⟨by simp [state, checkCap, checked], ?_⟩
  have notAtTurn : p.val.1.x ≠ a.finish := by
    cases h : a.forward
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at range
      exact Nat.ne_of_gt range.width
    · simp only [h, ↓reduceIte] at range
      exact Nat.ne_of_lt range.width
  have opened := v.contacts_eq
  rw [encoded] at opened
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at opened
  | some o =>
    obtain ⟨_, empty, outside⟩ := finiteCap_wall_points valid p origin opened (v.port port) turn top bottom notAtTurn
    intro s x hs interior
    exact empty hs (v.interior_between_feet outside interior)

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

/-- The empty side of an extreme station and the omitted lower port at
the opening do not contain stations on the opened boundary. -/
theorem Prepared.exteriorCap_no_stations {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) {port : Fin 3}
    (upper : v.candidate.gluing.topGap = none) (lower : v.candidate.gluing.bottomGap = none)
    (cap : v.port port = .opposite ∨ (v.port port = .lower ∧ v.candidate.station = exterior)) :
    ∀ {s x}, openStation word exterior s = some x → ¬ v.cut.Interior port x := by
  intro s x hs inside
  obtain ⟨pos, bounded⟩ := openStation_bounds hs
  have sorted := v.cut_eq
  by_cases atRoot : v.candidate.station = exterior
  · let high := 4 * (word.length + 1) + 2 * (word.length + 2)
    have hb : 1 < high := by dsimp [high]; omega
    have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq atRoot
    have cut : (OpenCut.mk 1 high 0).boundaryCut = some ⟨0, 1, high, by decide, hb⟩ := by
      simp [OpenCut.boundaryCut, hb, hb.le]
    rw [coords] at sorted
    change (OpenCut.mk 1 high 0).boundaryCut = some v.cut at sorted
    rw [cut] at sorted
    have eq := (Option.some.inj sorted).symm
    rcases BoundaryCut.cases_port port with rfl | rfl | rfl
    · simp [eq, BoundaryCut.Interior] at inside
      omega
    · simp [Prepared.port, eq, coords, high, atRoot] at cap
    · simp [eq, BoundaryCut.Interior] at inside
      dsimp [high] at inside
      omega
  · cases origin : stationOnBoundary word exterior with
    | none =>
      have opened := v.contacts_eq
      simp [ExteriorCandidate.openContacts, origin] at opened
    | some o =>
      obtain ⟨up, sc, lc⟩ := ExteriorCandidate.openContacts_upper_last v.contacts_eq origin atRoot upper
      have lo := ExteriorCandidate.openContacts_lowerExterior v.contacts_eq origin atRoot lower
      have st := (openStation_bounds (ExteriorCandidate.openContacts_station_eq v.contacts_eq)).2
      have sl : v.contacts.station < v.contacts.lower := st.trans_lt lo
      have cut : v.contacts.boundaryCut = some ⟨v.contacts.station, v.contacts.lower, v.contacts.upper, sl, lc⟩ := by
        simp [OpenCut.boundaryCut, Nat.min_eq_left sl.le, Nat.min_eq_right lc.le,
          Nat.max_eq_right sl.le, Nat.max_eq_left lc.le, Nat.min_eq_left sc.le,
          Nat.max_eq_right sc.le, sl, lc]
      rw [cut] at sorted
      have eq := (Option.some.inj sorted).symm
      rcases BoundaryCut.cases_port port with rfl | rfl | rfl
      · simp [Prepared.port, eq, atRoot, ne_of_lt sc, ne_of_lt lc] at cap
      · simp [eq, BoundaryCut.Interior] at inside
        omega
      · simp [Prepared.port, eq, atRoot] at cap

end MapFolding.GluingCandidate

namespace MapFolding.RayDiagram

open GluingCandidate

/-- Each prepared diagram port either passes the cap and empty-arc
checks or has a geometric strip to another station. -/
theorem preparedPort_cap_or_strip {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)}
    (v : Prepared (word runs) exterior) (encoded : v.candidate = encodeExteriorSite runs p)
    (covered : v.covered = p.val.1.cutCovered runs) (port : Fin 3) :
    (checkCap (word runs) exterior v.state (v.port port) = true ∧
      ∀ {s x}, openStation (word runs) exterior s = some x → ¬ v.cut.Interior port x) ∨
      ∃ q : {p // p ∈ indexedSites runs}, ∃ b, StripJoins runs p.val.1 q.val.1 (v.port port) b := by
  let a := v.port port
  rcases Site.tracePort_cases valid p a with ⟨r, t, i, turn, cap⟩ | strip | ⟨top, bottom⟩
  · exact Or.inl (finiteCap_verified valid p v encoded covered port turn cap.direction cap.top cap.bottom cap.geometry)
  · exact Or.inr strip
  · have opposite : a = .opposite := by
      cases h : a <;> simp [h, Site.portTop, Site.portBottom] at top bottom ⊢
    have upper : p.val.1.above runs = none := by simpa [opposite, Site.portTop] using top
    have lower : p.val.1.below runs = none := by simpa [opposite, Site.portBottom] using bottom
    have upperCode : v.candidate.gluing.topGap = none := by
      simpa [encoded, upper] using encodeSite_topGap runs p
    have lowerCode : v.candidate.gluing.bottomGap = none := by
      simpa [encoded, lower] using encodeSite_bottomGap runs p
    have state : v.state = encodeSiteState runs p := by simp [Prepared.state, encoded, covered, encodeSiteState]
    refine Or.inl ⟨?_, v.exteriorCap_no_stations upperCode lowerCode (Or.inl opposite)⟩
    rw [state]
    exact Site.checkPort_unbounded valid p a exterior top bottom

end MapFolding.RayDiagram
