import MapFolding.LowerOpening

/-! Boundary intervals of a strip retained by the gluing tree. The lower
wall follows the boundary to the right, and the upper wall to the left. -/

namespace MapFolding.RayDiagram

open GluingCandidate

theorem upperWall_position {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (other : (encodeExteriorSite runs p).station ≠ exterior) (port : Port) {r : Run}
    (wall : p.val.1.portTop runs port = some r) :
    Nonempty (OpenWallPoint runs r p.val.1.x false o (c.portFeet port).1) := by
  cases port with
  | upper | opposite => exact finiteContact_position valid p origin opened false wall
  | lower =>
    have eq : p.val.1.lowerIncident = r := Option.some.inj wall
    exact eq ▸ incidentWall_position valid p origin opened other false

theorem lowerWall_position {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (other : (encodeExteriorSite runs p).station ≠ exterior) (port : Port) {r : Run}
    (wall : p.val.1.portBottom runs port = some r) :
    Nonempty (OpenWallPoint runs r p.val.1.x true o (c.portFeet port).2) := by
  cases port with
  | lower | opposite => exact finiteContact_position valid p origin opened true wall
  | upper =>
    have eq : p.val.1.upperIncident = r := Option.some.inj wall
    exact eq ▸ incidentWall_position valid p origin opened other true

namespace OpenWallPoint

variable {runs : List Run} {r : Run} {x y a b origin : Nat} {above : Bool}

def raw (point : OpenWallPoint runs r x above origin a) : Nat :=
  onFace (word runs).length point.position (if above then r.forward else !r.forward)

private theorem origin_ne (point : OpenWallPoint runs r x above origin a) (positive : 1 < a) :
    origin ≠ point.raw := by
  intro h
  rw [show a = rotated (4 * ((word runs).length + 1)) origin point.raw from point.coordinate, ← h] at positive
  simp [rotated] at positive

theorem opened_between_iff (valid : check runs = true) (mem : r ∈ runs)
    (left : OpenWallPoint runs r x above origin a) (right : OpenWallPoint runs r y above origin b)
    (pa : 1 < a) (pb : 1 < b)
    {root : Fin ((word runs).length + 2)} (rootCode : stationOnBoundary (word runs) root = some origin)
    {z : Nat} (bound : z ≤ 4 * ((word runs).length + 1)) :
    rotated (4 * ((word runs).length + 1)) origin z ∈ Set.uIoo a b ↔ z ∈ Set.uIoo left.raw right.raw := by
  have outside := left.located.no_station_between valid mem right.located
    (if above then r.forward else !r.forward) rootCode
  have h := rotated_uIoo_iff left.bounded right.bounded bound (stationOnBoundary_bounds rootCode).1
    (left.origin_ne pa) (right.origin_ne pb) outside
  rwa [← left.coordinate, ← right.coordinate] at h

/-- A finite wall points in the direction of increasing horizontal
coordinates on the upper face, and in the reverse direction on the
lower face. -/
theorem ordered (valid : check runs = true) (mem : r ∈ runs)
    (left : OpenWallPoint runs r x above origin a) (right : OpenWallPoint runs r y above origin b)
    (lc : r.covers x = true) (rc : r.covers y = true) (order : x < y)
    (pa : 1 < a) (pb : 1 < b)
    {root : Fin ((word runs).length + 2)} (rootCode : stationOnBoundary (word runs) root = some origin) :
    if above then a ≤ b else b ≤ a := by
  have outside := left.located.no_station_between valid mem right.located
    (if above then r.forward else !r.forward) rootCode
  have iff := rotated_le_iff (stationOnBoundary_bounds rootCode).1
    (left.origin_ne pa) (right.origin_ne pb) outside
  have backwards := rotated_le_iff (stationOnBoundary_bounds rootCode).1
    (right.origin_ne pb) (left.origin_ne pa) (by rwa [Set.uIoo_comm])
  have lcCode : a = rotated (4 * ((word runs).length + 1)) origin left.raw := left.coordinate
  have rcCode : b = rotated (4 * ((word runs).length + 1)) origin right.raw := right.coordinate
  rw [← lcCode, ← rcCode] at iff backwards
  cases d : r.forward
  · have positions := right.located.ordered valid mem left.located rc lc (by simpa [d] using order)
    cases above
    · apply backwards.mpr
      simpa [raw, onFace, d] using positions
    · apply iff.mpr
      simp [raw, onFace, d]
      omega
  · have positions := left.located.ordered valid mem right.located lc rc (by simpa [d] using order)
    cases above
    · apply backwards.mpr
      simp [raw, onFace, d]
      omega
    · apply iff.mpr
      simpa [raw, onFace, d] using positions

/-- A finite contact in the interval of a wall is on its physical side
and lies strictly between the two stations. -/
theorem gap_between (valid : check runs = true) (mem : r ∈ runs)
    (left : OpenWallPoint runs r x above origin a) (right : OpenWallPoint runs r y above origin b)
    (lc : r.covers x = true) (rc : r.covers y = true) (order : x < y)
    (pa : 1 < a) (pb : 1 < b)
    {root : Fin ((word runs).length + 2)} (rootCode : stationOnBoundary (word runs) root = some origin)
    {t : Run} (tMem : t ∈ runs) {z : Nat} {g : Fin ((word runs).length + 1)}
    (gap : gapIndex t z runs = some g.val) (lo : t.left < z) (hi : z < t.right) (other : Bool)
    (inside : rotated (4 * ((word runs).length + 1)) origin (gapOnBoundary (word runs) g other) ∈ Set.uIoo a b) :
    t = r ∧ other = above ∧ x < z ∧ z < y := by
  have rawInside := (left.opened_between_iff valid mem right pa pb rootCode
    (gapOnBoundary_bounds (word runs) g other).1.le).mp inside
  have same := left.located.gap_run_between valid mem right.located
    (if above then r.forward else !r.forward) gap rawInside
  subst t
  have heading := goingRight_of_gapIndex valid mem gap
  have gBound := g.isLt
  simp only [raw, gapOnBoundary, heading] at rawInside
  obtain ⟨face, traversal⟩ := onFace_between left.located.position_le right.located.position_le
    (by omega : 2 * g.val + 1 ≤ 2 * ((word runs).length + 1)) rawInside
  have side : other = above := by
    cases above <;> cases other <;> cases d : r.forward <;> simp [d] at face ⊢
  exact ⟨rfl, side, left.located.gap_x_between valid mem right.located lc rc order gap lo hi traversal⟩

theorem no_station_between (valid : check runs = true) (mem : r ∈ runs)
    (left : OpenWallPoint runs r x above origin a) (right : OpenWallPoint runs r y above origin b)
    (pa : 1 < a) (pb : 1 < b)
    {root : Fin ((word runs).length + 2)} (rootCode : stationOnBoundary (word runs) root = some origin)
    {s : Fin ((word runs).length + 2)} {z : Nat} (station : openStation (word runs) root s = some z) :
    z ∉ Set.uIoo a b := by
  intro opened
  cases absolute : stationOnBoundary (word runs) s with
  | none => simp [openStation, rootCode, absolute] at station
  | some raw =>
    have code : z = rotated (4 * ((word runs).length + 1)) origin raw := by
      simpa [openStation, rootCode, absolute] using station.symm
    rw [code] at opened
    exact left.located.no_station_between valid mem right.located
      (if above then r.forward else !r.forward) absolute
      ((left.opened_between_iff valid mem right pa pb rootCode (stationOnBoundary_bounds absolute).1.le).mp opened)

end OpenWallPoint

/-- An identified strip wall follows a linearly ordered boundary interval.
Stations and cut contacts can coincide with its endpoints. -/
structure WallInterval (runs : List Run) (exterior : Fin ((word runs).length + 2))
    (first last : Nat) : Prop where
  ordered : first ≤ last
  no_station : ∀ {s x}, openStation (word runs) exterior s = some x → x ∉ Set.Ioo first last
  no_contact : ∀ (p : {p // p ∈ indexedSites runs}) {c : OpenCut},
    ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c →
      c.upper ∉ Set.Ioo first last ∧ c.lower ∉ Set.Ioo first last

private theorem contact_in_run_interior {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (above : Bool) {r : Run}
    (hit : (if above then p.val.1.below runs else p.val.1.above runs) = some r) :
    r ∈ runs ∧ r.left < p.val.1.x ∧ p.val.1.x < r.right := by
  have pMem : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  have data : r ∈ runs ∧ r.covers p.val.1.x = true ∧ ¬ p.val.1.Incident r := by
    cases above
    · have spec := p.val.1.above_spec runs
      change p.val.1.above runs = some r at hit
      rw [hit] at spec
      exact ⟨spec.1, spec.2.2.1, fun inc => (Nat.not_lt_of_ge inc.height_bounds.2) spec.2.1⟩
    · have spec := p.val.1.below_spec runs
      change p.val.1.below runs = some r at hit
      rw [hit] at spec
      exact ⟨spec.1, spec.2.2.1, fun inc => (Nat.not_lt_of_ge inc.height_bounds.1) spec.2.1⟩
  obtain ⟨mem, cover, outside⟩ := data
  obtain ⟨lo, hi⟩ : r.left ≤ p.val.1.x ∧ p.val.1.x ≤ r.right := by simpa [Run.covers] using cover
  have h₁ := fun eq => outside (Site.incident_of_endpoint valid pMem mem (Or.inl eq))
  have h₂ := fun eq => outside (Site.incident_of_endpoint valid pMem mem (Or.inr eq))
  exact ⟨mem, Nat.lt_of_le_of_ne lo (fun h => h₁ h.symm), Nat.lt_of_le_of_ne hi h₂⟩

/-- No station or contact lies strictly inside a finite strip wall away
from the opening. The two ends can be encoded as gaps or stations. -/
theorem GapRange.finite_wall_interval {runs : List Run} {top bottom : Option Run} {left right : Nat}
    (range : GapRange runs top bottom left right) (valid : check runs = true)
    {exterior : Fin ((word runs).length + 2)} {o : Nat} (origin : stationOnBoundary (word runs) exterior = some o)
    (above : Bool) {r : Run} (wall : (if above then bottom else top) = some r) {a b : Nat}
    (p : OpenWallPoint runs r left above o a) (q : OpenWallPoint runs r right above o b)
    (pa : 1 < a) (pb : 1 < b) :
    WallInterval runs exterior (if above then a else b) (if above then b else a) := by
  have ⟨mem, lo, hi⟩ : r ∈ runs ∧ r.left ≤ left ∧ right ≤ r.right := by
    cases above
    · exact range.top_bounds wall
    · exact range.bottom_bounds wall
  have lc : r.covers left = true := by simp [Run.covers, lo, range.width.le.trans hi]
  have rc : r.covers right = true := by simp [Run.covers, lo.trans range.width.le, hi]
  have uIoo (x : Nat) : x ∈ Set.Ioo (if above then a else b) (if above then b else a) → x ∈ Set.uIoo a b := by
    intro h
    cases above
    · exact Set.Ioo_subset_uIoo' (a := a) (b := b) h
    · exact Set.Ioo_subset_uIoo (a := a) (b := b) h
  have order := p.ordered valid mem q lc rc range.width pa pb origin
  refine ⟨by cases above <;> exact order,
    fun hs h => p.no_station_between valid mem q pa pb origin hs (uIoo _ h), ?_⟩
  intro s c opened
  have free (side : Bool) : c.wallContact side ∉ Set.uIoo a b := by
    intro inside
    have ⟨leftLt, rightLt⟩ : min a b < c.wallContact side ∧ c.wallContact side < max a b := inside
    have beyond : c.wallContact side < 4 * ((word runs).length + 1) := by
      have la := p.openedBound
      have lb := q.openedBound
      omega
    by_cases root : (encodeExteriorSite runs s).station = exterior
    · have coords := ExteriorCandidate.openContacts_at_opening opened root
      cases side
      · simp [coords, OpenCut.wallContact] at beyond
      · simp [coords, OpenCut.wallContact] at leftLt
    · cases hit : (if side then s.val.1.below runs else s.val.1.above runs) with
      | none =>
        cases side
        · change s.val.1.above runs = none at hit
          have noGap : (encodeExteriorSite runs s).gluing.topGap = none := by
            simpa [hit] using encodeSite_topGap runs s
          have exterior := (ExteriorCandidate.openContacts_upper_last opened origin root noGap).1
          exact (Nat.not_lt_of_ge exterior.le) beyond
        · change s.val.1.below runs = none at hit
          have noGap : (encodeExteriorSite runs s).gluing.bottomGap = none := by
            simpa [hit] using encodeSite_bottomGap runs s
          have exterior := ExteriorCandidate.openContacts_lowerExterior opened origin root noGap
          exact (Nat.not_lt_of_ge exterior.le) beyond
      | some t =>
        obtain ⟨g, gap, code⟩ := openContacts_wallCoordinate s origin opened side hit
        obtain ⟨tMem, tl, tr⟩ := contact_in_run_interior valid s side hit
        rw [code] at inside
        obtain ⟨same, sideEq, after, before⟩ :=
          p.gap_between valid mem q lc rc range.width pa pb origin tMem gap tl tr side inside
        subst t
        subst side
        cases above
        · exact (range.no_upper_contact valid s.property after before) (hit.trans wall.symm)
        · exact (range.no_lower_contact valid s.property after before) (hit.trans wall.symm)
  exact ⟨fun h => free false (uIoo _ h), fun h => free true (uIoo _ h)⟩

private def exteriorWallPos (n rank : Nat) (above : Bool) : Nat :=
  if above then 4 * (n + 1) + 1 + rank else 4 * (n + 1) + 2 * (n + 2) - rank

private theorem exteriorWall_coordinate {runs : List Run}
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (other : (encodeExteriorSite runs p).station ≠ exterior) (above : Bool)
    (absent : (if above then p.val.1.below runs else p.val.1.above runs) = none) :
    c.wallContact above = exteriorWallPos (word runs).length (stationRank runs p.val.1.x) above := by
  obtain ⟨high, low⟩ := ExteriorCandidate.openContacts_ofGluing_exterior opened origin other
  cases above
  · change p.val.1.above runs = none at absent
    have none : (encodeSite runs p).topGap = none := by simpa [absent] using encodeSite_topGap runs p
    exact high none
  · change p.val.1.below runs = none at absent
    have none : (encodeSite runs p).bottomGap = none := by simpa [absent] using encodeSite_bottomGap runs p
    exact low none

/-- A wall at infinity uses the horizontal station order along the
corresponding exterior boundary. No other station or contact lies in
its open interval. -/
theorem GapRange.exterior_wall_interval {runs : List Run} {top bottom : Option Run} (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) (range : GapRange runs top bottom p.val.1.x q.val.1.x)
    {exterior : Fin ((word runs).length + 2)} {o : Nat} (origin : stationOnBoundary (word runs) exterior = some o)
    {cp cq : OpenCut}
    (hp : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some cp)
    (hq : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some cq)
    (pOther : (encodeExteriorSite runs p).station ≠ exterior)
    (qOther : (encodeExteriorSite runs q).station ≠ exterior)
    (above : Bool) (wall : (if above then bottom else top) = none)
    (pContact : (if above then p.val.1.below runs else p.val.1.above runs) = none)
    (qContact : (if above then q.val.1.below runs else q.val.1.above runs) = none) :
    WallInterval runs exterior
      (if above then cp.wallContact above else cq.wallContact above)
      (if above then cq.wallContact above else cp.wallContact above) := by
  let n := (word runs).length
  let a := cp.wallContact above
  let b := cq.wallContact above
  have pa := exteriorWall_coordinate p origin hp pOther above pContact
  have qb := exteriorWall_coordinate q origin hq qOther above qContact
  have ap : a = exteriorWallPos n (stationRank runs p.val.1.x) above := pa
  have bp : b = exteriorWallPos n (stationRank runs q.val.1.x) above := qb
  have pBound := stationRank_bound p.property
  have qBound := stationRank_bound q.property
  have ranks := stationRank_lt_of_lt p.property range.width
  have pExt : 4 * (n + 1) < a := by rw [ap]; cases above <;> simp [exteriorWallPos, n] <;> omega
  have qExt : 4 * (n + 1) < b := by rw [bp]; cases above <;> simp [exteriorWallPos, n] <;> omega
  have aHigh : a < 4 * (n + 1) + 2 * (n + 2) := by
    obtain ⟨_, upper, lower⟩ := ExteriorCandidate.openContacts_other_bounds hp pOther
    cases above
    · exact upper.2
    · exact lower.2
  have bHigh : b < 4 * (n + 1) + 2 * (n + 2) := by
    obtain ⟨_, upper, lower⟩ := ExteriorCandidate.openContacts_other_bounds hq qOther
    cases above
    · exact upper.2
    · exact lower.2
  have ordered : if above then a ≤ b else b ≤ a := by
    rw [ap, bp]
    cases above <;> simp [exteriorWallPos, n] <;> omega
  have uIoo (x : Nat) : x ∈ Set.Ioo (if above then a else b) (if above then b else a) → x ∈ Set.uIoo a b := by
    intro h
    cases above
    · exact Set.Ioo_subset_uIoo' (a := a) (b := b) h
    · exact Set.Ioo_subset_uIoo (a := a) (b := b) h
  refine ⟨by cases above <;> exact ordered, ?_, ?_⟩
  · intro s x hs inside
    have h := uIoo _ inside
    rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at h
    have bound := (openStation_bounds hs).2
    dsimp [n] at *
    omega
  · intro t c opened
    have free (side : Bool) : c.wallContact side ∉ Set.uIoo a b := by
      intro inside
      rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at inside
      by_cases atRoot : (encodeExteriorSite runs t).station = exterior
      · have coords := ExteriorCandidate.openContacts_at_opening opened atRoot
        cases side
        · simp [coords, OpenCut.wallContact] at inside
          dsimp [n] at *
          omega
        · simp [coords, OpenCut.wallContact] at inside
      · cases hit : (if side then t.val.1.below runs else t.val.1.above runs) with
        | some r =>
          obtain ⟨foot⟩ := finiteContact_position valid t origin opened side hit
          have bound := foot.openedBound
          dsimp [n] at *
          omega
        | none =>
          have tCoord := exteriorWall_coordinate t origin opened atRoot side hit
          have tBound := stationRank_bound t.property
          rw [ap, bp, tCoord] at inside
          have between : side = above ∧ stationRank runs p.val.1.x < stationRank runs t.val.1.x ∧
              stationRank runs t.val.1.x < stationRank runs q.val.1.x := by
            cases side <;> cases above <;> simp [exteriorWallPos, n] at inside ⊢ <;> omega
          obtain ⟨same, loRank, hiRank⟩ := between
          subst side
          have lo := (stationRank_lt_iff p.property t.property).mp loRank
          have hi := (stationRank_lt_iff t.property q.property).mp hiRank
          cases above
          · exact (range.no_upper_contact valid t.property lo hi) (hit.trans wall.symm)
          · exact (range.no_lower_contact valid t.property lo hi) (hit.trans wall.symm)
    exact ⟨fun h => free false (uIoo _ h), fun h => free true (uIoo _ h)⟩

private theorem exteriorTop {runs : List Run} {s : Site} {u : Port}
    (h : s.portTop runs u = none) (c : OpenCut) : s.above runs = none ∧ (c.portFeet u).1 = c.upper := by
  cases u <;> simp [Site.portTop, OpenCut.portFeet] at h ⊢ <;> exact h

private theorem exteriorBottom {runs : List Run} {s : Site} {u : Port}
    (h : s.portBottom runs u = none) (c : OpenCut) : s.below runs = none ∧ (c.portFeet u).2 = c.lower := by
  cases u <;> simp [Site.portBottom, OpenCut.portFeet] at h ⊢ <;> exact h

/-- Both walls of a retained strip between nonopening stations are
directed intervals with no station or contact in their interiors.
Independently of which station is the parent in the gluing tree, the
upper wall runs left and the lower wall runs right. -/
theorem StripJoins.wall_intervals {runs : List Run} (valid : RayDiagram.check runs = true)
    (p q : {p // p ∈ indexedSites runs}) {u v : Port}
    (strip : StripJoins runs p.val.1 q.val.1 u v) (right : p.val.1.portRightward u = true)
    {exterior : Fin ((word runs).length + 2)} {cp cq : OpenCut}
    (hp : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some cp)
    (hq : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some cq)
    (pOther : (encodeExteriorSite runs p).station ≠ exterior)
    (qOther : (encodeExteriorSite runs q).station ≠ exterior) :
    WallInterval runs exterior (cq.portFeet v).1 (cp.portFeet u).1 ∧
      WallInterval runs exterior (cp.portFeet u).2 (cq.portFeet v).2 := by
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at hp
  | some o =>
    have range := strip.range
    simp only [right, ↓reduceIte] at range
    obtain ⟨ps, ph, pl⟩ := ExteriorCandidate.openContacts_other_bounds hp pOther
    obtain ⟨qs, qh, ql⟩ := ExteriorCandidate.openContacts_other_bounds hq qOther
    have pTop : 1 < (cp.portFeet u).1 := by cases u <;> first | exact ps.1 | exact ph.1
    have qTop : 1 < (cq.portFeet v).1 := by cases v <;> first | exact qs.1 | exact qh.1
    have pBottom : 1 < (cp.portFeet u).2 := by cases u <;> first | exact ps.1 | exact pl.1
    have qBottom : 1 < (cq.portFeet v).2 := by cases v <;> first | exact qs.1 | exact ql.1
    constructor
    · cases wall : p.val.1.portTop runs u with
      | none =>
        obtain ⟨pContact, pFoot⟩ := exteriorTop wall cp
        obtain ⟨qContact, qFoot⟩ := exteriorTop (strip.top.trans wall) cq
        rw [pFoot, qFoot]
        exact range.exterior_wall_interval valid p q origin hp hq pOther qOther false wall pContact qContact
      | some r =>
        obtain ⟨a⟩ := upperWall_position valid p origin hp pOther u wall
        obtain ⟨b⟩ := upperWall_position valid q origin hq qOther v (strip.top.trans wall)
        exact range.finite_wall_interval valid origin false wall a b pTop qTop
    · cases wall : p.val.1.portBottom runs u with
      | none =>
        obtain ⟨pContact, pFoot⟩ := exteriorBottom wall cp
        obtain ⟨qContact, qFoot⟩ := exteriorBottom (strip.bottom.trans wall) cq
        rw [pFoot, qFoot]
        exact range.exterior_wall_interval valid p q origin hp hq pOther qOther true wall pContact qContact
      | some r =>
        obtain ⟨a⟩ := lowerWall_position valid p origin hp pOther u wall
        obtain ⟨b⟩ := lowerWall_position valid q origin hq qOther v (strip.bottom.trans wall)
        exact range.finite_wall_interval valid origin true wall a b pBottom qBottom

/-- An upper ray contact and a lower ray contact never have the same
opened coordinate, even when they belong to different stations. -/
private theorem opposite_wall_contacts_ne {runs : List Run}
    (p q : {p // p ∈ indexedSites runs})
    {exterior : Fin ((word runs).length + 2)} {o : Nat} {cp cq : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (hp : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some cp)
    (hq : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some cq)
    (pOther : (encodeExteriorSite runs p).station ≠ exterior)
    (qOther : (encodeExteriorSite runs q).station ≠ exterior) :
    cp.lower ≠ cq.upper := by
  have nBound := (stationOnBoundary_bounds origin).1
  intro eq
  cases bot : p.val.1.below runs with
  | none =>
    have pc := exteriorWall_coordinate p origin hp pOther true bot
    change cp.lower = exteriorWallPos _ _ true at pc
    have pRank := stationRank_bound p.property
    cases top : q.val.1.above runs with
    | none =>
      have qc := exteriorWall_coordinate q origin hq qOther false top
      change cq.upper = exteriorWallPos _ _ false at qc
      have qRank := stationRank_bound q.property
      simp [exteriorWallPos] at pc qc
      omega
    | some r =>
      obtain ⟨g, _, qc⟩ := openContacts_wallCoordinate q origin hq false top
      have bound := (gapOnBoundary_bounds (word runs) g false).1
      change cq.upper = rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) g false) at qc
      have hi := (rotated_bounds nBound bound).2
      simp [exteriorWallPos] at pc
      omega
  | some r =>
    obtain ⟨g, _, pc⟩ := openContacts_wallCoordinate p origin hp true bot
    have pBound := (gapOnBoundary_bounds (word runs) g true).1
    change cp.lower = rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) g true) at pc
    cases top : q.val.1.above runs with
    | none =>
      have qc := exteriorWall_coordinate q origin hq qOther false top
      change cq.upper = exteriorWallPos _ _ false at qc
      have qRank := stationRank_bound q.property
      have hi := (rotated_bounds nBound pBound).2
      simp [exteriorWallPos] at qc
      omega
    | some t =>
      obtain ⟨h, _, qc⟩ := openContacts_wallCoordinate q origin hq false top
      have qBound := (gapOnBoundary_bounds (word runs) h false).1
      change cq.upper = rotated (4 * ((word runs).length + 1)) o (gapOnBoundary (word runs) h false) at qc
      rw [pc, qc] at eq
      have raw := rotated_injective nBound pBound qBound eq
      change onFace _ (2 * g.val + 1) (goingRight (word runs) g.val) =
        onFace _ (2 * h.val + 1) (!goingRight (word runs) h.val) at raw
      have same := gapOnFace_eq raw
      subst h
      have gBound := g.isLt
      cases d : goingRight (word runs) g.val <;> simp [onFace, d] at raw <;> omega

/-- A lower foot and an upper foot of a retained strip at distinct
nonopening stations are distinct. -/
theorem StripJoins.cross_wall_feet_ne {runs : List Run}
    (p q : {p // p ∈ indexedSites runs}) {u v : Port}
    (strip : StripJoins runs p.val.1 q.val.1 u v)
    {exterior : Fin ((word runs).length + 2)} {cp cq : OpenCut}
    (hp : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some cp)
    (hq : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs q) = some cq)
    (pOther : (encodeExteriorSite runs p).station ≠ exterior)
    (qOther : (encodeExteriorSite runs q).station ≠ exterior) :
    (cp.portFeet u).2 ≠ (cq.portFeet v).1 := by
  have ps := ExteriorCandidate.openContacts_station_eq hp
  have qs := ExteriorCandidate.openContacts_station_eq hq
  have stations : cp.station ≠ cq.station := by
    intro eq
    rw [eq] at ps
    have same := encodeSite_station_injective runs (openStation_injective ps qs)
    exact strip.distinct (congrArg (fun s : {s // s ∈ indexedSites runs} => s.val.1.x) same)
  cases origin : stationOnBoundary (word runs) exterior with
  | none => simp [ExteriorCandidate.openContacts, origin] at hp
  | some o =>
    have contacts := opposite_wall_contacts_ne p q origin hp hq pOther qOther
    have pContact := (ExteriorCandidate.openContacts_ne_station hp qs).2.symm
    have qContact := (ExteriorCandidate.openContacts_ne_station hq ps).1
    cases u <;> cases v <;> first | exact stations | exact contacts | exact pContact | exact qContact

theorem WallInterval.no_cut {runs : List Run} {exterior : Fin ((word runs).length + 2)}
    {first last : Nat} (wall : WallInterval runs exterior first last)
    (p : {p // p ∈ indexedSites runs}) (v : Prepared (word runs) exterior)
    (encoded : v.candidate = encodeExteriorSite runs p) {x : Nat} (on : v.cut.OnCut x) :
    ¬ BoundaryCut.CircInterior first last x := by
  have opened := v.contacts_eq
  rw [encoded] at opened
  obtain ⟨upper, lower⟩ := wall.no_contact p opened
  simp only [BoundaryCut.CircInterior, wall.ordered, ↓reduceIte]
  rcases (OpenCut.endpoints v.cut_eq).mp on with h | h | h
  · exact h ▸ wall.no_station (ExteriorCandidate.openContacts_station_eq opened)
  · exact h ▸ upper
  · exact h ▸ lower

/-- The two directed walls give the required separation and station
coverage once the cyclic order agrees with each station's orientation. -/
theorem StripJoins.ordered_prepared_ports {runs : List Run} (valid : RayDiagram.check runs = true)
    (p q : {p // p ∈ indexedSites runs})
    {exterior : Fin ((word runs).length + 2)} (a b : Prepared (word runs) exterior)
    (pa : a.candidate = encodeExteriorSite runs p) (qb : b.candidate = encodeExteriorSite runs q)
    (pOther : a.candidate.station ≠ exterior) (qOther : b.candidate.station ≠ exterior)
    (k l : Fin 3) (strip : StripJoins runs p.val.1 q.val.1 (a.port k) (b.port l))
    (right : p.val.1.portRightward (a.port k) = true)
    (pOrder : if p.val.1.incidentRightward then a.contacts.rightwardOrder else ¬ a.contacts.rightwardOrder)
    (qOrder : if q.val.1.incidentRightward then b.contacts.rightwardOrder else ¬ b.contacts.rightwardOrder) :
    a.cut.JoinedByWalls k b.cut l ∧
      ∀ {s x}, openStation (word runs) exterior s = some x →
        ¬ BoundaryCut.CircInterior (a.cut.start k) (b.cut.stop l) x ∧
        ¬ BoundaryCut.CircInterior (b.cut.start l) (a.cut.stop k) x := by
  have pFeet := a.port_directed k p.val.1.incidentRightward pOrder
  have qFeet := b.port_directed l q.val.1.incidentRightward qOrder
  have pDir : (if a.port k = .opposite then !p.val.1.incidentRightward else p.val.1.incidentRightward) = true := by
    cases h : a.port k <;> simpa [h, Site.portRightward] using right
  have qDir : (if b.port l = .opposite then !q.val.1.incidentRightward else q.val.1.incidentRightward) = false := by
    have left := strip.direction
    rw [right] at left
    cases h : b.port l <;> simpa [h, Site.portRightward] using left
  dsimp only at pFeet qFeet
  rw [pDir] at pFeet
  rw [qDir] at qFeet
  obtain ⟨pStart, pStop⟩ : a.cut.start k = (a.contacts.portFeet (a.port k)).2 ∧
      a.cut.stop k = (a.contacts.portFeet (a.port k)).1 := pFeet
  obtain ⟨qStart, qStop⟩ : b.cut.start l = (b.contacts.portFeet (b.port l)).1 ∧
      b.cut.stop l = (b.contacts.portFeet (b.port l)).2 := qFeet
  have hp := a.contacts_eq
  have hq := b.contacts_eq
  rw [pa] at hp pOther
  rw [qb] at hq qOther
  obtain ⟨upper, lower⟩ := strip.wall_intervals valid p q right hp hq pOther qOther
  rw [← qStart, ← pStop] at upper
  rw [← pStart, ← qStop] at lower
  have cross := strip.cross_wall_feet_ne p q hp hq pOther qOther
  rw [← pStart, ← qStart] at cross
  refine ⟨BoundaryCut.JoinedByWalls.of_empty cross ?_ ?_, ?_⟩
  · rintro x (on | on)
    · exact lower.no_cut p a pa on
    · exact lower.no_cut q b qb on
  · rintro x (on | on)
    · exact upper.no_cut p a pa on
    · exact upper.no_cut q b qb on
  · intro s x hs
    simp only [BoundaryCut.CircInterior, lower.ordered, upper.ordered, ↓reduceIte]
    exact ⟨lower.no_station hs, upper.no_station hs⟩

end MapFolding.RayDiagram
