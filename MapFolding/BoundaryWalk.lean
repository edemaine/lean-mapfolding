import MapFolding.RetainedWalls
import MapFolding.StripGraph

/-! The boundary walk leaves a cut along a strip wall. At the far end it
arrives at another cut, or returns to the other foot of its own port
when the strip is capped. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- The three points of a cut on the boundary. -/
inductive CutFoot
  | station
  | upper
  | lower
  deriving DecidableEq

namespace CutFoot

def coordinate (c : OpenCut) : CutFoot → Nat
  | .station => c.station
  | .upper => c.upper
  | .lower => c.lower

def upperOf : Port → CutFoot
  | .upper | .opposite => .upper
  | .lower => .station

def lowerOf : Port → CutFoot
  | .lower | .opposite => .lower
  | .upper => .station

@[simp] theorem upperOf_coordinate (c : OpenCut) (port : Port) :
    (upperOf port).coordinate c = (c.portFeet port).1 := by cases port <;> rfl

@[simp] theorem lowerOf_coordinate (c : OpenCut) (port : Port) :
    (lowerOf port).coordinate c = (c.portFeet port).2 := by cases port <;> rfl

private def departureFoot (right : Bool) (port : Port) : CutFoot :=
  if (if port = .opposite then !right else right) then lowerOf port else upperOf port

private def departurePort (right : Bool) : CutFoot → Port
  | .station => if right then .upper else .lower
  | .upper => if right then .opposite else .upper
  | .lower => if right then .lower else .opposite

/-- Every foot is the departure end of exactly one directed port. -/
def departure (s : Site) : Port ≃ CutFoot where
  toFun := departureFoot s.incidentRightward
  invFun := departurePort s.incidentRightward
  left_inv port := by cases h : s.incidentRightward <;> cases port <;> rfl
  right_inv foot := by cases h : s.incidentRightward <;> cases foot <;> rfl

/-- Every foot is the arrival end of exactly one directed port. -/
def arrival (s : Site) : Port ≃ CutFoot where
  toFun := departureFoot (!s.incidentRightward)
  invFun := departurePort (!s.incidentRightward)
  left_inv port := by cases h : s.incidentRightward <;> cases port <;> rfl
  right_inv foot := by cases h : s.incidentRightward <;> cases foot <;> rfl

theorem departure_eq (s : Site) (port : Port) :
    departure s port = if s.portRightward port then lowerOf port else upperOf port := by
  cases port <;> rfl

theorem arrival_eq (s : Site) (port : Port) :
    arrival s port = if s.portRightward port then upperOf port else lowerOf port := by
  cases h : s.incidentRightward <;> cases port <;> simp [arrival, departureFoot, Site.portRightward, h]

end CutFoot

namespace StripOpening

variable {runs : List Run} (opening : StripOpening runs)

abbrev Foot (runs : List Run) := {p // p ∈ indexedSites runs} × CutFoot

private abbrev StationPort (runs : List Run) := {p // p ∈ indexedSites runs} × Port

private def portKey (p : StationPort runs) : (Site × Nat) × Port := (p.1.val, p.2)

private def readPort (p : opening.retainedPorts) : StationPort runs :=
  (⟨p.val.1, (opening.mem_retainedPorts.mp p.property).1⟩, p.val.2)

private theorem readPort_key (p : opening.retainedPorts) : portKey (opening.readPort p) = p.val := rfl

private theorem readPort_mk (p : StationPort runs) (h : portKey p ∈ opening.retainedPorts) :
    opening.readPort ⟨portKey p, h⟩ = p := by
  exact Prod.ext (Subtype.ext rfl) rfl

/-- Cross a retained strip. At a cap, keep the same port so that the
step returns locally along the other wall. -/
private noncomputable def crossPort (valid : check runs = true) (p : StationPort runs) : StationPort runs := by
  classical
  exact if h : portKey p ∈ opening.retainedPorts then opening.readPort (opening.partner valid ⟨portKey p, h⟩)
    else p

private theorem crossPort_retained (valid : check runs = true) (p : StationPort runs)
    (h : portKey p ∈ opening.retainedPorts) :
    opening.crossPort valid p = opening.readPort (opening.partner valid ⟨portKey p, h⟩) := by
  classical
  simp [crossPort, h]

private theorem crossPort_cap (valid : check runs = true) (p : StationPort runs)
    (h : portKey p ∉ opening.retainedPorts) :
    opening.crossPort valid p = p := by
  classical
  simp [crossPort, h]

private theorem crossPort_involutive (valid : check runs = true) :
    Function.Involutive (opening.crossPort valid) := by
  classical
  intro p
  by_cases h : portKey p ∈ opening.retainedPorts
  · let q := opening.partner valid ⟨portKey p, h⟩
    have hq : portKey (opening.readPort q) ∈ opening.retainedPorts := q.property
    rw [opening.crossPort_retained valid p h]
    change opening.crossPort valid (opening.readPort q) = p
    rw [opening.crossPort_retained valid (opening.readPort q) hq]
    have eq : (⟨portKey (opening.readPort q), hq⟩ : opening.retainedPorts) = q := Subtype.ext rfl
    rw [eq]
    change opening.readPort (opening.partner valid (opening.partner valid ⟨portKey p, h⟩)) = p
    rw [opening.partner_involutive valid]
    exact opening.readPort_mk p h
  · rw [opening.crossPort_cap valid p h, opening.crossPort_cap valid p h]

private def departureEquiv (runs : List Run) : StationPort runs ≃ Foot runs where
  toFun p := (p.1, CutFoot.departure p.1.val.1 p.2)
  invFun x := (x.1, (CutFoot.departure x.1.val.1).symm x.2)
  left_inv p := Prod.ext rfl ((CutFoot.departure p.1.val.1).symm_apply_apply p.2)
  right_inv x := Prod.ext rfl ((CutFoot.departure x.1.val.1).apply_symm_apply x.2)

private def arrivalEquiv (runs : List Run) : StationPort runs ≃ Foot runs where
  toFun p := (p.1, CutFoot.arrival p.1.val.1 p.2)
  invFun x := (x.1, (CutFoot.arrival x.1.val.1).symm x.2)
  left_inv p := Prod.ext rfl ((CutFoot.arrival p.1.val.1).symm_apply_apply p.2)
  right_inv x := Prod.ext rfl ((CutFoot.arrival x.1.val.1).apply_symm_apply x.2)

/-- Follow the wall leaving one foot to the arrival foot at its end.
The port pairing and both cut-foot maps are invertible. -/
noncomputable def boundaryNext (valid : check runs = true) : Equiv.Perm (Foot runs) :=
  (departureEquiv runs).symm.trans
    ((⟨opening.crossPort valid, opening.crossPort valid, opening.crossPort_involutive valid,
      opening.crossPort_involutive valid⟩ : StationPort runs ≃ StationPort runs).trans (arrivalEquiv runs))

private theorem boundaryNext_departure (valid : check runs = true) (p : StationPort runs) :
    opening.boundaryNext valid (departureEquiv runs p) = arrivalEquiv runs (opening.crossPort valid p) := by
  simp [boundaryNext]
  rfl

theorem boundaryNext_station (valid : check runs = true) (x : Foot runs) :
    x.1 = (opening.boundaryNext valid x).1 ∨ opening.graph.Adj x.1 (opening.boundaryNext valid x).1 := by
  let p := (departureEquiv runs).symm x
  have departure : departureEquiv runs p = x := (departureEquiv runs).apply_symm_apply x
  rw [← departure, opening.boundaryNext_departure valid p]
  classical
  by_cases h : portKey p ∈ opening.retainedPorts
  · rw [opening.crossPort_retained valid p h]
    let q := opening.partner valid ⟨portKey p, h⟩
    exact Or.inr ⟨p.2, q.val.2, h, q.property, opening.joins_partner valid ⟨portKey p, h⟩⟩
  · rw [opening.crossPort_cap valid p h]
    exact Or.inl rfl

/-- Use the prepared geometry at a station to read its boundary feet.
The walk is independent of the port-availability mask. -/
noncomputable def prepared (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) :
    Prepared (word runs) (encodeSite runs opening.root).station :=
  (prepareExteriorSite_exists valid opening.root p opening.leftmost 0).choose

theorem prepared_candidate (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) :
    (opening.prepared valid p).candidate = encodeExteriorSite runs p :=
  (Prepared.withMask_fields (prepareExteriorSite_exists valid opening.root p opening.leftmost 0).choose_spec).1

theorem prepared_contacts_eq (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) :
    ExteriorCandidate.openContacts (word runs) (encodeSite runs opening.root).station
      (encodeExteriorSite runs p) = some (opening.prepared valid p).contacts := by
  rw [← opening.prepared_candidate valid p]
  exact (opening.prepared valid p).contacts_eq

private theorem station_ne_opening {p : {p // p ∈ indexedSites runs}} (other : p ≠ opening.root) :
    (encodeExteriorSite runs p).station ≠ (encodeSite runs opening.root).station :=
  fun h => other (encodeSite_station_injective runs h)

private def endCoordinate (runs : List Run) : Nat :=
  4 * ((word runs).length + 1) + 2 * ((word runs).length + 2)

private theorem opening_contacts (valid : check runs = true) :
    (opening.prepared valid opening.root).contacts = ⟨1, endCoordinate runs, 0⟩ :=
  ExteriorCandidate.openContacts_at_opening (opening.prepared_contacts_eq valid opening.root) rfl

private theorem nonopening_bounds (valid : check runs = true)
    {p : {p // p ∈ indexedSites runs}} (other : p ≠ opening.root) (foot : CutFoot) :
    1 < foot.coordinate (opening.prepared valid p).contacts ∧
      foot.coordinate (opening.prepared valid p).contacts < endCoordinate runs := by
  obtain ⟨station, upper, lower⟩ := ExteriorCandidate.openContacts_other_bounds
    (opening.prepared_contacts_eq valid p) (opening.station_ne_opening other)
  cases foot
  · exact station
  · exact upper
  · exact lower

/-- The numerical coordinate used by the cut and separation oracles. -/
noncomputable def boundaryCoordinate (valid : check runs = true) (x : Foot runs) : Nat :=
  x.2.coordinate (opening.prepared valid x.1).contacts

private def farthestX (runs : List Run) : Nat :=
  (indexedSites runs).foldr (fun p m => max p.1.x m) 0

private theorem x_le_farthest (p : {p // p ∈ indexedSites runs}) : p.val.1.x ≤ farthestX runs := by
  have bound (stations : List (Site × Nat)) (s : Site × Nat) (mem : s ∈ stations) :
      s.1.x ≤ stations.foldr (fun p m => max p.1.x m) 0 := by
    induction stations with
    | nil => simp at mem
    | cons a rest ih =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact le_max_left _ _
      · exact (ih later).trans (le_max_right _ _)
  exact bound _ _ p.property

private def footOffset (x : Foot runs) : Nat :=
  match x.2 with
  | .station => 0
  | .upper => farthestX runs - x.1.val.1.x
  | .lower => x.1.val.1.x

private theorem footOffset_bound (x : Foot runs) : footOffset x ≤ farthestX runs := by
  obtain ⟨p, foot⟩ := x
  cases foot
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _
  · exact x_le_farthest p

noncomputable def refinedCoordinate (valid : check runs = true) (x : Foot runs) : Nat :=
  opening.boundaryCoordinate valid x * (farthestX runs + 1) + footOffset x

private theorem refine_lt_of_coordinate_lt (valid : check runs = true) {x y : Foot runs}
    (order : opening.boundaryCoordinate valid x < opening.boundaryCoordinate valid y) :
    opening.refinedCoordinate valid x < opening.refinedCoordinate valid y := by
  have block := Nat.mul_le_mul_right (farthestX runs + 1) (Nat.succ_le_of_lt order)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at block
  have offset := footOffset_bound x
  unfold refinedCoordinate
  omega

private theorem refined_lt_of_offset_lt (valid : check runs = true) {x y : Foot runs}
    (same : opening.boundaryCoordinate valid x = opening.boundaryCoordinate valid y)
    (order : footOffset x < footOffset y) :
    opening.refinedCoordinate valid x < opening.refinedCoordinate valid y := by
  simp only [refinedCoordinate, same, Nat.add_lt_add_iff_left, order]

private theorem station_coordinate_ne {p q : {p // p ∈ indexedSites runs}} (valid : check runs = true)
    (different : p ≠ q) (foot : CutFoot) :
    opening.boundaryCoordinate valid (p, .station) ≠ opening.boundaryCoordinate valid (q, foot) := by
  have hp := opening.prepared_contacts_eq valid p
  have hq := opening.prepared_contacts_eq valid q
  have ps := ExteriorCandidate.openContacts_station_eq hp
  have qs := ExteriorCandidate.openContacts_station_eq hq
  cases foot with
  | station =>
    intro eq
    change (opening.prepared valid p).contacts.station = (opening.prepared valid q).contacts.station at eq
    rw [eq] at ps
    exact different (encodeSite_station_injective runs (openStation_injective ps qs))
  | upper => exact (ExteriorCandidate.openContacts_ne_station hq ps).1
  | lower => exact (ExteriorCandidate.openContacts_ne_station hq ps).2

/-- When a lower wall has both contacts in the same marker gap, their
horizontal coordinates give the increasing order on the upper face of
its run. A station foot cannot be tied with a foot of the other cut. -/
private theorem lowerWall_advances (valid : check runs = true)
    {p q : {p // p ∈ indexedSites runs}} {u v : Port} (width : p.val.1.x < q.val.1.x)
    (order : opening.boundaryCoordinate valid (p, CutFoot.lowerOf u) ≤
      opening.boundaryCoordinate valid (q, CutFoot.lowerOf v)) :
    opening.refinedCoordinate valid (p, CutFoot.lowerOf u) <
      opening.refinedCoordinate valid (q, CutFoot.lowerOf v) := by
  rcases order.lt_or_eq with lt | eq
  · exact opening.refine_lt_of_coordinate_lt valid lt
  · apply opening.refined_lt_of_offset_lt valid eq
    have ne : p ≠ q := fun h => width.ne (congrArg (fun t : {t // t ∈ indexedSites runs} => t.val.1.x) h)
    have pf : CutFoot.lowerOf u = .lower := by
      cases u <;> first | rfl | exact (opening.station_coordinate_ne valid ne _ eq).elim
    have qf : CutFoot.lowerOf v = .lower := by
      cases v <;> first | rfl | exact (opening.station_coordinate_ne valid ne.symm _ eq.symm).elim
    rw [pf, qf]
    exact width

/-- A tied coordinate on an upper wall is refined in decreasing
horizontal order along the lower face of the run. -/
private theorem upperWall_advances (valid : check runs = true)
    {p q : {p // p ∈ indexedSites runs}} {u v : Port} (width : p.val.1.x < q.val.1.x)
    (order : opening.boundaryCoordinate valid (q, CutFoot.upperOf v) ≤
      opening.boundaryCoordinate valid (p, CutFoot.upperOf u)) :
    opening.refinedCoordinate valid (q, CutFoot.upperOf v) <
      opening.refinedCoordinate valid (p, CutFoot.upperOf u) := by
  rcases order.lt_or_eq with lt | eq
  · exact opening.refine_lt_of_coordinate_lt valid lt
  · apply opening.refined_lt_of_offset_lt valid eq
    have ne : p ≠ q := fun h => width.ne (congrArg (fun t : {t // t ∈ indexedSites runs} => t.val.1.x) h)
    have pf : CutFoot.upperOf u = .upper := by
      cases u <;> first | rfl | exact (opening.station_coordinate_ne valid ne _ eq.symm).elim
    have qf : CutFoot.upperOf v = .upper := by
      cases v <;> first | rfl | exact (opening.station_coordinate_ne valid ne.symm _ eq).elim
    rw [pf, qf]
    have bound := x_le_farthest q
    change farthestX runs - q.val.1.x < farthestX runs - p.val.1.x
    omega

private theorem root_retained_upper (valid : check runs = true) {port : Port}
    (retained : (opening.root.val, port) ∈ opening.retainedPorts) : port = .upper := by
  classical
  obtain ⟨_, _, exterior, slit⟩ := opening.mem_retainedPorts.mp retained
  cases port with
  | upper => rfl
  | lower => exact (slit (by simp [slitPorts])).elim
  | opposite =>
    have none := Site.contacts_at_opening valid opening.root opening.leftmost
    exact (exterior (mem_exteriorCapPorts.mpr ⟨opening.root.property, none⟩)).elim

/-- Both directed walls of a retained strip increase in the refined
order, including the strip incident to the opening. -/
private theorem retained_pair_advances (valid : check runs = true)
    {p q : {p // p ∈ indexedSites runs}} {u v : Port}
    (pMem : (p.val, u) ∈ opening.retainedPorts) (qMem : (q.val, v) ∈ opening.retainedPorts)
    (strip : StripJoins runs p.val.1 q.val.1 u v) (right : p.val.1.portRightward u = true) :
    opening.refinedCoordinate valid (p, CutFoot.lowerOf u) <
        opening.refinedCoordinate valid (q, CutFoot.lowerOf v) ∧
      opening.refinedCoordinate valid (q, CutFoot.upperOf v) <
        opening.refinedCoordinate valid (p, CutFoot.upperOf u) := by
  have qLeft : q.val.1.portRightward v = false := by simp [strip.direction, right]
  have rightAtRoot := Site.incidentRightward_at_opening valid opening.root opening.leftmost
  have qOther : q ≠ opening.root := by
    intro eq
    subst q
    have port := opening.root_retained_upper valid qMem
    simp [port, Site.portRightward, rightAtRoot] at qLeft
  by_cases pRoot : p = opening.root
  · subst p
    obtain rfl := opening.root_retained_upper valid pMem
    refine ⟨opening.refine_lt_of_coordinate_lt valid ?_, opening.refine_lt_of_coordinate_lt valid ?_⟩
    · simpa [boundaryCoordinate, CutFoot.lowerOf, CutFoot.coordinate, opening.opening_contacts valid] using
        (opening.nonopening_bounds valid qOther (CutFoot.lowerOf v)).1
    · simpa [boundaryCoordinate, CutFoot.upperOf, CutFoot.coordinate, opening.opening_contacts valid] using
        (opening.nonopening_bounds valid qOther (CutFoot.upperOf v)).2
  · have hp := opening.prepared_contacts_eq valid p
    have hq := opening.prepared_contacts_eq valid q
    obtain ⟨upper, lower⟩ := strip.wall_intervals valid p q right hp hq
      (opening.station_ne_opening pRoot) (opening.station_ne_opening qOther)
    have range := strip.range
    simp only [right, ↓reduceIte] at range
    exact ⟨opening.lowerWall_advances valid range.width (by simpa [boundaryCoordinate] using lower.ordered),
      opening.upperWall_advances valid range.width (by simpa [boundaryCoordinate] using upper.ordered)⟩

/-- The last foot is the upper contact of the opening. Its outward
port wraps to the lower contact of the same cut. -/
def boundaryLast : Foot runs := (opening.root, .upper)

private theorem cap_advances (valid : check runs = true) (p : StationPort runs)
    (inactive : portKey p ∉ opening.retainedPorts)
    (notLast : departureEquiv runs p ≠ opening.boundaryLast) :
    opening.refinedCoordinate valid (departureEquiv runs p) <
      opening.refinedCoordinate valid (arrivalEquiv runs p) := by
  classical
  have excluded : portKey p ∈ finiteCapPorts runs ∪ exteriorCapPorts runs ∪ opening.slitPorts := by
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    exact inactive (opening.mem_retainedPorts.mpr ⟨p.1.property, h.1.1, h.1.2, h.2⟩)
  apply opening.refine_lt_of_coordinate_lt valid
  obtain ⟨q, port⟩ := p
  let prepared := opening.prepared valid q
  change (CutFoot.departure q.val.1 port).coordinate prepared.contacts <
    (CutFoot.arrival q.val.1 port).coordinate prepared.contacts
  rw [CutFoot.departure_eq, CutFoot.arrival_eq]
  simp only [Finset.mem_union, or_assoc] at excluded
  rcases excluded with finite | exterior | slit
  · obtain ⟨_, a, b, i, turn, cap⟩ := mem_finiteCapPorts.mp finite
    have order := finiteCap_feet_order valid q prepared (opening.prepared_candidate valid q) port turn cap
    cases dir : q.val.1.portRightward port <;> simpa [dir] using order
  · obtain ⟨_, top, bottom⟩ := mem_exteriorCapPorts.mp exterior
    have opp : port = .opposite := exteriorPort_opposite top bottom
    subst port
    have aboveNone : q.val.1.above runs = none := top
    by_cases atRoot : q = opening.root
    · subst q
      have right := Site.incidentRightward_at_opening valid opening.root opening.leftmost
      have eq : departureEquiv runs (opening.root, .opposite) = opening.boundaryLast := by
        simp [departureEquiv, boundaryLast, CutFoot.departure_eq, Site.portRightward, right, CutFoot.upperOf]
      exact (notLast eq).elim
    · have left := opening.exterior_incidentLeftward valid q exterior atRoot
      have origin := (encodeSite_lowerBoundary valid opening.root).1
      have topGap : (encodeExteriorSite runs q).gluing.topGap = none := by
        simpa [aboveNone] using encodeSite_topGap runs q
      have order := (ExteriorCandidate.openContacts_upper_last (opening.prepared_contacts_eq valid q)
        origin (opening.station_ne_opening atRoot) topGap).2.2
      simpa [Site.portRightward, left, OpenCut.portFeet, prepared] using order
  · change (q.val, port) ∈ opening.slitPorts at slit
    simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at slit
    have right := Site.incidentRightward_at_opening valid opening.root opening.leftmost
    rcases slit with ⟨same, rfl⟩ | ⟨same, rfl⟩
    · have eq : q = opening.root := Subtype.ext same
      subst q
      simp [Site.portRightward, right, OpenCut.portFeet, prepared, opening.opening_contacts valid]
    · have eq : q = opening.far := Subtype.ext same
      subst q
      have left : opening.far.val.1.portRightward opening.farPort = false := by
        simpa [Site.portRightward, right] using opening.lowerStrip.direction
      have order := opening.lowerStrip.opening_lower_feet_order valid opening.root opening.far
        opening.leftmost prepared (opening.prepared_candidate valid opening.far)
      simpa [left] using order

private theorem retained_advances (valid : check runs = true) (p : StationPort runs)
    (retained : portKey p ∈ opening.retainedPorts) :
    opening.refinedCoordinate valid (departureEquiv runs p) <
      opening.refinedCoordinate valid (arrivalEquiv runs (opening.crossPort valid p)) := by
  rw [opening.crossPort_retained valid p retained]
  let target := opening.partner valid ⟨portKey p, retained⟩
  let q := opening.readPort target
  change opening.refinedCoordinate valid (p.1, CutFoot.departure p.1.val.1 p.2) <
    opening.refinedCoordinate valid (q.1, CutFoot.arrival q.1.val.1 q.2)
  have strip : StripJoins runs p.1.val.1 q.1.val.1 p.2 q.2 := opening.joins_partner valid ⟨portKey p, retained⟩
  have qMem : (q.1.val, q.2) ∈ opening.retainedPorts := target.property
  rw [CutFoot.departure_eq, CutFoot.arrival_eq, strip.direction]
  cases direction : p.1.val.1.portRightward p.2
  · have right : q.1.val.1.portRightward q.2 = true := by simp [strip.direction, direction]
    simpa [direction] using (opening.retained_pair_advances valid qMem retained strip.symm right).2
  · simpa [direction] using (opening.retained_pair_advances valid retained qMem strip direction).1

/-- Every step of the boundary walk advances unless it wraps at the
upper contact of the opening. -/
theorem boundaryNext_advances (valid : check runs = true) {x : Foot runs} (notLast : x ≠ opening.boundaryLast) :
    opening.refinedCoordinate valid x < opening.refinedCoordinate valid (opening.boundaryNext valid x) := by
  let p := (departureEquiv runs).symm x
  have dep : departureEquiv runs p = x := (departureEquiv runs).apply_symm_apply x
  rw [← dep, opening.boundaryNext_departure valid p]
  classical
  by_cases retained : portKey p ∈ opening.retainedPorts
  · exact opening.retained_advances valid p retained
  · rw [opening.crossPort_cap valid p retained]
    exact opening.cap_advances valid p retained (dep ▸ notLast)

private theorem boundaryCoordinate_bound (valid : check runs = true) (x : Foot runs) :
    opening.boundaryCoordinate valid x ≤ endCoordinate runs := by
  obtain ⟨p, foot⟩ := x
  by_cases atRoot : p = opening.root
  · subst p
    cases foot <;> simp [boundaryCoordinate, CutFoot.coordinate, opening.opening_contacts valid, endCoordinate]
    omega
  · exact (opening.nonopening_bounds valid atRoot foot).2.le

private noncomputable def boundaryPosition (valid : check runs = true) (x : Foot runs) :
    Fin ((endCoordinate runs + 1) * (farthestX runs + 1)) := by
  refine ⟨opening.refinedCoordinate valid x, ?_⟩
  have cx := opening.boundaryCoordinate_bound valid x
  have bound := Nat.mul_le_mul_right (farthestX runs + 1) cx
  have offset := footOffset_bound x
  unfold refinedCoordinate
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Following the boundary walls connects every station to the opening. -/
theorem graph_connected (valid : check runs = true) : opening.graph.Connected := by
  apply opening.connected_of_boundary_walk Prod.fst (fun p => ⟨(p, CutFoot.station), rfl⟩)
    (opening.boundaryNext valid) opening.boundaryLast (opening.boundaryPosition valid)
  · intro x notLast
    exact opening.boundaryNext_advances valid notLast
  · exact opening.boundaryNext_station valid

/-- The strips retained after opening form a tree of stations. -/
theorem graph_isTree (valid : check runs = true) : opening.graph.IsTree :=
  opening.graph_isTree_of_connected valid (opening.graph_connected valid)

/-- The last step wraps to the lower contact of the opening. -/
theorem boundaryNext_last (valid : check runs = true) :
    opening.boundaryNext valid opening.boundaryLast = (opening.root, CutFoot.lower) := by
  have right := Site.incidentRightward_at_opening valid opening.root opening.leftmost
  let p : StationPort runs := (opening.root, .opposite)
  have dep : departureEquiv runs p = opening.boundaryLast := by
    simp [p, departureEquiv, boundaryLast, CutFoot.departure_eq, Site.portRightward, right, CutFoot.upperOf]
  have cap : portKey p ∉ opening.retainedPorts := by
    intro retained
    have exterior := (opening.mem_retainedPorts.mp retained).2.2.1
    exact exterior (mem_exteriorCapPorts.mpr
      ⟨opening.root.property, Site.contacts_at_opening valid opening.root opening.leftmost⟩)
  rw [← dep, opening.boundaryNext_departure valid p, opening.crossPort_cap valid p cap]
  simp [p, arrivalEquiv, CutFoot.arrival_eq, Site.portRightward, right, CutFoot.lowerOf]

/-- Every departure reaches the end of the opened boundary after
finitely many steps. -/
theorem boundaryNext_reaches_last (valid : check runs = true) (x : Foot runs) :
    ∃ n, (opening.boundaryNext valid)^[n] x = opening.boundaryLast := by
  let pos := opening.boundaryPosition valid
  let bound := (endCoordinate runs + 1) * (farthestX runs + 1)
  induction x using (measure (fun x => bound - (pos x).val)).wf.induction with
  | h x ih =>
    by_cases last : x = opening.boundaryLast
    · exact ⟨0, last⟩
    · have lt : (pos x).val < (pos (opening.boundaryNext valid x)).val :=
        opening.boundaryNext_advances valid last
      have bounded := (pos (opening.boundaryNext valid x)).isLt
      have decrease : bound - (pos (opening.boundaryNext valid x)).val < bound - (pos x).val := by
        dsimp only [bound] at bounded ⊢
        omega
      obtain ⟨n, reaches⟩ := ih _ decrease
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

/-- The number of steps to the upper contact of the opening without
wrapping to the first foot. -/
noncomputable def distanceToLast (valid : check runs = true) (x : Foot runs) : Nat := by
  classical
  exact Nat.find (opening.boundaryNext_reaches_last valid x)

theorem iterate_distanceToLast (valid : check runs = true) (x : Foot runs) :
    (opening.boundaryNext valid)^[opening.distanceToLast valid x] x = opening.boundaryLast := by
  classical
  exact Nat.find_spec (opening.boundaryNext_reaches_last valid x)

theorem distanceToLast_next (valid : check runs = true) {x : Foot runs} (last : x ≠ opening.boundaryLast) :
    opening.distanceToLast valid (opening.boundaryNext valid x) + 1 = opening.distanceToLast valid x := by
  classical
  have first := opening.iterate_distanceToLast valid x
  have second := opening.iterate_distanceToLast valid (opening.boundaryNext valid x)
  cases distance : opening.distanceToLast valid x with
  | zero => rw [distance, Function.iterate_zero_apply] at first; exact (last first).elim
  | succ n =>
    rw [distance, Function.iterate_succ_apply] at first
    have lo := Nat.find_min' (opening.boundaryNext_reaches_last valid (opening.boundaryNext valid x)) first
    have hi := Nat.find_min' (opening.boundaryNext_reaches_last valid x)
      (by rwa [Function.iterate_succ_apply] :
        (opening.boundaryNext valid)^[opening.distanceToLast valid (opening.boundaryNext valid x) + 1] x =
          opening.boundaryLast)
    change opening.distanceToLast valid (opening.boundaryNext valid x) ≤ n at lo
    change opening.distanceToLast valid x ≤ opening.distanceToLast valid (opening.boundaryNext valid x) + 1 at hi
    omega

private theorem iterate_from_distance (valid : check runs = true) {x y : Foot runs}
    (ordered : opening.distanceToLast valid y ≤ opening.distanceToLast valid x) :
    (opening.boundaryNext valid)^[opening.distanceToLast valid x - opening.distanceToLast valid y] x = y := by
  apply ((opening.boundaryNext valid).injective.iterate (opening.distanceToLast valid y))
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le ordered]
  exact (opening.iterate_distanceToLast valid x).trans (opening.iterate_distanceToLast valid y).symm

private theorem iterate_prefix_increases (valid : check runs = true) (x : Foot runs)
    {n : Nat} (positive : 0 < n) (within : n ≤ opening.distanceToLast valid x) :
    opening.refinedCoordinate valid x <
      opening.refinedCoordinate valid ((opening.boundaryNext valid)^[n] x) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    let y := (opening.boundaryNext valid)^[n] x
    have notLast : y ≠ opening.boundaryLast := by
      intro eq
      have premature := Nat.find_min' (opening.boundaryNext_reaches_last valid x) eq
      change opening.distanceToLast valid x ≤ n at premature
      omega
    have before : opening.refinedCoordinate valid x ≤ opening.refinedCoordinate valid y := by
      by_cases zero : n = 0
      · subst n
        exact Nat.le_refl _
      · exact (ih (Nat.pos_of_ne_zero zero) (by omega)).le
    rw [Function.iterate_succ_apply']
    exact before.trans_lt (opening.boundaryNext_advances valid notLast)

/-- The walk visits every foot in increasing order before wrapping.
Distances to the last foot therefore compare in the reverse order. -/
theorem refinedCoordinate_lt_iff_distance (valid : check runs = true) (x y : Foot runs) :
    opening.refinedCoordinate valid x < opening.refinedCoordinate valid y ↔
      opening.distanceToLast valid y < opening.distanceToLast valid x := by
  have fromDistance (a b : Foot runs) (before : opening.distanceToLast valid b < opening.distanceToLast valid a) :
      opening.refinedCoordinate valid a < opening.refinedCoordinate valid b := by
    have increasing := opening.iterate_prefix_increases valid a
      (Nat.sub_pos_of_lt before) (Nat.sub_le _ _)
    rwa [opening.iterate_from_distance valid before.le] at increasing
  refine ⟨fun before => ?_, fromDistance x y⟩
  rcases Nat.lt_trichotomy (opening.distanceToLast valid y) (opening.distanceToLast valid x) with lt | eq | gt
  · exact lt
  · have same := opening.iterate_from_distance valid (x := x) (y := y) eq.le
    rw [eq, Nat.sub_self, Function.iterate_zero_apply] at same
    exact (before.ne (congrArg (opening.refinedCoordinate valid) same)).elim
  · exact (before.asymm (fromDistance y x gt)).elim

/-- A nonwrapping step leaves no foot strictly between its endpoints. -/
theorem boundaryNext_no_skip (valid : check runs = true) {x : Foot runs} (notLast : x ≠ opening.boundaryLast)
    (y : Foot runs) :
    ¬ (opening.refinedCoordinate valid x < opening.refinedCoordinate valid y ∧
      opening.refinedCoordinate valid y < opening.refinedCoordinate valid (opening.boundaryNext valid x)) := by
  rintro ⟨lo, hi⟩
  have first := (opening.refinedCoordinate_lt_iff_distance valid _ _).mp lo
  have second := (opening.refinedCoordinate_lt_iff_distance valid _ _).mp hi
  have next := opening.distanceToLast_next valid notLast
  omega

private theorem edgeAt_eq_of_right (valid : check runs = true) (p q : StationPort runs)
    (hp : portKey p ∈ opening.retainedPorts) (hq : portKey q ∈ opening.retainedPorts)
    (right : p.1.val.1.portRightward p.2 = true) (strip : StripJoins runs p.1.val.1 q.1.val.1 p.2 q.2) :
    (opening.edgeAt valid ⟨portKey p, Finset.mem_filter.mpr ⟨hp, right⟩⟩).val = s(p.1, q.1) := by
  let source : opening.retainedPorts := ⟨portKey p, hp⟩
  let target : opening.retainedPorts := ⟨portKey q, hq⟩
  have matched := opening.partner_eq_of_strip valid source target strip
  change s(p.1, (opening.readPort (opening.partner valid source)).1) = s(p.1, q.1)
  rw [matched, opening.readPort_mk q hq]

private theorem port_eq_of_right_strip (valid : check runs = true)
    {p q : {p // p ∈ indexedSites runs}} {u v a b : Port}
    (pu : (p.val, u) ∈ opening.retainedPorts) (qv : (q.val, v) ∈ opening.retainedPorts)
    (pa : (p.val, a) ∈ opening.retainedPorts) (qb : (q.val, b) ∈ opening.retainedPorts)
    (first : StripJoins runs p.val.1 q.val.1 u v) (second : StripJoins runs p.val.1 q.val.1 a b)
    (right : p.val.1.portRightward u = true) : u = a := by
  have xrange := first.range
  simp only [right, ↓reduceIte] at xrange
  have otherRight : p.val.1.portRightward a = true := by
    have xrange' := second.range
    cases dir : p.val.1.portRightward a
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at xrange'
      exact (xrange.width.asymm xrange'.width).elim
    · rfl
  have edge := opening.edgeAt_eq_of_right valid (p, u) (q, v) pu qv right first
  have same := opening.edgeAt_eq_of_right valid (p, a) (q, b) pa qb otherRight second
  have bijective := opening.edgeAt_bijective_of_connected valid (opening.graph_connected valid)
  exact congrArg (fun w : opening.rightwardPorts => w.val.2)
    (bijective.1 (Subtype.ext (edge.trans same.symm)))

/-- The two stations of a retained strip determine both of its ports. -/
theorem retained_ports_unique (valid : check runs = true)
    {p q : {p // p ∈ indexedSites runs}} {u v a b : Port}
    (pu : (p.val, u) ∈ opening.retainedPorts) (qv : (q.val, v) ∈ opening.retainedPorts)
    (pa : (p.val, a) ∈ opening.retainedPorts) (qb : (q.val, b) ∈ opening.retainedPorts)
    (first : StripJoins runs p.val.1 q.val.1 u v) (second : StripJoins runs p.val.1 q.val.1 a b) :
    u = a ∧ v = b := by
  cases dir : p.val.1.portRightward u
  · have qRight : q.val.1.portRightward v = true := by simp [first.direction, dir]
    have eq := opening.port_eq_of_right_strip valid qv pu qb pa first.symm second.symm qRight
    subst b
    exact ⟨(StripJoins.unique valid q p p first.symm second.symm).2, rfl⟩
  · have eq := opening.port_eq_of_right_strip valid pu qv pa qb first second dir
    subst a
    exact ⟨rfl, (StripJoins.unique valid p q q first second).2⟩

private theorem boundaryNext_ports (valid : check runs = true) {x : Foot runs}
    (distinct : x.1 ≠ (opening.boundaryNext valid x).1) :
    ∃ u v, (x.1.val, u) ∈ opening.retainedPorts ∧
      ((opening.boundaryNext valid x).1.val, v) ∈ opening.retainedPorts ∧
      StripJoins runs x.1.val.1 (opening.boundaryNext valid x).1.val.1 u v ∧
      (opening.boundaryNext valid x).2 = CutFoot.arrival (opening.boundaryNext valid x).1.val.1 v := by
  let p := (departureEquiv runs).symm x
  have dep : departureEquiv runs p = x := (departureEquiv runs).apply_symm_apply x
  rw [← dep, opening.boundaryNext_departure valid p] at distinct ⊢
  classical
  by_cases retained : portKey p ∈ opening.retainedPorts
  · rw [opening.crossPort_retained valid p retained]
    let target := opening.partner valid ⟨portKey p, retained⟩
    exact ⟨p.2, target.val.2, retained, target.property,
      opening.joins_partner valid ⟨portKey p, retained⟩, rfl⟩
  · rw [opening.crossPort_cap valid p retained] at distinct
    exact (distinct rfl).elim

/-- On leaving a station through a port, the first return to that
station is at the arrival foot of the same port. For an uncapped
port the retained strip is a bridge of the station tree. -/
theorem boundary_first_return (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) (u : Port)
    {n : Nat} (positive : 0 < n)
    (returns : ((opening.boundaryNext valid)^[n] (p, CutFoot.departure p.val.1 u)).1 = p)
    (before : ∀ i, 0 < i → i < n →
      ((opening.boundaryNext valid)^[i] (p, CutFoot.departure p.val.1 u)).1 ≠ p) :
    (opening.boundaryNext valid)^[n] (p, CutFoot.departure p.val.1 u) = (p, CutFoot.arrival p.val.1 u) := by
  let source : StationPort runs := (p, u)
  let walk := fun k => (opening.boundaryNext valid)^[k] (departureEquiv runs source)
  change (walk n).1 = p at returns
  change ∀ i, 0 < i → i < n → (walk i).1 ≠ p at before
  change walk n = arrivalEquiv runs source
  have step (i : Nat) : walk (i + 1) = opening.boundaryNext valid (walk i) :=
    Function.iterate_succ_apply' _ i _
  have first : walk 1 = arrivalEquiv runs (opening.crossPort valid source) := by
    change opening.boundaryNext valid (departureEquiv runs source) = _
    exact opening.boundaryNext_departure valid source
  classical
  by_cases retained : portKey source ∈ opening.retainedPorts
  · rw [opening.crossPort_retained valid source retained] at first
    let target := opening.partner valid ⟨portKey source, retained⟩
    let q := (opening.readPort target).1
    have firstStation : (walk 1).1 = q := congrArg Prod.fst first
    have firstStrip : StripJoins runs p.val.1 q.val.1 u target.val.2 :=
      opening.joins_partner valid ⟨portKey source, retained⟩
    have different : p ≠ q :=
      fun eq => firstStrip.distinct (congrArg (fun t : {t // t ∈ indexedSites runs} => t.val.1.x) eq)
    have more : 1 < n := by
      by_contra! h
      have one : n = 1 := by omega
      subst n
      exact different (returns.symm.trans firstStation)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let remaining := opening.graph.deleteEdges {s(p, q)}
    have adjacent : opening.graph.Adj p q := ⟨u, target.val.2, retained, target.property, firstStrip⟩
    have bridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (opening.graph_isTree valid).isAcyclic) adjacent
    have apart : ¬ remaining.Reachable q p := fun reach => (SimpleGraph.isBridge_iff.mp bridge) reach.symm
    have reach (j : Nat) (within : j + 1 < k + 2) : remaining.Reachable q (walk (j + 1)).1 := by
      induction j with
      | zero => rw [firstStation]
      | succ j ih =>
        have earlier := ih (by omega)
        rw [show j + 1 + 1 = j + 2 by omega] at within ⊢
        have away := before (j + 1) (by omega) (by omega)
        have away' := before (j + 2) (by omega) within
        rcases opening.boundaryNext_station valid (walk (j + 1)) with equal | edge
        · rw [← step, show j + 1 + 1 = j + 2 by omega] at equal
          exact equal ▸ earlier
        · rw [← step, show j + 1 + 1 = j + 2 by omega] at edge
          apply earlier.trans
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.deleteEdges_adj.mpr ⟨edge, ?_⟩
          intro gone
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp gone) with ⟨atP, _⟩ | ⟨_, atP⟩
          · exact away atP
          · exact away' atP
    have prior := reach k (by omega)
    have noStay : (walk (k + 1)).1 ≠ (opening.boundaryNext valid (walk (k + 1))).1 := by
      rw [← step, show k + 1 + 1 = k + 2 by omega, returns]
      exact before (k + 1) (by omega) (by omega)
    obtain ⟨v, w, vm, wm, strip, arrives⟩ := opening.boundaryNext_ports valid noStay
    rw [← step, show k + 1 + 1 = k + 2 by omega, returns] at wm strip
    have other := before (k + 1) (by omega) (by omega)
    have atQ : (walk (k + 1)).1 = q := by
      by_contra notQ
      apply apart
      apply prior.trans
      apply SimpleGraph.Adj.reachable
      refine SimpleGraph.deleteEdges_adj.mpr ⟨⟨v, w, vm, wm, strip⟩, ?_⟩
      intro gone
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp gone) with ⟨atP, _⟩ | ⟨atQ, _⟩
      · exact other atP
      · exact notQ atQ
    rw [atQ] at vm strip
    have same := (opening.retained_ports_unique valid vm wm target.property retained strip firstStrip.symm).2
    rw [← step, show k + 1 + 1 = k + 2 by omega, returns, same] at arrives
    exact Prod.ext returns arrives
  · rw [opening.crossPort_cap valid source retained] at first
    have one : n = 1 := by
      by_contra ne
      exact before 1 (by omega) (by omega) (congrArg Prod.fst first)
    simpa [one] using first

private def boundaryFirst : Foot runs := (opening.root, .lower)

private theorem distanceToLast_le_first (valid : check runs = true) (x : Foot runs) :
    opening.distanceToLast valid x ≤ opening.distanceToLast valid opening.boundaryFirst := by
  by_cases first : x = opening.boundaryFirst
  · rw [first]
  · apply Nat.le_of_lt
    apply (opening.refinedCoordinate_lt_iff_distance valid _ _).mp
    apply opening.refine_lt_of_coordinate_lt valid
    have zero : opening.boundaryCoordinate valid opening.boundaryFirst = 0 := by
      simp [boundaryCoordinate, boundaryFirst, CutFoot.coordinate, opening.opening_contacts valid]
    rw [zero]
    obtain ⟨p, foot⟩ := x
    by_cases root : p = opening.root
    · subst p
      cases foot
      · simp [boundaryCoordinate, CutFoot.coordinate, opening.opening_contacts valid]
      · simp [boundaryCoordinate, CutFoot.coordinate, opening.opening_contacts valid, endCoordinate]
      · exact (first rfl).elim
    · exact Nat.zero_lt_of_lt (opening.nonopening_bounds valid root foot).1

private theorem distance_after_prefix (valid : check runs = true) (x : Foot runs)
    {n : Nat} (within : n ≤ opening.distanceToLast valid x) :
    opening.distanceToLast valid ((opening.boundaryNext valid)^[n] x) = opening.distanceToLast valid x - n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have notLast : (opening.boundaryNext valid)^[n] x ≠ opening.boundaryLast := by
      intro eq
      have bound := Nat.find_min' (opening.boundaryNext_reaches_last valid x) eq
      change opening.distanceToLast valid x ≤ n at bound
      omega
    have drop := opening.distanceToLast_next valid notLast
    rw [ih (by omega)] at drop
    rw [Function.iterate_succ_apply']
    omega

private theorem iterate_wrap (valid : check runs = true) (x : Foot runs) (n : Nat) :
    (opening.boundaryNext valid)^[n + (opening.distanceToLast valid x + 1)] x =
      (opening.boundaryNext valid)^[n] opening.boundaryFirst := by
  rw [Function.iterate_add_apply, Function.iterate_succ_apply', opening.iterate_distanceToLast valid,
    opening.boundaryNext_last valid]
  rfl

private noncomputable def cyclicDistance (valid : check runs = true) (x y : Foot runs) : Nat :=
  let a := opening.distanceToLast valid x
  let b := opening.distanceToLast valid y
  if b ≤ a then a - b else a + 1 + (opening.distanceToLast valid opening.boundaryFirst - b)

private theorem iterate_cyclicDistance (valid : check runs = true) (x y : Foot runs) :
    (opening.boundaryNext valid)^[opening.cyclicDistance valid x y] x = y := by
  simp only [cyclicDistance]
  split
  · exact opening.iterate_from_distance valid (by assumption)
  · rw [Nat.add_comm, opening.iterate_wrap valid]
    exact opening.iterate_from_distance valid (opening.distanceToLast_le_first valid y)

private theorem cyclicDistance_le_of_iterate (valid : check runs = true) {x y : Foot runs}
    {n : Nat} (eq : (opening.boundaryNext valid)^[n] x = y) :
    opening.cyclicDistance valid x y ≤ n := by
  let a := opening.distanceToLast valid x
  let b := opening.distanceToLast valid y
  let count := opening.distanceToLast valid opening.boundaryFirst
  change (if b ≤ a then a - b else a + 1 + (count - b)) ≤ n
  by_cases noWrap : n ≤ a
  · have d := opening.distance_after_prefix valid x noWrap
    rw [eq] at d
    change b = a - n at d
    simp [d]
    omega
  · by_cases nowrap : b ≤ a
    · simp [nowrap]
      omega
    · simp only [nowrap, ↓reduceIte]
      let t := n - (a + 1)
      have sum : t + (a + 1) = n := by dsimp [t]; omega
      by_cases within : t ≤ count
      · have step := opening.iterate_wrap valid x t
        rw [show t + (opening.distanceToLast valid x + 1) = n from sum, eq] at step
        have d := opening.distance_after_prefix valid opening.boundaryFirst within
        rw [← step] at d
        change b = count - t at d
        omega
      · omega

private theorem cyclicDistance_lt_of_inside (valid : check runs = true) {x y z : Foot runs}
    (inside : BoundaryCut.CircInterior (opening.refinedCoordinate valid x)
      (opening.refinedCoordinate valid y) (opening.refinedCoordinate valid z)) :
    opening.cyclicDistance valid x z < opening.cyclicDistance valid x y := by
  let a := opening.distanceToLast valid x
  let b := opening.distanceToLast valid y
  let c := opening.distanceToLast valid z
  let count := opening.distanceToLast valid opening.boundaryFirst
  have coordLe : opening.refinedCoordinate valid x ≤ opening.refinedCoordinate valid y ↔ b ≤ a := by
    rw [← not_lt, ← not_lt, opening.refinedCoordinate_lt_iff_distance valid]
  change (if c ≤ a then a - c else a + 1 + (count - c)) <
    (if b ≤ a then a - b else a + 1 + (count - b))
  have inOrder := inside
  simp only [BoundaryCut.CircInterior, coordLe, opening.refinedCoordinate_lt_iff_distance valid] at inOrder
  change (if b ≤ a then c < a ∧ b < c else c < a ∨ b < c) at inOrder
  by_cases nowrap : b ≤ a
  · simp only [nowrap, ↓reduceIte] at inOrder
    simp [nowrap, inOrder.1.le]
    omega
  · simp only [nowrap, ↓reduceIte] at inOrder
    rcases inOrder with low | high
    · simp [nowrap, low.le]
      omega
    · have ca : ¬ c ≤ a := by omega
      have cb : c ≤ count := opening.distanceToLast_le_first valid z
      simp [nowrap, ca]
      omega

private theorem cyclicDistance_pos (valid : check runs = true) {x y : Foot runs} (different : x ≠ y) :
    0 < opening.cyclicDistance valid x y := by
  apply Nat.pos_of_ne_zero
  intro eq
  have reach := opening.iterate_cyclicDistance valid x y
  rw [eq, Function.iterate_zero_apply] at reach
  exact different reach

private theorem no_cut_foot_between (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) (foot : CutFoot)
    (notDeparture : foot ≠ CutFoot.departure p.val.1 port) :
    ¬ BoundaryCut.CircInterior
      (opening.refinedCoordinate valid (p, CutFoot.departure p.val.1 port))
      (opening.refinedCoordinate valid (p, CutFoot.arrival p.val.1 port))
      (opening.refinedCoordinate valid (p, foot)) := by
  classical
  intro inside
  let x : Foot runs := (p, CutFoot.departure p.val.1 port)
  let y : Foot runs := (p, CutFoot.arrival p.val.1 port)
  let z : Foot runs := (p, foot)
  have diff : x ≠ y := by
    intro eq
    have same := congrArg Prod.snd eq
    change CutFoot.departure p.val.1 port = CutFoot.arrival p.val.1 port at same
    cases h : p.val.1.incidentRightward <;> cases port <;>
      simp [CutFoot.departure_eq, CutFoot.arrival_eq, Site.portRightward, h,
        CutFoot.upperOf, CutFoot.lowerOf] at same
  have returns : ∃ n, 0 < n ∧ ((opening.boundaryNext valid)^[n] x).1 = p :=
    ⟨opening.cyclicDistance valid x y, opening.cyclicDistance_pos valid diff,
      congrArg Prod.fst (opening.iterate_cyclicDistance valid x y)⟩
  let n := Nat.find returns
  have hit : 0 < n ∧ ((opening.boundaryNext valid)^[n] x).1 = p := Nat.find_spec returns
  have avoids (i : Nat) (positive : 0 < i) (earlier : i < n) :
      ((opening.boundaryNext valid)^[i] x).1 ≠ p :=
    fun same => (Nat.not_lt_of_ge (Nat.find_min' returns ⟨positive, same⟩)) earlier
  have firstReturn : (opening.boundaryNext valid)^[n] x = y :=
    opening.boundary_first_return valid p port hit.1 hit.2 avoids
  have whenReturns := opening.cyclicDistance_le_of_iterate valid firstReturn
  have earlier : opening.cyclicDistance valid x z < n :=
    (opening.cyclicDistance_lt_of_inside valid inside).trans_le whenReturns
  have xz : x ≠ z := fun eq => notDeparture (congrArg Prod.snd eq.symm)
  exact avoids _ (opening.cyclicDistance_pos valid xz) earlier
    (congrArg Prod.fst (opening.iterate_cyclicDistance valid x z))

private theorem coordinate_injective_at_station (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) :
    Function.Injective (fun f => opening.boundaryCoordinate valid (p, f)) := by
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut (opening.prepared valid p).cut_eq
  intro a b eq
  cases a <;> cases b <;>
    simp [boundaryCoordinate, CutFoot.coordinate, su, su.symm, sl, sl.symm, ul, ul.symm] at eq ⊢

private theorem refined_lt_iff_at_station (valid : check runs = true) (p : {p // p ∈ indexedSites runs})
    (a b : CutFoot) :
    opening.refinedCoordinate valid (p, a) < opening.refinedCoordinate valid (p, b) ↔
      opening.boundaryCoordinate valid (p, a) < opening.boundaryCoordinate valid (p, b) := by
  refine ⟨fun lt => ?_, opening.refine_lt_of_coordinate_lt valid⟩
  rcases Nat.lt_trichotomy (opening.boundaryCoordinate valid (p, a))
      (opening.boundaryCoordinate valid (p, b)) with h | h | h
  · exact h
  · obtain rfl := opening.coordinate_injective_at_station valid p h
    omega
  · have rev := opening.refine_lt_of_coordinate_lt valid h
    omega

/-- A station's cut follows the cyclic order of its geometric ports.
The first return along the boundary comes back to the same port, so
the third foot cannot occur inside that port's arc. -/
theorem prepared_cut_order (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) :
    if p.val.1.incidentRightward then (opening.prepared valid p).contacts.rightwardOrder
    else ¬ (opening.prepared valid p).contacts.rightwardOrder := by
  let c := (opening.prepared valid p).contacts
  have less := opening.refined_lt_iff_at_station valid p
  have le (a b : CutFoot) :
      opening.refinedCoordinate valid (p, a) ≤ opening.refinedCoordinate valid (p, b) ↔
        opening.boundaryCoordinate valid (p, a) ≤ opening.boundaryCoordinate valid (p, b) :=
    (not_lt (α := Nat)).symm.trans ((not_congr (less b a)).trans not_lt)
  have other : CutFoot.station ≠ CutFoot.departure p.val.1 .opposite := by
    cases h : p.val.1.incidentRightward <;>
      simp [CutFoot.departure_eq, Site.portRightward, h, CutFoot.upperOf, CutFoot.lowerOf]
  have noInside := opening.no_cut_foot_between valid p .opposite .station other
  simp only [BoundaryCut.CircInterior, le, less] at noInside
  obtain ⟨su, sl, ul⟩ := OpenCut.distinct_of_cut (opening.prepared valid p).cut_eq
  change c.station ≠ c.upper at su
  change c.station ≠ c.lower at sl
  change c.upper ≠ c.lower at ul
  change if p.val.1.incidentRightward then c.rightwardOrder else ¬ c.rightwardOrder
  cases dir : p.val.1.incidentRightward
  · have absent : ¬ BoundaryCut.CircInterior c.lower c.upper c.station := by
      simpa [boundaryCoordinate, CutFoot.coordinate, CutFoot.departure_eq, CutFoot.arrival_eq,
        CutFoot.upperOf, CutFoot.lowerOf, Site.portRightward, dir, BoundaryCut.CircInterior, c] using noInside
    by_cases ordered : c.lower ≤ c.upper <;>
      simp [BoundaryCut.CircInterior, ordered, OpenCut.rightwardOrder] at absent ⊢ <;> omega
  · have absent : ¬ BoundaryCut.CircInterior c.upper c.lower c.station := by
      simpa [boundaryCoordinate, CutFoot.coordinate, CutFoot.departure_eq, CutFoot.arrival_eq,
        CutFoot.upperOf, CutFoot.lowerOf, Site.portRightward, dir, BoundaryCut.CircInterior, c] using noInside
    by_cases ordered : c.upper ≤ c.lower <;>
      simp [BoundaryCut.CircInterior, ordered, OpenCut.rightwardOrder] at absent ⊢ <;> omega

/-- The cut order applies to every mask for the geometrically encoded
station. -/
theorem cut_order (valid : check runs = true) (p : {p // p ∈ indexedSites runs})
    (v : Prepared (word runs) (encodeSite runs opening.root).station)
    (encoded : v.candidate = encodeExteriorSite runs p) :
    if p.val.1.incidentRightward then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder := by
  have opened := v.contacts_eq
  rw [encoded] at opened
  have same := Option.some.inj ((opening.prepared_contacts_eq valid p).symm.trans opened)
  simpa only [same] using opening.prepared_cut_order valid p

/-- Away from the opening, a traced strip has the exact boundary wall
order selected by its two prepared ports. Both walls contain no station. -/
theorem retained_wall_order (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) (pOther : p ≠ opening.root) (qOther : q ≠ opening.root)
    (a b : Prepared (word runs) (encodeSite runs opening.root).station)
    (pa : a.candidate = encodeExteriorSite runs p) (qb : b.candidate = encodeExteriorSite runs q)
    (k l : Fin 3) (strip : StripJoins runs p.val.1 q.val.1 (a.port k) (b.port l)) :
    a.cut.JoinedByWalls k b.cut l ∧
      ∀ {s x}, openStation (word runs) (encodeSite runs opening.root).station s = some x →
        ¬ BoundaryCut.CircInterior (a.cut.start k) (b.cut.stop l) x ∧
        ¬ BoundaryCut.CircInterior (b.cut.start l) (a.cut.stop k) x := by
  have pNe : a.candidate.station ≠ (encodeSite runs opening.root).station := pa ▸ opening.station_ne_opening pOther
  have qNe : b.candidate.station ≠ (encodeSite runs opening.root).station := qb ▸ opening.station_ne_opening qOther
  have pOrder := opening.cut_order valid p a pa
  have qOrder := opening.cut_order valid q b qb
  cases right : p.val.1.portRightward (a.port k)
  · have qRight : q.val.1.portRightward (b.port l) = true := by simp [strip.direction, right]
    obtain ⟨walls, empty⟩ :=
      strip.symm.ordered_prepared_ports valid q p b a qb pa qNe pNe l k qRight qOrder pOrder
    exact ⟨walls.symm, fun hs => (empty hs).symm⟩
  · exact strip.ordered_prepared_ports valid p q a b pa qb pNe qNe k l right pOrder qOrder

/-- The geometric strip away from the opening passes the executable
edge check. It accounts for all stations on its arc as soon as the
child's inactive ports have empty arcs. -/
theorem retained_edge_checks (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) (pOther : p ≠ opening.root) (qOther : q ≠ opening.root)
    {vertices : Nat} (candidate : Fin vertices → Prepared (word runs) (encodeSite runs opening.root).station)
    {i j : Fin vertices} {k l : Fin 3}
    (pa : (candidate i).candidate = encodeExteriorSite runs p) (qb : (candidate j).candidate = encodeExteriorSite runs q)
    (pCovered : (candidate i).covered = p.val.1.cutCovered runs)
    (qCovered : (candidate j).covered = q.val.1.cutCovered runs)
    (strip : StripJoins runs p.val.1 q.val.1 ((candidate i).port k) ((candidate j).port l))
    (active : ∀ {s x r}, openStation (word runs) (encodeSite runs opening.root).station s = some x → r ≠ l →
      (candidate j).cut.Interior r x → (candidate j).active r = true) :
    (separation candidate).portOf i j = some k ∧ (separation candidate).portOf j i = some l ∧
    edge candidate i j = true ∧ edgeAccounts candidate
      (BoundaryCut.StationCounts.build ((stationEntries (word runs) (encodeSite runs opening.root).station).map Prod.snd))
      i j = true := by
  obtain ⟨walls, empty⟩ :=
    opening.retained_wall_order valid p q pOther qOther (candidate i) (candidate j) pa qb k l strip
  have different : (candidate i).candidate.station ≠ (candidate j).candidate.station := by
    rw [pa, qb]
    intro eq
    exact strip.distinct (congrArg (fun t : {t // t ∈ indexedSites runs} => t.val.1.x)
      (encodeSite_station_injective runs eq))
  obtain ⟨out, back⟩ := separation_of_wall_order candidate different walls
  exact ⟨out, back, strip.edge_of_separated valid candidate p q pa qb pCovered qCovered out back,
    edgeAccounts_of_wall_order candidate different walls empty active⟩

private theorem opening_separates (valid : check runs = true)
    (q : {p // p ∈ indexedSites runs}) {vertices : Nat}
    (candidate : Fin vertices → Prepared (word runs) (encodeSite runs opening.root).station)
    {i j : Fin vertices} {k l : Fin 3}
    (pa : (candidate i).candidate = encodeExteriorSite runs opening.root)
    (qb : (candidate j).candidate = encodeExteriorSite runs q)
    (rootPort : (candidate i).port k = .upper)
    (strip : StripJoins runs opening.root.val.1 q.val.1 .upper ((candidate j).port l)) :
    (separation candidate).portOf i j = some k ∧ (separation candidate).portOf j i = some l ∧ l = 2 := by
  have root : (candidate i).candidate.station = (encodeSite runs opening.root).station := pa ▸ rfl
  have other : q ≠ opening.root := fun eq =>
    strip.distinct (congrArg (fun t : {t // t ∈ indexedSites runs} => t.val.1.x) eq.symm)
  have near : (candidate j).candidate.station ≠ (encodeSite runs opening.root).station :=
    qb ▸ opening.station_ne_opening other
  obtain ⟨out, back⟩ := separation_opening_pair candidate root near
  have forward := separation_at_opening candidate root out
  have backward := (strip.opening_return valid opening.root q opening.leftmost (candidate j) qb).1
  have ke : k = 1 := (candidate i).port_injective (rootPort.trans forward.symm)
  have le : l = 2 := (candidate j).port_injective backward.symm
  exact ⟨ke ▸ out, le ▸ back, le⟩

/-- Every retained strip, in either direction, passes separation,
compatibility, and station accounting. For accounting, a port of the
destination with a station in its arc must be active. -/
theorem strip_edge_checks (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs})
    {vertices : Nat} (candidate : Fin vertices → Prepared (word runs) (encodeSite runs opening.root).station)
    {i j : Fin vertices} {k l : Fin 3}
    (pa : (candidate i).candidate = encodeExteriorSite runs p) (qb : (candidate j).candidate = encodeExteriorSite runs q)
    (pCovered : (candidate i).covered = p.val.1.cutCovered runs)
    (qCovered : (candidate j).covered = q.val.1.cutCovered runs)
    (pMem : (p.val, (candidate i).port k) ∈ opening.retainedPorts)
    (qMem : (q.val, (candidate j).port l) ∈ opening.retainedPorts)
    (strip : StripJoins runs p.val.1 q.val.1 ((candidate i).port k) ((candidate j).port l))
    (active : ∀ {s x r}, openStation (word runs) (encodeSite runs opening.root).station s = some x → r ≠ l →
      (candidate j).cut.Interior r x → (candidate j).active r = true) :
    (separation candidate).portOf i j = some k ∧ (separation candidate).portOf j i = some l ∧
    edge candidate i j = true ∧ edgeAccounts candidate
      (BoundaryCut.StationCounts.build ((stationEntries (word runs) (encodeSite runs opening.root).station).map Prod.snd))
      i j = true := by
  classical
  by_cases pRoot : p = opening.root
  · subst p
    have upper := opening.root_retained_upper valid pMem
    have fromRoot : StripJoins runs opening.root.val.1 q.val.1 .upper ((candidate j).port l) := upper ▸ strip
    obtain ⟨out, back, rfl⟩ := opening.opening_separates valid q candidate pa qb upper fromRoot
    exact ⟨out, back, fromRoot.opening_edge valid opening.root q opening.leftmost candidate pa qb pCovered qCovered,
      fromRoot.opening_edge_accounts valid opening.root q opening.leftmost candidate pa qb active⟩
  · by_cases qRoot : q = opening.root
    · subst q
      have upper := opening.root_retained_upper valid qMem
      have fromRoot : StripJoins runs opening.root.val.1 p.val.1 .upper ((candidate i).port k) :=
        upper ▸ strip.symm
      obtain ⟨back, out, _⟩ := opening.opening_separates valid p candidate qb pa upper fromRoot
      exact ⟨out, back, fromRoot.opening_return_edge valid opening.root p opening.leftmost candidate qb pa qCovered pCovered,
        fromRoot.opening_return_accounts valid opening.root p opening.leftmost candidate qb pa⟩
    · exact opening.retained_edge_checks valid p q pRoot qRoot candidate pa qb pCovered qCovered strip active

/-- In a prepared station, every port excluded from the retained
strips is a verified cap with an empty station arc. -/
theorem inactive_port_cap (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs})
    (v : Prepared (word runs) (encodeSite runs opening.root).station)
    (encoded : v.candidate = encodeExteriorSite runs p)
    (covered : v.covered = p.val.1.cutCovered runs) (k : Fin 3)
    (inactive : (p.val, v.port k) ∉ opening.retainedPorts) :
    checkCap (word runs) (encodeSite runs opening.root).station v.state (v.port k) = true ∧
      ∀ {s x}, openStation (word runs) (encodeSite runs opening.root).station s = some x → ¬ v.cut.Interior k x := by
  rcases preparedPort_cap_or_retainedStrip valid opening.root p opening.leftmost v encoded covered k with
    cap | ⟨q, b, strip, atP, atQ⟩
  · exact cap
  · exact (inactive (opening.strip_port_retained valid p q strip atP atQ)).elim

end StripOpening
end MapFolding.RayDiagram
