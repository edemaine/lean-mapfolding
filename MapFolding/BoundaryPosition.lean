import MapFolding.BoundarySweep

/-! Traversal positions for the endpoints of strip walls on a run. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- Odd traversal coordinates are marker gaps, and the even coordinates
at the two ends lie on the adjoining station. -/
inductive Run.TraversalPosition (runs : List Run) (r : Run) (x : Nat) : Nat → Prop where
  | gap {i} (code : gapIndex r x runs = some i) : TraversalPosition runs r x (2 * i + 1)
  | start {i} (atStart : x = r.start)
      (code : gapIndex r r.start runs = some i) : TraversalPosition runs r x (2 * i)
  | finish {i} (atFinish : x = r.finish)
      (code : gapIndex r r.finish runs = some i) : TraversalPosition runs r x (2 * (i + 1))

theorem Run.TraversalPosition.bounds {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x k first last : Nat} (position : r.TraversalPosition runs x k)
    (start : gapIndex r r.start runs = some first) (finish : gapIndex r r.finish runs = some last) :
    2 * first ≤ k ∧ k ≤ 2 * (last + 1) ∧
      (x ≠ r.start → 2 * first < k) ∧ (x ≠ r.finish → k < 2 * (last + 1)) := by
  cases position with
  | gap code =>
    obtain ⟨lo, hi⟩ := gapIndex_traversal_bounds valid mem code start finish
    exact ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩
  | start here code =>
    have eq := Option.some.inj (start.symm.trans code)
    have le := (gapIndex_traversal_bounds valid mem code start finish).2
    exact ⟨by omega, by omega, fun ne => (ne here).elim, fun _ => by omega⟩
  | finish here code =>
    have eq := Option.some.inj (finish.symm.trans code)
    have le := (gapIndex_traversal_bounds valid mem code start finish).1
    exact ⟨by omega, by omega, fun _ => by omega, fun ne => (ne here).elim⟩

/-- Distinct points in traversal order have weakly increasing codes.
Marker gaps can collapse several physical coordinates to one position. -/
theorem Run.TraversalPosition.ordered {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x y a b : Nat} (left : r.TraversalPosition runs x a)
    (right : r.TraversalPosition runs y b) (cx : r.covers x = true) (cy : r.covers y = true)
    (order : if r.forward then x < y else y < x) : a ≤ b := by
  obtain ⟨first, start⟩ := gapIndex_exists mem r.start
  obtain ⟨last, finish⟩ := gapIndex_exists mem r.finish
  have before : x ≠ r.finish := by
    intro h
    cases d : r.forward
    · have le : r.finish ≤ r.start := by simpa [Run.forward] using d
      simp [Run.covers, Run.left, Run.right, Nat.min_eq_right le, Nat.max_eq_left le] at cy
      simp [d, h] at order
      omega
    · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using d)
      simp [Run.covers, Run.left, Run.right, Nat.min_eq_left le, Nat.max_eq_right le] at cy
      simp [d, h] at order
      omega
  have after : y ≠ r.start := by
    intro h
    cases d : r.forward
    · have le : r.finish ≤ r.start := by simpa [Run.forward] using d
      simp [Run.covers, Run.left, Run.right, Nat.min_eq_right le, Nat.max_eq_left le] at cx
      simp [d, h] at order
      omega
    · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using d)
      simp [Run.covers, Run.left, Run.right, Nat.min_eq_left le, Nat.max_eq_right le] at cx
      simp [d, h] at order
      omega
  have rightBounds := right.bounds valid mem start finish
  have leftBounds := left.bounds valid mem start finish
  cases left with
  | start here code =>
    have eq := Option.some.inj (start.symm.trans code)
    omega
  | finish here _ => exact (before here).elim
  | gap ga =>
    cases right with
    | start here _ => exact (after here).elim
    | finish here code =>
      have eq := Option.some.inj (finish.symm.trans code)
      omega
    | gap gb =>
      cases d : r.forward
      · have lt : y < x := by simpa [d] using order
        have le := gapIndex_order valid mem lt.le gb ga
        simp [d] at le
        omega
      · have lt : x < y := by simpa [d] using order
        have le := gapIndex_order valid mem lt.le ga gb
        simp [d] at le
        omega

/-- In the interior of a run, the only traversal coordinate at a
specified horizontal coordinate is its marker gap. -/
theorem Run.TraversalPosition.eq_gap_at_interior {runs : List Run} {r : Run}
    {x a i : Nat} (point : r.TraversalPosition runs x a) (gap : gapIndex r x runs = some i)
    (left : r.left < x) (right : x < r.right) : a = 2 * i + 1 := by
  have startNe : x ≠ r.start := by
    intro eq
    rw [eq] at left right
    by_cases le : r.start ≤ r.finish
    · simp [Run.left, Nat.min_eq_left le] at left
    · simp [Run.right, Nat.max_eq_left (Nat.le_of_not_ge le)] at right
  have finishNe : x ≠ r.finish := by
    intro eq
    rw [eq] at left right
    by_cases le : r.start ≤ r.finish
    · simp [Run.right, Nat.max_eq_right le] at right
    · simp [Run.left, Nat.min_eq_right (Nat.le_of_not_ge le)] at left
  cases point with
  | gap code => rw [Option.some.inj (code.symm.trans gap)]
  | start atStart => exact (startNe atStart).elim
  | finish atFinish => exact (finishNe atFinish).elim

theorem Run.TraversalPosition.position_le {runs : List Run} {r : Run} {x k : Nat}
    (point : r.TraversalPosition runs x k) : k ≤ 2 * ((word runs).length + 1) := by
  cases point with
  | gap code => have h := gapIndex_bound code; omega
  | start _ code => have h := gapIndex_bound code; omega
  | finish _ code => have h := gapIndex_bound code; omega

/-- An interior marker gap between two boundary positions on a run
is at a horizontal coordinate strictly between their coordinates. -/
theorem Run.TraversalPosition.gap_x_between {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {left right x a b k : Nat}
    (p : r.TraversalPosition runs left a) (q : r.TraversalPosition runs right b)
    (lc : r.covers left = true) (rc : r.covers right = true) (ordered : left < right)
    (gap : gapIndex r x runs = some k) (lo : r.left < x) (hi : x < r.right)
    (between : 2 * k + 1 ∈ Set.uIoo a b) : left < x ∧ x < right := by
  have middle : r.TraversalPosition runs x (2 * k + 1) := .gap gap
  have cover : r.covers x = true := by simp [Run.covers, lo.le, hi.le]
  have dirOrder : if r.forward then a ≤ b else b ≤ a := by
    cases f : r.forward
    · simpa [f] using q.ordered valid mem p rc lc (by simpa [f] using ordered)
    · simpa [f] using p.ordered valid mem q lc rc (by simpa [f] using ordered)
  rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at between
  constructor
  · by_contra! late
    rcases Nat.lt_or_eq_of_le late with earlier | equal
    · cases f : r.forward
      · have h := p.ordered valid mem middle lc cover (by simpa [f] using earlier)
        simp [f] at dirOrder
        omega
      · have h := middle.ordered valid mem p cover lc (by simpa [f] using earlier)
        simp [f] at dirOrder
        omega
    · have code := (equal.symm ▸ p : r.TraversalPosition runs x a).eq_gap_at_interior gap lo hi
      omega
  · by_contra! early
    rcases Nat.lt_or_eq_of_le early with later | equal
    · cases f : r.forward
      · have h := middle.ordered valid mem q cover rc (by simpa [f] using later)
        simp [f] at dirOrder
        omega
      · have h := q.ordered valid mem middle rc cover (by simpa [f] using later)
        simp [f] at dirOrder
        omega
    · have code := (equal ▸ q).eq_gap_at_interior gap lo hi
      omega

private theorem Run.TraversalPosition.inside_bounds {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x y a b first last k : Nat}
    (left : r.TraversalPosition runs x a) (right : r.TraversalPosition runs y b)
    (start : gapIndex r r.start runs = some first) (finish : gapIndex r r.finish runs = some last)
    {f other : Bool} (bound : k ≤ 2 * ((word runs).length + 1))
    (inside : onFace (word runs).length k other ∈
      Set.uIoo (onFace (word runs).length a f) (onFace (word runs).length b f)) :
    2 * first < k ∧ k < 2 * (last + 1) := by
  have ⟨alo, ahi, _, _⟩ := left.bounds valid mem start finish
  have ⟨blo, bhi, _, _⟩ := right.bounds valid mem start finish
  have limit := gapIndex_bound finish
  obtain ⟨_, order⟩ := onFace_between (by omega) (by omega) bound inside
  rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo] at order
  omega

/-- Two points on the same run face enclose no station in their open
boundary interval, including when either point is a station endpoint. -/
theorem Run.TraversalPosition.no_station_between {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x y a b : Nat} (left : r.TraversalPosition runs x a)
    (right : r.TraversalPosition runs y b) (f : Bool)
    {s : Fin ((word runs).length + 2)} {raw : Nat}
    (station : stationOnBoundary (word runs) s = some raw) :
    raw ∉ Set.uIoo (onFace (word runs).length a f) (onFace (word runs).length b f) := by
  intro inside
  obtain ⟨first, start⟩ := gapIndex_exists mem r.start
  obtain ⟨last, finish⟩ := gapIndex_exists mem r.finish
  obtain ⟨other, coordinate⟩ := stationOnBoundary_onFace station
  have bound := s.isLt
  obtain ⟨lo, hi⟩ := left.inside_bounds valid mem right start finish
    (by omega : 2 * s.val ≤ 2 * ((word runs).length + 1)) (coordinate ▸ inside)
  exact no_station_between_gapIndices valid mem start finish
    (stationOnBoundary_exists.mpr ⟨raw, station⟩) (by omega) (by omega)

/-- The open boundary interval between two points of a run face can
contain gap coordinates only from that run. -/
theorem Run.TraversalPosition.gap_run_between {runs : List Run} {r : Run} (valid : check runs = true)
    (mem : r ∈ runs) {x y a b : Nat} (left : r.TraversalPosition runs x a)
    (right : r.TraversalPosition runs y b) (f : Bool)
    {t : Run} {z : Nat} {g : Fin ((word runs).length + 1)} (gap : gapIndex t z runs = some g.val)
    {other : Bool} (inside : onFace (word runs).length (2 * g.val + 1) other ∈
      Set.uIoo (onFace (word runs).length a f) (onFace (word runs).length b f)) : t = r := by
  obtain ⟨first, start⟩ := gapIndex_exists mem r.start
  obtain ⟨last, finish⟩ := gapIndex_exists mem r.finish
  have bound := g.isLt
  obtain ⟨lo, hi⟩ := left.inside_bounds valid mem right start finish
    (by omega : 2 * g.val + 1 ≤ 2 * ((word runs).length + 1)) inside
  exact (gapIndex_run_of_between start finish gap (by omega) (by omega)).symm

theorem Run.TraversalPosition.at_start {runs : List Run} {r : Run} {k first : Nat}
    (position : r.TraversalPosition runs r.start k) (even : k % 2 = 0)
    (ne : r.start ≠ r.finish) (start : gapIndex r r.start runs = some first) : k = 2 * first := by
  cases position with
  | gap => omega
  | start same code => rw [Option.some.inj (code.symm.trans start)]
  | finish same => exact (ne same).elim

theorem Run.TraversalPosition.at_finish {runs : List Run} {r : Run} {k last : Nat}
    (position : r.TraversalPosition runs r.finish k) (even : k % 2 = 0)
    (ne : r.start ≠ r.finish) (finish : gapIndex r r.finish runs = some last) : k = 2 * (last + 1) := by
  cases position with
  | gap => omega
  | start same => exact (ne same.symm).elim
  | finish same code => rw [Option.some.inj (code.symm.trans finish)]

theorem encodeSite_traversalPosition {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (above : Bool) :
    let s := p.val.1
    let station := (encodeSite runs p).station
    let r := if above then s.upperIncident else s.lowerIncident
    r.TraversalPosition runs s.x (2 * station.val) := by
  let r := if above then p.val.1.upperIncident else p.val.1.lowerIncident
  let station := (encodeSite runs p).station
  have gap : gapIndex r p.val.1.x runs = some (if p.val.1.x = r.start then station.val else station.val - 1) := by
    cases above
    · exact (encodeSite_lowerBoundary valid p).2
    · exact (encodeSite_upperBoundary valid p).2
  by_cases start : p.val.1.x = r.start
  · rw [start] at gap
    simp only [ite_true] at gap
    exact .start start gap
  · obtain ⟨up, low⟩ := Site.incident_endpoints valid p.property
    have endpoint : p.val.1.x = if p.val.1.incidentRightward then r.left else r.right := by
      cases above
      · exact low
      · exact up
    have finish : p.val.1.x = r.finish := by
      unfold Run.left Run.right at endpoint
      simp only [Nat.min_def, Nat.max_def] at endpoint
      split at endpoint <;> split at endpoint <;> first | exact endpoint | exact (start endpoint).elim
    have pos : 0 < station.val := by
      change 0 < p.val.2
      obtain ⟨⟨s, i⟩, sm⟩ := p
      cases s with
      | start a =>
        have impossible : a.start ≠ (if above then (Site.start a).upperIncident else (Site.start a).lowerIncident).start :=
          start
        cases above <;> exact (impossible rfl).elim
      | turn a b =>
        obtain ⟨pre, post, eq, index⟩ := indexedSites_shape sm
        change 0 < i
        rw [index]
        exact Nat.zero_lt_succ _
      | finish a =>
        obtain ⟨pre, eq, index⟩ := indexedSites_shape sm
        change 0 < i
        rw [index]
        exact Nat.zero_lt_succ _
    have code : gapIndex r r.finish runs = some (station.val - 1) := by
      simp only [start, ↓reduceIte] at gap
      rwa [finish] at gap
    have eq : 2 * (station.val - 1 + 1) = 2 * station.val := by omega
    change r.TraversalPosition runs p.val.1.x (2 * station.val)
    rw [← eq]
    exact .finish finish code

/-- One wall endpoint on an opened cut. Its traversal coordinate records
whether the endpoint is a marker gap or a station at the end of the run. -/
structure OpenWallPoint (runs : List Run) (r : Run) (x : Nat) (above : Bool)
    (origin opened : Nat) where
  position : Nat
  located : r.TraversalPosition runs x position
  coordinate : opened = rotated (4 * ((word runs).length + 1)) origin
    (onFace (word runs).length position (if above then r.forward else !r.forward))
  bounded : onFace (word runs).length position (if above then r.forward else !r.forward) ≤
    4 * ((word runs).length + 1)
  openedBound : opened ≤ 4 * ((word runs).length + 1)

theorem finiteContact_position {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (above : Bool) {r : Run}
    (contact : (if above then p.val.1.below runs else p.val.1.above runs) = some r) :
    Nonempty (OpenWallPoint runs r p.val.1.x above o (c.wallContact above)) := by
  obtain ⟨g, code, coord⟩ := openContacts_wallCoordinate p origin opened above contact
  have mem : r ∈ runs := by
    cases above
    · have spec := p.val.1.above_spec runs
      change p.val.1.above runs = some r at contact
      rw [contact] at spec
      exact spec.1
    · have spec := p.val.1.below_spec runs
      change p.val.1.below runs = some r at contact
      rw [contact] at spec
      exact spec.1
  have heading := goingRight_of_gapIndex valid mem code
  have bound := (gapOnBoundary_bounds (word runs) g above).1
  refine ⟨⟨2 * g.val + 1, .gap code, ?_, ?_, ?_⟩⟩
  · simpa only [gapOnBoundary, heading] using coord
  · exact Nat.le_of_lt (by simpa only [gapOnBoundary, heading] using bound)
  · rw [coord]
    unfold rotated
    have originBound := (stationOnBoundary_bounds origin).1
    split <;> omega

theorem incidentWall_position {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {exterior : Fin ((word runs).length + 2)} {o : Nat} {c : OpenCut}
    (origin : stationOnBoundary (word runs) exterior = some o)
    (opened : ExteriorCandidate.openContacts (word runs) exterior (encodeExteriorSite runs p) = some c)
    (other : (encodeExteriorSite runs p).station ≠ exterior) (above : Bool) :
    let r := if above then p.val.1.upperIncident else p.val.1.lowerIncident
    Nonempty (OpenWallPoint runs r p.val.1.x above o c.station) := by
  let r := if above then p.val.1.upperIncident else p.val.1.lowerIncident
  let station := (encodeSite runs p).station
  let period := 4 * ((word runs).length + 1)
  let absolute := onFace (word runs).length (2 * station.val) (if above then r.forward else !r.forward)
  have full : stationOnBoundary (word runs) station = some (absolute % period) := by
    cases above
    · exact (encodeSite_lowerBoundary valid p).1
    · have raw := (encodeSite_upperBoundary valid p).1
      have bound := (stationOnBoundary_bounds raw).1
      change absolute < period at bound
      rwa [Nat.mod_eq_of_lt bound]
  have eq := ExteriorCandidate.openContacts_station_eq opened
  change openStation (word runs) exterior station = some c.station at eq
  have decoded : c.station = rotated period o (absolute % period) := by
    simpa [openStation, origin, full, period] using eq.symm
  have stationBound := station.isLt
  have bound : absolute ≤ period := by
    cases f : (if above then r.forward else !r.forward)
    · simp [absolute, f, onFace, period]
    · simp [absolute, f, onFace, period]
      omega
  obtain ⟨strict, _, _⟩ := ExteriorCandidate.openContacts_other_bounds opened other
  have different : absolute % period ≠ o := by
    intro same
    rw [decoded, same] at strict
    simp [rotated] at strict
  have code := decoded.trans (rotated_mod_of_ne (stationOnBoundary_bounds origin).1 bound different)
  exact ⟨⟨2 * station.val, encodeSite_traversalPosition valid p above, code, bound, (openStation_bounds eq).2⟩⟩

end MapFolding.RayDiagram
