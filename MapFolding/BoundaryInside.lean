import MapFolding.BoundaryExterior

/-! Cut feet and ray endpoints on the compressed inside page. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

include opened in
theorem odd_centerline_foot_is_station (s : Visit word exterior)
    (inside : coordinate word exterior s ≤ centerlineEnd word)
    (odd : coordinate word exterior s % 2 = 1) : StationFoot s := by
  let v := (Prepared.all word exterior).get s.1
  have endpoint : coordinate word exterior s = v.contacts.station ∨
      coordinate word exterior s = v.contacts.upper ∨ coordinate word exterior s = v.contacts.lower :=
    (OpenCut.endpoints v.cut_eq).mp (BoundaryCut.JoinedByWalls.start_onCut v.cut s.2)
  rcases endpoint with station | upper | lower
  · exact station
  · by_cases atRoot : v.candidate.station = exterior
    · rw [ExteriorCandidate.openContacts_at_opening v.contacts_eq atRoot] at upper
      change coordinate word exterior s = 4 * (word.length + 1) + 2 * (word.length + 2) at upper
      unfold centerlineEnd at inside
      omega
    · cases gap : v.candidate.gluing.topGap with
      | none =>
          have after := (ExteriorCandidate.openContacts_upper_last v.contacts_eq opened atRoot gap).1
          rw [upper] at inside
          exact (inside.not_gt after).elim
      | some g =>
          have eq := (ExteriorCandidate.openContacts_finite_coords v.contacts_eq opened).1 g gap
          have parity := openedGapCode_even opened g false
          change v.contacts.upper = openedGapCode word origin g false at eq
          rw [upper, eq] at odd
          omega
  · by_cases atRoot : v.candidate.station = exterior
    · rw [ExteriorCandidate.openContacts_at_opening v.contacts_eq atRoot] at lower
      rw [lower] at odd
      contradiction
    · cases gap : v.candidate.gluing.bottomGap with
      | none =>
          have after := ExteriorCandidate.openContacts_lowerExterior v.contacts_eq opened atRoot gap
          rw [lower] at inside
          exact (inside.not_gt after).elim
      | some g =>
          have eq := (ExteriorCandidate.openContacts_finite_coords v.contacts_eq opened).2 g gap
          have parity := openedGapCode_even opened g true
          change v.contacts.lower = openedGapCode word origin g true at eq
          rw [lower, eq] at odd
          omega

/-- The position of an actual cut foot in the compressed drawing. -/
def compressedFoot (trace : Trace caps root child) (s : Visit word exterior) : Nat :=
  compressBoundaryCode trace (trace.refinedFoot s)

theorem compressedFoot_bounds {s : Visit word exterior} (mem : s ∈ trace.visits) :
    trace.refineCode (coordinate word exterior s) ≤ compressedFoot trace s ∧
      compressedFoot trace s < trace.refineCode (coordinate word exterior s + 1) := by
  have lo := compressBoundaryCode_mono trace (trace.refineCode_lt_refinedFoot (s := s) le_rfl).le
  rw [compressBoundaryCode_refineCode] at lo
  exact ⟨lo, (compressBoundaryCode_le trace _).trans_lt (trace.refinedFoot_lt_refineCode mem (Nat.lt_succ_self _))⟩

include opened in
private theorem compressedFoot_eq_of_not_station {s : Visit word exterior} (mem : s ∈ trace.visits)
    (contact : ¬ StationFoot s) : compressedFoot trace s = trace.refinedFoot s := by
  have offset := List.idxOf_lt_length_iff.mpr mem
  change trace.footOrdinal s < trace.visits.length at offset
  have short : trace.footOrdinal s + 1 < trace.refinementScale := by
    unfold Trace.refinementScale
    omega
  unfold compressedFoot Trace.refinedFoot
  rcases le_or_gt (coordinate word exterior s) (centerlineEnd word) with inside | outside
  · have notOdd : coordinate word exterior s % 2 ≠ 1 :=
      fun odd => contact (odd_centerline_foot_is_station opened s inside odd)
    rw [compressBoundaryCode_centerline_offset trace inside short, ite_eq_right notOdd, Nat.sub_zero]
  · exact compressBoundaryCode_exterior_offset trace outside short

include valid opened in
/-- The compression may move a station foot to its code, but distinct
cut feet retain their strict order. -/
theorem compressedFoot_strictMono {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (lt : trace.refinedFoot s < trace.refinedFoot t) : compressedFoot trace s < compressedFoot trace t := by
  have ordered : coordinate word exterior s ≤ coordinate word exterior t := by
    by_contra! reverse
    exact (trace.refinedFoot_lt_refineCode ht reverse).not_ge
      ((trace.refineCode_lt_refinedFoot (s := s) le_rfl).le.trans lt.le)
  rcases lt_or_eq_of_le ordered with before | same
  · exact (compressedFoot_bounds hs).2.trans_le
      ((trace.refineCode_strictMono.monotone before).trans (compressedFoot_bounds ht).1)
  · have neitherS : ¬ StationFoot s := fun station => lt.ne (congrArg trace.refinedFoot
      (station.same_code valid hs ht same))
    have neitherT : ¬ StationFoot t := fun station => lt.ne (congrArg trace.refinedFoot
      (station.same_code valid ht hs same.symm).symm)
    rwa [compressedFoot_eq_of_not_station opened hs neitherS, compressedFoot_eq_of_not_station opened ht neitherT]

include valid opened in
theorem compressedFoot_injective {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (eq : compressedFoot trace s = compressedFoot trace t) : s = t := by
  apply trace.refinedFoot_injective hs ht
  exact le_antisymm
    (le_of_not_gt fun lt => (compressedFoot_strictMono valid opened ht hs lt).ne eq.symm)
    (le_of_not_gt fun lt => (compressedFoot_strictMono valid opened hs ht lt).ne eq)

include opened in
/-- The ray coordinate is disjoint from the cut feet, even after
compression of the station padding. -/
theorem compressedFoot_ne_ray {s : Visit word exterior} (mem : s ∈ trace.visits)
    {j : Fin word.length} (ray : (toRay word[j.val]).isSome = true) (above : Bool) :
    compressedFoot trace s ≠ trace.refineCode (rayFaceCoordinate word origin above j) := by
  let v := (Prepared.all word exterior).get s.1
  have off : coordinate word exterior s ≠ rayFaceCoordinate word origin above j := by
    intro eq
    apply ray_coordinate_off_cut v opened ray (if above then goingRight word j.val else !goingRight word j.val)
    change v.cut.OnCut (rayFaceCoordinate word origin above j)
    rw [← eq]
    exact BoundaryCut.JoinedByWalls.start_onCut v.cut s.2
  intro same
  obtain ⟨lo, hi⟩ := compressedFoot_bounds mem
  rw [same] at lo hi
  have ge := trace.refineCode_strictMono.le_iff_le.mp lo
  have below := trace.refineCode_strictMono.lt_iff_lt.mp hi
  exact off (by omega)

/-- The compressed trace positions still cover the slots between its
first and last cut feet. -/
theorem compressed_slot_trace_segment {x : Nat}
    (lo : compressedFoot trace (root, 0) ≤ x) (hi : x < compressedFoot trace (root, 2)) :
    ∃ i : Fin trace.beforeLast.length,
      Step (searchOracles word exterior caps) (.node root child) (trace.segment i).1 (trace.segment i).2 ∧
      compressedFoot trace (trace.segment i).1 ≤ x ∧ x < compressedFoot trace (trace.segment i).2 :=
  trace.path.crosses_coordinate (compressedFoot trace) lo hi

include valid opened in
/-- The segment containing a compressed slot is unique. -/
theorem compressed_slot_trace_segment_unique {i j : Fin trace.beforeLast.length} {x : Nat}
    (iLo : compressedFoot trace (trace.segment i).1 ≤ x) (iHi : x < compressedFoot trace (trace.segment i).2)
    (jLo : compressedFoot trace (trace.segment j).1 ≤ x) (jHi : x < compressedFoot trace (trace.segment j).2) :
    i = j := by
  have separate {k l : Fin trace.beforeLast.length} (order : k < l) :
      compressedFoot trace (trace.segment k).2 ≤ compressedFoot trace (trace.segment l).1 := by
    have atK : trace.footOrdinal (trace.segment k).2 = k.val + 1 := trace.distinct.idxOf_getElem _ _
    have atL : trace.footOrdinal (trace.segment l).1 = l.val := trace.distinct.idxOf_getElem _ _
    have kMem : (trace.segment k).2 ∈ trace.visits := List.getElem_mem _
    have lMem : (trace.segment l).1 ∈ trace.visits := List.getElem_mem _
    rcases lt_or_eq_of_le (show k.val + 1 ≤ l.val from Nat.succ_le_of_lt order) with lt | eq
    · rw [← atK, ← atL] at lt
      exact (compressedFoot_strictMono valid opened kMem lMem ((trace.refinedFoot_lt_iff kMem lMem).mpr lt)).le
    · rw [← atK, ← atL] at eq
      exact (congrArg (compressedFoot trace) (trace.footOrdinal_injective kMem lMem eq)).le
  rcases lt_trichotomy i j with earlier | equal | later
  · exact (iHi.not_ge ((separate earlier).trans jLo)).elim
  · exact equal
  · exact (jHi.not_ge ((separate later).trans iLo)).elim

/-- Every strict perimeter slot lies in one of the compressed trace
segments, with its original checked transition. -/
theorem strict_slot_trace_segment (ends : ExteriorEnds trace) (i : Fin (trace.boundarySize - 1)) (page : Bool)
    (strict : ¬ PerimeterNeutralDart valid opened
      ((compressedBoundaryArrangement valid opened).regularDart i page)) :
    ∃ k : Fin trace.beforeLast.length,
      Step (searchOracles word exterior caps) (.node root child) (trace.segment k).1 (trace.segment k).2 ∧
      compressedFoot trace (trace.segment k).1 ≤ i.val ∧ i.val < compressedFoot trace (trace.segment k).2 := by
  classical
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  let a := perimeterDartIndex valid opened (pages.regularDart i false)
  let b := perimeterDartIndex valid opened (pages.regularDart i true)
  have atA : a.val = i.val := regular_perimeterDart_index valid opened i false
  have atB : b.val = i.val + 1 := regular_perimeterDart_index valid opened i true
  have adjacent : a.val + 1 = b.val := by rw [atA, atB]
  have directed : PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a := by
    by_contra! neither
    cases page
    · exact strict ⟨fun e => neither.1 e.2, fun e => neither.2 e.2⟩
    · exact strict ⟨fun e => neither.2 e.2, fun e => neither.1 e.2⟩
  have left : compressedFoot trace (root, 0) < trace.refineCode 1 :=
    (compressBoundaryCode_le trace _).trans_lt
      (trace.refinedFoot_lt_refineCode ((trace.covers _).mpr .root) (by simp [root_coordinate caps valid]))
  have top : compressedFoot trace (root, 2) = trace.refinedFoot (root, 2) := by
    have nonstation : ¬ StationFoot (root, 2) := by
      intro station
      have bounds := (openStation_bounds (ExteriorCandidate.openContacts_station_eq
        ((Prepared.all word exterior).get root).contacts_eq)).2
      rw [← show coordinate word exterior (root, 2) = _ from station, root_coordinate caps valid] at bounds
      simp [endCoordinate] at bounds
    exact compressedFoot_eq_of_not_station opened ((trace.covers _).mpr .root) nonstation
  have lowerBeforeTop : trace.refinedFoot ends.lower < trace.refinedFoot (root, 2) := by
    have earlier := (ExteriorCandidate.openContacts_other_bounds
      ((Prepared.all word exterior).get ends.lower.1).contacts_eq ends.lower_contact.away).2.2.2
    have code : coordinate word exterior ends.lower < coordinate word exterior (root, 2) := by
      rw [show coordinate word exterior ends.lower = _ from ends.lower_contact.foot, root_coordinate caps valid]
      exact earlier
    exact (trace.refinedFoot_lt_refineCode ends.lower_contact.mem code).trans
      (trace.refineCode_lt_refinedFoot le_rfl)
  apply compressed_slot_trace_segment
  all_goals rcases (ends.oriented_edge_iff valid opened adjacent).mp directed with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · rw [atA] at lo
    exact left.le.trans lo
  · rw [atA] at lo
    have first : trace.refineCode 1 ≤ trace.openingSeam := trace.refineCode_strictMono.monotone (by omega)
    exact left.le.trans (first.trans ((ends.upper_contact.beyond_seam opened).le.trans lo))
  · rw [atB] at hi
    rw [top]
    exact ((Nat.lt_succ_self i.val).trans_le hi).trans lowerBeforeTop
  · rw [atB] at hi
    rw [top]
    exact (Nat.lt_succ_self i.val).trans_le hi

/-- Inside chords retain their endpoint type under compression. Ray
endpoints stay at the refined centerline codes. -/
theorem compressed_inside_chord_cases {a b : Fin trace.boundarySize}
    (chord : (compressedBoundaryArrangement valid opened).inside.chord a b) :
    (∃ s t : Visit word exterior, s ∈ trace.visits ∧ t ∈ trace.visits ∧ s.1 = t.1 ∧
      compressedFoot trace s = a.val ∧ compressedFoot trace t = b.val) ∨
    (∃ (link : FiniteLink (.node root child)) (p q : Fin word.length),
      (link.indexedMatch valid).matching.Matches p q ∧
      trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = a.val ∧
      trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = b.val) := by
  obtain ⟨_, u, v, inner, atU, atV⟩ := chord
  have eqU : compressBoundaryCode trace u.val = a.val := congrArg Fin.val atU
  have eqV : compressBoundaryCode trace v.val = b.val := congrArg Fin.val atV
  change BoundaryChord valid trace origin u.val v.val at inner
  generalize hu : u.val = x at eqU inner
  generalize hv : v.val = y at eqV inner
  cases inner with
  | cut hs ht same _ => exact Or.inl ⟨_, _, hs, ht, same, eqU, eqV⟩
  | ray paired =>
      rw [compressBoundaryCode_refineCode] at eqU eqV
      exact Or.inr ⟨_, _, _, paired, eqU, eqV⟩

/-- Distinct feet of one cut still give an inside chord after
compression. -/
theorem compressed_inside_cut_chord {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (same : s.1 = t.1) {a b : Fin trace.boundarySize}
    (atA : compressedFoot trace s = a.val) (atB : compressedFoot trace t = b.val) (order : a < b) :
    (compressedBoundaryArrangement valid opened).inside.chord a b := by
  have before : trace.refinedFoot s < trace.refinedFoot t := by
    by_contra! reverse
    have bad := compressBoundaryCode_mono trace reverse
    change compressedFoot trace t ≤ compressedFoot trace s at bad
    rw [atA, atB] at bad
    exact order.not_ge bad
  exact ⟨order, ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid hs⟩,
    ⟨trace.refinedFoot t, trace.refinedFoot_lt_boundarySize valid ht⟩,
    .cut hs ht same before, Fin.ext atA, Fin.ext atB⟩

/-- The two endpoints of a selected ray pair are already fixed
positions in the compressed drawing. -/
theorem compressed_inside_ray_chord {link : FiniteLink (.node root child)} {p q : Fin word.length}
    (matched : (link.indexedMatch valid).matching.Matches p q) {a b : Fin trace.boundarySize}
    (atA : trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) =
      a.val)
    (atB : trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) =
      b.val) : (compressedBoundaryArrangement valid opened).inside.chord a b := by
  have chord : BoundaryChord valid trace origin _ _ := .ray matched
  have bounds := chord.endpoints_bounded opened
  have strict := chord.increasing opened
  have order : a.val < b.val := by rw [← atA, ← atB]; exact strict
  exact ⟨order, ⟨_, bounds.1⟩, ⟨_, bounds.2⟩, chord,
    Fin.ext ((compressBoundaryCode_refineCode trace _).trans atA),
    Fin.ext ((compressBoundaryCode_refineCode trace _).trans atB)⟩

/-- A chord spans both slots or neither if it avoids two paired wall
pieces. Their ends are joined by an outer chord and an inner chord,
which can collapse to a point at a cap. -/
theorem NoncrossingChords.slot_span_iff_of_connectors {n : Nat} (page : NoncrossingChords n)
    {a b c d x y : Fin n} {i j : Nat}
    (iLo : a.val ≤ i) (iHi : i < b.val) (middle : b ≤ c) (jLo : c.val ≤ j) (jHi : j < d.val)
    (outer : page.chord a d) (inner : b = c ∨ page.chord b c) (target : page.chord x y)
    (xAway : ¬ (a < x ∧ x < b) ∧ ¬ (c < x ∧ x < d))
    (yAway : ¬ (a < y ∧ y < b) ∧ ¬ (c < y ∧ y < d))
    (leftEdge : ¬ (x = a ∧ (y = b ∨ y = c)))
    (rightEdge : ¬ ((x = b ∨ x = c) ∧ y = d)) :
    (x.val ≤ i ∧ i < y.val) ↔ (x.val ≤ j ∧ j < y.val) := by
  have outerLeft := page.nonalternating target outer
  have outerRight := page.nonalternating outer target
  rcases inner with rfl | inner
  · omega
  · have innerLeft := page.nonalternating target inner
    have innerRight := page.nonalternating inner target
    omega

def compressedFootIndex (s : Visit word exterior) (mem : s ∈ trace.visits) : Fin trace.boundarySize :=
  ⟨compressedFoot trace s, (compressBoundaryCode_le trace _).trans_lt
    (trace.refinedFoot_lt_boundarySize valid mem)⟩

include valid opened in
theorem compressedFootIndex_lt {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (lt : trace.footOrdinal s < trace.footOrdinal t) :
    compressedFootIndex (trace := trace) valid s hs < compressedFootIndex valid t ht :=
  compressedFoot_strictMono valid opened hs ht ((trace.refinedFoot_lt_iff hs ht).mpr lt)

theorem no_compressed_foot_inside_segment (f : Fin trace.beforeLast.length) {s : Visit word exterior}
    (mem : s ∈ trace.visits) :
    ¬ (compressedFoot trace (trace.segment f).1 < compressedFoot trace s ∧
      compressedFoot trace s < compressedFoot trace (trace.segment f).2) := by
  rintro ⟨lo, hi⟩
  exact trace.no_refined_foot_inside_segment f mem
    ⟨lt_of_not_ge (fun wrong => lo.not_ge (compressBoundaryCode_mono trace wrong)),
     lt_of_not_ge (fun wrong => hi.not_ge (compressBoundaryCode_mono trace wrong))⟩

include valid opened in
/-- The two cuts joining paired segments give the outer and inner
chords bounding the strip on the inside page. -/
theorem inside_paired_segment_connectors {k l : Fin trace.beforeLast.length} (earlier : k < l)
    (firstCut : (trace.segment k).1.1 = (trace.segment l).2.1)
    (secondCut : (trace.segment k).2.1 = (trace.segment l).1.1) :
    let page := (compressedBoundaryArrangement valid opened).inside
    let a := compressedFootIndex valid (trace.segment k).1 (List.getElem_mem _)
    let b := compressedFootIndex valid (trace.segment k).2 (List.getElem_mem _)
    let c := compressedFootIndex valid (trace.segment l).1 (List.getElem_mem _)
    let d := compressedFootIndex valid (trace.segment l).2 (List.getElem_mem _)
    page.chord a d ∧ b ≤ c ∧ (b = c ∨ page.chord b c) := by
  intro page a b c d
  have firstMem (f : Fin trace.beforeLast.length) : (trace.segment f).1 ∈ trace.visits := List.getElem_mem _
  have lastMem (f : Fin trace.beforeLast.length) : (trace.segment f).2 ∈ trace.visits := List.getElem_mem _
  have firstOrd (f : Fin trace.beforeLast.length) : trace.footOrdinal (trace.segment f).1 = f.val :=
    trace.distinct.idxOf_getElem _ _
  have lastOrd (f : Fin trace.beforeLast.length) : trace.footOrdinal (trace.segment f).2 = f.val + 1 :=
    trace.distinct.idxOf_getElem _ _
  have outer : page.chord a d := by
    apply compressed_inside_cut_chord valid opened (firstMem k) (lastMem l) firstCut rfl rfl
    apply compressedFootIndex_lt valid opened
    rw [firstOrd, lastOrd]
    exact (show k.val < l.val from earlier).trans (Nat.lt_succ_self l.val)
  have middle : b ≤ c := by
    by_contra! reverse
    have le : trace.footOrdinal (trace.segment k).2 ≤ trace.footOrdinal (trace.segment l).1 := by
      rw [lastOrd, firstOrd]
      exact Nat.succ_le_of_lt earlier
    rcases lt_or_eq_of_le le with lt | eq
    · exact reverse.not_ge (compressedFootIndex_lt valid opened (lastMem k) (firstMem l) lt).le
    · have same := trace.footOrdinal_injective (lastMem k) (firstMem l) eq
      exact reverse.ne (Fin.ext (congrArg (compressedFoot trace) same)).symm
  exact ⟨outer, middle, (lt_or_eq_of_le middle).elim
    (fun lt => Or.inr (compressed_inside_cut_chord valid opened (lastMem k) (firstMem l) secondCut rfl rfl lt))
    Or.inl⟩

include valid opened in
/-- A cut chord spans both checked strip walls or neither. The two
wall intervals have consecutive trace feet, and the strip's two cuts
connect opposite ends of those intervals. -/
theorem inside_cut_chord_spans_paired_segments {k l : Fin trace.beforeLast.length} (earlier : k < l)
    (firstCut : (trace.segment k).1.1 = (trace.segment l).2.1)
    (secondCut : (trace.segment k).2.1 = (trace.segment l).1.1)
    (distinct : (trace.segment k).1.1 ≠ (trace.segment k).2.1)
    {i j : Nat} (iLo : compressedFoot trace (trace.segment k).1 ≤ i)
    (iHi : i < compressedFoot trace (trace.segment k).2)
    (jLo : compressedFoot trace (trace.segment l).1 ≤ j)
    (jHi : j < compressedFoot trace (trace.segment l).2)
    {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits) (sameCut : s.1 = t.1)
    (ordered : compressedFoot trace s < compressedFoot trace t) :
    (compressedFoot trace s ≤ i ∧ i < compressedFoot trace t) ↔
      (compressedFoot trace s ≤ j ∧ j < compressedFoot trace t) := by
  let first (f : Fin trace.beforeLast.length) := (trace.segment f).1
  let last (f : Fin trace.beforeLast.length) := (trace.segment f).2
  have firstMem (f : Fin trace.beforeLast.length) : first f ∈ trace.visits := List.getElem_mem _
  have lastMem (f : Fin trace.beforeLast.length) : last f ∈ trace.visits := List.getElem_mem _
  let a := compressedFootIndex valid (first k) (firstMem k)
  let b := compressedFootIndex valid (last k) (lastMem k)
  let c := compressedFootIndex valid (first l) (firstMem l)
  let d := compressedFootIndex valid (last l) (lastMem l)
  let x := compressedFootIndex valid s hs
  let y := compressedFootIndex valid t ht
  obtain ⟨outer, middle, inner⟩ := inside_paired_segment_connectors valid opened earlier firstCut secondCut
  have outside (f : Fin trace.beforeLast.length) {r : Visit word exterior} (mem : r ∈ trace.visits) :
      ¬ (compressedFoot trace (first f) < compressedFoot trace r ∧
        compressedFoot trace r < compressedFoot trace (last f)) := by
    exact no_compressed_foot_inside_segment f mem
  have left : ¬ (x = a ∧ (y = b ∨ y = c)) := by
    rintro ⟨xAt, yAt⟩
    have firstEq := compressedFoot_injective valid opened hs (firstMem k) (congrArg Fin.val xAt)
    have secondEq : t.1 = (last k).1 :=
      yAt.elim
        (fun eq => congrArg Prod.fst (compressedFoot_injective valid opened ht (lastMem k) (congrArg Fin.val eq)))
        (fun eq => (congrArg Prod.fst
          (compressedFoot_injective valid opened ht (firstMem l) (congrArg Fin.val eq))).trans secondCut.symm)
    exact distinct ((congrArg Prod.fst firstEq).symm.trans (sameCut.trans secondEq))
  have right : ¬ ((x = b ∨ x = c) ∧ y = d) := by
    rintro ⟨xAt, yAt⟩
    have firstEq : s.1 = (last k).1 :=
      xAt.elim
        (fun eq => congrArg Prod.fst (compressedFoot_injective valid opened hs (lastMem k) (congrArg Fin.val eq)))
        (fun eq => (congrArg Prod.fst
          (compressedFoot_injective valid opened hs (firstMem l) (congrArg Fin.val eq))).trans secondCut.symm)
    have secondEq := compressedFoot_injective valid opened ht (lastMem l) (congrArg Fin.val yAt)
    exact distinct (firstCut.trans ((congrArg Prod.fst secondEq).symm.trans (sameCut.symm.trans firstEq)))
  exact NoncrossingChords.slot_span_iff_of_connectors _ iLo iHi middle jLo jHi outer inner
    (compressed_inside_cut_chord valid opened hs ht sameCut rfl rfl ordered)
    ⟨outside k hs, outside l hs⟩ ⟨outside k ht, outside l ht⟩ left right

include valid opened in
theorem IndexedMatch.compressed_wall_segment {link : FacingLink (.node root child)} (data : IndexedMatch link)
    (above : Bool) {j : Fin word.length} (mem : j ∈ data.wallIndices above) :
    let x := rayFaceCoordinate word origin above j
    ∃ wall : WallSegment trace link.left link.right above x,
      compressedFoot trace (trace.segment wall.index).1 < trace.refineCode x ∧
        trace.refineCode x < compressedFoot trace (trace.segment wall.index).2 := by
  obtain ⟨wall⟩ := data.wall_segment valid trace opened above mem
  have ray : (toRay word[j.val]).isSome = true := by
    cases above
    · exact sliceIndex_isRay data.readTop mem
    · exact sliceIndex_isRay data.readBottom mem
  let s := (trace.segment wall.index).1
  let v := (Prepared.all word exterior).get s.1
  have ne : coordinate word exterior s ≠ rayFaceCoordinate word origin above j := by
    intro eq
    apply ray_coordinate_off_cut v opened ray (if above then goingRight word j.val else !goingRight word j.val)
    change v.cut.OnCut (rayFaceCoordinate word origin above j)
    rw [← eq]
    exact BoundaryCut.JoinedByWalls.start_onCut v.cut s.2
  obtain ⟨before, after⟩ := trace.refineCode_inside_segment wall.covers ne
  have start := compressBoundaryCode_mono trace before.le
  have finish := compressBoundaryCode_mono trace after.le
  rw [compressBoundaryCode_refineCode] at start finish
  exact ⟨wall, lt_of_le_of_ne start (compressedFoot_ne_ray opened (List.getElem_mem _) ray above),
    lt_of_le_of_ne finish (compressedFoot_ne_ray opened (List.getElem_mem _) ray above).symm⟩

include valid opened in
/-- A matched ray in a compressed trace segment belongs to the facing
gap at that segment's departure port. -/
theorem IndexedMatch.eq_of_ray_in_compressed_segment {link : FacingLink (.node root child)}
    (data : IndexedMatch link) (other : FacingLink (.node root child)) (above : Bool)
    {j : Fin word.length} (mem : j ∈ data.wallIndices above) {i : Fin trace.beforeLast.length}
    {port : TreePort (.node root child)} (departure : (trace.segment i).1 = (port.1.val, port.2))
    (shared : other.left = .port port ∨ other.right = .port port)
    (before : compressedFoot trace (trace.segment i).1 < trace.refineCode (rayFaceCoordinate word origin above j))
    (after : trace.refineCode (rayFaceCoordinate word origin above j) < compressedFoot trace (trace.segment i).2) :
    link = other := by
  obtain ⟨wall, wallBefore, wallAfter⟩ := data.compressed_wall_segment valid opened above mem
  have sameIndex := compressed_slot_trace_segment_unique valid opened wallBefore.le wallAfter before.le after
  have sameVisit := wall.departure.symm.trans (sameIndex ▸ departure)
  have samePort : wall.port = port :=
    Prod.ext (Subtype.ext (congrArg Prod.fst sameVisit)) (congrArg (fun s : Visit word exterior => s.2) sameVisit)
  exact FacingLink.eq_of_common_slot valid link other (.port port) (samePort ▸ wall.atSlot) shared

include valid in
/-- Both directed walls of a checked strip appear in the trace with the
same two cuts connecting their endpoints. -/
theorem checked_strip_trace_segments {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (edge : (HiddenTree.Tree.node root child).Edge v p u ∨ (HiddenTree.Tree.node root child).Edge u q v)
    (checked : Connection (searchOracles word exterior caps) v p u q) :
    ∃ k l : Fin trace.beforeLast.length,
      trace.segment k = ((v, p), (u, nextPort q)) ∧ trace.segment l = ((u, q), (v, nextPort p)) := by
  have visible := edge.elim (fun h => h.endpoints) (fun h => h.endpoints.symm)
  have there : Step (searchOracles word exterior caps) (.node root child) (v, p) (u, nextPort q) :=
    edge.elim (fun e => .descend e checked) (fun e => .ascend e checked.symm)
  have back : Step (searchOracles word exterior caps) (.node root child) (u, q) (v, nextPort p) :=
    edge.elim (fun e => .ascend e checked) (fun e => .descend e checked.symm)
  have nonclosing {v u : Fin (Prepared.all word exterior).length} {p : Fin 3}
      (out : (separation (Prepared.all word exterior).get).portOf v u = some p) :
      (v, nextPort p) ≠ (root, 0) := by
    have positive : 0 < coordinate word exterior (v, nextPort p) := by
      have stop := (separating_port_positive (Prepared.all word exterior).get out).2
      rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> exact stop
    intro eq
    rw [eq, root_coordinate caps valid] at positive
    simp at positive
  obtain ⟨k, first⟩ := trace.segment_of_step valid visible.1 there (nonclosing checked.back)
  obtain ⟨l, second⟩ := trace.segment_of_step valid visible.2 back (nonclosing checked.out)
  exact ⟨k, l, first, second⟩

include valid opened in
/-- A cut chord spans a slot on one wall of an active strip exactly
when it spans a slot on the opposite wall. -/
theorem inside_cut_chord_spans_checked_strip {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (edge : (HiddenTree.Tree.node root child).Edge v p u ∨ (HiddenTree.Tree.node root child).Edge u q v)
    (checked : Connection (searchOracles word exterior caps) v p u q)
    {i j : Nat} (iLo : compressedFoot trace (v, p) ≤ i) (iHi : i < compressedFoot trace (u, nextPort q))
    (jLo : compressedFoot trace (u, q) ≤ j) (jHi : j < compressedFoot trace (v, nextPort p))
    {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits) (sameCut : s.1 = t.1)
    (ordered : compressedFoot trace s < compressedFoot trace t) :
    (compressedFoot trace s ≤ i ∧ i < compressedFoot trace t) ↔
      (compressedFoot trace s ≤ j ∧ j < compressedFoot trace t) := by
  obtain ⟨k, l, first, second⟩ := checked_strip_trace_segments (trace := trace) valid edge checked
  have different : v ≠ u := by
    rintro rfl
    have out : (separation (Prepared.all word exterior).get).portOf v v = some p := checked.out
    rw [(separation (Prepared.all word exterior).get).noSelf] at out
    contradiction
  have neq : k ≠ l := by
    intro eq
    rw [eq, second] at first
    exact different (congrArg (fun pair : Visit word exterior × Visit word exterior => pair.1.1) first).symm
  have directions {a b : Fin trace.beforeLast.length} {v u : Fin (Prepared.all word exterior).length}
      {p q : Fin 3} {r w : Nat} (order : a < b) (distinct : v ≠ u)
      (wall : trace.segment a = ((v, p), (u, nextPort q)))
      (opposite : trace.segment b = ((u, q), (v, nextPort p)))
      (rLo : compressedFoot trace (v, p) ≤ r) (rHi : r < compressedFoot trace (u, nextPort q))
      (wLo : compressedFoot trace (u, q) ≤ w) (wHi : w < compressedFoot trace (v, nextPort p)) :
      (compressedFoot trace s ≤ r ∧ r < compressedFoot trace t) ↔
        (compressedFoot trace s ≤ w ∧ w < compressedFoot trace t) := by
    apply inside_cut_chord_spans_paired_segments valid opened order _ _ _ _ _ _ _ hs ht sameCut ordered
    · rw [wall, opposite]
    · rw [wall, opposite]
    · simpa only [wall] using distinct
    · simpa only [wall] using rLo
    · simpa only [wall] using rHi
    · simpa only [opposite] using wLo
    · simpa only [opposite] using wHi
  rcases lt_or_gt_of_ne neq with kl | lk
  · exact directions kl different first second iLo iHi jLo jHi
  · exact (directions lk different.symm second first jLo jHi iLo iHi).symm

end MapFolding.GluingCandidate.AcceptedGap
