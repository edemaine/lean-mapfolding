import MapFolding.BoundaryReflection

/-! Outside the opened boundary, reflected points are joined to their
originals and each station foot is joined to its centerline code. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

/-- This visit is the foot at its own station rather than a contact. -/
def StationFoot (s : Visit word exterior) : Prop :=
  coordinate word exterior s = ((Prepared.all word exterior).get s.1).contacts.station

theorem StationFoot.same_code
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    {s t : Visit word exterior} (station : StationFoot s)
    (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (eq : coordinate word exterior s = coordinate word exterior t) : s = t := by
  let a := (Prepared.all word exterior).get s.1
  let b := (Prepared.all word exterior).get t.1
  have code : openStation word exterior a.candidate.station = some (coordinate word exterior t) := by
    rw [← eq, station]
    exact ExteriorCandidate.openContacts_station_eq a.contacts_eq
  have foot : b.cut.OnCut (coordinate word exterior t) := BoundaryCut.JoinedByWalls.start_onCut b.cut t.2
  have stationEq := b.station_of_onCut code foot
  have vertices : (⟨s.1, (trace.covers s).mp hs⟩ : {v // (Tree.node root child).Contains v}) =
      ⟨t.1, (trace.covers t).mp ht⟩ := (accepted_distinct_stations caps valid).label_injective stationEq
  have same := congrArg Subtype.val vertices
  rcases s with ⟨v, p⟩
  rcases t with ⟨w, q⟩
  change v = w at same
  subst w
  exact congrArg (Prod.mk v) ((Trace.coordinate_port_strictMono (word := word) (exterior := exterior) v).injective eq)

/-- A station foot is attached to one of the two copies of its turn,
or to a fixed endpoint of the centerline. -/
theorem StationFoot.anchor (trace : Trace caps root child) {s : Visit word exterior} (station : StationFoot s)
    (opened : stationOnBoundary word exterior = some origin) :
    let point := ((Prepared.all word exterior).get s.1).candidate.station
    let base := trace.refineCode (coordinate word exterior s)
    (point = 0 ∧ base = trace.openRefinedCenterline origin 0) ∨
      (point.val = word.length + 1 ∧
        base = trace.openRefinedCenterline origin (trace.refineCode (2 * (word.length + 1)))) ∨
      ∃ (j : Fin word.length) (above : Bool),
        point = markerPoint j ∧ base = trace.refineCode (rayFaceCoordinate word origin above j) := by
  let v := (Prepared.all word exterior).get s.1
  let point := v.candidate.station
  have code := ExteriorCandidate.openContacts_station_eq v.contacts_eq
  change openStation word exterior point = some v.contacts.station at code
  obtain ⟨raw, rawCode⟩ := stationOnBoundary_exists.mp (openStation_isStation code).2
  have openedCode : rotated (centerlineEnd word) origin raw = v.contacts.station := by
    simpa [openStation, opened, rawCode, centerlineEnd] using code
  have actual : coordinate word exterior s = rotated (centerlineEnd word) origin raw :=
    station.trans openedCode.symm
  change (point = 0 ∧ trace.refineCode (coordinate word exterior s) = _) ∨
    (point.val = word.length + 1 ∧ trace.refineCode (coordinate word exterior s) = _) ∨ _
  by_cases first : point = 0
  · refine Or.inl ⟨first, ?_⟩
    have rawZero : raw = 0 := by simpa [stationOnBoundary, first] using rawCode.symm
    rw [actual, rawZero]
    simpa only [Trace.refineCode, Nat.mul_zero] using (trace.openRefinedCenterline_refineCode origin 0).symm
  by_cases last : point.val = word.length + 1
  · refine Or.inr (Or.inl ⟨last, ?_⟩)
    have rawLast : raw = 2 * (word.length + 1) := by
      simpa [stationOnBoundary, first, last] using rawCode.symm
    rw [actual, rawLast, trace.openRefinedCenterline_refineCode]
  · right
    right
    have hp := point.isLt
    have pos : 0 < point.val := by
      exact Nat.pos_of_ne_zero (fun h => first (Fin.ext h))
    let j : Fin word.length := ⟨point.val - 1, by omega⟩
    have atJ : j.val + 1 = point.val := by dsimp [j]; omega
    obtain ⟨forward, face⟩ := stationOnBoundary_onFace rawCode
    refine ⟨j, forward == goingRight word j.val, Fin.ext atJ.symm, ?_⟩
    show trace.refineCode (coordinate word exterior s) = _
    rw [actual, face, ← atJ]
    cases forward <;> cases dir : goingRight word j.val <;> simp [rayFaceCoordinate, letterCode, dir, centerlineEnd]

/-- Positions used by the outside connections: an unshifted code, an
actual cut foot, or a reflected contact in the free part of a gap. -/
def OutsideEndpoint (trace : Trace caps root child) (x : Nat) : Prop :=
  (∃ code, x = trace.refineCode code) ∨
  (∃ s ∈ trace.visits, x = trace.refinedFoot s) ∨
  (∃ code, trace.refineCode (code - 1) + trace.visits.length < x ∧ x < trace.refineCode code)

private theorem OutsideEndpoint.minimum {a b : Nat}
    (ha : OutsideEndpoint trace a) (hb : OutsideEndpoint trace b) : OutsideEndpoint trace (min a b) := by
  rcases le_total a b with ab | ba
  · rwa [min_eq_left ab]
  · rwa [min_eq_right ba]

private theorem OutsideEndpoint.maximum {a b : Nat}
    (ha : OutsideEndpoint trace a) (hb : OutsideEndpoint trace b) : OutsideEndpoint trace (max a b) := by
  rcases le_total a b with ab | ba
  · rwa [max_eq_right ab]
  · rwa [max_eq_left ba]

private theorem StationFoot.no_endpoint_between
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    {s : Visit word exterior} (station : StationFoot s) (hs : s ∈ trace.visits)
    {x : Nat} (endpoint : OutsideEndpoint trace x) :
    ¬ (trace.refineCode (coordinate word exterior s) < x ∧ x < trace.refinedFoot s) := by
  rintro ⟨lo, hi⟩
  rcases endpoint with ⟨code, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨code, after, before⟩
  · have lt := trace.refineCode_strictMono.lt_iff_lt.mp lo
    exact lt_asymm hi (trace.refinedFoot_lt_refineCode hs lt)
  · rcases lt_trichotomy (coordinate word exterior t) (coordinate word exterior s) with lt | eq | gt
    · exact lt_asymm lo (trace.refinedFoot_lt_refineCode ht lt)
    · exact hi.ne ((congrArg trace.refinedFoot (station.same_code valid hs ht eq.symm)).symm)
    · exact lt_asymm hi ((trace.refinedFoot_lt_refineCode hs gt).trans
        (trace.refineCode_lt_refinedFoot (Nat.le_refl _)))
  · rcases le_total code (coordinate word exterior s) with early | later
    · exact lt_asymm lo (before.trans_le (trace.refineCode_strictMono.monotone early))
    · have strict : coordinate word exterior s < code := by
        by_contra! ge
        exact lt_asymm lo (before.trans_le (trace.refineCode_strictMono.monotone ge))
      have compare := trace.refineCode_strictMono.monotone (show coordinate word exterior s ≤ code - 1 by omega)
      have small : trace.footOrdinal s + 1 ≤ trace.visits.length := List.idxOf_lt_length_iff.mpr hs
      unfold Trace.refinedFoot at hi
      omega

/-- The connections on the opposite side of the boundary: mirror pairs
and the short chords from station feet to their centerline codes. -/
inductive OutsideConnection (trace : Trace caps root child) (origin : Nat) : Nat → Nat → Prop where
  | letter (j : Fin word.length) :
      OutsideConnection trace origin
        (trace.refineCode (rayFaceCoordinate word origin false j))
        (trace.refineCode (rayFaceCoordinate word origin true j))
  | finite {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool} :
      FiniteContact trace s g above →
      OutsideConnection trace origin (trace.refinedFoot s) (reflectedContact trace origin s g above)
  | station {s : Visit word exterior} :
      StationFoot s → s ∈ trace.visits →
      OutsideConnection trace origin (trace.refineCode (coordinate word exterior s)) (trace.refinedFoot s)
  | seam :
      OutsideConnection trace origin (trace.refinedFoot (root, 0)) trace.openingSeam

theorem OutsideConnection.endpoints {a b : Nat} (connection : OutsideConnection trace origin a b)
    (opened : stationOnBoundary word exterior = some origin) : OutsideEndpoint trace a ∧ OutsideEndpoint trace b := by
  cases connection with
  | letter j => exact ⟨Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
  | finite c => exact ⟨Or.inr (Or.inl ⟨_, c.mem, rfl⟩), Or.inr (Or.inr ⟨_, c.reflected_in_gap opened⟩)⟩
  | station _ mem => exact ⟨Or.inl ⟨_, rfl⟩, Or.inr (Or.inl ⟨_, mem, rfl⟩)⟩
  | seam => exact ⟨Or.inr (Or.inl ⟨_, (trace.covers _).mpr .root, rfl⟩), Or.inl ⟨_, rfl⟩⟩

private theorem OutsideConnection.pair_or_station_or_seam {a b : Nat} (connection : OutsideConnection trace origin a b)
    (opened : stationOnBoundary word exterior = some origin) :
    (trace.ReflectedPair origin a b ∨
      ∃ (s : Visit word exterior), StationFoot s ∧ s ∈ trace.visits ∧
        a = trace.refineCode (coordinate word exterior s) ∧ b = trace.refinedFoot s) ∨
    (a = trace.refinedFoot (root, 0) ∧ b = trace.openingSeam) := by
  cases connection with
  | letter j => exact Or.inl (Or.inl (letter_reflected_pair trace origin j))
  | finite c => exact Or.inl (Or.inl (c.reflected_pair opened))
  | station station mem => exact Or.inl (Or.inr ⟨_, station, mem, rfl, rfl⟩)
  | seam => exact Or.inr ⟨rfl, rfl⟩

/-- The seam encloses the outside connections of the doubled centerline. -/
private theorem OutsideConnection.relative_to_seam
    {a b : Nat} (connection : OutsideConnection trace origin a b)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    let lo := trace.refinedFoot (root, 0)
    let hi := trace.openingSeam
    (lo < a ∧ a < hi ∧ lo < b ∧ b < hi) ∨ (a = lo ∧ b = hi) := by
  intro lo hi
  have start : coordinate word exterior (root, 0) = 0 := by simp [root_coordinate caps valid]
  have startLt : lo < trace.refineCode 1 := trace.refinedFoot_lt_refineCode ((trace.covers _).mpr .root) (by omega)
  have opening : origin < centerlineEnd word := (stationOnBoundary_bounds opened).1
  have inside {p q : Nat} (pair : trace.ReflectedPair origin p q) :
      lo < p ∧ p < hi ∧ lo < q ∧ q < hi := by
    obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := pair.between_seams opening
    exact ⟨startLt.trans_le ha, hb, startLt.trans_le hc, hd⟩
  cases connection with
  | letter j => exact Or.inl (inside (letter_reflected_pair trace origin j))
  | finite c => exact Or.inl (inside (c.reflected_pair opened))
  | @station s own mem =>
    have code := ExteriorCandidate.openContacts_station_eq ((Prepared.all word exterior).get s.1).contacts_eq
    have bounds := openStation_bounds code
    rw [← own] at bounds
    have loCode := trace.refineCode_strictMono.monotone bounds.1
    have hiCode := trace.refineCode_strictMono (Nat.lt_succ_of_le bounds.2)
    have footLo := trace.refineCode_lt_refinedFoot (s := s) le_rfl
    have footHi := trace.refinedFoot_lt_refineCode mem (Nat.lt_succ_of_le bounds.2)
    exact Or.inl ⟨startLt.trans_le loCode, hiCode, (startLt.trans_le loCode).trans footLo, footHi⟩
  | seam => exact Or.inr ⟨rfl, rfl⟩

/-- Neither endpoint of an outside chord extends beyond the
centerline seam into the exterior arcs. -/
theorem OutsideConnection.le_openingSeam {a b : Nat} (connection : OutsideConnection trace origin a b)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    a ≤ trace.openingSeam ∧ b ≤ trace.openingSeam := by
  obtain ⟨_, aBound, _, bBound⟩ | ⟨rfl, rfl⟩ := connection.relative_to_seam valid opened
  · exact ⟨aBound.le, bBound.le⟩
  · exact ⟨(trace.refinedFoot_lt_refineCode ((trace.covers _).mpr .root)
      (by simp [root_coordinate caps valid])).le, le_rfl⟩

/-- The complete outside collection of connections has no alternating
endpoints. Shared endpoints are allowed at a station's centerline code. -/
theorem OutsideConnection.nonalternating
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) {a b c d : Nat}
    (ab : OutsideConnection trace origin a b) (cd : OutsideConnection trace origin c d) :
    ¬ (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) := by
  have seamOrder : trace.refinedFoot (root, 0) < trace.openingSeam :=
    trace.refinedFoot_lt_refineCode ((trace.covers _).mpr .root) (by simp [root_coordinate caps valid])
  rintro ⟨lo, mid, hi⟩
  by_cases seamAB : a = trace.refinedFoot (root, 0) ∧ b = trace.openingSeam
  · have sameSide := cd.relative_to_seam valid opened
    dsimp only at sameSide
    omega
  by_cases seamCD : c = trace.refinedFoot (root, 0) ∧ d = trace.openingSeam
  · have sameSide := ab.relative_to_seam valid opened
    dsimp only at sameSide
    omega
  rcases (ab.pair_or_station_or_seam opened).resolve_right seamAB with first | ⟨s, station, mem, rfl, rfl⟩
  · rcases (cd.pair_or_station_or_seam opened).resolve_right seamCD with second | ⟨s, station, mem, rfl, rfl⟩
    · have sameSide := first.nonalternating second (stationOnBoundary_bounds opened).1
      omega
    · have order := trace.refineCode_lt_refinedFoot (s := s) (Nat.le_refl _)
      rw [min_eq_left order.le] at mid
      rw [max_eq_right order.le] at hi
      obtain ⟨ea, eb⟩ := ab.endpoints opened
      exact station.no_endpoint_between valid mem (ea.maximum eb) ⟨mid, hi⟩
  · have order := trace.refineCode_lt_refinedFoot (s := s) (Nat.le_refl _)
    rw [min_eq_left order.le] at lo
    rw [max_eq_right order.le] at mid
    obtain ⟨ec, ed⟩ := cd.endpoints opened
    exact station.no_endpoint_between valid mem (ec.minimum ed) ⟨lo, mid⟩

end MapFolding.GluingCandidate.AcceptedGap
