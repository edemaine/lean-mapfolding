import MapFolding.BoundaryConnections

/-! The two collections of chords on a common finite cyclic boundary. -/

namespace MapFolding.GluingCandidate.AcceptedBoundary.Trace

open HiddenTree

variable {word : List Junction} {exterior : WordPoint word}
variable {capOK : Prepared word exterior → Fin 3 → Bool}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}

def boundarySize (trace : Trace capOK root child) : Nat :=
  trace.refineCode (endCoordinate word + 1)

private theorem coordinate_le_end (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {s : Visit word exterior} (mem : s ∈ trace.visits) :
    coordinate word exterior s ≤ endCoordinate word := by
  rcases List.mem_append.mp mem with before | last
  · have ordered := (List.pairwise_append.mp trace.ordered).2.2 s before (root, 2) (by simp)
    change coordinate word exterior s ≤ coordinate word exterior (root, 2) at ordered
    simpa [root_coordinate capOK valid] using ordered
  · rw [List.mem_singleton.mp last, root_coordinate capOK valid]
    simp

theorem refinedFoot_lt_boundarySize (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {s : Visit word exterior} (mem : s ∈ trace.visits) : trace.refinedFoot s < trace.boundarySize :=
  trace.refinedFoot_lt_refineCode mem (Nat.lt_succ_of_le (trace.coordinate_le_end valid mem))

theorem refineCode_lt_boundarySize (trace : Trace capOK root child) {code : Nat}
    (bound : code ≤ endCoordinate word) : trace.refineCode code < trace.boundarySize :=
  trace.refineCode_strictMono (Nat.lt_succ_of_le bound)

private theorem openRefinedCenterline_lt_boundarySize (trace : Trace capOK root child)
    {origin raw : Nat} (opening : origin < centerlineEnd word)
    (bound : raw < trace.refineCode (centerlineEnd word)) :
    trace.openRefinedCenterline origin raw < trace.boundarySize := by
  have code := (rotated_bounds (trace.refineCode_strictMono opening) bound).2
  have step : trace.refineCode (centerlineEnd word + 1) =
      trace.refineCode (centerlineEnd word) + trace.refinementScale := Nat.mul_succ _ _
  have pos := trace.refinementScale_pos
  have inside : trace.openRefinedCenterline origin raw < trace.refineCode (centerlineEnd word + 1) := by
    unfold openRefinedCenterline
    omega
  exact inside.trans_le (trace.refineCode_strictMono.monotone (by dsimp [endCoordinate, centerlineEnd]; omega))

theorem ReflectedPair.endpoints_bounded {trace : Trace capOK root child} {origin a b : Nat}
    (pair : trace.ReflectedPair origin a b) (opening : origin < centerlineEnd word) :
    a < trace.boundarySize ∧ b < trace.boundarySize := by
  cases pair with
  | of_position positive bound =>
    exact ⟨trace.openRefinedCenterline_lt_boundarySize opening bound,
      trace.openRefinedCenterline_lt_boundarySize opening (by omega)⟩

end MapFolding.GluingCandidate.AcceptedBoundary.Trace

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable {valid : ValidTree (searchOracles word exterior caps) (.node root child)}

theorem BoundaryChord.endpoints_bounded {a b : Nat} (chord : BoundaryChord valid trace origin a b)
    (opened : stationOnBoundary word exterior = some origin) :
    a < trace.boundarySize ∧ b < trace.boundarySize := by
  cases chord with
  | cut ha hb _ _ => exact ⟨trace.refinedFoot_lt_boundarySize valid ha, trace.refinedFoot_lt_boundarySize valid hb⟩
  | @ray _ i j _ =>
    have top := rayFaceCoordinate_le_centerlineEnd opened false i
    have bottom := rayFaceCoordinate_le_centerlineEnd opened true j
    have finite : centerlineEnd word ≤ endCoordinate word := by unfold centerlineEnd endCoordinate; omega
    exact ⟨trace.refineCode_lt_boundarySize ((min_le_left _ _).trans (top.trans finite)),
      trace.refineCode_lt_boundarySize ((max_le top bottom).trans finite)⟩

theorem OutsideConnection.endpoints_bounded {a b : Nat} (connection : OutsideConnection trace origin a b)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    a < trace.boundarySize ∧ b < trace.boundarySize := by
  have opening : origin < centerlineEnd word := (stationOnBoundary_bounds opened).1
  cases connection with
  | letter j => exact (letter_reflected_pair trace origin j).endpoints_bounded opening
  | finite c => exact (c.reflected_pair opened).endpoints_bounded opening
  | @station s _ mem =>
    exact ⟨(trace.refineCode_lt_refinedFoot (s := s) le_rfl).trans (trace.refinedFoot_lt_boundarySize valid mem),
      trace.refinedFoot_lt_boundarySize valid mem⟩
  | seam =>
    exact ⟨trace.refinedFoot_lt_boundarySize valid ((trace.covers _).mpr .root),
      trace.refineCode_lt_boundarySize (by unfold centerlineEnd endCoordinate; omega)⟩

/-- A collection of chords indexed by their lower and upper endpoints
on a finite cyclic boundary. -/
structure NoncrossingChords (n : Nat) where
  chord : Fin n → Fin n → Prop
  ordered : ∀ {a b}, chord a b → a < b
  nonalternating : ∀ {a b c d}, chord a b → chord c d → ¬ (a < c ∧ c < b ∧ b < d)

/-- Both chord collections on the accepted boundary. Each collection
can be placed on its own side of the same cyclic order. -/
structure BoundaryArrangement (n : Nat) where
  inside : NoncrossingChords n
  outside : NoncrossingChords n

def boundaryArrangement (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin) :
    BoundaryArrangement trace.boundarySize where
  inside := {
    chord := fun a b => BoundaryChord valid trace origin a.val b.val
    ordered := fun h => h.increasing opened
    nonalternating := fun ab cd => ab.nonalternating cd opened }
  outside := {
    chord := fun a b => a < b ∧ (OutsideConnection trace origin a.val b.val ∨ OutsideConnection trace origin b.val a.val)
    ordered := fun h => h.1
    nonalternating := by
      intro a b c d ⟨ab, insideAB⟩ ⟨cd, insideCD⟩ bad
      have endpoints (p q : Nat) (ordered : p < q)
          (h : OutsideConnection trace origin p q ∨ OutsideConnection trace origin q p) :
          ∃ x y, OutsideConnection trace origin x y ∧ min x y = p ∧ max x y = q := by
        rcases h with h | h
        · exact ⟨p, q, h, min_eq_left ordered.le, max_eq_right ordered.le⟩
        · exact ⟨q, p, h, min_eq_right ordered.le, max_eq_left ordered.le⟩
      obtain ⟨x, y, first, lo₁, hi₁⟩ := endpoints a.val b.val ab insideAB
      obtain ⟨z, w, second, lo₂, hi₂⟩ := endpoints c.val d.val cd insideCD
      apply first.nonalternating valid opened second
      rw [lo₁, hi₁, lo₂, hi₂]
      exact bad }

/-- Identify the two ends of each chord, regardless of its side or
its direction in the boundary order. -/
def BoundaryArrangement.Identified {n : Nat} (arrangement : BoundaryArrangement n) :=
  Relation.EqvGen (fun a b => arrangement.inside.chord a b ∨ arrangement.outside.chord a b)

theorem identified_of_outside {a b : Fin trace.boundarySize}
    (opened : stationOnBoundary word exterior = some origin)
    (connection : OutsideConnection trace origin a.val b.val) :
    (boundaryArrangement valid trace opened).Identified a b := by
  rcases lt_trichotomy a b with ab | eq | ba
  · exact .rel _ _ (Or.inr ⟨ab, Or.inl connection⟩)
  · subst b
    exact .refl _
  · exact .symm _ _ (.rel _ _ (Or.inr ⟨ba, Or.inr connection⟩))

/-- The forward centerline copy of a word point. -/
def wordBoundaryIndex (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (p : WordPoint word) : Fin trace.boundarySize := by
  have bound : 2 * p.val < centerlineEnd word := by
    have idx := p.isLt
    unfold centerlineEnd
    omega
  have center : centerlineEnd word ≤ endCoordinate word := by unfold centerlineEnd endCoordinate; omega
  exact ⟨trace.refineCode (rotated (centerlineEnd word) origin (2 * p.val)),
    trace.refineCode_lt_boundarySize ((rotated_bounds (stationOnBoundary_bounds opened).1 bound).2.trans center)⟩

def letterFaceIndex (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) (j : Fin word.length) : Fin trace.boundarySize := by
  have center : centerlineEnd word ≤ endCoordinate word := by unfold centerlineEnd endCoordinate; omega
  exact ⟨trace.refineCode (rayFaceCoordinate word origin above j),
    trace.refineCode_lt_boundarySize ((rayFaceCoordinate_le_centerlineEnd opened above j).trans center)⟩

theorem identified_marker_face
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) (j : Fin word.length) :
    (boundaryArrangement valid trace opened).Identified
      (wordBoundaryIndex trace opened (markerPoint j)) (letterFaceIndex trace opened above j) := by
  have forward : wordBoundaryIndex trace opened (markerPoint j) =
      letterFaceIndex trace opened (goingRight word j.val) j := by
    apply Fin.ext
    cases dir : goingRight word j.val <;>
      simp [wordBoundaryIndex, letterFaceIndex, markerPoint, rayFaceCoordinate, letterCode, onFace, centerlineEnd, dir]
  have letter : (boundaryArrangement valid trace opened).Identified
      (letterFaceIndex trace opened false j) (letterFaceIndex trace opened true j) :=
    identified_of_outside opened (.letter j)
  rw [forward]
  cases above <;> cases goingRight word j.val
  · exact .refl _
  · exact .symm _ _ letter
  · exact letter
  · exact .refl _

/-- Contracting the chords identifies the word points of every selected
ray pair. -/
theorem identified_of_match
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (link : FiniteLink (.node root child)) {i j : Fin word.length}
    (matched : (link.indexedMatch valid).matching.Matches i j) :
    (boundaryArrangement valid trace opened).Identified
      (wordBoundaryIndex trace opened (markerPoint i)) (wordBoundaryIndex trace opened (markerPoint j)) := by
  have chord : (boundaryArrangement valid trace opened).Identified
      (letterFaceIndex trace opened false i) (letterFaceIndex trace opened true j) := by
    have ray : BoundaryChord valid trace origin _ _ := .ray matched
    rcases le_total (rayFaceCoordinate word origin false i) (rayFaceCoordinate word origin true j) with le | le
    · rw [min_eq_left le, max_eq_right le] at ray
      exact .rel _ _ (Or.inl ray)
    · rw [min_eq_right le, max_eq_left le] at ray
      exact .symm _ _ (.rel _ _ (Or.inl ray))
  exact .trans _ _ _ (identified_marker_face valid trace opened false i)
    (.trans _ _ _ chord (.symm _ _ (identified_marker_face valid trace opened true j)))

/-- A cut chord identifies any two feet of the same station. -/
theorem identified_of_same_cut (opened : stationOnBoundary word exterior = some origin)
    {s t : Visit word exterior} (hs : s ∈ trace.visits) (ht : t ∈ trace.visits) (same : s.1 = t.1) :
    (boundaryArrangement valid trace opened).Identified
      ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid hs⟩
      ⟨trace.refinedFoot t, trace.refinedFoot_lt_boundarySize valid ht⟩ := by
  rcases lt_trichotomy (trace.refinedFoot s) (trace.refinedFoot t) with lt | eq | gt
  · exact .rel _ _ (Or.inl (.cut hs ht same lt))
  · have st := trace.refinedFoot_injective hs ht eq
    subst t
    exact .refl _
  · exact .symm _ _ (.rel _ _ (Or.inl (.cut ht hs same.symm gt)))

/-- The station's boundary foot is identified with the forward copy
of the station's word point. -/
theorem identified_of_stationFoot
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {s : Visit word exterior} (mem : s ∈ trace.visits) (station : StationFoot s) :
    (boundaryArrangement valid trace opened).Identified
      (wordBoundaryIndex trace opened ((Prepared.all word exterior).get s.1).candidate.station)
      ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid mem⟩ := by
  let base : Fin trace.boundarySize := ⟨trace.refineCode (coordinate word exterior s),
    (trace.refineCode_lt_refinedFoot (s := s) le_rfl).trans (trace.refinedFoot_lt_boundarySize valid mem)⟩
  let point := ((Prepared.all word exterior).get s.1).candidate.station
  have atBase : (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened point) base := by
    rcases station.anchor trace opened with ⟨first, h⟩ | ⟨last, h⟩ | ⟨j, above, atLetter, h⟩
    · have eq : wordBoundaryIndex trace opened point = base := by
        apply Fin.ext
        change trace.refineCode (rotated (centerlineEnd word) origin (2 * point.val)) =
          trace.refineCode (coordinate word exterior s)
        change point = 0 at first
        have openingEq := trace.openRefinedCenterline_refineCode origin 0
        have zero : trace.refineCode 0 = 0 := Nat.mul_zero _
        rw [zero] at openingEq
        have idx : point.val = 0 := congrArg Fin.val first
        rw [h, idx, Nat.mul_zero, openingEq]
      rw [eq]
      exact .refl _
    · have eq : wordBoundaryIndex trace opened point = base := by
        apply Fin.ext
        change trace.refineCode (rotated (centerlineEnd word) origin (2 * point.val)) =
          trace.refineCode (coordinate word exterior s)
        change point.val = word.length + 1 at last
        rw [h, last, trace.openRefinedCenterline_refineCode]
      rw [eq]
      exact .refl _
    · have eq : base = letterFaceIndex trace opened above j := Fin.ext h
      change point = markerPoint j at atLetter
      rw [eq, atLetter]
      exact identified_marker_face valid trace opened above j
  exact .trans _ _ _ atBase (identified_of_outside opened (.station station mem))

/-- Every foot belongs to the same contracted boundary vertex as the
word point at its station. -/
theorem identified_of_cutFoot
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {s : Visit word exterior} (mem : s ∈ trace.visits) :
    (boundaryArrangement valid trace opened).Identified
      (wordBoundaryIndex trace opened ((Prepared.all word exterior).get s.1).candidate.station)
      ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid mem⟩ := by
  let v := (Prepared.all word exterior).get s.1
  have on : v.cut.OnCut v.contacts.station := (OpenCut.endpoints v.cut_eq).mpr (Or.inl rfl)
  obtain ⟨p, station⟩ : ∃ p : Fin 3, StationFoot (s.1, p) := by
    rcases on with first | middle | last
    · exact ⟨0, first.symm⟩
    · exact ⟨1, middle.symm⟩
    · exact ⟨2, last.symm⟩
  have hm : (s.1, p) ∈ trace.visits := (trace.covers _).mpr ((trace.covers s).mp mem)
  exact .trans _ _ _ (identified_of_stationFoot valid opened hm station)
    (identified_of_same_cut opened hm mem rfl)

end MapFolding.GluingCandidate.AcceptedGap
