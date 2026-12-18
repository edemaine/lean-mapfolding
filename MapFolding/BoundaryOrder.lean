import MapFolding.BoundaryArrangement

/-! Horizontal travel on the finite walls and exterior arcs of the
opened boundary. The two copies of the opening are joined by the
outside seam chord. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable {valid : ValidTree (searchOracles word exterior caps) (.node root child)}

private theorem rotated_before_gap {period origin code : Nat}
    (positive : 0 < code) (away : code ≠ origin) :
    rotated period origin (code - 1) = rotated period origin code - 1 := by
  unfold rotated
  by_cases before : code < origin
  · simp only [ite_eq_left before, ite_eq_left (show code - 1 < origin by omega)]
    omega
  · simp only [ite_eq_right before, ite_eq_right (show ¬ code - 1 < origin by omega)]
    omega

private theorem rotated_after_gap {period origin code : Nat}
    (opening : origin < period) (bound : code < period) :
    rotated period origin ((code + 1) % period) =
      if (code + 1) % period = origin then 1 else rotated period origin code + 1 := by
  by_cases wrap : code + 1 = period
  · rw [wrap, Nat.mod_self]
    by_cases first : origin = 0
    · simp [first, rotated]
    · have pos := Nat.pos_of_ne_zero first
      simp only [rotated, ite_eq_left pos, ite_eq_right (Ne.symm first),
        ite_eq_right (show ¬ code < origin by omega), Nat.add_zero]
      omega
  · rw [Nat.mod_eq_of_lt (show code + 1 < period by omega)]
    by_cases atOpening : code + 1 = origin
    · simp [atOpening, rotated]
    · unfold rotated
      by_cases before : code < origin
      · simp only [ite_eq_left before, ite_eq_left (show code + 1 < origin by omega), ite_eq_right atOpening]
        omega
      · simp only [ite_eq_right before, ite_eq_right (show ¬ code + 1 < origin by omega), ite_eq_right atOpening]
        omega

/-- A word point on either traversal face of the doubled centerline.
At raw position zero the two copies coincide. -/
def rawWordCode (word : List Junction) (forward : Bool) (s : WordPoint word) : Nat :=
  onFace word.length (2 * s.val) forward % centerlineEnd word

private theorem rawWordCode_bound (word : List Junction) (forward : Bool) (s : WordPoint word) :
    rawWordCode word forward s < centerlineEnd word :=
  Nat.mod_lt _ (by unfold centerlineEnd; omega)

private theorem rawWordCode_forward (s : WordPoint word) : rawWordCode word true s = 2 * s.val := by
  have bound := s.isLt
  change (2 * s.val) % centerlineEnd word = 2 * s.val
  exact Nat.mod_eq_of_lt (by unfold centerlineEnd; omega)

private theorem rawWordCode_of_nonzero (forward : Bool) {s : WordPoint word} (positive : 0 < s.val) :
    rawWordCode word forward s = onFace word.length (2 * s.val) forward := by
  have bound := s.isLt
  apply Nat.mod_eq_of_lt
  cases forward <;> simp only [onFace, centerlineEnd, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem rawWordCode_at_zero (forward : Bool) {s : WordPoint word} (zero : s.val = 0) :
    rawWordCode word forward s = 0 := by
  cases forward <;> simp [rawWordCode, zero, onFace, centerlineEnd]

private theorem rawWordCode_point {s t : WordPoint word} {sf tf : Bool}
    (eq : rawWordCode word sf s = rawWordCode word tf t) : s = t := by
  have sb := s.isLt
  have tb := t.isLt
  apply Fin.ext
  rcases Nat.eq_zero_or_pos s.val with szero | spos <;> rcases Nat.eq_zero_or_pos t.val with tzero | tpos
  · exact szero.trans tzero.symm
  · rw [rawWordCode_at_zero _ szero, rawWordCode_of_nonzero _ tpos] at eq
    cases tf <;> simp only [onFace, Bool.false_eq_true, ↓reduceIte] at eq <;> omega
  · rw [rawWordCode_of_nonzero _ spos, rawWordCode_at_zero _ tzero] at eq
    cases sf <;> simp only [onFace, Bool.false_eq_true, ↓reduceIte] at eq <;> omega
  · rw [rawWordCode_of_nonzero _ spos, rawWordCode_of_nonzero _ tpos] at eq
    cases sf <;> cases tf <;> simp [onFace] at eq <;> omega

private theorem rawWordCode_at_opening (opened : stationOnBoundary word exterior = some origin)
    {s : WordPoint word} {forward : Bool} (atOpening : rawWordCode word forward s = origin) : s = exterior := by
  obtain ⟨face, atFace⟩ := stationOnBoundary_onFace opened
  have bound : origin < centerlineEnd word := (stationOnBoundary_bounds opened).1
  have code : rawWordCode word face exterior = origin := by
    unfold rawWordCode
    rw [← atFace, Nat.mod_eq_of_lt bound]
  exact rawWordCode_point (atOpening.trans code.symm)

/-- A chosen traversal copy of a word point in the opened order. -/
def wordFaceIndex (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (forward : Bool) (s : WordPoint word) : Fin trace.boundarySize :=
  ⟨trace.refineCode (rotated (centerlineEnd word) origin (rawWordCode word forward s)),
    trace.refineCode_lt_boundarySize
      ((rotated_bounds (stationOnBoundary_bounds opened).1 (rawWordCode_bound word forward s)).2.trans
        (by unfold endCoordinate; omega))⟩

theorem identified_wordFace
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (forward : Bool) (s : WordPoint word) :
    (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened s)
      (wordFaceIndex trace opened forward s) := by
  have sameIndex (same : rawWordCode word forward s = 2 * s.val) :
      wordBoundaryIndex trace opened s = wordFaceIndex trace opened forward s := by
    apply Fin.ext
    simp [wordBoundaryIndex, wordFaceIndex, same]
  by_cases first : s.val = 0
  · rw [← sameIndex (by rw [rawWordCode_at_zero _ first, first, Nat.mul_zero])]
    exact .refl _
  by_cases last : s.val = word.length + 1
  · have same : rawWordCode word forward s = 2 * s.val := by
      rw [rawWordCode_of_nonzero _ (Nat.pos_of_ne_zero first)]
      cases forward <;> simp [onFace, last]
      omega
    rw [← sameIndex same]
    exact .refl _
  have size := s.isLt
  let j : Fin word.length := ⟨s.val - 1, by omega⟩
  have atMarker : s = markerPoint j := Fin.ext (by dsimp [markerPoint, j]; omega)
  let above := forward == goingRight word j.val
  have copy : wordFaceIndex trace opened forward s = letterFaceIndex trace opened above j := by
    have valEq : s.val = j.val + 1 := by dsimp [j]; omega
    have positive : 0 < s.val := Nat.pos_of_ne_zero first
    apply Fin.ext
    change trace.refineCode (rotated (centerlineEnd word) origin (rawWordCode word forward s)) =
      trace.refineCode (rayFaceCoordinate word origin above j)
    rw [rawWordCode_of_nonzero _ positive, valEq]
    cases forward <;> cases dir : goingRight word j.val <;>
      simp [above, rayFaceCoordinate, letterCode, dir, centerlineEnd]
  rw [copy, atMarker]
  exact identified_marker_face valid trace opened above j

/-- The opening station is identified with the last centerline code. -/
theorem identified_openingSeam
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin) :
    (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened exterior)
      ⟨trace.openingSeam, trace.refineCode_lt_boundarySize (by unfold centerlineEnd endCoordinate; omega)⟩ := by
  have atFoot := identified_of_cutFoot valid opened (s := (root, 0)) ((trace.covers _).mpr .root)
  have rootWord := (accepted_root caps valid).1
  change ((Prepared.all word exterior).get root).candidate.station = exterior at rootWord
  rw [rootWord] at atFoot
  exact .trans _ _ _ atFoot (identified_of_outside opened .seam)

/-- Code of a finite gap on one side of its run. -/
def openedGapCode (word : List Junction) (origin : Nat) (g : Fin (word.length + 1)) (above : Bool) : Nat :=
  rotated (centerlineEnd word) origin (gapOnBoundary word g above)

private theorem gap_raw_ne_origin (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) : gapOnBoundary word g above ≠ origin := by
  intro same
  have odd := (gapOnBoundary_bounds word g above).2
  rw [same, (stationOnBoundary_bounds opened).2] at odd
  contradiction

theorem openedGapCode_bounds (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) :
    1 < openedGapCode word origin g above ∧ openedGapCode word origin g above ≤ centerlineEnd word := by
  have opening := (stationOnBoundary_bounds opened).1
  have bound := (gapOnBoundary_bounds word g above).1
  obtain ⟨pos, hi⟩ := rotated_bounds opening bound
  have diff : openedGapCode word origin g above ≠ 1 := by
    intro eq
    have atOrigin : rotated (centerlineEnd word) origin origin = 1 := by simp [rotated]
    exact gap_raw_ne_origin opened g above (rotated_injective opening bound opening (eq.trans atOrigin.symm))
  exact ⟨lt_of_le_of_ne pos diff.symm, hi⟩

/-- Consecutive word points bounding a finite gap, in traversal order
on the chosen face. -/
def gapFirstPoint (word : List Junction) (g : Fin (word.length + 1)) (above : Bool) : WordPoint word :=
  if above then gapLeft word g else gapRight word g

def gapLastPoint (word : List Junction) (g : Fin (word.length + 1)) (above : Bool) : WordPoint word :=
  if above then gapRight word g else gapLeft word g

private def gapForwardFace (word : List Junction) (g : Fin (word.length + 1)) (above : Bool) : Bool :=
  if above then goingRight word g.val else !goingRight word g.val

private theorem gap_raw_endpoints (g : Fin (word.length + 1)) (above : Bool) :
    rawWordCode word (gapForwardFace word g above) (gapFirstPoint word g above) = gapOnBoundary word g above - 1 ∧
      rawWordCode word (gapForwardFace word g above) (gapLastPoint word g above) =
        (gapOnBoundary word g above + 1) % centerlineEnd word := by
  have gapBound := g.isLt
  have rawFirst :
      onFace word.length (2 * (gapFirstPoint word g above).val) (gapForwardFace word g above) =
        gapOnBoundary word g above - 1 := by
    cases above <;> cases dir : goingRight word g.val <;>
      simp [gapFirstPoint, gapForwardFace, gapLeft, gapRight, gapOnBoundary, onFace, dir] <;> omega
  have rawLast :
      onFace word.length (2 * (gapLastPoint word g above).val) (gapForwardFace word g above) =
        gapOnBoundary word g above + 1 := by
    cases above <;> cases dir : goingRight word g.val <;>
      simp [gapLastPoint, gapForwardFace, gapLeft, gapRight, gapOnBoundary, onFace, dir] <;> omega
  constructor
  · rw [rawWordCode, rawFirst]
    exact Nat.mod_eq_of_lt (((Nat.sub_le _ _).trans_lt (gapOnBoundary_bounds word g above).1))
  · rw [rawWordCode, rawLast]

private theorem rotated_last_gap_at_opening {period origin code : Nat}
    (bound : code < period) (atOpening : (code + 1) % period = origin) :
    rotated period origin code = period := by
  by_cases wrap : code + 1 = period
  · rw [wrap, Nat.mod_self] at atOpening
    rw [← atOpening]
    simpa [rotated] using wrap
  · rw [Nat.mod_eq_of_lt (show code + 1 < period by omega)] at atOpening
    unfold rotated
    rw [ite_eq_left (show code < origin by omega)]
    omega

/-- Refined positions at the ends of a gap on a specified face.
The last endpoint uses the seam copy when the gap ends at the slit. -/
def gapBoundaryStart (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) : Fin trace.boundarySize :=
  ⟨trace.refineCode (openedGapCode word origin g above - 1),
    trace.refineCode_lt_boundarySize (by
      have bound := (openedGapCode_bounds opened g above).2
      unfold centerlineEnd endCoordinate at *
      omega)⟩

def gapBoundaryStop (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) : Fin trace.boundarySize :=
  ⟨trace.refineCode (openedGapCode word origin g above + 1),
    trace.refineCode_lt_boundarySize (by
      have bound := (openedGapCode_bounds opened g above).2
      unfold centerlineEnd endCoordinate at *
      omega)⟩

theorem identified_gapBoundary
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) :
    (boundaryArrangement valid trace opened).Identified
        (wordBoundaryIndex trace opened (gapFirstPoint word g above)) (gapBoundaryStart trace opened g above) ∧
      (boundaryArrangement valid trace opened).Identified
        (wordBoundaryIndex trace opened (gapLastPoint word g above)) (gapBoundaryStop trace opened g above) := by
  let raw := gapOnBoundary word g above
  let face := gapForwardFace word g above
  have rawBound : raw < centerlineEnd word := (gapOnBoundary_bounds word g above).1
  have originBound : origin < centerlineEnd word := (stationOnBoundary_bounds opened).1
  have rawPos : 0 < raw := by
    have odd : raw % 2 = 1 := (gapOnBoundary_bounds word g above).2
    omega
  have ⟨first, last⟩ := gap_raw_endpoints (word := word) g above
  change rawWordCode word face (gapFirstPoint word g above) = raw - 1 at first
  change rawWordCode word face (gapLastPoint word g above) = (raw + 1) % centerlineEnd word at last
  constructor
  · have eq : wordFaceIndex trace opened face (gapFirstPoint word g above) = gapBoundaryStart trace opened g above := by
      apply Fin.ext
      change trace.refineCode (rotated (centerlineEnd word) origin (rawWordCode word face _)) =
        trace.refineCode (rotated (centerlineEnd word) origin raw - 1)
      rw [first, rotated_before_gap rawPos (gap_raw_ne_origin opened g above)]
    rw [← eq]
    exact identified_wordFace valid trace opened face (gapFirstPoint word g above)
  · by_cases atOpening : (raw + 1) % centerlineEnd word = origin
    · have p := rawWordCode_at_opening opened (last.trans atOpening)
      rw [p]
      have eq : gapBoundaryStop trace opened g above =
          (⟨trace.openingSeam, trace.refineCode_lt_boundarySize (by unfold centerlineEnd endCoordinate; omega)⟩ :
            Fin trace.boundarySize) := by
        apply Fin.ext
        change trace.refineCode (rotated (centerlineEnd word) origin raw + 1) =
          trace.refineCode (centerlineEnd word + 1)
        rw [rotated_last_gap_at_opening rawBound atOpening]
      rw [eq]
      exact identified_openingSeam valid trace opened
    · have eq : wordFaceIndex trace opened face (gapLastPoint word g above) = gapBoundaryStop trace opened g above := by
        apply Fin.ext
        change trace.refineCode (rotated (centerlineEnd word) origin (rawWordCode word face _)) =
          trace.refineCode (rotated (centerlineEnd word) origin raw + 1)
        rw [last, rotated_after_gap originBound rawBound, ite_eq_right atOpening]
      rw [← eq]
      exact identified_wordFace valid trace opened face (gapLastPoint word g above)

/-- Positions on the wall of a marker gap are its ends and its actual
finite contacts. The offset of a station foot from its centerline code
represents the same station. -/
inductive OnGapBoundary (trace : Trace caps root child) (origin : Nat)
    (g : Fin (word.length + 1)) (above : Bool) : Nat → Prop where
  | start : OnGapBoundary trace origin g above (trace.refineCode (openedGapCode word origin g above - 1))
  | stop : OnGapBoundary trace origin g above (trace.refineCode (openedGapCode word origin g above + 1))
  | contact {s : Visit word exterior} :
      FiniteContact trace s g above → OnGapBoundary trace origin g above (trace.refinedFoot s)

/-- Points on either exterior arc. The opening has one endpoint on
each arc, with the lower endpoint at the seam copy. -/
inductive OnExteriorBoundary (trace : Trace caps root child) (above : Bool) : Nat → Prop where
  | contact {s : Visit word exterior} :
      ExteriorContact trace s above → OnExteriorBoundary trace above (trace.refinedFoot s)
  | opening :
      OnExteriorBoundary trace above (if above then trace.openingSeam else trace.refinedFoot (root, 2))

/-- Strict eastward travel on the uncontracted boundary. On an upper
run face or the lower exterior arc this follows the increasing trace
order. On the other face it runs backwards. -/
inductive BoundaryArc (trace : Trace caps root child) (origin : Nat) :
    Fin trace.boundarySize → Fin trace.boundarySize → Prop where
  | finite (g : Fin (word.length + 1)) (above : Bool) {a b : Fin trace.boundarySize} :
      OnGapBoundary trace origin g above a.val → OnGapBoundary trace origin g above b.val →
      (if above then a < b else b < a) → BoundaryArc trace origin a b
  | exterior (above : Bool) {a b : Fin trace.boundarySize} :
      OnExteriorBoundary trace above a.val → OnExteriorBoundary trace above b.val →
      (if above then a < b else b < a) → BoundaryArc trace origin a b

abbrev BoundaryVertex {n : Nat} (arrangement : BoundaryArrangement n) :=
  Quotient (Relation.EqvGen.setoid (fun a b => arrangement.inside.chord a b ∨ arrangement.outside.chord a b))

def boundaryVertexOf {n : Nat} (arrangement : BoundaryArrangement n) (a : Fin n) : BoundaryVertex arrangement :=
  Quotient.mk _ a

theorem boundaryVertexOf_eq_iff {n : Nat} (arrangement : BoundaryArrangement n) (a b : Fin n) :
    boundaryVertexOf arrangement a = boundaryVertexOf arrangement b ↔ arrangement.Identified a b :=
  Quotient.eq

/-- Project each eastward boundary interval through the contracted
chords. Its transitive closure records strict horizontal travel. -/
def BoundaryLess (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (x y : BoundaryVertex (boundaryArrangement valid trace opened)) : Prop :=
  let arrangement := boundaryArrangement valid trace opened
  ∃ a b, boundaryVertexOf arrangement a = x ∧ boundaryVertexOf arrangement b = y ∧ BoundaryArc trace origin a b

def wordBoundaryVertex (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (s : WordPoint word) : BoundaryVertex (boundaryArrangement valid trace opened) :=
  boundaryVertexOf (boundaryArrangement valid trace opened) (wordBoundaryIndex trace opened s)

theorem BoundaryArc.on_wordVertices
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {a b : Fin trace.boundarySize} {s t : WordPoint word}
    (arc : BoundaryArc trace origin a b)
    (start : (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened s) a)
    (finish : (boundaryArrangement valid trace opened).Identified (wordBoundaryIndex trace opened t) b) :
    BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened s) (wordBoundaryVertex valid trace opened t) :=
  ⟨a, b, (Quotient.sound start).symm, (Quotient.sound finish).symm, arc⟩

private theorem gapBoundary_order (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) :
    gapBoundaryStart trace opened g above < gapBoundaryStop trace opened g above := by
  apply trace.refineCode_strictMono
  omega

/-- The gap inequality follows one complete gap interval eastward. -/
theorem boundaryLess_gap
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) :
    BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened (gapLeft word g))
      (wordBoundaryVertex valid trace opened (gapRight word g)) := by
  obtain ⟨first, last⟩ := identified_gapBoundary valid trace opened g true
  exact (BoundaryArc.finite g true .start .stop
    (gapBoundary_order opened g true)).on_wordVertices valid opened first last

/-- A finite contact splits its gap into two strict eastward intervals
at the station carrying the contact. -/
theorem boundaryLess_contact
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v)
    {g : Fin (word.length + 1)} (above : Bool)
    (contact : let c := (Prepared.all word exterior).get v
      (if above then c.candidate.gluing.bottomGap else c.candidate.gluing.topGap) = some g) :
    let s := ((Prepared.all word exterior).get v).candidate.station
    BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened (gapLeft word g))
        (wordBoundaryVertex valid trace opened s) ∧
      BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened s)
        (wordBoundaryVertex valid trace opened (gapRight word g)) := by
  obtain ⟨p, c, _⟩ := existsUnique_finiteContact trace mem above contact
  let s : Visit word exterior := (v, p)
  let foot : Fin trace.boundarySize :=
    ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid c.mem⟩
  have code : coordinate word exterior s = openedGapCode word origin g above := c.coordinate opened
  have startLt : gapBoundaryStart trace opened g above < foot := by
    show trace.refineCode (openedGapCode word origin g above - 1) < trace.refinedFoot s
    apply trace.refineCode_lt_refinedFoot
    rw [code]
    exact Nat.sub_le _ _
  have stopLt : foot < gapBoundaryStop trace opened g above := by
    show trace.refinedFoot s < trace.refineCode (openedGapCode word origin g above + 1)
    apply trace.refinedFoot_lt_refineCode c.mem
    rw [code]
    omega
  have onFoot : OnGapBoundary trace origin g above foot.val := .contact c
  have station := identified_of_cutFoot valid opened c.mem
  obtain ⟨first, last⟩ := identified_gapBoundary valid trace opened g above
  cases above
  · exact ⟨(BoundaryArc.finite g false .stop onFoot stopLt).on_wordVertices
        valid opened last station,
      (BoundaryArc.finite g false onFoot .start startLt).on_wordVertices
        valid opened station first⟩
  · exact ⟨(BoundaryArc.finite g true .start onFoot startLt).on_wordVertices
        valid opened first station,
      (BoundaryArc.finite g true onFoot .stop stopLt).on_wordVertices
        valid opened station last⟩

private theorem opening_rank_zero (v : Prepared word exterior)
    (opened : stationOnBoundary word exterior = some origin) (opening : v.candidate.station = exterior) :
    v.candidate.rank? = some 0 := by
  obtain ⟨top, bottom⟩ := ExteriorCandidate.openContacts_opening_no_finite v.contacts_eq opened opening
  have station : openStation word exterior exterior = some 1 := by simp [openStation, opened, rotated]
  have ok := v.contacts_eq
  simp [ExteriorCandidate.openContacts, opened, station, opening, top, bottom] at ok
  simp [ExteriorCandidate.rank?, top, ok.1.1]

/-- On either exterior arc, a nonopening contact lies eastward of
the opening endpoint. -/
theorem boundaryLess_opening_exterior
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {b : Visit word exterior} {above : Bool} (contact : ExteriorContact trace b above) :
    BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened exterior)
      (wordBoundaryVertex valid trace opened ((Prepared.all word exterior).get b.1).candidate.station) := by
  let foot : Fin trace.boundarySize := ⟨trace.refinedFoot b, trace.refinedFoot_lt_boundarySize valid contact.mem⟩
  have station := identified_of_cutFoot valid opened contact.mem
  cases above
  · have rootMem : (root, (2 : Fin 3)) ∈ trace.visits := (trace.covers _).mpr .root
    let start : Fin trace.boundarySize := ⟨trace.refinedFoot (root, 2), trace.refinedFoot_lt_boundarySize valid rootMem⟩
    have opening := identified_of_cutFoot valid opened rootMem
    have rootWord := (accepted_root caps valid).1
    change ((Prepared.all word exterior).get root).candidate.station = exterior at rootWord
    rw [rootWord] at opening
    have upper : coordinate word exterior b < endCoordinate word := by
      have bounds := ExteriorCandidate.openContacts_other_bounds
        ((Prepared.all word exterior).get b.1).contacts_eq contact.away
      exact contact.foot ▸ bounds.2.1.2
    have order : foot < start := by
      change trace.refinedFoot b < trace.refinedFoot (root, 2)
      have bound := trace.refinedFoot_lt_refineCode contact.mem upper
      have lo := trace.refineCode_lt_refinedFoot (s := (root, 2)) le_rfl
      rw [root_coordinate caps valid] at lo
      exact bound.trans (by simpa using lo)
    exact (BoundaryArc.exterior false (a := start) (b := foot) .opening (.contact contact) order).on_wordVertices
      valid opened opening station
  · let start : Fin trace.boundarySize := ⟨trace.openingSeam,
      trace.refineCode_lt_boundarySize (by unfold centerlineEnd endCoordinate; omega)⟩
    exact (BoundaryArc.exterior true (a := start) (b := foot) .opening (.contact contact)
      (contact.beyond_seam opened)).on_wordVertices valid opened (identified_openingSeam valid trace opened) station

set_option maxHeartbeats 500000 in
/-- The exterior rank comparison follows one of the two oriented
exterior arcs. -/
theorem boundaryLess_exteriorOrder
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    {v u : Fin (Prepared.all word exterior).length}
    (atV : (Tree.node root child).Contains v) (atU : (Tree.node root child).Contains u)
    (above : Bool)
    (missingV : let c := (Prepared.all word exterior).get v
      (if above then c.candidate.gluing.bottomGap else c.candidate.gluing.topGap) = none)
    (missingU : let c := (Prepared.all word exterior).get u
      (if above then c.candidate.gluing.bottomGap else c.candidate.gluing.topGap) = none)
    {i j : Nat} (rankV : ((Prepared.all word exterior).get v).candidate.rank? = some i)
    (rankU : ((Prepared.all word exterior).get u).candidate.rank? = some j) (order : i < j) :
    BoundaryLess valid trace opened
      (wordBoundaryVertex valid trace opened ((Prepared.all word exterior).get v).candidate.station)
      (wordBoundaryVertex valid trace opened ((Prepared.all word exterior).get u).candidate.station) := by
  let a := (Prepared.all word exterior).get v
  let b := (Prepared.all word exterior).get u
  have otherU : b.candidate.station ≠ exterior := by
    intro opening
    have zero := opening_rank_zero b opened opening
    have eq := Option.some.inj (rankU.symm.trans zero)
    omega
  obtain ⟨q, cu, _⟩ := existsUnique_exteriorContact trace atU above otherU missingU
  by_cases opening : a.candidate.station = exterior
  · change BoundaryLess valid trace opened (wordBoundaryVertex valid trace opened a.candidate.station)
      (wordBoundaryVertex valid trace opened b.candidate.station)
    rw [opening]
    exact boundaryLess_opening_exterior (trace := trace) (b := (u, q)) valid opened cu
  obtain ⟨p, cv, _⟩ := existsUnique_exteriorContact trace atV above opening missingV
  let s : Visit word exterior := (v, p)
  let t : Visit word exterior := (u, q)
  let left : Fin trace.boundarySize := ⟨trace.refinedFoot s, trace.refinedFoot_lt_boundarySize valid cv.mem⟩
  let right : Fin trace.boundarySize := ⟨trace.refinedFoot t, trace.refinedFoot_lt_boundarySize valid cu.mem⟩
  obtain ⟨iBound, codeV⟩ := cv.code_of_rank opened rankV
  obtain ⟨jBound, codeU⟩ := cu.code_of_rank opened rankU
  have earlier {s t : Visit word exterior} (mem : s ∈ trace.visits)
      (lt : coordinate word exterior s < coordinate word exterior t) : trace.refinedFoot s < trace.refinedFoot t :=
    (trace.refinedFoot_lt_refineCode mem lt).trans (trace.refineCode_lt_refinedFoot le_rfl)
  have increasing : if above then left < right else right < left := by
    change if above then trace.refinedFoot s < trace.refinedFoot t else trace.refinedFoot t < trace.refinedFoot s
    change coordinate word exterior s = exteriorContactCode word i above at codeV
    change coordinate word exterior t = exteriorContactCode word j above at codeU
    cases above
    · apply earlier cu.mem
      rw [codeV, codeU]
      simp only [exteriorContactCode, Bool.false_eq_true, ↓reduceIte]
      unfold endCoordinate
      omega
    · apply earlier cv.mem
      rw [codeV, codeU]
      simp only [exteriorContactCode, ↓reduceIte]
      omega
  exact (BoundaryArc.exterior above (.contact cv) (.contact cu) increasing).on_wordVertices valid opened
    (identified_of_cutFoot valid opened cv.mem) (identified_of_cutFoot valid opened cu.mem)

end MapFolding.GluingCandidate.AcceptedGap
