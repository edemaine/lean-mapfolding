import MapFolding.BoundaryOrder

/-! Collapse the padding at centerline points before using adjacent
boundary positions as graph edges. Nonalternation survives this
monotone change of positions. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

private theorem rotated_parity (opened : stationOnBoundary word exterior = some origin) (code : Nat) :
    rotated (centerlineEnd word) origin code % 2 = (code + 1) % 2 := by
  have ⟨bound, parity⟩ := stationOnBoundary_bounds opened
  unfold rotated centerlineEnd
  split <;> omega

theorem openedGapCode_even (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) :
    openedGapCode word origin g above % 2 = 0 := by
  rw [openedGapCode, rotated_parity opened]
  have odd := (gapOnBoundary_bounds word g above).2
  omega

/-- An opened centerline point has an odd code. At most one station
foot occupies the initial padding after that code. -/
private def stationPadding (trace : Trace caps root child) (code : Nat) : Nat :=
  if code ≤ centerlineEnd word ∧ code % 2 = 1 then trace.visits.length else 0

def compressBoundaryCode (trace : Trace caps root child) (x : Nat) : Nat :=
  let code := x / trace.refinementScale
  max (trace.refineCode code) (x - stationPadding trace code)

private theorem refineCode_div (trace : Trace caps root child) (code offset : Nat)
    (small : offset < trace.refinementScale) :
    (trace.refineCode code + offset) / trace.refinementScale = code := by
  rw [Nat.add_comm, Trace.refineCode, Nat.add_mul_div_left _ _ trace.refinementScale_pos,
    Nat.div_eq_of_lt small, Nat.zero_add]

theorem compressBoundaryCode_le (trace : Trace caps root child) (x : Nat) :
    compressBoundaryCode trace x ≤ x :=
  max_le (Nat.mul_div_le _ _) (Nat.sub_le _ _)

theorem compressBoundaryCode_mono (trace : Trace caps root child) : Monotone (compressBoundaryCode trace) := by
  intro x y xy
  have q := Nat.div_le_div_right (c := trace.refinementScale) xy
  rcases le_iff_lt_or_eq.mp q with less | same
  · have before : x < trace.refineCode (x / trace.refinementScale + 1) := by
      rw [Trace.refineCode, Nat.mul_succ]
      calc
        x = trace.refinementScale * (x / trace.refinementScale) + x % trace.refinementScale :=
          (Nat.div_add_mod x trace.refinementScale).symm
        _ < _ := Nat.add_lt_add_left (Nat.mod_lt x trace.refinementScale_pos) _
    have base := trace.refineCode_strictMono.monotone (Nat.succ_le_of_lt less)
    exact (compressBoundaryCode_le trace x).trans
      (before.le.trans (base.trans (le_max_left _ _)))
  · unfold compressBoundaryCode
    rw [same]
    exact max_le_max_left _ (Nat.sub_le_sub_right xy _)

theorem compressBoundaryCode_refineCode (trace : Trace caps root child) (code : Nat) :
    compressBoundaryCode trace (trace.refineCode code) = trace.refineCode code := by
  have div := refineCode_div trace code 0 trace.refinementScale_pos
  rw [Nat.add_zero] at div
  simp only [compressBoundaryCode, div, max_eq_left (Nat.sub_le _ _)]

private theorem compressBoundaryCode_add (trace : Trace caps root child) (code offset : Nat)
    (small : offset < trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode code + offset) =
      trace.refineCode code + (offset - stationPadding trace code) := by
  simp only [compressBoundaryCode, refineCode_div trace code offset small]
  omega

/-- At a doubled-centerline code, only the initial padding of a word
point is removed. Gap codes are even and retain every offset. -/
theorem compressBoundaryCode_centerline_offset (trace : Trace caps root child) {code offset : Nat}
    (codeBound : code ≤ centerlineEnd word) (small : offset < trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode code + offset) =
      trace.refineCode code + (offset - if code % 2 = 1 then trace.visits.length else 0) := by
  rw [compressBoundaryCode_add trace code offset small]
  simp [stationPadding, codeBound]

theorem compressBoundaryCode_exterior_offset (trace : Trace caps root child) {code offset : Nat}
    (exteriorCode : centerlineEnd word < code) (small : offset < trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode code + offset) = trace.refineCode code + offset := by
  rw [compressBoundaryCode_add trace code offset small]
  simp [stationPadding, not_le_of_gt exteriorCode]

theorem StationFoot.code_odd (opened : stationOnBoundary word exterior = some origin)
    {s : Visit word exterior} (station : StationFoot s) :
    coordinate word exterior s % 2 = 1 := by
  have read := ExteriorCandidate.openContacts_station_eq ((Prepared.all word exterior).get s.1).contacts_eq
  obtain ⟨raw, atRaw⟩ := stationOnBoundary_exists.mp (openStation_isStation read).2
  rw [← station] at read
  have code : coordinate word exterior s = rotated (centerlineEnd word) origin raw := by
    unfold openStation at read
    rw [opened, atRaw] at read
    exact (Option.some.inj read).symm
  rw [code, rotated_parity opened]
  have even := (stationOnBoundary_bounds atRaw).2
  omega

theorem compressBoundaryCode_stationFoot (opened : stationOnBoundary word exterior = some origin)
    {s : Visit word exterior} (station : StationFoot s) (mem : s ∈ trace.visits) :
    compressBoundaryCode trace (trace.refinedFoot s) = trace.refineCode (coordinate word exterior s) := by
  have read := ExteriorCandidate.openContacts_station_eq ((Prepared.all word exterior).get s.1).contacts_eq
  rw [← station] at read
  have upper : coordinate word exterior s ≤ centerlineEnd word := (openStation_bounds read).2
  have odd := StationFoot.code_odd opened station
  have offset : trace.footOrdinal s + 1 ≤ trace.visits.length := List.idxOf_lt_length_iff.mpr mem
  have small : trace.footOrdinal s + 1 < trace.refinementScale := by
    unfold Trace.refinementScale
    omega
  rw [Trace.refinedFoot, compressBoundaryCode_add _ _ _ small, stationPadding, ite_eq_left ⟨upper, odd⟩,
    Nat.sub_eq_zero_of_le offset, Nat.add_zero]

theorem OnGapBoundary.compress_eq {g : Fin (word.length + 1)} {above : Bool} {x : Nat}
    (point : OnGapBoundary trace origin g above x) (opened : stationOnBoundary word exterior = some origin) :
    compressBoundaryCode trace x = x := by
  cases point with
  | start => exact compressBoundaryCode_refineCode _ _
  | stop => exact compressBoundaryCode_refineCode _ _
  | @contact s contact =>
    have offset : trace.footOrdinal s + 1 ≤ trace.visits.length := List.idxOf_lt_length_iff.mpr contact.mem
    have small : trace.footOrdinal s + 1 < trace.refinementScale := by
      unfold Trace.refinementScale
      omega
    have even : coordinate word exterior s % 2 = 0 := by
      rw [contact.coordinate opened]
      exact openedGapCode_even opened g above
    rw [Trace.refinedFoot, compressBoundaryCode_add _ _ _ small]
    simp [stationPadding, even]

theorem OnExteriorBoundary.compress_eq {above : Bool} {x : Nat}
    (point : OnExteriorBoundary trace above x) (opened : stationOnBoundary word exterior = some origin)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child)) :
    compressBoundaryCode trace x = x := by
  have fixed {s : Visit word exterior} (mem : s ∈ trace.visits)
      (far : centerlineEnd word < coordinate word exterior s) :
      compressBoundaryCode trace (trace.refinedFoot s) = trace.refinedFoot s := by
    have offset : trace.footOrdinal s + 1 ≤ trace.visits.length := List.idxOf_lt_length_iff.mpr mem
    have small : trace.footOrdinal s + 1 < trace.refinementScale := by
      unfold Trace.refinementScale
      omega
    rw [Trace.refinedFoot, compressBoundaryCode_add _ _ _ small]
    simp [stationPadding, not_le_of_gt far]
  cases point with
  | contact contact =>
    obtain ⟨rank, positive, bound, eq⟩ := contact.code opened
    apply fixed contact.mem
    rw [eq]
    exact (Nat.lt_succ_self _).trans (exteriorContactCode_bounds positive bound above).1
  | opening =>
    cases above
    · apply fixed ((trace.covers _).mpr .root)
      rw [root_coordinate caps valid]
      simp [endCoordinate, centerlineEnd]
    · exact compressBoundaryCode_refineCode _ _

def compressBoundary (trace : Trace caps root child) (x : Fin trace.boundarySize) : Fin trace.boundarySize :=
  ⟨compressBoundaryCode trace x.val, (compressBoundaryCode_le trace x.val).trans_lt x.isLt⟩

theorem compressBoundary_mono (trace : Trace caps root child) : Monotone (compressBoundary trace) :=
  fun _ _ h => compressBoundaryCode_mono trace h

theorem BoundaryArc.compress_eq
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) {a b : Fin trace.boundarySize}
    (arc : BoundaryArc trace origin a b) : compressBoundary trace a = a ∧ compressBoundary trace b = b := by
  cases arc with
  | finite _ _ left right _ => exact ⟨Fin.ext (left.compress_eq opened), Fin.ext (right.compress_eq opened)⟩
  | exterior _ left right _ =>
    exact ⟨Fin.ext (left.compress_eq opened valid), Fin.ext (right.compress_eq opened valid)⟩

/-- A monotone change of boundary positions can merge the ends of a
chord. Chords with distinct images retain their nonalternation. -/
def NoncrossingChords.image {n m : Nat} (page : NoncrossingChords n)
    (f : Fin n → Fin m) (ordered : Monotone f) : NoncrossingChords m where
  chord a b := a < b ∧ ∃ u v, page.chord u v ∧ f u = a ∧ f v = b
  ordered h := h.1
  nonalternating := by
    rintro _ _ _ _ ⟨_, u, v, uv, rfl, rfl⟩ ⟨_, s, t, st, rfl, rfl⟩ ⟨lo, mid, hi⟩
    have reflects {p q : Fin n} (less : f p < f q) : p < q :=
      lt_of_not_ge fun reverse => less.not_ge (ordered reverse)
    exact page.nonalternating uv st ⟨reflects lo, reflects mid, reflects hi⟩

def BoundaryArrangement.image {n m : Nat} (arrangement : BoundaryArrangement n)
    (f : Fin n → Fin m) (ordered : Monotone f) : BoundaryArrangement m :=
  ⟨arrangement.inside.image f ordered, arrangement.outside.image f ordered⟩

theorem BoundaryArrangement.Identified.map {n m : Nat} {arrangement : BoundaryArrangement n}
    {f : Fin n → Fin m} (ordered : Monotone f) {a b : Fin n} (h : arrangement.Identified a b) :
    (arrangement.image f ordered).Identified (f a) (f b) := by
  induction h with
  | rel u v chord =>
    have le : f u ≤ f v := ordered (chord.elim arrangement.inside.ordered arrangement.outside.ordered).le
    rcases le_iff_lt_or_eq.mp le with lt | eq
    · exact .rel _ _ (chord.imp (fun h => ⟨lt, u, v, h, rfl, rfl⟩) (fun h => ⟨lt, u, v, h, rfl, rfl⟩))
    · rw [eq]
      exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def compressedBoundaryArrangement
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) : BoundaryArrangement trace.boundarySize :=
  (boundaryArrangement valid trace opened).image (compressBoundary trace) (compressBoundary_mono trace)

end MapFolding.GluingCandidate.AcceptedGap
