import MapFolding.BoundaryChords

/-! Pairing the copies of a finite contact across the doubled centerline.
The opposite copy uses the free interval immediately before its mirrored
gap code. -/

namespace MapFolding.GluingCandidate.AcceptedBoundary.Trace

open HiddenTree Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {capOK : Prepared word exterior → Fin 3 → Bool}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}

/-- Rotate a position of the refined centerline at the same slit as
the unrefined boundary. -/
def openRefinedCenterline (trace : Trace capOK root child) (origin raw : Nat) : Nat :=
  (trace.refinementScale - 1) +
    rotated (trace.refineCode (centerlineEnd word)) (trace.refineCode origin) raw

/-- The copy of the opening after the last centerline gap. -/
def openingSeam (trace : Trace capOK root child) : Nat :=
  trace.refineCode (centerlineEnd word + 1)

theorem openRefinedCenterline_add (trace : Trace capOK root child) (origin code : Nat)
    {offset : Nat} (small : offset < trace.refinementScale) :
    trace.openRefinedCenterline origin (trace.refineCode code + offset) =
      trace.refineCode (rotated (centerlineEnd word) origin code) + offset := by
  have step (k : Nat) : trace.refineCode (k + 1) = trace.refineCode k + trace.refinementScale :=
    Nat.mul_succ _ _
  have positive := trace.refinementScale_pos
  by_cases before : code < origin
  · have shifted : trace.refineCode code + offset < trace.refineCode origin := by
      calc
        trace.refineCode code + offset < trace.refineCode (code + 1) := by
          rw [step]
          omega
        _ ≤ trace.refineCode origin := trace.refineCode_strictMono.monotone before
    simp only [openRefinedCenterline, rotated, ite_eq_left before, ite_eq_left shifted]
    simp only [refineCode, Nat.mul_add, Nat.mul_sub, Nat.mul_one]
    omega
  · have shifted : ¬ (trace.refineCode code + offset < trace.refineCode origin) := by
      have order := trace.refineCode_strictMono.monotone (le_of_not_gt before)
      omega
    simp only [openRefinedCenterline, rotated, ite_eq_right before, ite_eq_right shifted]
    simp only [refineCode, Nat.mul_add, Nat.mul_sub, Nat.mul_one]
    have order : trace.refinementScale * origin ≤ trace.refinementScale * code :=
      Nat.mul_le_mul_left _ (le_of_not_gt before)
    omega

theorem openRefinedCenterline_refineCode (trace : Trace capOK root child) (origin code : Nat) :
    trace.openRefinedCenterline origin (trace.refineCode code) =
      trace.refineCode (rotated (centerlineEnd word) origin code) := by
  simpa only [Nat.add_zero] using trace.openRefinedCenterline_add origin code trace.refinementScale_pos

theorem openRefinedCenterline_sub (trace : Trace capOK root child) (origin : Nat) {code : Nat}
    (positive : 0 < code) (offSlit : code ≠ origin) {offset : Nat}
    (offsetPos : 0 < offset) (small : offset < trace.refinementScale) :
    trace.openRefinedCenterline origin (trace.refineCode code - offset) =
      trace.refineCode (rotated (centerlineEnd word) origin code) - offset := by
  have scalePos := trace.refinementScale_pos
  have prev : trace.refineCode (code - 1) + trace.refinementScale = trace.refineCode code := by
    unfold refineCode
    rw [← Nat.mul_succ, show (code - 1).succ = code by omega]
  have step : rotated (centerlineEnd word) origin (code - 1) + 1 = rotated (centerlineEnd word) origin code := by
    by_cases before : code < origin
    · simp only [rotated, ite_eq_left before, ite_eq_left (show code - 1 < origin by omega)]
      omega
    · have earlier : ¬ code - 1 < origin := by omega
      simp only [rotated, ite_eq_right before, ite_eq_right earlier]
      omega
  have refinedStep : trace.refineCode (rotated (centerlineEnd word) origin (code - 1)) + trace.refinementScale =
      trace.refineCode (rotated (centerlineEnd word) origin code) := by
    rw [← step]
    exact (Nat.mul_succ _ _).symm
  have raw : trace.refineCode code - offset =
      trace.refineCode (code - 1) + (trace.refinementScale - offset) := by omega
  rw [raw, trace.openRefinedCenterline_add origin (code - 1) (by omega)]
  omega

theorem openRefinedCenterline_injective (trace : Trace capOK root child)
    {origin a b : Nat} (opening : origin < centerlineEnd word)
    (ha : a < trace.refineCode (centerlineEnd word)) (hb : b < trace.refineCode (centerlineEnd word))
    (eq : trace.openRefinedCenterline origin a = trace.openRefinedCenterline origin b) : a = b :=
  rotated_injective (trace.refineCode_strictMono opening) ha hb (Nat.add_left_cancel eq)

/-- The same reflection pairs can be read in the opened refined order. -/
theorem scaled_reflections_nonalternating (trace : Trace capOK root child)
    {origin a b : Nat} (opening : origin < centerlineEnd word)
    (ha : 0 < a) (ha' : a < trace.refineCode (centerlineEnd word))
    (hb : 0 < b) (hb' : b < trace.refineCode (centerlineEnd word)) :
    let x := trace.openRefinedCenterline origin a
    let y := trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - a)
    let z := trace.openRefinedCenterline origin b
    let w := trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - b)
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  have nested := AcceptedGap.rotated_reflections_nonalternating (trace.refineCode_strictMono opening) ha ha' hb hb'
  dsimp only [openRefinedCenterline] at nested ⊢
  omega

/-- A pair of positive positions related by reflection of the centerline,
read in the opened refined order. -/
inductive ReflectedPair (trace : Trace capOK root child) (origin : Nat) : Nat → Nat → Prop where
  | of_position {raw : Nat} : 0 < raw → raw < trace.refineCode (centerlineEnd word) →
    ReflectedPair trace origin (trace.openRefinedCenterline origin raw)
      (trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - raw))

theorem ReflectedPair.symm {trace : Trace capOK root child} {origin a b : Nat}
    (pair : trace.ReflectedPair origin a b) : trace.ReflectedPair origin b a := by
  cases pair with
  | @of_position raw pos bound =>
    let period := trace.refineCode (centerlineEnd word)
    have round : period - (period - raw) = raw := by omega
    conv => rhs; rw [← round]
    exact .of_position (by omega) (by omega)

/-- Any two reflection pairs are nonalternating on the opened boundary. -/
theorem ReflectedPair.nonalternating {trace : Trace capOK root child} {origin a b c d : Nat}
    (ab : trace.ReflectedPair origin a b) (cd : trace.ReflectedPair origin c d)
    (opening : origin < centerlineEnd word) :
    (min a b < c ∧ c < max a b) ↔ (min a b < d ∧ d < max a b) := by
  cases ab with
  | of_position ha ha' =>
    cases cd with
    | of_position hc hc' => exact trace.scaled_reflections_nonalternating opening ha ha' hc hc'

theorem ReflectedPair.between_seams {trace : Trace capOK root child} {origin a b : Nat}
    (pair : trace.ReflectedPair origin a b) (opening : origin < centerlineEnd word) :
    (trace.refineCode 1 ≤ a ∧ a < trace.openingSeam) ∧
      (trace.refineCode 1 ≤ b ∧ b < trace.openingSeam) := by
  have inside {raw : Nat} (bound : raw < trace.refineCode (centerlineEnd word)) :
      trace.refineCode 1 ≤ trace.openRefinedCenterline origin raw ∧
        trace.openRefinedCenterline origin raw < trace.openingSeam := by
    have span := rotated_bounds (trace.refineCode_strictMono opening) bound
    have positive := trace.refinementScale_pos
    have seam : trace.openingSeam = trace.refineCode (centerlineEnd word) + trace.refinementScale :=
      Nat.mul_succ _ _
    unfold openRefinedCenterline
    rw [seam, show trace.refineCode 1 = trace.refinementScale by exact Nat.mul_one _]
    omega
  cases pair with
  | of_position positive bound => exact ⟨inside bound, inside (by omega)⟩

/-- Positioning a reflected contact just before its gap code leaves it
clear of all actual feet. -/
theorem reflect_offset_bounds (trace : Trace capOK root child) {code offset : Nat}
    (positive : 0 < code) (offsetPos : 0 < offset) (small : offset ≤ trace.visits.length) :
    trace.refineCode (code - 1) + trace.visits.length < trace.refineCode code - offset ∧
      trace.refineCode code - offset < trace.refineCode code := by
  have step : trace.refineCode (code - 1) + trace.refinementScale = trace.refineCode code := by
    unfold refineCode
    rw [← Nat.mul_succ, show (code - 1).succ = code by omega]
  unfold refinementScale at step
  omega

theorem ne_refinedFoot_before_code (trace : Trace capOK root child) {x code : Nat}
    (lo : trace.refineCode (code - 1) + trace.visits.length < x) (hi : x < trace.refineCode code)
    {s : Visit word exterior} (mem : s ∈ trace.visits) : x ≠ trace.refinedFoot s := by
  rcases lt_or_ge (coordinate word exterior s) code with lt | ge
  · have le := trace.refineCode_strictMono.monotone (show coordinate word exterior s ≤ code - 1 by omega)
    have offset : trace.footOrdinal s + 1 ≤ trace.visits.length := List.idxOf_lt_length_iff.mpr mem
    unfold refinedFoot
    omega
  · exact (hi.trans (trace.refineCode_lt_refinedFoot ge)).ne

theorem ne_refineCode_before_code (trace : Trace capOK root child) {x code : Nat}
    (lo : trace.refineCode (code - 1) + trace.visits.length < x) (hi : x < trace.refineCode code)
    (k : Nat) : x ≠ trace.refineCode k := by
  rcases lt_or_ge k code with lt | ge
  · have le := trace.refineCode_strictMono.monotone (show k ≤ code - 1 by omega)
    omega
  · exact (hi.trans_le (trace.refineCode_strictMono.monotone ge)).ne

end MapFolding.GluingCandidate.AcceptedBoundary.Trace

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}

/-- A finite upper or lower contact recorded by a cut foot. -/
structure FiniteContact (trace : Trace caps root child) (s : Visit word exterior)
    (g : Fin (word.length + 1)) (above : Bool) : Prop where
  mem : s ∈ trace.visits
  gap : let v := (Prepared.all word exterior).get s.1
    (if above then v.candidate.gluing.bottomGap else v.candidate.gluing.topGap) = some g
  foot : let v := (Prepared.all word exterior).get s.1
    coordinate word exterior s = if above then v.contacts.lower else v.contacts.upper

theorem FiniteContact.coordinate {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) :
    AcceptedBoundary.coordinate word exterior s = rotated (centerlineEnd word) origin (gapOnBoundary word g above) := by
  have ⟨top, bottom⟩ := ExteriorCandidate.openContacts_finite_coords
    ((Prepared.all word exterior).get s.1).contacts_eq opened
  cases above
  · exact c.foot.trans (top g c.gap)
  · exact c.foot.trans (bottom g c.gap)

/-- Each finite contact of a selected cut has one departure visit. -/
private theorem existsUnique_foot_for_contact (trace : Trace caps root child)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v)
    (above : Bool) :
    let c := (Prepared.all word exterior).get v
    let x := if above then c.contacts.lower else c.contacts.upper
    ∃! p : Fin 3, (v, p) ∈ trace.visits ∧ coordinate word exterior (v, p) = x := by
  let c := (Prepared.all word exterior).get v
  let x := if above then c.contacts.lower else c.contacts.upper
  have on : c.cut.OnCut x := (OpenCut.endpoints c.cut_eq).mpr (by cases above <;> simp [x])
  obtain ⟨p, eq⟩ : ∃ p : Fin 3, coordinate word exterior (v, p) = x := by
    rcases on with first | middle | last
    · exact ⟨0, first.symm⟩
    · exact ⟨1, middle.symm⟩
    · exact ⟨2, last.symm⟩
  refine ⟨p, ⟨(trace.covers _).mpr mem, eq⟩, ?_⟩
  intro q h
  exact (Trace.coordinate_port_strictMono (word := word) (exterior := exterior) v).injective (h.2.trans eq.symm)

theorem existsUnique_finiteContact (trace : Trace caps root child)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v)
    (above : Bool) {g : Fin (word.length + 1)}
    (gap : let c := (Prepared.all word exterior).get v
      (if above then c.candidate.gluing.bottomGap else c.candidate.gluing.topGap) = some g) :
    ∃! p : Fin 3, FiniteContact trace (v, p) g above := by
  obtain ⟨p, ⟨atTrace, foot⟩, unique⟩ := existsUnique_foot_for_contact trace mem above
  exact ⟨p, ⟨atTrace, gap, foot⟩, fun q c => unique q ⟨c.mem, c.foot⟩⟩

theorem gapOnBoundary_flip (g : Fin (word.length + 1)) (above : Bool) :
    gapOnBoundary word g (!above) = centerlineEnd word - gapOnBoundary word g above := by
  have bound := g.isLt
  cases above <;> cases dir : goingRight word g.val <;>
    simp [gapOnBoundary, onFace, dir, centerlineEnd] <;> omega

private theorem FiniteContact.offset_le {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) : trace.footOrdinal s + 1 ≤ trace.visits.length :=
  List.idxOf_lt_length_iff.mpr c.mem

private theorem FiniteContact.offset_small {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) : trace.footOrdinal s + 1 < trace.refinementScale := by
  have le := c.offset_le
  unfold Trace.refinementScale
  omega

/-- Undo the opening and retain the tie-breaking offset of a finite
contact foot. -/
def rawContact (trace : Trace caps root child) (s : Visit word exterior)
    (g : Fin (word.length + 1)) (above : Bool) : Nat :=
  trace.refineCode (gapOnBoundary word g above) + (trace.footOrdinal s + 1)

/-- The inserted copy of a finite contact on the opposite side of its run. -/
def reflectedContact (trace : Trace caps root child) (origin : Nat) (s : Visit word exterior)
    (g : Fin (word.length + 1)) (above : Bool) : Nat :=
  trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - rawContact trace s g above)

theorem FiniteContact.raw_bounds {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) :
    0 < rawContact trace s g above ∧ rawContact trace s g above < trace.refineCode (centerlineEnd word) := by
  have room := c.offset_small
  constructor
  · unfold rawContact
    omega
  · unfold rawContact
    calc
      _ < trace.refineCode (gapOnBoundary word g above + 1) := by
        unfold Trace.refineCode
        rw [Nat.mul_succ]
        omega
      _ ≤ trace.refineCode (centerlineEnd word) :=
        trace.refineCode_strictMono.monotone (gapOnBoundary_bounds word g above).1

theorem FiniteContact.open_raw {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) :
    trace.openRefinedCenterline origin (rawContact trace s g above) = trace.refinedFoot s := by
  rw [rawContact, trace.openRefinedCenterline_add origin _ c.offset_small, Trace.refinedFoot, c.coordinate opened]

private theorem FiniteContact.reflected_code {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) :
    reflectedContact trace origin s g above =
      trace.refineCode (rotated (centerlineEnd word) origin (gapOnBoundary word g (!above))) -
        (trace.footOrdinal s + 1) := by
  let code := gapOnBoundary word g (!above)
  have bounds := gapOnBoundary_bounds word g (!above)
  have positive : 0 < code := by
    have odd : code % 2 = 1 := bounds.2
    omega
  have offSlit : code ≠ origin := by
    intro eq
    have odd := bounds.2
    change code % 2 = 1 at odd
    rw [eq, (stationOnBoundary_bounds opened).2] at odd
    contradiction
  have reflect : trace.refineCode (centerlineEnd word) - rawContact trace s g above =
      trace.refineCode code - (trace.footOrdinal s + 1) := by
    unfold rawContact
    rw [Nat.sub_add_eq]
    have eq : trace.refineCode code = trace.refineCode (centerlineEnd word) -
        trace.refineCode (gapOnBoundary word g above) := by
      simp only [code, gapOnBoundary_flip, Trace.refineCode, Nat.mul_sub]
    rw [eq]
  rw [reflectedContact, reflect, trace.openRefinedCenterline_sub origin positive offSlit (by omega) c.offset_small]

/-- The opposite copy is in the same marker gap and uses the unused
part of the interval before its gap code. -/
theorem FiniteContact.reflected_in_gap {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) :
    let code := rotated (centerlineEnd word) origin (gapOnBoundary word g (!above))
    trace.refineCode (code - 1) + trace.visits.length < reflectedContact trace origin s g above ∧
      reflectedContact trace origin s g above < trace.refineCode code := by
  intro code
  have cPos : 0 < code := (rotated_bounds (stationOnBoundary_bounds opened).1
    (gapOnBoundary_bounds word g (!above)).1).1
  rw [c.reflected_code opened]
  exact trace.reflect_offset_bounds cPos (Nat.succ_pos _) c.offset_le

theorem FiniteContact.reflected_ne_refinedFoot {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin)
    {t : Visit word exterior} (mem : t ∈ trace.visits) :
    reflectedContact trace origin s g above ≠ trace.refinedFoot t := by
  obtain ⟨before, after⟩ := c.reflected_in_gap opened
  exact trace.ne_refinedFoot_before_code before after mem

theorem FiniteContact.reflected_ne_refineCode {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) (k : Nat) :
    reflectedContact trace origin s g above ≠ trace.refineCode k := by
  obtain ⟨before, after⟩ := c.reflected_in_gap opened
  exact trace.ne_refineCode_before_code before after k

/-- Reflected contacts of different visits are distinct. -/
theorem FiniteContact.reflected_injective {s t : Visit word exterior} {g h : Fin (word.length + 1)}
    {above below : Bool} (c : FiniteContact trace s g above) (d : FiniteContact trace t h below)
    (opened : stationOnBoundary word exterior = some origin)
    (eq : reflectedContact trace origin s g above = reflectedContact trace origin t h below) : s = t := by
  obtain ⟨posS, boundS⟩ := c.raw_bounds
  obtain ⟨posT, boundT⟩ := d.raw_bounds
  have reflect := trace.openRefinedCenterline_injective (stationOnBoundary_bounds opened).1
    (show trace.refineCode (centerlineEnd word) - rawContact trace s g above < _ by omega)
    (show trace.refineCode (centerlineEnd word) - rawContact trace t h below < _ by omega) eq
  have rawEq : rawContact trace s g above = rawContact trace t h below := by omega
  exact trace.refinedFoot_injective c.mem d.mem
    ((c.open_raw opened).symm.trans ((congrArg (trace.openRefinedCenterline origin) rawEq).trans (d.open_raw opened)))

theorem FiniteContact.reflected_pair {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
    (c : FiniteContact trace s g above) (opened : stationOnBoundary word exterior = some origin) :
    trace.ReflectedPair origin (trace.refinedFoot s) (reflectedContact trace origin s g above) := by
  rw [← c.open_raw opened, reflectedContact]
  exact .of_position c.raw_bounds.1 c.raw_bounds.2

/-- The two copies of a letter are included in the same reflection
pairing as the finite contacts. -/
theorem letter_reflected_pair (trace : Trace caps root child) (origin : Nat) (j : Fin word.length) :
    trace.ReflectedPair origin
      (trace.refineCode (rayFaceCoordinate word origin false j))
      (trace.refineCode (rayFaceCoordinate word origin true j)) := by
  let raw := 2 * (j.val + 1)
  let period := centerlineEnd word
  have atJ := j.isLt
  have positive : 0 < raw := by dsimp [raw]; omega
  have bound : raw < period := by dsimp [raw, period, centerlineEnd]; omega
  have pair : trace.ReflectedPair origin
      (trace.openRefinedCenterline origin (trace.refineCode raw))
      (trace.openRefinedCenterline origin (trace.refineCode period - trace.refineCode raw)) :=
    .of_position (trace.refineCode_strictMono positive) (trace.refineCode_strictMono bound)
  have sub : trace.refineCode period - trace.refineCode raw = trace.refineCode (period - raw) :=
    (Nat.mul_sub _ _ _).symm
  rw [sub, trace.openRefinedCenterline_refineCode, trace.openRefinedCenterline_refineCode] at pair
  cases dir : goingRight word j.val
  · simpa [rayFaceCoordinate, letterCode, onFace, dir, raw, period, centerlineEnd] using pair
  · simpa [rayFaceCoordinate, letterCode, onFace, dir, raw, period, centerlineEnd] using pair.symm

/-- The exterior part of the boundary follows the bottom arc in
increasing rank and the top arc in decreasing rank. -/
def exteriorContactCode (word : List Junction) (rank : Nat) (above : Bool) : Nat :=
  if above then centerlineEnd word + 1 + rank else endCoordinate word - rank

/-- An unbounded contact away from the opening. The opening has its
own two endpoint codes. -/
structure ExteriorContact (trace : Trace caps root child) (s : Visit word exterior) (above : Bool) : Prop where
  mem : s ∈ trace.visits
  away : ((Prepared.all word exterior).get s.1).candidate.station ≠ exterior
  unbounded : let v := (Prepared.all word exterior).get s.1
    (if above then v.candidate.gluing.bottomGap else v.candidate.gluing.topGap) = none
  foot : let v := (Prepared.all word exterior).get s.1
    coordinate word exterior s = if above then v.contacts.lower else v.contacts.upper

theorem existsUnique_exteriorContact (trace : Trace caps root child)
    {v : Fin (Prepared.all word exterior).length} (mem : (Tree.node root child).Contains v)
    (above : Bool) (away : ((Prepared.all word exterior).get v).candidate.station ≠ exterior)
    (unbounded : let c := (Prepared.all word exterior).get v
      (if above then c.candidate.gluing.bottomGap else c.candidate.gluing.topGap) = none) :
    ∃! p : Fin 3, ExteriorContact trace (v, p) above := by
  obtain ⟨p, ⟨atTrace, foot⟩, unique⟩ := existsUnique_foot_for_contact trace mem above
  exact ⟨p, ⟨atTrace, away, unbounded, foot⟩, fun q c => unique q ⟨c.mem, c.foot⟩⟩

theorem ExteriorContact.code_of_rank {s : Visit word exterior} {above : Bool}
    (c : ExteriorContact trace s above) (opened : stationOnBoundary word exterior = some origin)
    {rank : Nat} (recorded : ((Prepared.all word exterior).get s.1).candidate.rank? = some rank) :
    rank < word.length + 2 ∧ coordinate word exterior s = exteriorContactCode word rank above := by
  let v := (Prepared.all word exterior).get s.1
  obtain ⟨bound, upper, lower⟩ := ExteriorCandidate.openContacts_exterior_rank v.contacts_eq opened c.away rank recorded
  refine ⟨bound, ?_⟩
  cases above
  · exact c.foot.trans (upper c.unbounded)
  · exact c.foot.trans (lower c.unbounded)

theorem ExteriorContact.code {s : Visit word exterior} {above : Bool}
    (c : ExteriorContact trace s above) (opened : stationOnBoundary word exterior = some origin) :
    ∃ rank, 0 < rank ∧ rank < word.length + 2 ∧ coordinate word exterior s = exteriorContactCode word rank above := by
  let v := (Prepared.all word exterior).get s.1
  have missing : v.candidate.gluing.topGap = none ∨ v.candidate.gluing.bottomGap = none := by
    cases above
    · exact Or.inl c.unbounded
    · exact Or.inr c.unbounded
  obtain ⟨rank, recorded⟩ : ∃ rank, v.candidate.rank? = some rank := by
    rcases missing with top | bottom
    · simp [ExteriorCandidate.rank?, top]
    · simp [ExteriorCandidate.rank?, bottom]
      split <;> simp
  obtain ⟨bound, coord⟩ := c.code_of_rank opened recorded
  have positive : 0 < rank := by
    by_contra! notPos
    have zero : rank = 0 := by omega
    subst rank
    have ok := v.contacts_eq
    have station := ExteriorCandidate.openContacts_station_eq ok
    cases top : v.candidate.gluing.topGap <;> cases bottom : v.candidate.gluing.bottomGap <;>
      simp [ExteriorCandidate.rank?, top, bottom] at recorded
    all_goals simp [ExteriorCandidate.openContacts, opened, station, top, bottom, recorded] at ok
    all_goals exact c.away ok.1
  exact ⟨rank, positive, bound, coord⟩

theorem exteriorContactCode_bounds {rank : Nat} (positive : 0 < rank) (bound : rank < word.length + 2) (above : Bool) :
    centerlineEnd word + 1 < exteriorContactCode word rank above ∧
      exteriorContactCode word rank above ≤ endCoordinate word := by
  cases above <;> simp [exteriorContactCode, centerlineEnd, endCoordinate] <;> omega

theorem ExteriorContact.beyond_seam {s : Visit word exterior} {above : Bool}
    (c : ExteriorContact trace s above) (opened : stationOnBoundary word exterior = some origin) :
    trace.openingSeam < trace.refinedFoot s := by
  obtain ⟨rank, positive, bound, actual⟩ := c.code opened
  have farther := trace.refineCode_strictMono (exteriorContactCode_bounds positive bound above).1
  have after := trace.refineCode_lt_refinedFoot (s := s) (Nat.le_refl _)
  rw [actual] at after
  exact farther.trans after

/-- Every cut foot is an incident station, a contact, or an endpoint
of the slit at the opening. -/
theorem classify_cut_foot (trace : Trace caps root child) {s : Visit word exterior} (mem : s ∈ trace.visits) :
    let v := (Prepared.all word exterior).get s.1
    coordinate word exterior s = v.contacts.station ∨
      (∃ g above, FiniteContact trace s g above) ∨
      (∃ above, ExteriorContact trace s above) ∨
      (coordinate word exterior s = 0 ∨ coordinate word exterior s = endCoordinate word) := by
  let v := (Prepared.all word exterior).get s.1
  have on : v.cut.OnCut (coordinate word exterior s) := BoundaryCut.JoinedByWalls.start_onCut v.cut s.2
  have contacts (above : Bool)
      (foot : coordinate word exterior s = if above then v.contacts.lower else v.contacts.upper) :
      (∃ g above, FiniteContact trace s g above) ∨ (∃ above, ExteriorContact trace s above) ∨
        (coordinate word exterior s = 0 ∨ coordinate word exterior s = endCoordinate word) := by
    cases gap : (if above then v.candidate.gluing.bottomGap else v.candidate.gluing.topGap) with
    | some g => exact Or.inl ⟨g, above, mem, gap, foot⟩
    | none =>
      by_cases opening : v.candidate.station = exterior
      · have eq := ExteriorCandidate.openContacts_at_opening v.contacts_eq opening
        rw [eq] at foot
        cases above
        · exact Or.inr (Or.inr (Or.inr foot))
        · exact Or.inr (Or.inr (Or.inl foot))
      · exact Or.inr (Or.inl ⟨above, mem, opening, gap, foot⟩)
  rcases (OpenCut.endpoints v.cut_eq).mp on with station | upper | lower
  · exact Or.inl station
  · exact Or.inr (contacts false upper)
  · exact Or.inr (contacts true lower)

end MapFolding.GluingCandidate.AcceptedGap
