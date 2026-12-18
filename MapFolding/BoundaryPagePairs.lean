import MapFolding.BoundaryExterior

/-! The chord intervals on the outside page after compression. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

include valid in
private theorem compressed_opening_foot_lt_centerline :
    compressBoundaryCode trace (trace.refinedFoot (root, 0)) < trace.refineCode 1 := by
  apply (compressBoundaryCode_le trace _).trans_lt
  exact trace.refinedFoot_lt_refineCode ((trace.covers _).mpr .root) (by simp [root_coordinate caps valid])

/-- Every surviving outside chord is the image of a reflection pair
or the chord across the opening seam. -/
theorem compressed_outside_chord_cases {a b : Fin trace.boundarySize}
    (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
    (∃ x y, trace.ReflectedPair origin x y ∧
      compressBoundaryCode trace x = a.val ∧ compressBoundaryCode trace y = b.val) ∨
    (a.val = compressBoundaryCode trace (trace.refinedFoot (root, 0)) ∧ b.val = trace.openingSeam) := by
  obtain ⟨strict, u, v, connection, iu, iv⟩ := chord
  have atU : compressBoundaryCode trace u.val = a.val := congrArg Fin.val iu
  have atV : compressBoundaryCode trace v.val = b.val := congrArg Fin.val iv
  have cut : compressBoundaryCode trace trace.openingSeam = trace.openingSeam :=
    compressBoundaryCode_refineCode trace _
  have leftOfSeam := (compressed_opening_foot_lt_centerline (trace := trace) valid).trans_le
    (trace.refineCode_strictMono.monotone (show 1 ≤ centerlineEnd word + 1 by omega))
  have classify {x y : Nat} (link : OutsideConnection trace origin x y) :
      trace.ReflectedPair origin x y ∨ compressBoundaryCode trace x = compressBoundaryCode trace y ∨
        (compressBoundaryCode trace x = compressBoundaryCode trace (trace.refinedFoot (root, 0)) ∧
         compressBoundaryCode trace y = trace.openingSeam) := by
    cases link with
    | letter j => exact Or.inl (letter_reflected_pair trace origin j)
    | finite contact => exact Or.inl (contact.reflected_pair opened)
    | station atStation mem => exact Or.inr (Or.inl ((compressBoundaryCode_refineCode trace _).trans
        (compressBoundaryCode_stationFoot opened atStation mem).symm))
    | seam => exact Or.inr (Or.inr ⟨rfl, cut⟩)
  rcases connection.2 with forward | backward
  · rcases classify forward with pair | collapsed | ⟨first, last⟩
    · exact Or.inl ⟨_, _, pair, atU, atV⟩
    · exact (strict.ne (Fin.ext (atU.symm.trans (collapsed.trans atV)))).elim
    · exact Or.inr ⟨atU.symm.trans first, atV.symm.trans last⟩
  · rcases classify backward with pair | collapsed | ⟨last, first⟩
    · exact Or.inl ⟨_, _, pair.symm, atU, atV⟩
    · exact (strict.ne (Fin.ext (atU.symm.trans (collapsed.symm.trans atV)))).elim
    · have ba : b.val < a.val := by rw [← atU, ← atV, first, last]; exact leftOfSeam
      exact (lt_asymm strict ba).elim

/-- For slots along the centerline, the seam spans both slots.
Only the reflected chords need to be checked individually. -/
theorem outside_chords_agree_of_reflections {i j : Nat}
    (iStart : trace.refineCode 1 ≤ i) (iStop : i < trace.openingSeam)
    (jStart : trace.refineCode 1 ≤ j) (jStop : j < trace.openingSeam)
    (same : ∀ {x y}, trace.ReflectedPair origin x y →
      (compressBoundaryCode trace x ≤ i ∧ i < compressBoundaryCode trace y ↔
        compressBoundaryCode trace x ≤ j ∧ j < compressBoundaryCode trace y))
    {a b : Fin trace.boundarySize} (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
    (a.val ≤ i ∧ i < b.val) ↔ (a.val ≤ j ∧ j < b.val) := by
  rcases compressed_outside_chord_cases valid opened chord with ⟨x, y, pair, atA, atB⟩ | ⟨atA, atB⟩
  · simpa only [atA, atB] using same pair
  · rw [atA, atB]
    have lo := (compressed_opening_foot_lt_centerline (trace := trace) valid).le
    exact ⟨fun _ => ⟨lo.trans jStart, jStop⟩, fun _ => ⟨lo.trans iStart, iStop⟩⟩

private theorem reflection_image_unique {x y z : Nat} (opening : origin < centerlineEnd word)
    (first : trace.ReflectedPair origin x y) (second : trace.ReflectedPair origin x z) : y = z := by
  have raw {a b} (pair : trace.ReflectedPair origin a b) :
      ∃ t < trace.refineCode (centerlineEnd word), trace.openRefinedCenterline origin t = a ∧
        trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - t) = b := by
    cases pair with
    | of_position _ bound => exact ⟨_, bound, rfl, rfl⟩
  obtain ⟨u, uBound, atX, atY⟩ := raw first
  obtain ⟨v, vBound, atX', atZ⟩ := raw second
  have same := trace.openRefinedCenterline_injective opening uBound vBound (atX.trans atX'.symm)
  exact atY.symm.trans (same.symm ▸ atZ)

private theorem reflected_closed_interval {x y a b : Nat} (opening : origin < centerlineEnd word)
    (chord : trace.ReflectedPair origin x y) (pair : trace.ReflectedPair origin a b) :
    (min x y ≤ a ∧ a ≤ max x y) ↔ (min x y ≤ b ∧ b ≤ max x y) := by
  have forward {p q} (relation : trace.ReflectedPair origin p q)
      (inside : min x y ≤ p ∧ p ≤ max x y) : min x y ≤ q ∧ q ≤ max x y := by
    by_cases first : p = x
    · subst p
      rw [reflection_image_unique opening relation chord]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    by_cases last : p = y
    · subst p
      rw [reflection_image_unique opening relation chord.symm]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    have strict := (chord.nonalternating relation opening).mp (show min x y < p ∧ p < max x y by omega)
    exact ⟨strict.1.le, strict.2.le⟩
  exact ⟨forward pair, forward pair.symm⟩

private theorem compressed_slot_spanned_iff {i u x y : Nat}
    (start : compressBoundaryCode trace u ≤ i) (finish : i < compressBoundaryCode trace (u + 1)) :
    (compressBoundaryCode trace x ≤ i ∧ i < compressBoundaryCode trace y) ↔ (x ≤ u ∧ u < y) := by
  constructor
  · rintro ⟨lo, hi⟩
    constructor
    · by_contra! after
      exact (finish.trans_le ((compressBoundaryCode_mono trace) (Nat.succ_le_of_lt after))).not_ge lo
    · by_contra! before
      exact hi.not_ge (((compressBoundaryCode_mono trace) before).trans start)
  · rintro ⟨lo, hi⟩
    exact ⟨((compressBoundaryCode_mono trace) lo).trans start,
      finish.trans_le ((compressBoundaryCode_mono trace) (Nat.succ_le_of_lt hi))⟩

/-- Reflected unit intervals give the same outside chord intervals
after compression whenever each image contains the chosen slot. -/
theorem outside_chords_agree_of_reflected_slots {i j u v : Nat}
    (iStart : trace.refineCode 1 ≤ i) (iStop : i < trace.openingSeam)
    (jStart : trace.refineCode 1 ≤ j) (jStop : j < trace.openingSeam)
    (startI : compressBoundaryCode trace u ≤ i) (stopI : i < compressBoundaryCode trace (u + 1))
    (startJ : compressBoundaryCode trace v ≤ j) (stopJ : j < compressBoundaryCode trace (v + 1))
    (left : trace.ReflectedPair origin u (v + 1)) (right : trace.ReflectedPair origin (u + 1) v)
    {a b : Fin trace.boundarySize} (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
    (a.val ≤ i ∧ i < b.val) ↔ (a.val ≤ j ∧ j < b.val) := by
  apply outside_chords_agree_of_reflections valid opened iStart iStop jStart jStop _ chord
  intro x y pair
  rw [compressed_slot_spanned_iff startI stopI, compressed_slot_spanned_iff startJ stopJ]
  by_cases order : x ≤ y
  · have opening := (stationOnBoundary_bounds opened).1
    have h₁ := reflected_closed_interval opening pair left
    have h₂ := reflected_closed_interval opening pair right
    rw [min_eq_left order, max_eq_right order] at h₁ h₂
    constructor
    · intro span
      have vEnd := h₁.mp ⟨span.1, by omega⟩
      have vStart := h₂.mp ⟨by omega, by omega⟩
      omega
    · intro span
      have uStart := h₁.mpr ⟨by omega, by omega⟩
      have uEnd := h₂.mpr ⟨span.1, by omega⟩
      omega
  · omega

/-- If the images of two reflected unit intervals contain centerline
slots, the outside darts of those slots are cofacial. -/
theorem outside_regularDarts_same_face_of_reflected_slots {i j : Fin (trace.boundarySize - 1)} {u v : Nat}
    (iStart : trace.refineCode 1 ≤ i.val) (iStop : i.val < trace.openingSeam)
    (jStart : trace.refineCode 1 ≤ j.val) (jStop : j.val < trace.openingSeam)
    (startI : compressBoundaryCode trace u ≤ i.val) (stopI : i.val < compressBoundaryCode trace (u + 1))
    (startJ : compressBoundaryCode trace v ≤ j.val) (stopJ : j.val < compressBoundaryCode trace (v + 1))
    (left : trace.ReflectedPair origin u (v + 1)) (right : trace.ReflectedPair origin (u + 1) v) :
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    (perimeterRotation valid opened).faceNext.SameCycle
      (pages.regularDart i false) (pages.regularDart j false) := by
  apply perimeter_regularDarts_same_face_of_chords (trace := trace) valid opened
  exact outside_chords_agree_of_reflected_slots valid opened iStart iStop jStart jStop
    startI stopI startJ stopJ left right

include opened in
private theorem gap_reflected_before (g : Fin (word.length + 1)) (above : Bool)
    {offset : Nat} (small : offset < trace.refinementScale) :
    trace.ReflectedPair origin (trace.refineCode (openedGapCode word origin g above) - offset)
      (trace.refineCode (openedGapCode word origin g (!above)) + offset) := by
  let raw := gapOnBoundary word g above
  have rawBound := (gapOnBoundary_bounds word g above).1
  have rawOdd := (gapOnBoundary_bounds word g above).2
  have originEven := (stationOnBoundary_bounds opened).2
  have rawPos : 0 < raw := by change raw % 2 = 1 at rawOdd; omega
  have away : raw ≠ origin := by change raw % 2 = 1 at rawOdd; omega
  have lo : trace.refinementScale ≤ trace.refineCode raw :=
    (Nat.mul_one _).symm.trans_le (trace.refineCode_strictMono.monotone rawPos)
  have hi : trace.refineCode raw < trace.refineCode (centerlineEnd word) :=
    trace.refineCode_strictMono rawBound
  have pair : trace.ReflectedPair origin
      (trace.openRefinedCenterline origin (trace.refineCode raw - offset))
      (trace.openRefinedCenterline origin (trace.refineCode (centerlineEnd word) - (trace.refineCode raw - offset))) :=
    .of_position (by omega) (by omega)
  have opposite : trace.refineCode (centerlineEnd word) - (trace.refineCode raw - offset) =
      trace.refineCode (gapOnBoundary word g (!above)) + offset := by
    rw [gapOnBoundary_flip]
    simp only [Trace.refineCode, Nat.mul_sub]
    change trace.refinementScale * centerlineEnd word - (trace.refinementScale * raw - offset) =
      trace.refinementScale * centerlineEnd word - trace.refinementScale * raw + offset
    change trace.refinementScale ≤ trace.refinementScale * raw at lo
    change trace.refinementScale * raw < trace.refinementScale * centerlineEnd word at hi
    omega
  rw [opposite, trace.openRefinedCenterline_add origin _ small] at pair
  by_cases zero : offset = 0
  · simpa only [zero, Nat.sub_zero, trace.openRefinedCenterline_refineCode, raw, openedGapCode] using pair
  · rw [trace.openRefinedCenterline_sub origin rawPos away (Nat.pos_of_ne_zero zero) small] at pair
    exact pair

include opened in
/-- In the interiors of the paired copies of a gap, reflection reverses
offsets measured from the starts of those copies. -/
theorem gap_reflected_position (g : Fin (word.length + 1)) (above : Bool)
    {offset : Nat} (positive : 0 < offset) (small : offset < 2 * trace.refinementScale) :
    trace.ReflectedPair origin
      (trace.refineCode (openedGapCode word origin g above - 1) + offset)
      (trace.refineCode (openedGapCode word origin g (!above) - 1) + (2 * trace.refinementScale - offset)) := by
  let size := trace.refinementScale
  let k := openedGapCode word origin g above
  let l := openedGapCode word origin g (!above)
  have step {c : Nat} (pos : 0 < c) : trace.refineCode (c - 1) + size = trace.refineCode c := by
    change size * (c - 1) + size = size * c
    rw [← Nat.mul_succ, show (c - 1).succ = c by omega]
  have left := step (show 0 < k from (openedGapCode_bounds opened g above).1.trans' Nat.zero_lt_one)
  have right := step (show 0 < l from (openedGapCode_bounds opened g (!above)).1.trans' Nat.zero_lt_one)
  change trace.ReflectedPair origin (trace.refineCode (k - 1) + offset)
    (trace.refineCode (l - 1) + (2 * size - offset))
  by_cases before : offset ≤ size
  · have pair := gap_reflected_before (trace := trace) opened g above
      (offset := size - offset) (by change size - offset < size; omega)
    change trace.ReflectedPair origin (trace.refineCode k - (size - offset))
      (trace.refineCode l + (size - offset)) at pair
    rwa [show trace.refineCode k - (size - offset) = trace.refineCode (k - 1) + offset by omega,
      show trace.refineCode l + (size - offset) = trace.refineCode (l - 1) + (2 * size - offset) by omega] at pair
  · have pair := (gap_reflected_before (trace := trace) opened g (!above)
      (offset := offset - size) (by change offset - size < size; omega)).symm
    simp only [Bool.not_not] at pair
    change trace.ReflectedPair origin (trace.refineCode k + (offset - size))
      (trace.refineCode l - (offset - size)) at pair
    rwa [show trace.refineCode k + (offset - size) = trace.refineCode (k - 1) + offset by omega,
      show trace.refineCode l - (offset - size) = trace.refineCode (l - 1) + (2 * size - offset) by omega] at pair

private theorem compressed_outside_endpoints_avoid_tail {code : Nat} (even : code % 2 = 0)
    {a b : Fin trace.boundarySize} (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
    let tail := Set.Ioo (trace.refineCode code + trace.visits.length) (trace.refineCode (code + 1))
    a.val ∉ tail ∧ b.val ∉ tail := by
  let tail := Set.Ioo (trace.refineCode code + trace.visits.length) (trace.refineCode (code + 1))
  have before {x : Nat} (bound : x ≤ trace.refineCode code + trace.visits.length) :
      compressBoundaryCode trace x ∉ tail := fun hit => hit.1.not_ge ((compressBoundaryCode_le trace x).trans bound)
  have after {x : Nat} (bound : trace.refineCode (code + 1) ≤ x) :
      compressBoundaryCode trace x ∉ tail := by
    have order := compressBoundaryCode_mono trace bound
    rw [compressBoundaryCode_refineCode] at order
    exact fun hit => hit.2.not_ge order
  have base (k : Nat) : compressBoundaryCode trace (trace.refineCode k) ∉ tail := by
    rcases le_or_gt k code with early | late
    · exact before ((trace.refineCode_strictMono.monotone early).trans (Nat.le_add_right _ _))
    · exact after (trace.refineCode_strictMono.monotone late)
  have foot {s : Visit word exterior} (mem : s ∈ trace.visits) :
      compressBoundaryCode trace (trace.refinedFoot s) ∉ tail := by
    rcases le_or_gt (coordinate word exterior s) code with early | late
    · apply before
      exact Nat.add_le_add (trace.refineCode_strictMono.monotone early) (List.idxOf_lt_length_iff.mpr mem)
    · exact after (trace.refineCode_lt_refinedFoot late).le
  have reflected {s : Visit word exterior} {g : Fin (word.length + 1)} {above : Bool}
      (contact : FiniteContact trace s g above) : compressBoundaryCode trace (reflectedContact trace origin s g above)
        ∉ tail := by
    let k := openedGapCode word origin g (!above)
    have parity : k % 2 = 0 := openedGapCode_even opened g (!above)
    obtain ⟨low, high⟩ := contact.reflected_in_gap opened
    change trace.refineCode (k - 1) + trace.visits.length < _ at low
    change _ < trace.refineCode k at high
    rcases le_or_gt k code with early | late
    · exact before ((high.le.trans (trace.refineCode_strictMono.monotone early)).trans (Nat.le_add_right _ _))
    · have codeLt : code + 1 ≤ k - 1 := by omega
      exact after ((trace.refineCode_strictMono.monotone codeLt).trans ((Nat.le_add_right _ _).trans low.le))
  have endpoints {x y : Nat} (link : OutsideConnection trace origin x y) :
      compressBoundaryCode trace x ∉ tail ∧ compressBoundaryCode trace y ∉ tail := by
    cases link with
    | letter j => exact ⟨base _, base _⟩
    | finite contact => exact ⟨foot contact.mem, reflected contact⟩
    | station _ mem => exact ⟨base _, foot mem⟩
    | seam => exact ⟨foot ((trace.covers _).mpr .root), base _⟩
  obtain ⟨_, u, v, connection, iu, iv⟩ := chord
  have atU : compressBoundaryCode trace u.val = a.val := congrArg Fin.val iu
  have atV : compressBoundaryCode trace v.val = b.val := congrArg Fin.val iv
  rw [← atU, ← atV]
  exact connection.2.elim endpoints (fun back => (endpoints back).symm)

/-- Sliding a slot within the last part of an even code block does not
change the outside chords that span it. -/
theorem outside_chords_agree_in_even_tail {code i j : Nat} (even : code % 2 = 0)
    (iStart : trace.refineCode code + trace.visits.length ≤ i) (iStop : i < trace.refineCode (code + 1))
    (jStart : trace.refineCode code + trace.visits.length ≤ j) (jStop : j < trace.refineCode (code + 1))
    {a b : Fin trace.boundarySize} (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
    (a.val ≤ i ∧ i < b.val) ↔ (a.val ≤ j ∧ j < b.val) := by
  obtain ⟨lo, hi⟩ := compressed_outside_endpoints_avoid_tail valid opened even chord
  change ¬ (_ < a.val ∧ a.val < _) at lo
  change ¬ (_ < b.val ∧ b.val < _) at hi
  omega

private theorem refineCode_gap_before {code : Nat} (positive : 0 < code) :
    trace.refineCode (code - 1) + trace.refinementScale = trace.refineCode code := by
  change trace.refinementScale * (code - 1) + trace.refinementScale = trace.refinementScale * code
  rw [← Nat.mul_succ, show (code - 1).succ = code by omega]

private theorem compress_left_gap_lt {code q : Nat} (positive : 0 < code)
    (codeBound : code ≤ centerlineEnd word) (even : code % 2 = 0) (small : q < trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode (code - 1) + q) =
      trace.refineCode (code - 1) + (q - trace.visits.length) := by
  rw [compressBoundaryCode_centerline_offset trace (show code - 1 ≤ centerlineEnd word by omega) small,
    ite_eq_left (show (code - 1) % 2 = 1 by omega)]

private theorem compress_right_gap {code q : Nat} (codeBound : code ≤ centerlineEnd word)
    (even : code % 2 = 0) (small : q ≤ trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode code + q) = trace.refineCode code + q := by
  rcases lt_or_eq_of_le small with lt | eq
  · rw [compressBoundaryCode_centerline_offset trace codeBound lt, even]
    simp
  · have step : trace.refineCode code + trace.refinementScale = trace.refineCode (code + 1) :=
      (Nat.mul_succ _ _).symm
    rw [eq, step]
    exact compressBoundaryCode_refineCode trace _

private theorem compress_left_gap_step {code q : Nat} (positive : 0 < code)
    (codeBound : code ≤ centerlineEnd word) (even : code % 2 = 0) (small : q < trace.refinementScale) :
    let lo := trace.refineCode (code - 1)
    compressBoundaryCode trace (lo + (q + 1)) =
      if q + 1 < trace.refinementScale then lo + (q + 1 - trace.visits.length) else trace.refineCode code := by
  intro lo
  by_cases below : q + 1 < trace.refinementScale
  · rw [ite_eq_left below]
    exact compress_left_gap_lt positive codeBound even below
  · have endOfBlock : q + 1 = trace.refinementScale := by omega
    rw [ite_eq_right below, endOfBlock]
    change compressBoundaryCode trace (trace.refineCode (code - 1) + trace.refinementScale) = _
    rw [refineCode_gap_before positive]
    exact compressBoundaryCode_refineCode trace _

private theorem compress_gap_right_offset {code q : Nat} (positive : 0 < code)
    (codeBound : code ≤ centerlineEnd word) (even : code % 2 = 0)
    (lower : trace.refinementScale ≤ q) (upper : q ≤ 2 * trace.refinementScale) :
    compressBoundaryCode trace (trace.refineCode (code - 1) + q) = trace.refineCode (code - 1) + q := by
  have step := refineCode_gap_before (trace := trace) positive
  have offset : trace.refineCode (code - 1) + q =
      trace.refineCode code + (q - trace.refinementScale) := by omega
  rw [offset, compress_right_gap codeBound even (by omega)]

/-- Each slot on the doubled centerline has a slot in the opposite copy
of its gap with the same outside chord intervals. A slot whose reflection
would collapse can slide within the chord-free tail of its code block. -/
theorem outside_chord_partner_in_opposite_gap (g : Fin (word.length + 1)) (above : Bool)
    {i : Nat} (lo : trace.refineCode (openedGapCode word origin g above - 1) ≤ i)
    (hi : i < trace.refineCode (openedGapCode word origin g above + 1)) :
    ∃ j, trace.refineCode (openedGapCode word origin g (!above) - 1) ≤ j ∧
      j < trace.refineCode (openedGapCode word origin g (!above) + 1) ∧
      ∀ {a b : Fin trace.boundarySize}, (compressedBoundaryArrangement valid opened).outside.chord a b →
        (a.val ≤ i ∧ i < b.val ↔ a.val ≤ j ∧ j < b.val) := by
  let size := trace.refinementScale
  let pad := trace.visits.length
  let k := openedGapCode word origin g above
  let l := openedGapCode word origin g (!above)
  let start := trace.refineCode (k - 1)
  let other := trace.refineCode (l - 1)
  have scale : size = 2 * (pad + 1) := rfl
  have padPos : 0 < pad := List.length_pos_of_mem ((trace.covers (root, 0)).mpr .root)
  have kRange : 1 < k ∧ k ≤ centerlineEnd word := openedGapCode_bounds opened g above
  have lRange : 1 < l ∧ l ≤ centerlineEnd word := openedGapCode_bounds opened g (!above)
  have kPos : 0 < k := by omega
  have lPos : 0 < l := by omega
  have kEven : k % 2 = 0 := openedGapCode_even opened g above
  have lEven : l % 2 = 0 := openedGapCode_even opened g (!above)
  have kMiddle : start + size = trace.refineCode k := refineCode_gap_before kPos
  have lMiddle : other + size = trace.refineCode l := refineCode_gap_before lPos
  have kEnd : trace.refineCode (k + 1) = start + 2 * size := by
    rw [Trace.refineCode, Nat.mul_succ, ← Trace.refineCode, ← kMiddle]
    change start + size + size = _
    omega
  have lEnd : trace.refineCode (l + 1) = other + 2 * size := by
    rw [Trace.refineCode, Nat.mul_succ, ← Trace.refineCode, ← lMiddle]
    change other + size + size = _
    omega
  have kStart : trace.refineCode 1 ≤ start := trace.refineCode_strictMono.monotone (by omega)
  have lStart : trace.refineCode 1 ≤ other := trace.refineCode_strictMono.monotone (by omega)
  have kSeam : trace.refineCode (k + 1) ≤ trace.openingSeam :=
    trace.refineCode_strictMono.monotone (Nat.succ_le_succ kRange.2)
  have lSeam : trace.refineCode (l + 1) ≤ trace.openingSeam :=
    trace.refineCode_strictMono.monotone (Nat.succ_le_succ lRange.2)
  change start ≤ i at lo
  change i < trace.refineCode (k + 1) at hi
  rw [kEnd] at hi
  have assemble {p j q t : Nat} (qPos : 0 < q) (qSmall : q + 1 < 2 * size)
      (reflected : q + t + 1 = 2 * size)
      (pLo : start ≤ p) (pHi : p < start + 2 * size)
      (jLo : other ≤ j) (jHi : j < other + 2 * size)
      (pStart : compressBoundaryCode trace (start + q) ≤ p)
      (pStop : p < compressBoundaryCode trace (start + (q + 1)))
      (jStart : compressBoundaryCode trace (other + t) ≤ j)
      (jStop : j < compressBoundaryCode trace (other + (t + 1)))
      (slide : ∀ {a b : Fin trace.boundarySize}, (compressedBoundaryArrangement valid opened).outside.chord a b →
        (a.val ≤ i ∧ i < b.val ↔ a.val ≤ p ∧ p < b.val)) :
      ∃ j, other ≤ j ∧ j < other + 2 * size ∧
        ∀ {a b : Fin trace.boundarySize}, (compressedBoundaryArrangement valid opened).outside.chord a b →
          (a.val ≤ i ∧ i < b.val ↔ a.val ≤ j ∧ j < b.val) := by
    have left := gap_reflected_position (trace := trace) opened g above qPos
      (show q < 2 * trace.refinementScale by change q < 2 * size; omega)
    have right := gap_reflected_position (trace := trace) opened g above (Nat.succ_pos q) qSmall
    change trace.ReflectedPair origin (start + q) (other + (2 * size - q)) at left
    change trace.ReflectedPair origin (start + (q + 1)) (other + (2 * size - (q + 1))) at right
    rw [show 2 * size - q = t + 1 by omega, ← Nat.add_assoc] at left
    rw [show 2 * size - (q + 1) = t by omega] at right
    rw [← Nat.add_assoc] at pStop jStop
    refine ⟨j, jLo, jHi, fun chord => (slide chord).trans ?_⟩
    exact outside_chords_agree_of_reflected_slots valid opened (kStart.trans pLo)
      ((kEnd ▸ pHi).trans_le kSeam) (lStart.trans jLo) ((lEnd ▸ jHi).trans_le lSeam)
      pStart pStop jStart jStop left right chord
  change ∃ j, other ≤ j ∧ j < trace.refineCode (l + 1) ∧ _
  rw [lEnd]
  by_cases first : i < start + size
  · let q := min (i - start + pad) (size - 1)
    let t := 2 * size - (q + 1)
    have qPad : pad ≤ q := by dsimp [q]; omega
    have qSmall : q < size := by dsimp [q]; omega
    have tBounds : size ≤ t ∧ t + 1 ≤ 2 * size := by dsimp [t]; omega
    have picture : q + t + 1 = 2 * size := by dsimp [t]; omega
    have iStart : compressBoundaryCode trace (start + q) ≤ i := by
      rw [compress_left_gap_lt kPos kRange.2 kEven qSmall]
      change start + (q - pad) ≤ i
      dsimp [q]
      omega
    have iStop : i < compressBoundaryCode trace (start + (q + 1)) := by
      rw [compress_left_gap_step kPos kRange.2 kEven qSmall]
      split
      · change i < start + (q + 1 - pad)
        dsimp [q] at *
        omega
      · rwa [← kMiddle]
    have jStart : compressBoundaryCode trace (other + t) ≤ other + t :=
      (compress_gap_right_offset lPos lRange.2 lEven tBounds.1 (by omega)).le
    have jStop : other + t < compressBoundaryCode trace (other + (t + 1)) := by
      rw [compress_gap_right_offset lPos lRange.2 lEven (by omega) tBounds.2]
      omega
    exact assemble (p := i) (j := other + t) (by omega) (by omega) picture lo hi
      (by omega) (by omega) iStart iStop jStart jStop (fun _ => Iff.rfl)
  · let q := min (i - start) (2 * size - (pad + 1))
    let t := 2 * size - (q + 1)
    let p := start + q
    let j := other + (t - pad)
    have qLo : size ≤ q := by dsimp [q]; omega
    have qHi : q + 1 < 2 * size := by dsimp [q]; omega
    have tPad : pad ≤ t := by dsimp [t, q]; omega
    have tSmall : t < size := by dsimp [t]; omega
    have picture : q + t + 1 = 2 * size := by dsimp [t]; omega
    have pStart : compressBoundaryCode trace (start + q) ≤ p :=
      (compress_gap_right_offset kPos kRange.2 kEven qLo (by omega)).le
    have pStop : p < compressBoundaryCode trace (start + (q + 1)) := by
      rw [compress_gap_right_offset kPos kRange.2 kEven (by omega) (by omega)]
      dsimp [p]
      omega
    have jStart : compressBoundaryCode trace (other + t) ≤ j :=
      (compress_left_gap_lt lPos lRange.2 lEven tSmall).le
    have jStop : j < compressBoundaryCode trace (other + (t + 1)) := by
      rw [compress_left_gap_step lPos lRange.2 lEven tSmall]
      split
      · dsimp [j]
        omega
      · rw [← lMiddle]
        dsimp [j]
        omega
    have slide {a b : Fin trace.boundarySize} (chord : (compressedBoundaryArrangement valid opened).outside.chord a b) :
        (a.val ≤ i ∧ i < b.val ↔ a.val ≤ p ∧ p < b.val) := by
      by_cases equal : i = p
      · rw [equal]
      · have after : trace.refineCode k + pad ≤ p := by
          rw [← kMiddle]
          dsimp [p, q] at *
          omega
        have order : p ≤ i := by dsimp [p, q]; omega
        exact outside_chords_agree_in_even_tail valid opened kEven (after.trans order)
          (kEnd ▸ hi) after (kEnd ▸ (order.trans_lt hi)) chord
    exact assemble (p := p) (j := j) (by omega) qHi picture (by dsimp [p]; omega)
      (by dsimp [p]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega) pStart pStop jStart jStop slide

/-- Every oriented slot on the outside page has an oppositely oriented
partner on that page, spanned by the same chords. -/
theorem outside_regular_slot_has_partner (ends : ExteriorEnds trace) (i : Fin (trace.boundarySize - 1))
    (strict : ¬ PerimeterNeutralDart valid opened
      ((compressedBoundaryArrangement valid opened).regularDart i false)) :
    ∃ j, PerimeterChordPartner valid opened i j false := by
  classical
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  let a := perimeterDartIndex valid opened (pages.regularDart i false)
  let b := perimeterDartIndex valid opened (pages.regularDart i true)
  have atA : a.val = i.val := regular_perimeterDart_index valid opened i false
  have atB : b.val = i.val + 1 := regular_perimeterDart_index valid opened i true
  have adjacent : a.val + 1 = b.val := by rw [atA, atB]
  have oriented : PerimeterEastDart valid opened (pages.regularDart i false) ∨
      PerimeterEastDart valid opened (pages.regularDart i true) := by
    by_contra! neither
    exact strict neither
  by_cases before : i.val < trace.openingSeam
  · have ordered : PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a :=
      oriented.imp (fun east => east.2) (fun east => east.2)
    have gapBounds {above : Bool} (span : PerimeterInterval trace origin above a.val b.val) :
        ∃ g : Fin (word.length + 1),
          trace.refineCode (openedGapCode word origin g above - 1) ≤ i.val ∧
          i.val < trace.refineCode (openedGapCode word origin g above + 1) := by
      cases span with
      | gap g lo hi =>
          rw [atA] at lo
          rw [atB] at hi
          exact ⟨g, lo, by omega⟩
      | exterior left _ lo _ =>
          exact (before.not_ge (atA ▸ (left.bounds valid opened).1.trans lo)).elim
    have left : ∃ (above : Bool) (g : Fin (word.length + 1)),
        trace.refineCode (openedGapCode word origin g above - 1) ≤ i.val ∧
        i.val < trace.refineCode (openedGapCode word origin g above + 1) := by
      rcases ordered with (⟨_, east⟩ | ⟨reverse, _⟩) | (⟨reverse, _⟩ | ⟨_, west⟩)
      · exact ⟨true, gapBounds east⟩
      · omega
      · omega
      · exact ⟨false, gapBounds west⟩
    obtain ⟨above, g, lo, hi⟩ := left
    obtain ⟨j, jLo, jHi, same⟩ := outside_chord_partner_in_opposite_gap valid opened g above lo hi
    have beforeEnd : j < trace.openingSeam := jHi.trans_le
      (trace.refineCode_strictMono.monotone (Nat.succ_le_succ (openedGapCode_bounds opened g (!above)).2))
    have within : trace.openingSeam < trace.boundarySize := trace.refineCode_lt_boundarySize
      (by unfold centerlineEnd endCoordinate; omega)
    let index : Fin (trace.boundarySize - 1) := ⟨j, by omega⟩
    have eastI := regular_perimeterDart_east_of_interval valid opened i above
      (PerimeterInterval.gap g lo (show i.val + 1 ≤ _ by omega))
    have eastJ := regular_perimeterDart_east_of_interval valid opened index (!above)
      (PerimeterInterval.gap g jLo (show j + 1 ≤ _ by omega))
    refine ⟨index, ?_, @same⟩
    cases above
    · exact Or.inr ⟨eastI, eastJ⟩
    · exact Or.inl ⟨eastI, eastJ⟩
  · have iAfter : trace.openingSeam ≤ i.val := le_of_not_gt before
    have noChords (j : Fin (trace.boundarySize - 1)) (jAfter : trace.openingSeam ≤ j.val)
        {x y} (chord : pages.outside.chord x y) :
        (x.val ≤ i.val ∧ i.val < y.val) ↔ (x.val ≤ j.val ∧ j.val < y.val) := by
      have limit := outside_chord_le_openingSeam valid opened chord
      exact ⟨fun hi => (hi.2.not_ge (limit.trans iAfter)).elim,
        fun hi => (hi.2.not_ge (limit.trans jAfter)).elim⟩
    rcases oriented with east | west
    · obtain ⟨j, start, westJ⟩ := ends.upper_arc_start valid opened
      have after : trace.openingSeam ≤ j.val := start.symm ▸ (ends.upper_contact.beyond_seam opened).le
      exact ⟨j, Or.inl ⟨east, westJ⟩, noChords j after⟩
    · have range := ends.lower_contact.beyond_seam opened
      have upper := trace.refinedFoot_lt_boundarySize valid ends.lower_contact.mem
      let j : Fin (trace.boundarySize - 1) := ⟨trace.openingSeam, by omega⟩
      have eastJ := ends.lower_arc_regular_east valid opened j le_rfl
        (show trace.openingSeam + 1 ≤ trace.refinedFoot ends.lower by omega)
      exact ⟨j, Or.inr ⟨west, eastJ⟩, noChords j le_rfl⟩

end MapFolding.GluingCandidate.AcceptedGap
