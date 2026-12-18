import MapFolding.BoundaryCompression

/-! Subdivide the two-page boundary into individual perimeter edges.
The wall intervals assign a single direction to each strict edge. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable {valid : ValidTree (searchOracles word exterior caps) (.node root child)}

theorem OnGapBoundary.bounds {g : Fin (word.length + 1)} {above : Bool} {x : Nat}
    (point : OnGapBoundary trace origin g above x)
    (opened : stationOnBoundary word exterior = some origin) :
    (gapBoundaryStart trace opened g above).val ≤ x ∧ x ≤ (gapBoundaryStop trace opened g above).val := by
  have endpoints : gapBoundaryStart trace opened g above ≤ gapBoundaryStop trace opened g above :=
    trace.refineCode_strictMono.monotone (by omega)
  cases point with
  | start => exact ⟨le_rfl, endpoints⟩
  | stop => exact ⟨endpoints, le_rfl⟩
  | @contact s c =>
    have code : coordinate word exterior s = openedGapCode word origin g above := c.coordinate opened
    exact ⟨(trace.refineCode_lt_refinedFoot (by rw [code]; exact Nat.sub_le _ _)).le,
      (trace.refinedFoot_lt_refineCode c.mem (by rw [code]; exact Nat.lt_succ_self _)).le⟩

theorem OnExteriorBoundary.bounds {above : Bool} {x : Nat} (point : OnExteriorBoundary trace above x)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    trace.openingSeam ≤ x ∧
      (if above then x < trace.refineCode (exteriorMiddle word + 1)
        else trace.refineCode (exteriorMiddle word + 1) ≤ x) := by
  cases point with
  | contact c =>
    refine ⟨(c.beyond_seam opened).le, ?_⟩
    obtain ⟨rank, _, bound, code⟩ := c.code opened
    cases above
    · apply (trace.refineCode_lt_refinedFoot _).le
      simp only [code, exteriorContactCode, exteriorMiddle, endCoordinate, centerlineEnd, Bool.false_eq_true,
        ↓reduceIte]
      omega
    · apply trace.refinedFoot_lt_refineCode c.mem
      simp only [code, exteriorContactCode, exteriorMiddle, ↓reduceIte]
      omega
  | opening =>
    cases above
    · have later : trace.refineCode (exteriorMiddle word + 1) ≤ trace.refinedFoot (root, 2) := by
        apply (trace.refineCode_lt_refinedFoot _).le
        have coord : coordinate word exterior (root, 2) = endCoordinate word := by
          simpa using root_coordinate caps valid (2 : Fin 3)
        rw [coord]
        unfold exteriorMiddle endCoordinate centerlineEnd
        omega
      exact ⟨(trace.refineCode_strictMono.monotone (by unfold exteriorMiddle; omega)).trans later, later⟩
    · exact ⟨le_rfl, trace.refineCode_strictMono (by unfold exteriorMiddle; omega)⟩

/-- A subinterval of one oriented wall, written in increasing order
of boundary positions. The Boolean specifies its direction of travel. -/
inductive PerimeterInterval (trace : Trace caps root child) (origin : Nat) (above : Bool)
    (a b : Nat) : Prop where
  | gap (g : Fin (word.length + 1)) :
      trace.refineCode (openedGapCode word origin g above - 1) ≤ a →
      b ≤ trace.refineCode (openedGapCode word origin g above + 1) →
      PerimeterInterval trace origin above a b
  | exterior {s t : Nat} :
      OnExteriorBoundary trace above s → OnExteriorBoundary trace above t → s ≤ a → b ≤ t →
      PerimeterInterval trace origin above a b

theorem PerimeterInterval.subinterval {above : Bool} {a b c d : Nat}
    (span : PerimeterInterval trace origin above a b) (left : a ≤ c) (right : d ≤ b) :
    PerimeterInterval trace origin above c d := by
  cases span with
  | gap g lo hi => exact .gap g (lo.trans left) (right.trans hi)
  | exterior hx hy lo hi => exact .exterior hx hy (lo.trans left) (right.trans hi)

private theorem gap_stop_le_seam (opened : stationOnBoundary word exterior = some origin)
    (g : Fin (word.length + 1)) (above : Bool) :
    trace.refineCode (openedGapCode word origin g above + 1) ≤ trace.openingSeam :=
  trace.refineCode_strictMono.monotone (Nat.succ_le_succ (openedGapCode_bounds opened g above).2)

theorem PerimeterInterval.direction_unique
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {a b : Nat} (lt : a < b) (increasing : PerimeterInterval trace origin true a b)
    (decreasing : PerimeterInterval trace origin false a b) : False := by
  cases increasing with
  | gap g gStart gStop =>
    cases decreasing with
    | gap h hStart hStop =>
      have different : openedGapCode word origin g true ≠ openedGapCode word origin h false :=
      fun eq => opposite_gap_codes_ne g h true
        (rotated_injective (stationOnBoundary_bounds opened).1 (gapOnBoundary_bounds word g true).1
          (gapOnBoundary_bounds word h false).1 eq)
      have evenG := openedGapCode_even opened g true
      have evenH := openedGapCode_even opened h false
      rcases lt_or_gt_of_ne different with gh | hg
      · have code : openedGapCode word origin g true + 1 ≤ openedGapCode word origin h false - 1 := by omega
        exact lt.not_ge (gStop.trans ((trace.refineCode_strictMono.monotone code).trans hStart))
      · have code : openedGapCode word origin h false + 1 ≤ openedGapCode word origin g true - 1 := by omega
        exact lt.not_ge (hStop.trans ((trace.refineCode_strictMono.monotone code).trans gStart))
    | exterior uOn _ uv _ =>
      exact lt.not_ge (gStop.trans ((gap_stop_le_seam opened g true).trans ((uOn.bounds valid opened).1.trans uv)))
  | exterior sOn tOn st ts =>
    cases decreasing with
    | gap h _ hStop =>
      exact lt.not_ge (hStop.trans ((gap_stop_le_seam opened h false).trans ((sOn.bounds valid opened).1.trans st)))
    | @exterior u _ uOn _ uv _ =>
      have below : _ < trace.refineCode (exteriorMiddle word + 1) := (tOn.bounds valid opened).2
      have above : trace.refineCode (exteriorMiddle word + 1) ≤ u := (uOn.bounds valid opened).2
      exact lt.not_ge (ts.trans (below.le.trans (above.trans uv)))

/-- A directed edge between consecutive positions of the perimeter.
The cyclic edge through zero is outside the wall intervals. -/
def PerimeterEast (trace : Trace caps root child) (origin : Nat) (a b : Fin trace.boundarySize) : Prop :=
  (a.val + 1 = b.val ∧ PerimeterInterval trace origin true a.val b.val) ∨
    (b.val + 1 = a.val ∧ PerimeterInterval trace origin false b.val a.val)

theorem PerimeterEast.asymm
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) {a b : Fin trace.boundarySize}
    (ab : PerimeterEast trace origin a b) (ba : PerimeterEast trace origin b a) : False := by
  rcases ab with ⟨step, wall⟩ | ⟨step, wall⟩ <;> rcases ba with ⟨back, other⟩ | ⟨back, other⟩
  · omega
  · exact wall.direction_unique valid opened (by omega) other
  · exact other.direction_unique valid opened (by omega) wall
  · omega

private theorem exists_gap_at_code (opened : stationOnBoundary word exterior = some origin) {code : Nat}
    (lo : 1 < code) (hi : code ≤ centerlineEnd word) (even : code % 2 = 0) :
    ∃ (g : Fin (word.length + 1)) (above : Bool), openedGapCode word origin g above = code := by
  have ⟨originBound, originEven⟩ := stationOnBoundary_bounds opened
  let raw := if origin + (code - 1) < centerlineEnd word then origin + (code - 1)
    else origin + (code - 1) - centerlineEnd word
  have rawInfo : raw < centerlineEnd word ∧ raw % 2 = 1 ∧ rotated (centerlineEnd word) origin raw = code := by
    dsimp only [raw]
    split <;> unfold rotated centerlineEnd at * <;> split <;> omega
  have select (g : Fin (word.length + 1)) (forward : Bool)
      (face : onFace word.length (2 * g.val + 1) forward = raw) :
      ∃ above, gapOnBoundary word g above = raw := by
    cases forward <;> cases dir : goingRight word g.val
    · exact ⟨true, by simpa [gapOnBoundary, dir] using face⟩
    · exact ⟨false, by simpa [gapOnBoundary, dir] using face⟩
    · exact ⟨false, by simpa [gapOnBoundary, dir] using face⟩
    · exact ⟨true, by simpa [gapOnBoundary, dir] using face⟩
  by_cases first : raw < 2 * (word.length + 1)
  · let g : Fin (word.length + 1) := ⟨raw / 2, by omega⟩
    obtain ⟨above, eq⟩ := select g true (by simp [onFace, g]; omega)
    exact ⟨g, above, by rw [openedGapCode, eq, rawInfo.2.2]⟩
  · have bound := rawInfo.1
    have odd := rawInfo.2.1
    let g : Fin (word.length + 1) := ⟨(centerlineEnd word - raw) / 2, by unfold centerlineEnd; omega⟩
    obtain ⟨above, eq⟩ := select g false (by simp [onFace, g, centerlineEnd] at *; omega)
    exact ⟨g, above, by rw [openedGapCode, eq, rawInfo.2.2]⟩

/-- Every perimeter edge along the doubled centerline is on a finite wall. -/
theorem perimeterEast_on_centerline (opened : stationOnBoundary word exterior = some origin)
    {a b : Fin trace.boundarySize} (step : a.val + 1 = b.val)
    (lo : trace.refineCode 1 ≤ a.val) (hi : b.val ≤ trace.openingSeam) :
    PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a := by
  let code := a.val / trace.refinementScale
  have floor : trace.refineCode code ≤ a.val := Nat.mul_div_le _ _
  have ceil : a.val < trace.refineCode (code + 1) := by
    change a.val < trace.refinementScale * (code + 1)
    rw [Nat.mul_succ]
    calc
      a.val = trace.refineCode code + a.val % trace.refinementScale := (Nat.div_add_mod _ _).symm
      _ < _ := Nat.add_lt_add_left (Nat.mod_lt _ trace.refinementScale_pos) _
  have codeLo : 1 ≤ code := by
    by_contra! zero
    have le := trace.refineCode_strictMono.monotone (show code + 1 ≤ 1 by omega)
    exact (ceil.trans_le le).not_ge lo
  have codeHi : code ≤ centerlineEnd word := by
    by_contra! large
    have le := trace.refineCode_strictMono.monotone (Nat.succ_le_of_lt large)
    exact (Nat.lt_of_lt_of_le (show a.val < b.val by omega) hi).not_ge (le.trans floor)
  let k := if code % 2 = 0 then code else code + 1
  have kInfo : 1 < k ∧ k ≤ centerlineEnd word ∧ k % 2 = 0 ∧ k - 1 ≤ code ∧ code ≤ k := by
    dsimp only [k]
    unfold centerlineEnd at *
    split <;> omega
  obtain ⟨g, above, eq⟩ := exists_gap_at_code opened kInfo.1 kInfo.2.1 kInfo.2.2.1
  have within : PerimeterInterval trace origin above a.val b.val := by
    apply PerimeterInterval.gap g <;> rw [eq]
    · exact (trace.refineCode_strictMono.monotone kInfo.2.2.2.1).trans floor
    · exact (show b.val ≤ trace.refineCode (code + 1) by omega).trans
        (trace.refineCode_strictMono.monotone (Nat.succ_le_succ kInfo.2.2.2.2))
  cases above
  · exact Or.inr (Or.inr ⟨step, within⟩)
  · exact Or.inl (Or.inl ⟨step, within⟩)

private theorem consecutive_path {n : Nat} {r : Fin n → Fin n → Prop} {a b : Fin n}
    (lt : a < b) (steps : ∀ {x y : Fin n}, a ≤ x → y ≤ b → x.val + 1 = y.val → r x y) :
    Relation.TransGen r a b := by
  have path (k : Nat) (y : Fin n) (within : y ≤ b) (dist : a.val + k + 1 = y.val) :
      Relation.TransGen r a y := by
    induction k generalizing y with
    | zero => exact .single (steps le_rfl within (by omega))
    | succ k ih =>
      let prev : Fin n := ⟨a.val + k + 1, by have := y.isLt; omega⟩
      have lower : a ≤ prev := by change a.val ≤ a.val + k + 1; omega
      have upper : prev ≤ b := by change a.val + k + 1 ≤ b.val; omega
      exact .tail (ih prev upper rfl) (steps lower within (by change (a.val + k + 1) + 1 = y.val; omega))
  exact path (b.val - a.val - 1) b le_rfl (by omega)

theorem PerimeterInterval.path {above : Bool} {a b : Fin trace.boundarySize}
    (span : PerimeterInterval trace origin above a.val b.val) (lt : a < b) :
    if above then Relation.TransGen (PerimeterEast trace origin) a b
    else Relation.TransGen (PerimeterEast trace origin) b a := by
  cases above
  · apply (Relation.transGen_swap (r := PerimeterEast trace origin)).mp
    exact consecutive_path lt (fun lo hi step => Or.inr ⟨step, span.subinterval lo hi⟩)
  · exact consecutive_path lt (fun lo hi step => Or.inl ⟨step, span.subinterval lo hi⟩)

theorem BoundaryArc.perimeter_path
    (opened : stationOnBoundary word exterior = some origin) {a b : Fin trace.boundarySize}
    (arc : BoundaryArc trace origin a b) : Relation.TransGen (PerimeterEast trace origin) a b := by
  cases arc with
  | finite g above first last order =>
    obtain ⟨loFirst, hiFirst⟩ := first.bounds opened
    obtain ⟨loLast, hiLast⟩ := last.bounds opened
    cases above
    · exact (PerimeterInterval.gap g loLast hiFirst : PerimeterInterval trace origin false b.val a.val).path order
    · exact (PerimeterInterval.gap g loFirst hiLast : PerimeterInterval trace origin true a.val b.val).path order
  | exterior above first last order =>
    cases above
    · exact (PerimeterInterval.exterior last first le_rfl le_rfl : PerimeterInterval trace origin false b.val a.val).path order
    · exact (PerimeterInterval.exterior first last le_rfl le_rfl : PerimeterInterval trace origin true a.val b.val).path order

/-- Perimeter edges with no eastward direction contribute equality
constraints, as do the chords on both pages. -/
def PerimeterNeutral (trace : Trace caps root child) (origin : Nat) (a b : Fin trace.boundarySize) : Prop :=
  let successor (u v : Fin trace.boundarySize) :=
    u.val + 1 = v.val ∨ (u.val + 1 = trace.boundarySize ∧ v.val = 0)
  successor a b ∧ ¬ PerimeterEast trace origin a b ∧ ¬ PerimeterEast trace origin b a

def PerimeterGlue (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) (a b : Fin trace.boundarySize) : Prop :=
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  (pages.inside.chord a b ∨ pages.outside.chord a b) ∨ PerimeterNeutral trace origin a b

abbrev PerimeterVertex (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :=
  Quotient (Relation.EqvGen.setoid (PerimeterGlue (trace := trace) valid opened))

def perimeterVertexOf (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) (a : Fin trace.boundarySize) :
    PerimeterVertex (trace := trace) valid opened :=
  Quotient.mk _ a

def PerimeterLess (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    (x y : PerimeterVertex (trace := trace) valid opened) : Prop :=
  ∃ a b, perimeterVertexOf valid opened a = x ∧ perimeterVertexOf valid opened b = y ∧
    PerimeterEast trace origin a b

def boundaryToPerimeter
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin) :
    BoundaryVertex (boundaryArrangement valid trace opened) → PerimeterVertex (trace := trace) valid opened :=
  Quotient.lift (fun a => perimeterVertexOf valid opened (compressBoundary trace a)) fun _ _ eq =>
    Quotient.sound (Relation.EqvGen.mono (fun _ _ chord => Or.inl chord) _ _
      (BoundaryArrangement.Identified.map (arrangement := boundaryArrangement valid trace opened)
        (compressBoundary_mono trace) eq))

theorem boundaryToPerimeter_path
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    {x y : BoundaryVertex (boundaryArrangement valid trace opened)}
    (path : Relation.TransGen (BoundaryLess valid trace opened) x y) :
    Relation.TransGen (PerimeterLess valid opened) (boundaryToPerimeter valid opened x)
      (boundaryToPerimeter valid opened y) := by
  let q := perimeterVertexOf (trace := trace) valid opened
  apply path.lift' (boundaryToPerimeter valid opened)
  intro x y h
  obtain ⟨a, b, rfl, rfl, arc⟩ := h
  obtain ⟨left, right⟩ := arc.compress_eq valid opened
  change Relation.TransGen (PerimeterLess valid opened) (q (compressBoundary trace a)) (q (compressBoundary trace b))
  rw [left, right]
  exact (arc.perimeter_path opened).lift q (fun _ _ step => ⟨_, _, rfl, rfl, step⟩)

def wordPerimeterVertex (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (s : WordPoint word) : PerimeterVertex (trace := trace) valid opened :=
  boundaryToPerimeter valid opened (wordBoundaryVertex valid trace opened s)

theorem wordPerimeterVertex_eq_index (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (opened : stationOnBoundary word exterior = some origin)
    (s : WordPoint word) :
    wordPerimeterVertex valid trace opened s = perimeterVertexOf valid opened (wordBoundaryIndex trace opened s) := by
  change perimeterVertexOf valid opened (compressBoundary trace (wordBoundaryIndex trace opened s)) = _
  apply congrArg (perimeterVertexOf valid opened)
  exact Fin.ext (compressBoundaryCode_refineCode _ _)

/-- Acyclicity can be proved on the finite two-page graph with
individual directed perimeter edges and equality edges. -/
theorem boundaryLess_acyclic_of_perimeter
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (opened : stationOnBoundary word exterior = some origin)
    (acyclic : Relation.Acyclic (PerimeterLess (trace := trace) valid opened)) :
    Relation.Acyclic (BoundaryLess valid trace opened) :=
  ⟨fun x cycle => acyclic.irrefl (boundaryToPerimeter valid opened x) (boundaryToPerimeter_path valid opened cycle)⟩

end MapFolding.GluingCandidate.AcceptedGap
