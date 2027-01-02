import MapFolding.HiddenTreeTour
import MapFolding.WordWalls

/-! The boundary trace obtained from an accepted gluing tree. -/

namespace MapFolding.GluingCandidate.AcceptedBoundary

open HiddenTree Boundary

variable {word : List Junction} {exterior : Fin (word.length + 2)}

private abbrev size (word : List Junction) (exterior : Fin (word.length + 2)) :=
  (Prepared.all word exterior).length

private abbrev prepared (word : List Junction) (exterior : Fin (word.length + 2)) :=
  (Prepared.all word exterior).get

abbrev Visit (word : List Junction) (exterior : Fin (word.length + 2)) :=
  State (size word exterior) 3

/-- The coordinate of the departure foot of a port. -/
def coordinate (word : List Junction) (exterior : Fin (word.length + 2)) (v : Visit word exterior) : Nat :=
  (prepared word exterior v.1).cut.start v.2

/-- The upper exterior contact at the opening is the final coordinate. -/
def endCoordinate (word : List Junction) : Nat :=
  4 * (word.length + 1) + 2 * (word.length + 2)

private theorem coordinate_next (v : Fin (size word exterior)) (p : Fin 3) :
    coordinate word exterior (v, nextPort p) = (prepared word exterior v).cut.stop p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rfl

private theorem root_cut (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (size word exterior)} {child}
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child)) :
    (prepared word exterior root).cut = ⟨0, 1, endCoordinate word, by decide, by
      unfold endCoordinate
      omega⟩ := by
  let v := prepared word exterior root
  have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq (accepted_root capOK valid).1
  have hi : 1 < endCoordinate word := by unfold endCoordinate; omega
  change v.contacts = ⟨1, endCoordinate word, 0⟩ at coords
  have expected : (OpenCut.mk 1 (endCoordinate word) 0).boundaryCut = some ⟨0, 1, endCoordinate word, by decide, hi⟩ := by
    simp [OpenCut.boundaryCut, hi, hi.le]
  have actual := v.cut_eq
  rw [coords, expected] at actual
  exact (Option.some.inj actual).symm

theorem root_coordinate (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (size word exterior)} {child}
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child)) (p : Fin 3) :
    coordinate word exterior (root, p) = if p = 0 then 0 else if p = 1 then 1 else endCoordinate word := by
  change (prepared word exterior root).cut.start p = _
  simp only [root_cut capOK valid, BoundaryCut.start]

private theorem cap_nowrap (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (size word exterior)} {child}
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {v : Fin (size word exterior)} (mem : (Tree.node root child).Contains v)
    (off : (prepared word exterior v).active 2 = false) : v = root := by
  by_contra different
  let c := prepared word exterior v
  have label : c.candidate.station ≠ exterior := by
    intro eq
    have same : (⟨v, mem⟩ : {w // (Tree.node root child).Contains w}) = ⟨root, .root⟩ :=
      (accepted_distinct_stations capOK valid).label_injective (eq.trans (accepted_root capOK valid).1.symm)
    exact different (congrArg Subtype.val same)
  obtain ⟨hs, hu, hl⟩ := ExteriorCandidate.openContacts_other_bounds c.contacts_eq label
  have cutPoint := (OpenCut.endpoints c.cut_eq).mp (Or.inl rfl)
  have positive : 0 < c.cut.first := by
    rcases cutPoint with e | e | e <;> omega
  have slit : (prepared word exterior root).cut.OnCut 0 := by
    rw [root_cut capOK valid]
    exact Or.inl rfl
  have noFoot := accepted_inactive_open_arc capOK valid mem (Tree.Contains.root (v := root) (child := child)) 2 off slit
  have inside : c.cut.Interior 2 0 := by simp [BoundaryCut.Interior, positive]
  exact noFoot inside

private theorem connection_interval (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : Tree (size word exterior) 3} (valid : ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (size word exterior)} (vMem : t.Contains v) (uMem : t.Contains u)
    {p q : Fin 3} (connection : Connection (searchOracles word exterior capOK) v p u q) :
    let a := coordinate word exterior (v, p)
    let b := coordinate word exterior (u, nextPort q)
    a ≤ b ∧ 0 < b ∧ ∀ {w x}, t.Contains w → (prepared word exterior w).cut.OnCut x →
      ¬ (a < x ∧ x < b) := by
  let candidates := prepared word exterior
  obtain ⟨_, order, _, empty⟩ := accepted_connection_wall_intervals capOK valid vMem uMem connection
  have back := connection.back
  change (separation candidates).portOf u v = some q at back
  have endPos := (separating_port_positive candidates back).2
  dsimp only
  rw [coordinate_next]
  refine ⟨order, endPos, ?_⟩
  intro w x mem foot hx
  apply (empty mem foot).1
  rw [BoundaryCut.CircInterior, ite_eq_left order]
  exact hx

/-- Every step other than the closing arc at the slit advances weakly in
the opened boundary order and skips no cut point. -/
theorem step_interval (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (size word exterior)} {child}
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {a b : Visit word exterior}
    (step : Step (searchOracles word exterior capOK) (.node root child) a b)
    (regular : a ≠ (root, 2)) :
    coordinate word exterior a ≤ coordinate word exterior b ∧ 0 < coordinate word exterior b ∧
      ∀ {w x}, (Tree.node root child).Contains w → (prepared word exterior w).cut.OnCut x →
        ¬ (coordinate word exterior a < x ∧ x < coordinate word exterior b) := by
  cases step with
  | descend edge conn => exact connection_interval capOK valid edge.endpoints.1 edge.endpoints.2 conn
  | ascend edge conn => exact connection_interval capOK valid edge.endpoints.2 edge.endpoints.1 conn.symm
  | @cap v p mem off =>
    rw [searchOracles_active_eq] at off
    let c := (prepared word exterior v).cut
    have ordered : c.start p ≤ c.stop p ∧ 0 < c.stop p := by
      have first := c.first_lt_middle
      have second := c.middle_lt_last
      rcases BoundaryCut.cases_port p with rfl | rfl | rfl
      · exact ⟨first.le, (Nat.zero_le _).trans_lt first⟩
      · exact ⟨second.le, (Nat.zero_le _).trans_lt second⟩
      · exact (regular (by rw [cap_nowrap capOK valid mem off])).elim
    rw [coordinate_next]
    refine ⟨ordered.1, ordered.2, ?_⟩
    intro w x wMem foot inside
    have interior : c.Interior p x := (c.interior_endpoints p x).mpr (by
      rw [BoundaryCut.CircInterior, ite_eq_left ordered.1]
      exact inside)
    exact accepted_inactive_open_arc capOK valid mem wMem p off foot interior

/-- The opened trace starts at the lower slit and ends at the upper
exterior foot of the opening. Its prefix excludes that final foot. -/
structure Trace (capOK : Prepared word exterior → Fin 3 → Bool)
    (root : Fin (size word exterior)) (child : Fin 3 → Option (Tree (size word exterior) 3)) where
  beforeLast : List (Visit word exterior)
  path : Trail (Step (searchOracles word exterior capOK) (.node root child)) (root, 0) beforeLast (root, 2)
  closes : Step (searchOracles word exterior capOK) (.node root child) (root, 2) (root, 0)
  distinct : (beforeLast ++ [(root, 2)]).Nodup
  covers : ∀ s, s ∈ beforeLast ++ [(root, 2)] ↔ (Tree.node root child).Contains s.1
  ordered : (beforeLast ++ [(root, 2)]).Pairwise (fun a b => coordinate word exterior a ≤ coordinate word exterior b)
  nonalternating : Nonalternating ((beforeLast ++ [(root, 2)]).map Prod.fst)

/-- The checked tree traces the entire opened boundary exactly once,
including separate occurrences for feet with equal marker-gap codes. -/
theorem exists_trace (capOK : Prepared word exterior → Fin 3 → Bool)
    {root : Fin (size word exterior)} {child}
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child)) :
    Nonempty (Trace capOK root child) := by
  obtain ⟨visits, walk, distinct, covers, nonalternating⟩ := tour valid (accepted_tree_distinct capOK valid)
  have first : (root, (0 : Fin 3)) ∈ visits := (covers _).mpr .root
  have nonempty : visits ≠ [] := List.ne_nil_of_mem first
  obtain ⟨init, last, eq, path, close⟩ := walk.lastStep nonempty
  have zero : coordinate word exterior (root, 0) = 0 := root_coordinate capOK valid 0
  have final : last = (root, 2) := by
    by_contra different
    have positive := (step_interval capOK valid close different).2.1
    rw [zero] at positive
    exact (Nat.lt_irrefl _ positive)
  subst last
  rw [eq] at distinct covers nonalternating
  refine ⟨⟨init, path, close, distinct, covers, path.pairwise_of_le (coordinate word exterior) ?_,
    nonalternating⟩⟩
  intro a b next mem
  have noLast : a ≠ (root, 2) := fun h =>
    List.disjoint_left.mp distinct.disjoint mem (List.mem_singleton.mpr h)
  exact (step_interval capOK valid next noLast).1

/-- Acceptance by the word solver gives a checked tree and a full trace
of its opened boundary. -/
theorem trace_of_solveWord (accepted : solveWord word = true) :
    ∃ (opening : Fin (word.length + 2)) (root : Fin (size word opening))
      (child : Fin 3 → Option (Tree (size word opening) 3)),
      let capOK := fun (v : Prepared word opening) p => checkCap word opening v.state (v.port p)
      ValidTree (searchOracles word opening capOK) (.node root child) ∧ Nonempty (Trace capOK root child) := by
  obtain ⟨opening, solved⟩ := (solveWord_iff word).mp accepted
  let capOK := fun (v : Prepared word opening) p => checkCap word opening v.state (v.port p)
  obtain ⟨t, valid, _, _⟩ := solve_accounts capOK solved
  cases t with
  | node root child => exact ⟨opening, root, child, valid, exists_trace capOK valid⟩

/-- The raw coordinate of a letter on one face of the doubled boundary. -/
def letterCode (word : List Junction) (j : Fin word.length) (forward : Bool) : Nat :=
  onFace word.length (2 * (j.val + 1)) forward

private theorem letterCode_bounds (j : Fin word.length) (forward : Bool) :
    letterCode word j forward < 4 * (word.length + 1) ∧ letterCode word j forward % 2 = 0 := by
  have bound := j.isLt
  cases forward <;> simp [letterCode, onFace] <;> omega

/-- Every rotated letter coordinate precedes the final exterior foot. -/
theorem letterCoordinate_before_end {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin) (j : Fin word.length) (forward : Bool) :
    rotated (4 * (word.length + 1)) origin (letterCode word j forward) < endCoordinate word := by
  have bound := (rotated_bounds (stationOnBoundary_bounds opened).1 (letterCode_bounds j forward).1).2
  unfold endCoordinate
  omega

/-- The letters strictly inside a finite wall are exactly the indices
from the smaller gap up to the larger gap, read on the wall's face. -/
theorem letterCode_inside_finite_wall {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident above : Bool)
    (j : Fin word.length) (forward : Bool) :
    letterCode word j forward ∈
      Set.uIoo (rawWallPosition left true leftIncident above) (rawWallPosition right false rightIncident above) ↔
      min left.val right.val ≤ j.val ∧ j.val < max left.val right.val ∧
      forward = (if above then goingRight word left.val else !goingRight word left.val) := by
  let a := wallPosition left true leftIncident
  let b := wallPosition right false rightIncident
  let side := if above then goingRight word left.val else !goingRight word left.val
  have same : goingRight word left.val = goingRight word right.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  have leftCode : rawWallPosition left true leftIncident above = onFace word.length a side := rfl
  have rightCode : rawWallPosition right false rightIncident above = onFace word.length b side := by
    change onFace word.length b (if above then goingRight word right.val else !goingRight word right.val) = _
    rw [← same]
  have ⟨alo, ahi⟩ := wallPosition_bounds left true leftIncident
  have ⟨blo, bhi⟩ := wallPosition_bounds right false rightIncident
  have leftBound := left.isLt
  have rightBound := right.isLt
  have letterBound := j.isLt
  rw [leftCode, rightCode, letterCode]
  constructor
  · intro inside
    obtain ⟨face, between⟩ := onFace_between (by dsimp [a]; omega) (by dsimp [b]; omega) (by omega) inside
    simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at between
    dsimp only [a, b] at between
    rcases Nat.le_total left.val right.val with lr | rl
    · rw [Nat.min_eq_left lr, Nat.max_eq_right lr]
      exact ⟨by omega, by omega, face.symm⟩
    · rw [Nat.min_eq_right rl, Nat.max_eq_left rl]
      exact ⟨by omega, by omega, face.symm⟩
  · rintro ⟨lo, hi, rfl⟩
    have order := span.2
    have startBias : if goingRight word left.val then a ≤ 2 * left.val + 1 else 2 * left.val + 1 ≤ a := by
      cases present : leftIncident <;> cases dir : goingRight word left.val <;>
        simp [a, wallPosition, present, dir]
      omega
    have endBias : if goingRight word left.val then 2 * right.val + 1 ≤ b else b ≤ 2 * right.val + 1 := by
      cases present : rightIncident <;> cases dir : goingRight word left.val <;>
        simp [b, wallPosition, present, ← same, dir]
      omega
    have between : 2 * (j.val + 1) ∈ Set.uIoo a b := by
      cases dir : goingRight word left.val
      · simp [dir] at order startBias endBias
        rw [Nat.min_eq_right order] at lo
        rw [Nat.max_eq_left order] at hi
        rw [Set.uIoo_comm]
        exact Set.Ioo_subset_uIoo ⟨by omega, by omega⟩
      · simp [dir] at order startBias endBias
        rw [Nat.min_eq_left order] at lo
        rw [Nat.max_eq_right order] at hi
        exact Set.Ioo_subset_uIoo ⟨by omega, by omega⟩
    have ab : a ≤ 4 * (word.length + 1) := by dsimp [a]; omega
    have bb : b ≤ 4 * (word.length + 1) := by dsimp [b]; omega
    change onFace word.length (2 * (j.val + 1)) side ∈
      Set.uIoo (onFace word.length a side) (onFace word.length b side)
    simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at between
    cases side <;>
      simp only [onFace, Bool.false_eq_true, ↓reduceIte, Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] <;> omega

private theorem rayCode_ne_station {j : Fin word.length} (ray : (toRay word[j.val]).isSome = true)
    (forward : Bool) {s : Fin (word.length + 2)} {raw : Nat}
    (station : stationOnBoundary word s = some raw) : letterCode word j forward ≠ raw := by
  intro eq
  obtain ⟨face, code⟩ := stationOnBoundary_onFace station
  have jBound := j.isLt
  have sBound := s.isLt
  have same : s.val = j.val + 1 := by
    rw [code] at eq
    cases forward <;> cases face <;> simp [letterCode, onFace] at eq <;> omega
  have step := runNumber_step (word := word) j.isLt
  simp only [ray, ↓reduceIte, Nat.add_zero] at step
  have run : runNumber word j.castSucc.val = runNumber word j.succ.val := step.symm
  exact no_station_inside_run run (by simp [same]) (by simp [same])
    (stationOnBoundary_exists.mpr ⟨raw, station⟩)

/-- On a finite wall away from the opening, the letters read by the
wall's slice are precisely the letters in its open boundary interval. -/
theorem letterCode_inside_checked_wall (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftGap : strip.left.wallGap above = some l) (rightGap : strip.right.wallGap above = some r)
    (j : Fin word.length) (forward : Bool) :
    rotated (4 * (word.length + 1)) origin (letterCode word j forward) ∈
      Set.uIoo (v.contacts.wallFoot (v.port p) above) (u.contacts.wallFoot (u.port q) above) ↔
      min l.val r.val ≤ j.val ∧ j.val < max l.val r.val ∧
      forward = (if above then goingRight word l.val else !goingRight word l.val) := by
  have interval := strip.finite_foot_interval v u p q vMouth uMouth vOther uOther above leftGap rightGap
  rw [interval.2.2.2 opened (letterCode_bounds j forward).1.le]
  have span : WallSpan word (strip.left.wallGap above) (strip.right.wallGap above) := by
    cases above
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  rw [leftGap, rightGap] at span
  exact letterCode_inside_finite_wall span _ _ above j forward

/-- A letter face with no station at its raw coordinate cannot be a cut
foot. Finite contacts have odd codes and exterior contacts lie off the
doubled centerline. -/
theorem letter_coordinate_off_cut (v : Prepared word exterior) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (forward : Bool)
    (noStation : ∀ s, stationOnBoundary word s ≠ some (letterCode word j forward)) :
    ¬ v.cut.OnCut (rotated (4 * (word.length + 1)) origin (letterCode word j forward)) := by
  let period := 4 * (word.length + 1)
  let raw := letterCode word j forward
  let x := rotated period origin raw
  change ¬ v.cut.OnCut x
  have ⟨rawBound, even⟩ := letterCode_bounds j forward
  have originBound := (stationOnBoundary_bounds opened).1
  have xBounds : 0 < x ∧ x ≤ period := rotated_bounds originBound rawBound
  have gapNe (g : Fin (word.length + 1)) (face : Bool) :
      x ≠ rotated period origin (gapOnBoundary word g face) := by
    intro eq
    have ⟨bound, odd⟩ := gapOnBoundary_bounds word g face
    have same := rotated_injective originBound rawBound bound eq
    omega
  have stationNe : x ≠ v.contacts.station := by
    intro eq
    have read := ExteriorCandidate.openContacts_station_eq v.contacts_eq
    cases s : stationOnBoundary word v.candidate.station with
    | none => simp [openStation, opened, s] at read
    | some code =>
      have projected : rotated period origin code = v.contacts.station := by simpa [openStation, opened, s, period] using read
      have same := rotated_injective originBound rawBound (stationOnBoundary_bounds s).1
        (eq.trans projected.symm)
      exact noStation _ (same.symm ▸ s)
  obtain ⟨upper, lower⟩ := ExteriorCandidate.openContacts_finite_coords v.contacts_eq opened
  intro on
  rcases (OpenCut.endpoints v.cut_eq).mp on with station | top | bottom
  · exact stationNe station
  · cases gap : v.candidate.gluing.topGap with
    | some g => exact gapNe g false (top.trans (upper g gap))
    | none =>
      by_cases root : v.candidate.station = exterior
      · rw [ExteriorCandidate.openContacts_at_opening v.contacts_eq root] at top
        change x = period + 2 * (word.length + 2) at top
        have beyond : period < x := by rw [top]; omega
        exact (Nat.not_lt_of_ge xBounds.2) beyond
      · have far := (ExteriorCandidate.openContacts_upper_last v.contacts_eq opened root gap).1
        rw [← top] at far
        exact (Nat.not_lt_of_ge xBounds.2) far
  · cases gap : v.candidate.gluing.bottomGap with
    | some g => exact gapNe g true (bottom.trans (lower g gap))
    | none =>
      by_cases root : v.candidate.station = exterior
      · rw [ExteriorCandidate.openContacts_at_opening v.contacts_eq root] at bottom
        change x = 0 at bottom
        exact (Nat.ne_of_gt xBounds.1) bottom
      · have far := ExteriorCandidate.openContacts_lowerExterior v.contacts_eq opened root gap
        rw [← bottom] at far
        exact (Nat.not_lt_of_ge xBounds.2) far

/-- Both faces of a ray marker are off the cuts. -/
theorem ray_coordinate_off_cut (v : Prepared word exterior) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    {j : Fin word.length} (ray : (toRay word[j.val]).isSome = true) (forward : Bool) :
    ¬ v.cut.OnCut (rotated (4 * (word.length + 1)) origin (letterCode word j forward)) :=
  letter_coordinate_off_cut v opened j forward (fun _ station => rayCode_ne_station ray forward station rfl)

namespace Trace

variable {capOK : Prepared word exterior → Fin 3 → Bool} {root : Fin (size word exterior)} {child}

def visits (trace : Trace capOK root child) : List (Visit word exterior) :=
  trace.beforeLast ++ [(root, 2)]

/-- The consecutive departures that bound one wall or cap interval. -/
def segment (trace : Trace capOK root child) (i : Fin trace.beforeLast.length) :
    Visit word exterior × Visit word exterior :=
  have bound := i.isLt
  (trace.visits[i.val]'(by simp only [visits, List.length_append, List.length_singleton]; omega),
    trace.visits[i.val + 1]'(by simp only [visits, List.length_append, List.length_singleton]; omega))

/-- A coordinate belongs to the segment's half-open interval. -/
def Covers (trace : Trace capOK root child) (i : Fin trace.beforeLast.length) (x : Nat) : Prop :=
  coordinate word exterior (trace.segment i).1 ≤ x ∧ x < coordinate word exterior (trace.segment i).2

private theorem covering_segment (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {x : Nat} (beforeEnd : x < endCoordinate word) :
    ∃ i : Fin trace.beforeLast.length,
      Step (searchOracles word exterior capOK) (.node root child) (trace.segment i).1 (trace.segment i).2 ∧
      trace.Covers i x := by
  have zero : coordinate word exterior (root, 0) = 0 := root_coordinate capOK valid 0
  have finish : coordinate word exterior (root, 2) = endCoordinate word := root_coordinate capOK valid 2
  exact trace.path.crosses_coordinate (coordinate word exterior) (zero.symm ▸ Nat.zero_le x)
    (finish.symm ▸ beforeEnd)

/-- The half-open intervals of the trace cover the opened boundary up to
the last cut foot. Zero-length intervals account for repeated codes. -/
theorem covers_coordinate (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {x : Nat} (beforeEnd : x < endCoordinate word) :
    ∃ a b, Step (searchOracles word exterior capOK) (.node root child) a b ∧
      a ∈ trace.beforeLast ∧ coordinate word exterior a ≤ x ∧ x < coordinate word exterior b := by
  obtain ⟨i, step, lo, hi⟩ := trace.covering_segment valid beforeEnd
  have mem : (trace.segment i).1 ∈ trace.beforeLast := by
    simp only [segment, visits, List.getElem_append_left i.isLt]
    exact List.getElem_mem _
  exact ⟨_, _, step, mem, lo, hi⟩

/-- Every coordinate before the end of the opened boundary belongs to
exactly one interval of the trace. -/
theorem unique_covering_segment (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {x : Nat} (beforeEnd : x < endCoordinate word) :
    ∃! i : Fin trace.beforeLast.length, trace.Covers i x := by
  obtain ⟨i, _, inside⟩ := trace.covering_segment valid beforeEnd
  have separate {j k : Fin trace.beforeLast.length} (earlier : j.val < k.val)
      (hj : trace.Covers j x) (hk : trace.Covers k x) : False := by
    have nextBound : j.val + 1 < trace.visits.length := by
      have bound := j.isLt
      simp only [visits, List.length_append, List.length_singleton]
      omega
    have kBound : k.val < trace.visits.length := by
      have bound := k.isLt
      simp only [visits, List.length_append, List.length_singleton]
      omega
    have monotone : coordinate word exterior trace.visits[j.val + 1] ≤ coordinate word exterior trace.visits[k.val] := by
      rcases Nat.lt_or_eq_of_le earlier with lt | eq
      · exact List.pairwise_iff_getElem.mp trace.ordered _ _ nextBound kBound lt
      · have same : (⟨j.val + 1, nextBound⟩ : Fin trace.visits.length) = ⟨k.val, kBound⟩ := Fin.ext eq
        exact (congrArg (fun index => coordinate word exterior (trace.visits.get index)) same).le
    exact (Nat.not_le_of_gt hj.2) (monotone.trans hk.1)
  refine ⟨i, inside, fun j hj => ?_⟩
  rcases lt_trichotomy j.val i.val with earlier | same | later
  · exact (separate earlier hj inside).elim
  · exact Fin.ext same
  · exact (separate later inside hj).elim

/-- An open interval between cut points with no intervening cut foot
has exactly the endpoints of the trace segment containing any of its
interior coordinates. This allows several feet to share an endpoint. -/
theorem find_wall_segment (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {v u : Fin (size word exterior)} (vMem : (Tree.node root child).Contains v)
    (uMem : (Tree.node root child).Contains u) {left right x : Nat}
    (leftFoot : (prepared word exterior v).cut.OnCut left)
    (rightFoot : (prepared word exterior u).cut.OnCut right)
    (clear : ∀ {w z}, (Tree.node root child).Contains w → (prepared word exterior w).cut.OnCut z →
      ¬ (left < z ∧ z < right))
    (inside : left < x ∧ x < right) (beforeEnd : x < endCoordinate word) :
    ∃ i : Fin trace.beforeLast.length, coordinate word exterior (trace.segment i).1 = left ∧
      coordinate word exterior (trace.segment i).2 = right := by
  obtain ⟨i, step, cover⟩ := trace.covering_segment valid beforeEnd
  let a := (trace.segment i).1
  let b := (trace.segment i).2
  have aIn : a ∈ trace.beforeLast := by
    simp only [a, segment, visits, List.getElem_append_left i.isLt]
    exact List.getElem_mem _
  have bIn : b ∈ trace.visits := by
    exact List.getElem_mem _
  have aMem : (Tree.node root child).Contains a.1 := (trace.covers _).mp (List.mem_append_left _ aIn)
  have bMem : (Tree.node root child).Contains b.1 := (trace.covers _).mp bIn
  have regular : a ≠ (root, 2) := fun eq =>
    List.disjoint_left.mp trace.distinct.disjoint aIn (List.mem_singleton.mpr eq)
  obtain ⟨_, _, empty⟩ := step_interval capOK valid step regular
  have aFoot : (prepared word exterior a.1).cut.OnCut (coordinate word exterior a) :=
    BoundaryCut.JoinedByWalls.start_onCut _ _
  have bFoot : (prepared word exterior b.1).cut.OnCut (coordinate word exterior b) :=
    BoundaryCut.JoinedByWalls.start_onCut _ _
  change coordinate word exterior a ≤ x ∧ x < coordinate word exterior b at cover
  refine ⟨i, Nat.le_antisymm ?_ ?_, Nat.le_antisymm ?_ ?_⟩
  · by_contra! greater
    exact clear aMem aFoot ⟨greater, cover.1.trans_lt inside.2⟩
  · by_contra! smaller
    exact empty vMem leftFoot ⟨smaller, inside.1.trans cover.2⟩
  · by_contra! greater
    exact empty uMem rightFoot ⟨cover.1.trans_lt inside.2, greater⟩
  · by_contra! smaller
    exact clear bMem bFoot ⟨inside.1.trans cover.2, smaller⟩

/-- A letter face off the cuts belongs strictly inside one wall or
cap interval of the accepted trace. -/
theorem unique_letter_segment (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (forward : Bool)
    (noStation : ∀ s, stationOnBoundary word s ≠ some (letterCode word j forward)) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j forward)
    ∃! i : Fin trace.beforeLast.length,
      coordinate word exterior (trace.segment i).1 < x ∧ x < coordinate word exterior (trace.segment i).2 := by
  let x := rotated (4 * (word.length + 1)) origin (letterCode word j forward)
  have xBound : x < endCoordinate word := letterCoordinate_before_end opened j forward
  obtain ⟨i, cover, unique⟩ := trace.unique_covering_segment valid xBound
  have notFoot : x ≠ coordinate word exterior (trace.segment i).1 := by
    intro exactFoot
    apply letter_coordinate_off_cut (prepared word exterior (trace.segment i).1.1) opened j forward noStation
    change (prepared word exterior (trace.segment i).1.1).cut.OnCut x
    rw [exactFoot]
    exact BoundaryCut.JoinedByWalls.start_onCut _ _
  exact ⟨i, ⟨lt_of_le_of_ne cover.1 notFoot.symm, cover.2⟩,
    fun k inside => unique k ⟨inside.1.le, inside.2⟩⟩

/-- Each face of every ray marker lies strictly inside a unique wall or
cap interval of the accepted trace. -/
theorem unique_ray_segment (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (ray : (toRay word[j.val]).isSome = true) (forward : Bool) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j forward)
    ∃! i : Fin trace.beforeLast.length,
      coordinate word exterior (trace.segment i).1 < x ∧ x < coordinate word exterior (trace.segment i).2 :=
  unique_letter_segment trace valid opened j forward (fun _ station => rayCode_ne_station ray forward station rfl)

/-- The ordinal of a foot in the trace distinguishes separate visits,
including contacts with the same numerical boundary coordinate. -/
def footOrdinal (trace : Trace capOK root child) (s : Visit word exterior) : Nat :=
  trace.visits.idxOf s

theorem footOrdinal_injective (trace : Trace capOK root child) {a b : Visit word exterior}
    (aMem : a ∈ trace.visits) (bMem : b ∈ trace.visits)
    (same : trace.footOrdinal a = trace.footOrdinal b) : a = b := by
  have left := List.getElem?_idxOf aMem
  have right := List.getElem?_idxOf bMem
  change trace.visits.idxOf a = trace.visits.idxOf b at same
  rw [same] at left
  exact Option.some.inj (left.symm.trans right)

/-- Strict coordinate comparisons agree with the ordinal in the
boundary trace. -/
theorem footOrdinal_lt_of_coordinate_lt (trace : Trace capOK root child) {a b : Visit word exterior}
    (aMem : a ∈ trace.visits) (bMem : b ∈ trace.visits)
    (lt : coordinate word exterior a < coordinate word exterior b) : trace.footOrdinal a < trace.footOrdinal b := by
  have ha : trace.footOrdinal a < trace.visits.length := List.idxOf_lt_length_iff.mpr aMem
  have hb : trace.footOrdinal b < trace.visits.length := List.idxOf_lt_length_iff.mpr bMem
  have aEq : trace.visits[trace.footOrdinal a] = a := List.getElem_idxOf ha
  have bEq : trace.visits[trace.footOrdinal b] = b := List.getElem_idxOf hb
  by_contra! ge
  rcases Nat.lt_or_eq_of_le ge with earlier | same
  · have bad := List.pairwise_iff_getElem.mp trace.ordered _ _ hb ha earlier
    change coordinate word exterior trace.visits[trace.footOrdinal b] ≤
      coordinate word exterior trace.visits[trace.footOrdinal a] at bad
    rw [aEq, bEq] at bad
    exact (Nat.not_le_of_gt lt) bad
  · exact (lt.ne (congrArg (coordinate word exterior) (trace.footOrdinal_injective aMem bMem same.symm)))

end Trace

end MapFolding.GluingCandidate.AcceptedBoundary
