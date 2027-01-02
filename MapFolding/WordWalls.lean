import MapFolding.CoordinateOrder
import MapFolding.StripOrder
import MapFolding.BoundarySweep
import MapFolding.CapBoundary

/-! Recovering the finite boundary walls of a strip directly from the word. -/

namespace MapFolding.GluingCandidate

/-- The doubled traversal position of a finite mouth wall. A contact
occurs inside the given gap. At an incident wall the mouth uses the end
of the gap from which it faces into the run. -/
def wallPosition {word : List Junction} (g : Fin (word.length + 1))
    (rightward incident : Bool) : Nat :=
  if incident then
    if rightward = goingRight word g.val then 2 * g.val else 2 * (g.val + 1)
  else 2 * g.val + 1

theorem wallPosition_bounds {word : List Junction} (g : Fin (word.length + 1))
    (rightward incident : Bool) :
    2 * g.val ≤ wallPosition g rightward incident ∧
      wallPosition g rightward incident ≤ 2 * (g.val + 1) := by
  unfold wallPosition
  split <;> first | split <;> omega | omega

private def wallFace {word : List Junction} (g : Fin (word.length + 1)) (above : Bool) : Bool :=
  if above then goingRight word g.val else !goingRight word g.val

private theorem goingRight_step {word : List Junction} {i : Nat} (hi : i < word.length)
    (turn : (toRay word[i]).isSome = false) : goingRight word (i + 1) = !goingRight word i := by
  have h := runNumber_step hi
  simp only [turn, Bool.false_eq_true, ↓reduceIte] at h
  change (runNumber word (i + 1) % 2 == 0) = !(runNumber word i % 2 == 0)
  rw [h]
  by_cases even : runNumber word i % 2 = 0
  · have odd : (runNumber word i + 1) % 2 ≠ 0 := by omega
    simp [even, odd]
  · have odd : (runNumber word i + 1) % 2 = 0 := by omega
    simp [even, odd]

/-- At an incident port, the finite wall foot is the station. Reading
that gap on the adjacent run face gives the raw boundary station code.
The endpoint of the return face is identified with zero. -/
theorem incident_wall_position {word : List Junction} {s : Fin (word.length + 2)}
    {dir : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word s = some (dir, up, down)) (above : Bool) :
    let g := if above then up else down
    wallPosition g dir true = 2 * s.val ∧
      stationOnBoundary word s =
        some (onFace word.length (2 * s.val) (wallFace g above) % (4 * (word.length + 1))) := by
  by_cases hs : s = 0
  · subst s
    have eq : (true, (0 : Fin (word.length + 1)), (0 : Fin (word.length + 1))) =
        (dir, up, down) := by simpa [incidentGaps] using read
    cases eq
    cases above <;> simp [wallPosition, stationOnBoundary, wallFace, goingRight, onFace]
  by_cases last : s.val = word.length + 1
  · have pos : s.val ≠ 0 := fun h => hs (Fin.ext h)
    have eq : (!goingRight word word.length, Fin.last word.length, Fin.last word.length) =
        (dir, up, down) := by simpa [incidentGaps, pos, last] using read
    cases eq
    have bound : 2 * (word.length + 1) < 4 * (word.length + 1) := by omega
    cases h : goingRight word word.length <;> cases above <;>
      simp [wallPosition, stationOnBoundary, hs, last, wallFace, onFace, Fin.val_last, h,
        Nat.mod_eq_of_lt bound] <;> omega
  · have pos : s.val ≠ 0 := fun h => hs (Fin.ext h)
    have valid := s.isLt
    let i := s.val - 1
    have ilt : i < word.length := by dsimp [i]; omega
    have next : i + 1 = s.val := by dsimp [i]; omega
    let before : Fin (word.length + 1) := ⟨i, by omega⟩
    let after : Fin (word.length + 1) := ⟨s.val, by omega⟩
    have lookup : word[s.val - 1]? = some word[i] := List.getElem?_eq_getElem ilt
    simp only [incidentGaps, pos, last, ↓reduceDIte, ↓reduceIte] at read
    change (match word[i]? with
      | some .east => some (!goingRight word i, before, after)
      | some .west => some (!goingRight word i, after, before)
      | _ => none) = some (dir, up, down) at read
    rw [List.getElem?_eq_getElem ilt] at read
    cases turn : word[i] with
    | north | south => simp [turn] at read
    | east | west =>
      have flip : goingRight word s.val = !goingRight word i := by
        rw [← next]
        exact goingRight_step ilt (by rw [turn]; rfl)
      simp only [turn, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl, rfl⟩ := read
      have small : 2 * s.val < 4 * (word.length + 1) := by omega
      have reverseSmall : 4 * (word.length + 1) - 2 * s.val < 4 * (word.length + 1) := by omega
      cases h : goingRight word i <;> cases above <;>
        simp [wallPosition, stationOnBoundary, hs, last, lookup, turn, wallFace, before, after, h, flip,
          onFace, i, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt reverseSmall] <;> omega

/-- A strict interior index of a single run cannot be a station. -/
theorem no_station_inside_run {word : List Junction} {first last : Fin (word.length + 1)}
    (same : runNumber word first.val = runNumber word last.val)
    {s : Fin (word.length + 2)} (lo : first.val < s.val) (hi : s.val ≤ last.val) :
    ¬ IsStation word s := by
  have bound := last.isLt
  have positive : s.val ≠ 0 := by omega
  have before : s.val - 1 < word.length := by omega
  have next : s.val - 1 + 1 = s.val := by omega
  have eq := runNumber_step (word := word) before
  rw [next] at eq
  have lower : runNumber word first.val ≤ runNumber word (s.val - 1) := runNumber_mono word (by omega)
  have upper : runNumber word s.val ≤ runNumber word last.val := runNumber_mono word hi
  rintro (zero | final | turn | turn)
  · exact positive (congrArg Fin.val zero)
  · omega
  all_goals
    rw [List.getElem?_eq_getElem before, Option.some.injEq] at turn
    simp [turn, toRay] at eq
    omega

/-- The physical left and right endpoints of a finite wall are ordered
in traversal order on a forward run and in reverse on a backward run. -/
theorem wallPosition_span {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident : Bool) :
    if goingRight word left.val then wallPosition left true leftIncident ≤ wallPosition right false rightIncident
    else wallPosition right false rightIncident ≤ wallPosition left true leftIncident := by
  obtain ⟨same, indices⟩ := span
  have dir : goingRight word left.val = goingRight word right.val :=
    congrArg (fun n : Nat => n % 2 == 0) same
  obtain ⟨lb, la⟩ := wallPosition_bounds left true leftIncident
  obtain ⟨rb, ra⟩ := wallPosition_bounds right false rightIncident
  rcases lt_trichotomy left.val right.val with lr | eq | rl
  · cases q : goingRight word left.val <;> simp [q] at indices ⊢ <;> omega
  · have e := Fin.ext eq
    subst right
    cases q : goingRight word left.val <;> cases leftIncident <;> cases rightIncident <;>
      simp [wallPosition, q] <;> omega
  · cases q : goingRight word left.val <;> simp [q] at indices ⊢ <;> omega

/-- The endpoint before the boundary is opened. The last coordinate of
the return face is an alternative representative of zero. -/
def rawWallPosition {word : List Junction} (g : Fin (word.length + 1))
    (rightward incident above : Bool) : Nat :=
  onFace word.length (wallPosition g rightward incident) (wallFace g above)

theorem rawWallPosition_bound {word : List Junction} (g : Fin (word.length + 1))
    (rightward incident above : Bool) : rawWallPosition g rightward incident above ≤ 4 * (word.length + 1) := by
  have bound := (wallPosition_bounds g rightward incident).2
  have gap := g.isLt
  unfold rawWallPosition onFace
  split <;> omega

/-- Along an upper face the wall's boundary coordinates grow from left
to right; along a lower face they grow from right to left. -/
theorem rawWallPosition_order {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident above : Bool) :
    if above then rawWallPosition left true leftIncident above ≤ rawWallPosition right false rightIncident above
    else rawWallPosition right false rightIncident above ≤ rawWallPosition left true leftIncident above := by
  have same : goingRight word left.val = goingRight word right.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  have order := wallPosition_span span leftIncident rightIncident
  cases direction : goingRight word left.val <;> cases above <;>
    simp [rawWallPosition, wallFace, onFace, ← same, direction] at order ⊢ <;> omega

/-- Neither face of a station lies strictly inside the raw interval
of a single finite wall. -/
theorem rawWallPosition_no_station_face {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident above : Bool)
    {s : Fin (word.length + 2)} (station : IsStation word s) (face : Bool) :
    onFace word.length (2 * s.val) face ∉ Set.uIoo (rawWallPosition left true leftIncident above) (rawWallPosition right false rightIncident above) := by
  intro inside
  have same : goingRight word left.val = goingRight word right.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  have side : wallFace left above = wallFace right above := by simp [wallFace, same]
  obtain ⟨lf, lh⟩ := wallPosition_bounds left true leftIncident
  obtain ⟨rf, rh⟩ := wallPosition_bounds right false rightIncident
  rw [rawWallPosition, rawWallPosition, ← side] at inside
  have leftBound := left.isLt
  have rightBound := right.isLt
  have stationBound := s.isLt
  obtain ⟨_, between⟩ := onFace_between (by omega) (by omega) (by omega) inside
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at between
  rcases Nat.le_total left.val right.val with lr | rl
  · exact no_station_inside_run span.1 (by omega) (by omega) station
  · exact no_station_inside_run span.1.symm (by omega) (by omega) station

/-- The selected station code never lies inside the raw interval of one wall. -/
theorem rawWallPosition_no_station {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident above : Bool)
    {s : Fin (word.length + 2)} {x : Nat} (station : stationOnBoundary word s = some x) :
    x ∉ Set.uIoo (rawWallPosition left true leftIncident above) (rawWallPosition right false rightIncident above) := by
  obtain ⟨face, code⟩ := stationOnBoundary_onFace station
  rw [code]
  exact rawWallPosition_no_station_face span leftIncident rightIncident above
    (stationOnBoundary_exists.mpr ⟨x, station⟩) face

/-- A marker gap in the strict interior of a wall belongs to the same
run and is read on the same physical face. -/
theorem rawWallPosition_gap_between {word : List Junction} {left right : Fin (word.length + 1)}
    (span : WallSpan word (some left) (some right)) (leftIncident rightIncident above : Bool)
    {g : Fin (word.length + 1)} {face : Bool}
    (inside : gapOnBoundary word g face ∈
      Set.uIoo (rawWallPosition left true leftIncident above) (rawWallPosition right false rightIncident above)) :
    runNumber word g.val = runNumber word left.val ∧ face = above := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  have gapBound := g.isLt
  have same : goingRight word left.val = goingRight word right.val :=
    congrArg (fun n : Nat => n % 2 == 0) span.1
  have side : wallFace left above = wallFace right above := by simp [wallFace, same]
  obtain ⟨lf, lh⟩ := wallPosition_bounds left true leftIncident
  obtain ⟨rf, rh⟩ := wallPosition_bounds right false rightIncident
  rw [rawWallPosition, rawWallPosition, ← side] at inside
  change onFace word.length (2 * g.val + 1) (wallFace g face) ∈ _ at inside
  obtain ⟨onFace, between⟩ := onFace_between (by omega) (by omega) (by omega) inside
  simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo] at between
  have number : runNumber word g.val = runNumber word left.val := by
    rcases Nat.le_total left.val right.val with lr | rl
    · exact Nat.le_antisymm ((runNumber_mono word (show g.val ≤ right.val by omega)).trans_eq span.1.symm)
        (runNumber_mono word (show left.val ≤ g.val by omega))
    · exact Nat.le_antisymm (runNumber_mono word (show g.val ≤ left.val by omega))
        (span.1.le.trans (runNumber_mono word (show right.val ≤ g.val by omega)))
  have direction : goingRight word g.val = goingRight word left.val :=
    congrArg (fun n : Nat => n % 2 == 0) number
  refine ⟨number, ?_⟩
  cases face <;> cases above <;> cases h : goingRight word left.val <;>
    simp [wallFace, direction, h] at onFace ⊢

/-- A lower strip wall uses the upper face of its run. An upper strip
wall uses the lower face of its run. -/
def Mouth.wallGap {n : Nat} (m : Mouth n) (above : Bool) : Option (Fin (n + 1)) :=
  if above then m.lower else m.upper

def OpenCut.wallFoot (c : OpenCut) (p : Port) (above : Bool) : Nat :=
  if above then (c.portFeet p).2 else (c.portFeet p).1

def Port.incidentWall (p : Port) (above : Bool) : Bool :=
  match p, above with
  | .upper, true | .lower, false => true
  | _, _ => false

theorem OpenCut.wallFoot_of_incident (c : OpenCut) (p : Port) (above : Bool)
    (incident : p.incidentWall above = true) : c.wallFoot p above = c.station := by
  cases p <;> cases above <;> simp [Port.incidentWall, OpenCut.wallFoot, OpenCut.portFeet] at incident ⊢

/-- The finite foot selected by a prepared port has the same boundary
code as the wall endpoint read from the word. -/
theorem Prepared.finite_foot_coordinate {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    {g : Fin (word.length + 1)} (above : Bool) (finite : m.wallGap above = some g) :
    v.contacts.wallFoot (v.port p) above = rotated (4 * (word.length + 1)) origin
      (rawWallPosition g m.rightward ((v.port p).incidentWall above) above % (4 * (word.length + 1))) := by
  cases inside : incidentGaps word v.state.gluing.station with
  | none => simp [mouth, inside] at read
  | some fields =>
    obtain ⟨direction, up, down⟩ := fields
    have station (a : Bool) : v.contacts.station = rotated (4 * (word.length + 1)) origin
        (rawWallPosition (if a then up else down) direction true a % (4 * (word.length + 1))) := by
      obtain ⟨pos, code⟩ := incident_wall_position inside a
      have found := ExteriorCandidate.openContacts_station_eq v.contacts_eq
      change stationOnBoundary word v.candidate.station = _ at code
      simp [openStation, opened, code] at found
      simpa [rawWallPosition, pos] using found.symm
    obtain ⟨top, bottom⟩ := ExteriorCandidate.openContacts_finite_coords v.contacts_eq opened
    have physical (a : Bool) (facing : Bool) :
        rawWallPosition g facing false a = gapOnBoundary word g a := by
      rfl
    have small (a : Bool) : gapOnBoundary word g a % (4 * (word.length + 1)) = gapOnBoundary word g a :=
      Nat.mod_eq_of_lt (gapOnBoundary_bounds word g a).1
    have topMod := small false
    have bottomMod := small true
    simp [gapOnBoundary] at topMod bottomMod
    cases kind : v.port p <;> cases above <;>
      simp [mouth, inside, kind] at read <;> subst m <;>
      simp [Mouth.wallGap] at finite
    · simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall, physical, topMod,
        gapOnBoundary, Prepared.state] using top g finite
    · subst g
      simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall] using station true
    · subst g
      simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall] using station false
    · simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall, physical, bottomMod,
        gapOnBoundary, Prepared.state] using bottom g finite
    · simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall, physical, topMod,
        gapOnBoundary, Prepared.state] using top g finite
    · simpa [kind, OpenCut.wallFoot, OpenCut.portFeet, Port.incidentWall, physical, bottomMod,
        gapOnBoundary, Prepared.state] using bottom g finite

/-- Each finite wall foot is on the doubled centerline portion of the
opened boundary. -/
theorem Prepared.finite_foot_le_period {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    {g : Fin (word.length + 1)} (above : Bool) (finite : m.wallGap above = some g) :
    v.contacts.wallFoot (v.port p) above ≤ 4 * (word.length + 1) := by
  rw [v.finite_foot_coordinate p opened read above finite]
  have period : 0 < 4 * (word.length + 1) := by omega
  exact (rotated_bounds (stationOnBoundary_bounds opened).1 (Nat.mod_lt _ period)).2

/-- A finite wall contact uses the opened coordinate of its marker gap. -/
theorem Prepared.finite_contact_coordinate {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    {g : Fin (word.length + 1)} (above : Bool) (finite : m.wallGap above = some g)
    (contact : (v.port p).incidentWall above = false) :
    v.contacts.wallFoot (v.port p) above = rotated (4 * (word.length + 1)) origin (gapOnBoundary word g above) := by
  rw [v.finite_foot_coordinate p opened read above finite, contact]
  change rotated (4 * (word.length + 1)) origin (gapOnBoundary word g above % (4 * (word.length + 1))) = _
  rw [Nat.mod_eq_of_lt (gapOnBoundary_bounds word g above).1]

private theorem opened_station_ne_gap {word : List Junction} {exterior s : Fin (word.length + 2)} {o x : Nat}
    (opening : stationOnBoundary word exterior = some o) (station : openStation word exterior s = some x)
    (g : Fin (word.length + 1)) (above : Bool) :
    x ≠ rotated (4 * (word.length + 1)) o (gapOnBoundary word g above) := by
  intro same
  cases code : stationOnBoundary word s with
  | none => simp [openStation, opening, code] at station
  | some raw =>
    have ⟨bound, even⟩ := stationOnBoundary_bounds code
    have ⟨gapBound, odd⟩ := gapOnBoundary_bounds word g above
    have eq : rotated (4 * (word.length + 1)) o raw = x := by simpa [openStation, opening, code] using station
    have := rotated_injective (stationOnBoundary_bounds opening).1 bound gapBound (eq.trans same)
    omega

theorem opposite_gap_codes_ne {word : List Junction}
    (g h : Fin (word.length + 1)) (above : Bool) :
    gapOnBoundary word g above ≠ gapOnBoundary word h (!above) := by
  intro eq
  change onFace word.length (2 * g.val + 1) (wallFace g above) =
    onFace word.length (2 * h.val + 1) (wallFace h (!above)) at eq
  have same := gapOnFace_eq eq
  subst h
  have bound := g.isLt
  cases above <;> cases dir : goingRight word g.val <;> simp [wallFace, onFace, dir] at eq <;> omega

/-- Opposite finite wall feet of different stations have different
boundary codes. -/
theorem Prepared.opposite_finite_feet_ne {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    (different : v.candidate.station ≠ u.candidate.station)
    {a b : Mouth word.length} (vRead : mouth word v.state.gluing (v.port p) = some a)
    (uRead : mouth word u.state.gluing (u.port q) = some b)
    {g h : Fin (word.length + 1)} (above : Bool)
    (vGap : a.wallGap above = some g) (uGap : b.wallGap (!above) = some h) :
    v.contacts.wallFoot (v.port p) above ≠ u.contacts.wallFoot (u.port q) (!above) := by
  have vStation := ExteriorCandidate.openContacts_station_eq v.contacts_eq
  have uStation := ExteriorCandidate.openContacts_station_eq u.contacts_eq
  cases hv : (v.port p).incidentWall above <;> cases hu : (u.port q).incidentWall (!above)
  · rw [v.finite_contact_coordinate p opened vRead above vGap hv,
      u.finite_contact_coordinate q opened uRead (!above) uGap hu]
    exact fun eq => opposite_gap_codes_ne g h above (rotated_injective (stationOnBoundary_bounds opened).1
      (gapOnBoundary_bounds word g above).1 (gapOnBoundary_bounds word h (!above)).1 eq)
  · rw [v.finite_contact_coordinate p opened vRead above vGap hv, OpenCut.wallFoot_of_incident _ _ _ hu]
    exact (opened_station_ne_gap opened uStation g above).symm
  · rw [OpenCut.wallFoot_of_incident _ _ _ hv, u.finite_contact_coordinate q opened uRead (!above) uGap hu]
    exact opened_station_ne_gap opened vStation h (!above)
  · rw [OpenCut.wallFoot_of_incident _ _ _ hv, OpenCut.wallFoot_of_incident _ _ _ hu]
    intro eq
    rw [eq] at vStation
    exact different (openStation_injective vStation uStation)

/-- An unbounded mouth wall uses the exterior coordinate for its face. -/
theorem Prepared.exterior_foot_coordinate {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    (other : v.candidate.station ≠ exterior)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (above : Bool) (infinite : m.wallGap above = none) :
    ∃ rank, v.candidate.rank? = some rank ∧ rank < word.length + 2 ∧
      v.contacts.wallFoot (v.port p) above = (if above then 4 * (word.length + 1) + 1 + rank
        else 4 * (word.length + 1) + 2 * (word.length + 2) - rank) := by
  have recorded (missing : v.candidate.gluing.topGap = none ∨ v.candidate.gluing.bottomGap = none) :
      ∃ rank, v.candidate.rank? = some rank := by
    rcases missing with h | h
    · simp [ExteriorCandidate.rank?, h]
    · simp [ExteriorCandidate.rank?, h]
      split <;> simp
  cases incident : incidentGaps word v.state.gluing.station with
  | none => simp [mouth, incident] at read
  | some gaps =>
    obtain ⟨dir, up, down⟩ := gaps
    cases kind : v.port p <;> cases above <;>
      simp [mouth, incident, kind] at read <;> subst m <;>
      simp [Mouth.wallGap] at infinite
    all_goals
      have absent : v.candidate.gluing.topGap = none ∨ v.candidate.gluing.bottomGap = none := by
        first | exact Or.inl infinite | exact Or.inr infinite
      obtain ⟨rank, h⟩ := recorded absent
      obtain ⟨bound, top, bottom⟩ := ExteriorCandidate.openContacts_exterior_rank
        v.contacts_eq opened other rank h
      refine ⟨rank, h, bound, ?_⟩
      simp [OpenCut.wallFoot, OpenCut.portFeet]
      first | exact top infinite | exact bottom infinite

/-- Every foot of a nonopening cut has a coordinate beyond the start
of the opened boundary. -/
theorem Prepared.wallFoot_above_opening {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) (above : Bool) (other : v.candidate.station ≠ exterior) :
    1 < v.contacts.wallFoot (v.port p) above := by
  obtain ⟨s, u, l⟩ := ExteriorCandidate.openContacts_other_bounds v.contacts_eq other
  cases (v.port p) <;> cases above <;> first | exact s.1 | exact u.1 | exact l.1

/-- The two ends of a finite wall in a checked strip read in the
physical boundary order after opening. No other station occurs strictly
between their boundary codes. -/
theorem PortStrip.finite_foot_interval {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftGap : strip.left.wallGap above = some l) (rightGap : strip.right.wallGap above = some r) :
    let a := v.contacts.wallFoot (v.port p) above
    let b := u.contacts.wallFoot (u.port q) above
    (if above then a ≤ b else b ≤ a) ∧
      (∀ {s x}, openStation word exterior s = some x → x ∉ Set.uIoo a b) ∧
      (∀ {o} (_ : stationOnBoundary word exterior = some o) {g face},
        rotated (4 * (word.length + 1)) o (gapOnBoundary word g face) ∈ Set.uIoo a b →
        runNumber word g.val = runNumber word l.val ∧ face = above) ∧
      ∀ {o} (_ : stationOnBoundary word exterior = some o) {x : Nat}, x ≤ 4 * (word.length + 1) →
        (rotated (4 * (word.length + 1)) o x ∈ Set.uIoo a b ↔
          x ∈ Set.uIoo (rawWallPosition l true ((v.port p).incidentWall above) above)
            (rawWallPosition r false ((u.port q).incidentWall above) above)) := by
  let L := rawWallPosition l true ((v.port p).incidentWall above) above
  let R := rawWallPosition r false ((u.port q).incidentWall above) above
  let period := 4 * (word.length + 1)
  dsimp only
  have span : WallSpan word (strip.left.wallGap above) (strip.right.wallGap above) := by
    cases above
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  rw [leftGap, rightGap] at span
  obtain ⟨dirL, dirR, _, _⟩ := readStrip_fields strip.read
  cases origin : stationOnBoundary word exterior with
  | none =>
    have prepared := v.contacts_eq
    simp [ExteriorCandidate.openContacts, origin] at prepared
  | some o =>
    have codeL := v.finite_foot_coordinate p origin vMouth above leftGap
    have codeR := u.finite_foot_coordinate q origin uMouth above rightGap
    rw [dirL] at codeL
    rw [dirR] at codeR
    change v.contacts.wallFoot (v.port p) above = rotated period o (L % period) at codeL
    change u.contacts.wallFoot (u.port q) above = rotated period o (R % period) at codeR
    have boundL : L ≤ period := rawWallPosition_bound _ _ _ _
    have boundR : R ≤ period := rawWallPosition_bound _ _ _ _
    have originBound : o < period := (stationOnBoundary_bounds origin).1
    have notL : L % period ≠ o := by
      intro same
      have pos := v.wallFoot_above_opening p above vOther
      simp [codeL, same, rotated] at pos
    have notR : R % period ≠ o := by
      intro same
      have pos := u.wallFoot_above_opening q above uOther
      simp [codeR, same, rotated] at pos
    rw [rotated_mod_of_ne originBound boundL notL] at codeL
    rw [rotated_mod_of_ne originBound boundR notR] at codeR
    have neL : o ≠ L := fun eq => notL (by rw [← eq, Nat.mod_eq_of_lt originBound])
    have neR : o ≠ R := fun eq => notR (by rw [← eq, Nat.mod_eq_of_lt originBound])
    have noStation {s x} (station : stationOnBoundary word s = some x) : x ∉ Set.uIoo L R :=
      rawWallPosition_no_station span _ _ _ station
    have raw := rawWallPosition_order span ((v.port p).incidentWall above) ((u.port q).incidentWall above) above
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [codeL, codeR]
      cases above
      · exact (rotated_le_iff originBound neR neL (by simpa [Set.uIoo_comm] using noStation origin)).mpr raw
      · exact (rotated_le_iff originBound neL neR (noStation origin)).mpr raw
    · intro s x station inside
      cases rawCode : stationOnBoundary word s with
      | none => simp [openStation, origin, rawCode] at station
      | some k =>
        have eq : rotated period o k = x := by simpa [openStation, origin, rawCode, period] using station
        rw [← eq, codeL, codeR] at inside
        have insideRaw := (rotated_uIoo_iff boundL boundR (stationOnBoundary_bounds rawCode).1.le
          originBound neL neR (noStation origin)).mp inside
        exact noStation rawCode insideRaw
    · intro origin' h g face inside
      have eq : o = origin' := Option.some.inj h
      subst origin'
      rw [codeL, codeR] at inside
      have insideRaw := (rotated_uIoo_iff boundL boundR (gapOnBoundary_bounds word g face).1.le
        originBound neL neR (noStation origin)).mp inside
      exact rawWallPosition_gap_between span _ _ _ insideRaw
    · intro origin' h x bound
      have eq : o = origin' := Option.some.inj h
      subst origin'
      rw [codeL, codeR]
      exact rotated_uIoo_iff boundL boundR bound originBound neL neR (noStation origin)

private theorem opposite_finite_foot_outside {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {origin : Nat}
    (opened : stationOnBoundary word exterior = some origin)
    {m : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (above : Bool) {g : Fin (word.length + 1)} (finite : m.wallGap (!above) = some g) {a b : Nat}
    (noStation : ∀ {s x}, openStation word exterior s = some x → x ∉ Set.uIoo a b)
    (faceOfGap : ∀ {g face}, rotated (4 * (word.length + 1)) origin (gapOnBoundary word g face) ∈
      Set.uIoo a b → face = above) : v.contacts.wallFoot (v.port p) (!above) ∉ Set.uIoo a b := by
  intro inside
  cases incident : (v.port p).incidentWall (!above)
  · rw [v.finite_contact_coordinate p opened read (!above) finite incident] at inside
    have bad := faceOfGap inside
    cases above <;> contradiction
  · rw [OpenCut.wallFoot_of_incident _ _ _ incident] at inside
    exact noStation (ExteriorCandidate.openContacts_station_eq v.contacts_eq) inside

/-- The four feet of a strip with two finite walls occur in physical
wall order on the opened boundary. -/
theorem PortStrip.finite_wall_order {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    (different : v.candidate.station ≠ u.candidate.station)
    {lBottom rBottom lTop rTop : Fin (word.length + 1)}
    (leftBottom : strip.left.wallGap true = some lBottom) (rightBottom : strip.right.wallGap true = some rBottom)
    (leftTop : strip.left.wallGap false = some lTop) (rightTop : strip.right.wallGap false = some rTop) :
    BoundaryCut.StripOrder (v.contacts.portFeet (v.port p)).2 (u.contacts.portFeet (u.port q)).2
      (u.contacts.portFeet (u.port q)).1 (v.contacts.portFeet (v.port p)).1 := by
  have bottom := strip.finite_foot_interval v u p q vMouth uMouth vOther uOther true leftBottom rightBottom
  have top := strip.finite_foot_interval v u p q vMouth uMouth vOther uOther false leftTop rightTop
  cases opened : stationOnBoundary word exterior with
  | none =>
    have prepared := v.contacts_eq
    simp [ExteriorCandidate.openContacts, opened] at prepared
  | some o =>
    have feet (c : Prepared word exterior) (k : Fin 3) :
        (c.contacts.portFeet (c.port k)).2 ≠ (c.contacts.portFeet (c.port k)).1 := by
      have cut := c.cut.start_ne_stop k
      rcases c.port_feet k with ⟨start, stop⟩ | ⟨start, stop⟩
      · rw [start, stop] at cut
        exact cut.symm
      · rwa [start, stop] at cut
    have separate := v.opposite_finite_feet_ne u p q opened different vMouth uMouth true leftBottom rightTop
    have topOutside (x : Prepared word exterior) (k : Fin 3) {m : Mouth word.length}
        (read : mouth word x.state.gluing (x.port k) = some m) {g : Fin (word.length + 1)}
        (gap : m.wallGap false = some g) :
        (x.contacts.portFeet (x.port k)).1 ∉ Set.uIoo (v.contacts.portFeet (v.port p)).2
          (u.contacts.portFeet (u.port q)).2 :=
      opposite_finite_foot_outside x k opened read true gap bottom.2.1
        (fun inside => (bottom.2.2.1 opened inside).2)
    have bottomOutside :
        (v.contacts.portFeet (v.port p)).2 ∉ Set.uIoo (v.contacts.portFeet (v.port p)).1
          (u.contacts.portFeet (u.port q)).1 :=
      opposite_finite_foot_outside v p opened vMouth false leftBottom top.2.1
        (fun inside => (top.2.2.1 opened inside).2)
    have interval {a b x : Nat} (order : a ≤ b) (inside : BoundaryCut.CircInterior a b x) :
        x ∈ Set.uIoo a b := by
      simp [BoundaryCut.CircInterior, order] at inside
      exact Set.Ioo_subset_uIoo inside
    apply BoundaryCut.stripOrder_of_empty (feet v p) (feet u q) separate
    · exact fun h => topOutside u q uMouth rightTop (interval bottom.1 h)
    · exact fun h => topOutside v p vMouth leftTop (interval bottom.1 h)
    · intro h
      have inside : (v.contacts.portFeet (v.port p)).2 ∈ Set.uIoo
          (u.contacts.portFeet (u.port q)).1 (v.contacts.portFeet (v.port p)).1 := interval top.1 h
      rw [Set.uIoo_comm] at inside
      exact bottomOutside inside

/-- On an unbounded wall the checked exterior ranks determine the
relative order of the two exterior feet. -/
theorem PortStrip.exterior_foot_interval {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    (above : Bool) (leftGap : strip.left.wallGap above = none) (rightGap : strip.right.wallGap above = none)
    (ranks : ∀ i j, v.candidate.rank? = some i → u.candidate.rank? = some j → i < j) :
    let a := v.contacts.wallFoot (v.port p) above
    let b := u.contacts.wallFoot (u.port q) above
    4 * (word.length + 1) < a ∧ 4 * (word.length + 1) < b ∧ (if above then a < b else b < a) := by
  cases origin : stationOnBoundary word exterior with
  | none =>
    have prepared := v.contacts_eq
    simp [ExteriorCandidate.openContacts, origin] at prepared
  | some o =>
    obtain ⟨i, iRank, ib, a⟩ := v.exterior_foot_coordinate p origin vOther vMouth above leftGap
    obtain ⟨j, jRank, jb, b⟩ := u.exterior_foot_coordinate q origin uOther uMouth above rightGap
    have before := ranks i j iRank jRank
    dsimp only
    rw [a, b]
    cases above <;> simp <;> omega

/-- A strip with one finite wall and one exterior wall has the physical
cyclic order of its four feet. -/
theorem PortStrip.mixed_wall_order {word : List Junction} {exterior : Fin (word.length + 2)}
    (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    (above : Bool) (ext : strip.left.wallGap above = none)
    {g : Fin (word.length + 1)} (fin : strip.left.wallGap (!above) = some g)
    (ranks : ∀ i j, v.candidate.rank? = some i → u.candidate.rank? = some j → i < j) :
    BoundaryCut.StripOrder (v.contacts.portFeet (v.port p)).2 (u.contacts.portFeet (u.port q)).2
      (u.contacts.portFeet (u.port q)).1 (v.contacts.portFeet (v.port p)).1 := by
  have span (a : Bool) : WallSpan word (strip.left.wallGap a) (strip.right.wallGap a) := by
    cases a
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  have exteriorWall := span above
  have finiteWall := span (!above)
  rw [ext] at exteriorWall
  rw [fin] at finiteWall
  have rightExt : strip.right.wallGap above = none := by
    cases h : strip.right.wallGap above <;> simp [WallSpan, h] at exteriorWall ⊢
  obtain ⟨r, rightFin⟩ : ∃ r, strip.right.wallGap (!above) = some r := by
    cases h : strip.right.wallGap (!above) <;> simp [WallSpan, h] at finiteWall ⊢
  obtain ⟨av, bu, orderE⟩ := strip.exterior_foot_interval v u p q vMouth uMouth vOther uOther
    above ext rightExt ranks
  have orderF := (strip.finite_foot_interval v u p q vMouth uMouth vOther uOther (!above) fin rightFin).1
  cases origin : stationOnBoundary word exterior with
  | none =>
    have prepared := v.contacts_eq
    simp [ExteriorCandidate.openContacts, origin] at prepared
  | some o =>
    have cv := v.finite_foot_le_period p origin vMouth (!above) fin
    have du := u.finite_foot_le_period q origin uMouth (!above) rightFin
    cases above <;> simp [OpenCut.wallFoot, BoundaryCut.StripOrder] at av bu orderE orderF cv du ⊢ <;> omega

/-- An arc facing another cut has a finite bounding wall. The port
with two unbounded walls is an exterior cap. -/
theorem Prepared.mouth_has_finite_wall {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) {v u : Fin vertices} {p : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    {m : Mouth word.length} (read : mouth word (candidate v).state.gluing ((candidate v).port p) = some m) :
    ∃ above, (m.wallGap above).isSome = true := by
  have root := ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq
  have inner := (BoundaryCut.stationSeparation_eq_some.mp out).2
  by_contra zeroWall
  have both (a : Bool) : m.wallGap a = none := by
    cases h : m.wallGap a with
    | none => rfl
    | some g => exact (zeroWall ⟨a, by simp [h]⟩).elim
  have top := both false
  have bottom := both true
  let c := candidate v
  cases seen : incidentGaps word c.state.gluing.station with
  | none =>
    change mouth word c.state.gluing (c.port p) = some m at read
    simp [mouth, seen] at read
  | some fields =>
    obtain ⟨dir, up, down⟩ := fields
    change mouth word c.state.gluing (c.port p) = some m at read
    cases kind : c.port p <;> simp [mouth, seen, kind] at read <;> subst m <;>
      simp [Mouth.wallGap] at top bottom
    exact c.exteriorCap_no_stations top bottom (Or.inl kind) root inner

/-- The rank test orders the exterior feet in physical order regardless
of which direction the edge was checked in the recurrence. -/
private theorem edge_rank_ascending {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q)
    (checked : edge candidate v u = true ∨ edge candidate u v = true)
    {a b : Mouth word.length}
    (vRead : mouth word (candidate v).state.gluing ((candidate v).port p) = some a)
    (uRead : mouth word (candidate u).state.gluing ((candidate u).port q) = some b)
    (right : a.rightward = true) (left : b.rightward = false) :
    ∀ i j, (candidate v).candidate.rank? = some i → (candidate u).candidate.rank? = some j → i < j := by
  intro i j rankV rankU
  rcases checked with checked | checked
  · simp only [edge, out, back, rankV, rankU, vRead, right, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at checked
    exact checked.1
  · simp only [edge, out, back, rankV, rankU, uRead, left, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at checked
    exact checked.1

/-- A checked edge away from the opening joins its two ports in the
physical order of its walls. -/
theorem edge_physical_wall_order_away {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q)
    (checked : edge candidate v u = true ∨ edge candidate u v = true)
    (strip : PortStrip word (candidate v).state (candidate u).state ((candidate v).port p) ((candidate u).port q))
    (vMouth : mouth word (candidate v).state.gluing ((candidate v).port p) = some strip.left)
    (uMouth : mouth word (candidate u).state.gluing ((candidate u).port q) = some strip.right)
    (vOther : (candidate v).candidate.station ≠ exterior) (uOther : (candidate u).candidate.station ≠ exterior) :
    BoundaryCut.StripOrder ((candidate v).contacts.portFeet ((candidate v).port p)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).1
      ((candidate v).contacts.portFeet ((candidate v).port p)).1 := by
  obtain ⟨right, left, _, _⟩ := readStrip_fields strip.read
  have ascending := edge_rank_ascending candidate out back checked vMouth uMouth right left
  cases top : strip.left.wallGap false with
  | none =>
    cases bottom : strip.left.wallGap true with
    | none =>
      obtain ⟨side, present⟩ := Prepared.mouth_has_finite_wall candidate out vMouth
      cases side <;> simp [top, bottom] at present
    | some g =>
      exact strip.mixed_wall_order (candidate v) (candidate u) p q vMouth uMouth vOther uOther false top bottom ascending
  | some g =>
    cases bottom : strip.left.wallGap true with
    | none =>
      exact strip.mixed_wall_order (candidate v) (candidate u) p q vMouth uMouth vOther uOther true bottom top ascending
    | some h =>
      obtain ⟨topSpan, bottomSpan⟩ := strip.wall_spans
      have topSpan : WallSpan word (strip.left.wallGap false) (strip.right.wallGap false) := topSpan
      have bottomSpan : WallSpan word (strip.left.wallGap true) (strip.right.wallGap true) := bottomSpan
      rw [top] at topSpan
      rw [bottom] at bottomSpan
      obtain ⟨r, topR⟩ : ∃ r, strip.right.wallGap false = some r := by
        cases hx : strip.right.wallGap false <;> simp [WallSpan, hx] at topSpan ⊢
      obtain ⟨s, bottomR⟩ : ∃ s, strip.right.wallGap true = some s := by
        cases hx : strip.right.wallGap true <;> simp [WallSpan, hx] at bottomSpan ⊢
      have different := (separation_distinguishes candidate).other back
      exact strip.finite_wall_order (candidate v) (candidate u) p q vMouth uMouth vOther uOther different
        bottom bottomR top topR

/-- The upper port at the opening has a finite lower wall and an
unbounded upper wall, and its upper wall starts at the last exterior
coordinate. -/
private theorem opening_edge_wall_order {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (vRoot : (candidate v).candidate.station = exterior)
    (strip : PortStrip word (candidate v).state (candidate u).state ((candidate v).port p) ((candidate u).port q))
    (vMouth : mouth word (candidate v).state.gluing ((candidate v).port p) = some strip.left)
    (uMouth : mouth word (candidate u).state.gluing ((candidate u).port q) = some strip.right) :
    BoundaryCut.StripOrder ((candidate v).contacts.portFeet ((candidate v).port p)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).1
      ((candidate v).contacts.portFeet ((candidate v).port p)).1 := by
  let root := candidate v
  let other := candidate u
  have kind := separation_at_opening candidate vRoot out
  have different : other.candidate.station ≠ exterior := fun same =>
    (separation_distinguishes candidate).other out (same.trans vRoot.symm)
  cases opened : stationOnBoundary word exterior with
  | none =>
    have prepared := root.contacts_eq
    simp [ExteriorCandidate.openContacts, opened] at prepared
  | some o =>
    have contacts := ExteriorCandidate.openContacts_at_opening root.contacts_eq vRoot
    have upper := (ExteriorCandidate.openContacts_opening_no_finite root.contacts_eq opened vRoot).1
    have leftWalls : strip.left.upper = none ∧ ∃ g, strip.left.lower = some g := by
      cases h : incidentGaps word root.state.gluing.station with
      | none =>
        change mouth word root.state.gluing (root.port p) = some strip.left at vMouth
        simp [mouth, h] at vMouth
      | some fields =>
        obtain ⟨dir, up, down⟩ := fields
        change root.port p = .upper at kind
        change mouth word root.state.gluing (root.port p) = some strip.left at vMouth
        simp [mouth, h, kind] at vMouth
        rw [← vMouth]
        exact ⟨upper, ⟨up, rfl⟩⟩
    obtain ⟨topL, g, botL⟩ := leftWalls
    obtain ⟨topSpan, botSpan⟩ := strip.wall_spans
    rw [topL] at topSpan
    rw [botL] at botSpan
    have topR : strip.right.wallGap false = none := by
      change strip.right.upper = none
      cases h : strip.right.upper <;> simp [WallSpan, h] at topSpan ⊢
    obtain ⟨r, botR⟩ : ∃ r, strip.right.wallGap true = some r := by
      change ∃ r, strip.right.lower = some r
      cases h : strip.right.lower <;> simp [WallSpan, h] at botSpan ⊢
    obtain ⟨rank, _, rankBound, upperCoord⟩ := other.exterior_foot_coordinate q opened different uMouth false topR
    have lowerCoord := other.finite_foot_le_period q opened uMouth true botR
    have lowerPos := other.wallFoot_above_opening q true different
    change root.port p = .upper at kind
    change BoundaryCut.StripOrder (root.contacts.portFeet (root.port p)).2 (other.contacts.portFeet (other.port q)).2
      (other.contacts.portFeet (other.port q)).1 (root.contacts.portFeet (root.port p)).1
    change 1 < (other.contacts.portFeet (other.port q)).2 at lowerPos
    change (other.contacts.portFeet (other.port q)).2 ≤ 4 * (word.length + 1) at lowerCoord
    change (other.contacts.portFeet (other.port q)).1 =
      4 * (word.length + 1) + 2 * (word.length + 2) - rank at upperCoord
    rw [kind, contacts]
    change BoundaryCut.StripOrder 1 (other.contacts.portFeet (other.port q)).2
      (other.contacts.portFeet (other.port q)).1 (4 * (word.length + 1) + 2 * (word.length + 2))
    rw [upperCoord]
    exact Or.inl ⟨lowerPos.le, by omega, Nat.sub_le _ _⟩

/-- Every accepted edge, oriented by its two checked mouths, has
physically ordered wall feet. -/
theorem edge_physical_wall_order {word : List Junction} {exterior : Fin (word.length + 2)}
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (openingRight : stationFacesRight word exterior = true)
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q)
    (checked : edge candidate v u = true ∨ edge candidate u v = true)
    (strip : PortStrip word (candidate v).state (candidate u).state ((candidate v).port p) ((candidate u).port q))
    (vMouth : mouth word (candidate v).state.gluing ((candidate v).port p) = some strip.left)
    (uMouth : mouth word (candidate u).state.gluing ((candidate u).port q) = some strip.right) :
    BoundaryCut.StripOrder ((candidate v).contacts.portFeet ((candidate v).port p)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).2
      ((candidate u).contacts.portFeet ((candidate u).port q)).1
      ((candidate v).contacts.portFeet ((candidate v).port p)).1 := by
  by_cases root : (candidate v).candidate.station = exterior
  · exact opening_edge_wall_order candidate out root strip vMouth uMouth
  by_cases atRight : (candidate u).candidate.station = exterior
  · have dir := (readStrip_fields strip.read).2.1
    have kind := separation_at_opening candidate atRight back
    change mouth word (candidate u).state.gluing ((candidate u).port q) = some strip.right at uMouth
    change (candidate u).state.gluing.station = exterior at atRight
    cases incident : incidentGaps word exterior with
    | none => simp [stationFacesRight, incident] at openingRight
    | some fields =>
      obtain ⟨side, up, lower⟩ := fields
      have sideTrue : side = true := by simpa [stationFacesRight, incident] using openingRight
      simp [mouth, atRight, kind, incident, sideTrue] at uMouth
      rw [← uMouth] at dir
      contradiction
  · exact edge_physical_wall_order_away candidate out back checked strip vMouth uMouth root atRight

/-- The cyclic order of a cut agrees with the direction of the incident
runs of its station. -/
def Prepared.Oriented {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : Prop :=
  if stationFacesRight word v.candidate.station then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder

/-- Checking the start foot of one port suffices to fix the orientation
of the entire cut. -/
theorem Prepared.oriented_iff_mouth {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) (p : Fin 3) {m : Mouth word.length}
    (read : mouth word v.state.gluing (v.port p) = some m) :
    v.Oriented ↔ v.cut.start p =
      (if m.rightward then (v.contacts.portFeet (v.port p)).2 else (v.contacts.portFeet (v.port p)).1) := by
  let d := stationFacesRight word v.candidate.station
  have direction : m.rightward = if v.port p = .opposite then !d else d := by
    cases h : incidentGaps word v.state.gluing.station with
    | none => simp [mouth, h] at read
    | some fields =>
      obtain ⟨side, up, down⟩ := fields
      have hs : d = side := by
        change stationFacesRight word v.state.gluing.station = side
        simp [stationFacesRight, h]
      cases port : v.port p <;> simp [mouth, h, port] at read <;> simp [← read, hs]
  have distinct : (v.contacts.portFeet (v.port p)).1 ≠ (v.contacts.portFeet (v.port p)).2 := by
    have endpoints := v.cut.start_ne_stop p
    rcases v.port_feet p with ⟨s, t⟩ | ⟨s, t⟩
    · rwa [s, t] at endpoints
    · rw [s, t] at endpoints
      exact endpoints.symm
  constructor
  · intro order
    rw [direction]
    exact (v.port_directed p d order).1
  · intro correct
    by_contra bad
    have opposite : if !d then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder := by
      change ¬ (if d then v.contacts.rightwardOrder else ¬ v.contacts.rightwardOrder) at bad
      cases h : d <;> simpa [h] using bad
    have flip : (if v.port p = .opposite then !(!d) else !d) = !m.rightward := by
      rw [direction]
      cases (v.port p) <;> simp
    have wrong := (v.port_directed p (!d) opposite).1
    rw [flip] at wrong
    cases h : m.rightward <;> simp [h] at wrong correct
    · exact distinct (correct.symm.trans wrong)
    · exact distinct (wrong.symm.trans correct)

/-- All cuts of an accepted tree have the cyclic order prescribed by
the junction word. The orientation propagates from the exterior opening
through the physical wall order of each checked edge. -/
theorem accepted_cut_orientation {word : List Junction} {exterior : Fin (word.length + 2)}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t) :
    ∀ v, t.Contains v → ((Prepared.all word exterior).get v).Oriented := by
  apply accepted_cut_induction capOK valid Prepared.Oriented
  · intro v root right
    have coords := ExteriorCandidate.openContacts_at_opening v.contacts_eq root
    simp [Prepared.Oriented, root, right, coords, OpenCut.rightwardOrder]
    omega
  · dsimp only
    intro v u p q right out back checked oriented
    let candidates := (Prepared.all word exterior).get
    let a := candidates v
    let b := candidates u
    obtain ⟨strip⟩ := edge_portStrip candidates out back checked
    have walls := BoundaryCut.JoinedByWalls.of_mutual (BoundaryCut.stationSeparation_eq_some.mp out).1
      (BoundaryCut.stationSeparation_eq_some.mp back).1
    obtain ⟨leftward, rightward, _, _⟩ := readStrip_fields strip.read
    rcases strip.mouths with ⟨vLeft, uRight, _, _⟩ | ⟨vRight, uLeft, _, _⟩
    · have feet := edge_physical_wall_order candidates right out back (.inl checked) strip vLeft uRight
      have first := (a.oriented_iff_mouth p vLeft).mp oriented
      have second := (a.port_orientation_iff b p q walls feet).mp (by simpa [leftward] using first)
      exact (b.oriented_iff_mouth q uRight).mpr (by simpa [rightward] using second)
    · have feet := edge_physical_wall_order candidates right back out (.inr checked) strip.swap uLeft vRight
      have second := (a.oriented_iff_mouth p vRight).mp oriented
      have first := (b.port_orientation_iff a q p walls.symm feet).mpr (by simpa [rightward] using second)
      exact (b.oriented_iff_mouth q uLeft).mpr (by simpa [leftward] using first)

end MapFolding.GluingCandidate
