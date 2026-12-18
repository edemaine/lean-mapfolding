import MapFolding.DiagramTransition

/-! The ports of the candidate read from a diagram station refer to the
same boundary runs and prefix states as the station's geometric ports. -/

namespace MapFolding.RayDiagram

open GluingCandidate RayMatching

/-- The upper run incident to a station. -/
def Site.upperIncident : Site → Run
  | .start r | .finish r => r
  | .turn a b => if b.height < a.height then a else b

/-- The lower run incident to a station. -/
def Site.lowerIncident : Site → Run
  | .start r | .finish r => r
  | .turn a b => if b.height < a.height then b else a

/-- Whether the incident runs extend to the right of a station. -/
def Site.incidentRightward : Site → Bool
  | .start r => r.forward
  | .finish r | .turn r _ => !r.forward

private theorem gapIndex_append {pre rest : List Run} {r : Run} (absent : r ∉ pre) (x : Nat) :
    gapIndex r x (pre ++ rest) = (gapIndex r x rest).map (fun j => runOffset pre + j) := by
  induction pre with
  | nil => cases eq : gapIndex r x rest <;> simp [eq, runOffset]
  | cons a pre ih =>
    have diff : a ≠ r := fun eq => absent (List.mem_cons.mpr (Or.inl eq.symm))
    have tail : r ∉ pre := fun hit => absent (List.mem_cons_of_mem _ hit)
    rw [List.cons_append, gapIndex, ite_eq_right diff, ih tail]
    cases gapIndex r x rest <;> simp [runOffset, Nat.add_assoc]

private theorem word_cons_cons (r next : Run) (tail : List Run) :
    word (r :: next :: tail) =
      (r.marks.map (fun (_, mark) => if mark = .north then Junction.north else .south) ++
        [if r.height > next.height then .east else .west]) ++ word (next :: tail) := by
  simp [word, List.append_assoc]

private theorem word_drop_offset (pre : List Run) (a : Run) (rs : List Run) :
    (word (pre ++ a :: rs)).drop (runOffset pre) = word (a :: rs) := by
  induction pre with
  | nil => rfl
  | cons r pre ih =>
    have nonempty : pre ++ a :: rs ≠ [] := by simp
    obtain ⟨next, tail, eq⟩ := List.exists_cons_of_ne_nil nonempty
    rw [List.cons_append, eq, word_cons_cons, runOffset, List.drop_append]
    have size : (r.marks.map (fun m : Mark => if m.2 = Ray.north then Junction.north else .south) ++
        [if r.height > next.height then Junction.east else .west]).length = r.marks.length + 1 := by simp
    rw [List.drop_of_length_le (by rw [size]; omega), List.nil_append, size,
      Nat.add_sub_cancel_left, ← eq, ih]

private theorem word_length_offset (pre : List Run) (a : Run) (rs : List Run) :
    (word (pre ++ a :: rs)).length = runOffset pre + (word (a :: rs)).length := by
  induction pre with
  | nil => simp [runOffset]
  | cons r pre ih =>
    have nonempty : pre ++ a :: rs ≠ [] := by simp
    obtain ⟨next, tail, eq⟩ := List.exists_cons_of_ne_nil nonempty
    rw [List.cons_append, eq, word_cons_cons]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, runOffset]
    rw [← eq, ih]
    omega

private theorem word_turn_at (pre : List Run) (a b : Run) (rs : List Run) :
    (word (pre ++ a :: b :: rs))[runOffset pre + a.marks.length]? =
      some (if b.height < a.height then .east else .west) := by
  have atTurn : (word (a :: b :: rs))[a.marks.length]? =
      some (if b.height < a.height then Junction.east else .west) := by
    simp only [word, List.getElem?_append, List.length_map]
    simp
  rw [← word_drop_offset pre a (b :: rs), List.getElem?_drop] at atTurn
  simpa [Nat.add_comm] using atTurn

private theorem runs_nodup {runs : List Run} (valid : check runs = true) : runs.Nodup := by
  have pair : (runs.map Run.height).Pairwise (· ≠ ·) := heights_nodup_of_check valid
  exact (List.pairwise_map.mp pair).imp (fun different same => different (congrArg Run.height same))

private theorem run_not_in_prefix {pre : List Run} {a : Run} {rs : List Run}
    (nodup : (pre ++ a :: rs).Nodup) : a ∉ pre := by
  intro mem
  have pair : (pre ++ a :: rs).Pairwise (· ≠ ·) := nodup
  exact (List.pairwise_append.mp pair).2.2 a mem a List.mem_cons_self rfl

private theorem runOffset_snoc (pre : List Run) (a : Run) :
    runOffset (pre ++ [a]) = runOffset pre + a.marks.length + 1 := by
  induction pre with
  | nil => simp [runOffset]
  | cons r rs ih => simp [runOffset, ih, Nat.add_assoc]

private theorem lookup_start {runs : List Run} {a : Run} (valid : check runs = true)
    {s : Fin ((word runs).length + 2)} (index : s.val = 0) (runs_eq : ∃ rest, runs = a :: rest) :
    incidentGaps (word runs) s = some (a.forward, 0, 0) ∧ gapIndex a a.start runs = some 0 := by
  obtain ⟨rs, rfl⟩ := runs_eq
  have order := List.all_eq_true.mp (ordered_of_check valid) a List.mem_cons_self
  have site : gapIndex a a.start (a :: rs) = some 0 := by simp [gapIndex, a.gapOnRun_start order]
  have heading := goingRight_of_gapIndex valid List.mem_cons_self site
  simp [goingRight] at heading
  exact ⟨by simp [incidentGaps, index, ← heading], site⟩

private theorem lookup_finish {runs : List Run} {a : Run} (valid : check runs = true)
    {s : Fin ((word runs).length + 2)} (index : s.val = (word runs).length + 1)
    (runs_eq : ∃ pre, runs = pre ++ [a]) :
    let last := Fin.last (word runs).length
    incidentGaps (word runs) s = some (!a.forward, last, last) ∧
      gapIndex a a.finish runs = some last.val := by
  obtain ⟨pre, rfl⟩ := runs_eq
  have aMem := List.mem_append_right pre (show a ∈ [a] from List.mem_cons_self)
  have order := List.all_eq_true.mp (ordered_of_check valid) a aMem
  have site : gapIndex a a.finish (pre ++ [a]) = some (word (pre ++ [a])).length := by
    rw [gapIndex_append (run_not_in_prefix (runs_nodup valid)), word_length_offset pre a []]
    simp [gapIndex, word, a.gapOnRun_finish order]
  have heading := goingRight_of_gapIndex valid aMem site
  exact ⟨by simp [incidentGaps, index, heading], site⟩

private theorem lookup_turn {runs : List Run} {a b : Run} (valid : check runs = true)
    {s : Fin ((word runs).length + 2)} {pre rest : List Run} (runs_eq : runs = pre ++ a :: b :: rest)
    (index : s.val = runOffset pre + a.marks.length + 1) :
    (gapIndex a a.finish runs = some (s.val - 1) ∧ gapIndex b a.finish runs = some s.val ∧
      (word runs)[s.val - 1]? = some (if b.height < a.height then .east else .west)) ∧
    (∃ u l, incidentGaps (word runs) s = some (!a.forward, u, l) ∧
      gapIndex (Site.upperIncident (.turn a b)) a.finish runs = some u.val ∧
      gapIndex (Site.lowerIncident (.turn a b)) a.finish runs = some l.val) := by
  have pair : (a, b) ∈ runs.zip runs.tail := (adjacent_iff ..).mpr ⟨pre, rest, runs_eq⟩
  have joined := joins_of_check valid pair
  have same : a.finish = b.start := by simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined; exact joined.1.1
  subst runs
  have aMem : a ∈ pre ++ a :: b :: rest := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ pre ++ a :: b :: rest := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have orders := List.all_eq_true.mp (ordered_of_check valid)
  have prior : gapIndex a a.finish (pre ++ a :: b :: rest) = some (s.val - 1) := by
    rw [gapIndex_append (run_not_in_prefix (runs_nodup valid)), gapIndex, ite_eq_left rfl,
      a.gapOnRun_finish (orders a aMem)]
    simp [index]
  have nodup : ((pre ++ [a]) ++ b :: rest).Nodup := by simpa [List.append_assoc] using runs_nodup valid
  have after : gapIndex b a.finish (pre ++ a :: b :: rest) = some s.val := by
    rw [index, same, ← show (pre ++ [a]) ++ b :: rest = pre ++ a :: b :: rest from by simp [List.append_assoc],
      gapIndex_append (run_not_in_prefix nodup), gapIndex, ite_eq_left rfl, b.gapOnRun_start (orders b bMem)]
    simp [runOffset_snoc]
  have pos : s.val ≠ 0 := by omega
  have wordLen := word_length_offset pre a (b :: rest)
  have notEnd : s.val ≠ (word (pre ++ a :: b :: rest)).length + 1 := by
    simp only [word, List.length_append, List.length_map, List.length_singleton] at wordLen
    omega
  have code : (word (pre ++ a :: b :: rest))[s.val - 1]? =
      some (if b.height < a.height then Junction.east else .west) := by
    simpa [index] using word_turn_at pre a b rest
  have dir := goingRight_of_gapIndex valid aMem prior
  let u : Fin ((word (pre ++ a :: b :: rest)).length + 1) :=
    ⟨s.val - 1, Nat.lt_succ_of_le (gapIndex_bound prior)⟩
  let l : Fin ((word (pre ++ a :: b :: rest)).length + 1) :=
    ⟨s.val, Nat.lt_succ_of_le (gapIndex_bound after)⟩
  refine ⟨⟨prior, after, code⟩, ?_⟩
  by_cases east : b.height < a.height
  · refine ⟨u, l, ?_, by simpa [Site.upperIncident, east, u] using prior,
      by simpa [Site.lowerIncident, east, l] using after⟩
    simp [incidentGaps, pos, notEnd, code, east, dir, u, l]
  · refine ⟨l, u, ?_, by simpa [Site.upperIncident, east, l] using after,
      by simpa [Site.lowerIncident, east, u] using prior⟩
    simp [incidentGaps, pos, notEnd, code, east, dir, u, l]

/-- The word indices immediately before and after a turn belong to its
incoming and outgoing runs. -/
theorem indexedTurn_word_gaps {runs : List Run} (valid : check runs = true)
    {a b : Run} {i : Nat} (mem : (Site.turn a b, i) ∈ indexedSites runs) :
    gapIndex a a.finish runs = some (i - 1) ∧ gapIndex b a.finish runs = some i ∧
      (word runs)[i - 1]? = some (if b.height < a.height then .east else .west) := by
  obtain ⟨pre, post, eq, index⟩ := indexedSites_shape mem
  let s : Fin ((word runs).length + 2) := ⟨i, Nat.lt_succ_of_le (indexedSites_bound mem)⟩
  exact (lookup_turn valid (s := s) eq index).1

/-- A station's incident word gaps encode its upper and lower incident
runs, with the correct horizontal orientation. -/
theorem encodeSite_incidentGaps {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) :
    let g := encodeSite runs p
    let station := p.val.1
    ∃ u l, incidentGaps (word runs) g.station = some (station.incidentRightward, u, l) ∧
      gapIndex station.upperIncident station.x runs = some u.val ∧
      gapIndex station.lowerIncident station.x runs = some l.val := by
  obtain ⟨⟨s, i⟩, mem⟩ := p
  have shape := indexedSites_shape mem
  have number := encodeSite_station runs ⟨(s, i), mem⟩
  cases s with
  | start a =>
    obtain ⟨rs, index⟩ := shape
    obtain ⟨gap, code⟩ := lookup_start valid (number.trans index) rs
    exact ⟨0, 0, gap, code, code⟩
  | finish a =>
    obtain ⟨pre, runs_eq, index⟩ := shape
    have val : i = (word runs).length + 1 := by
      rw [index, runs_eq, word_length_offset pre a []]
      simp [word]
    obtain ⟨gap, code⟩ := lookup_finish valid (number.trans val) ⟨pre, runs_eq⟩
    exact ⟨Fin.last _, Fin.last _, gap, code, code⟩
  | turn a b =>
    obtain ⟨pre, rest, runs_eq, index⟩ := shape
    obtain ⟨u, l, gap, top, bottom⟩ := (lookup_turn valid runs_eq (number.trans index)).2
    exact ⟨u, l, gap, top, bottom⟩

/-- An encoded station is on the upper face of its upper incident run.
The adjacent gap comes after it at the traversal start, and before it at
the traversal finish. -/
theorem encodeSite_upperBoundary {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) :
    let s := p.val.1
    let station := (encodeSite runs p).station
    let r := s.upperIncident
    stationOnBoundary (word runs) station =
      some (onFace (word runs).length (2 * station.val) r.forward) ∧
    gapIndex r s.x runs = some (if s.x = r.start then station.val else station.val - 1) := by
  obtain ⟨⟨s, i⟩, mem⟩ := p
  let p : {p // p ∈ indexedSites runs} := ⟨(s, i), mem⟩
  let station := (encodeSite runs p).station
  change stationOnBoundary (word runs) station =
    some (onFace (word runs).length (2 * station.val) s.upperIncident.forward) ∧
    gapIndex s.upperIncident s.x runs = some (if s.x = s.upperIncident.start then station.val else station.val - 1)
  have number : station.val = i := rfl
  have nonzero (pos : 0 < station.val) : station ≠ 0 := fun h => by
    rw [h] at pos
    exact Nat.lt_irrefl 0 pos
  have shape := indexedSites_shape mem
  cases s with
  | start a =>
    obtain ⟨rs, index⟩ := shape
    have zero : station.val = 0 := number.trans index
    have z : station = 0 := Fin.ext zero
    obtain ⟨_, startGap⟩ := lookup_start valid zero rs
    obtain ⟨tail, runs_eq⟩ := rs
    have aMem : a ∈ runs := by simp [runs_eq]
    have forward : a.forward = true := by
      simpa [goingRight] using (goingRight_of_gapIndex valid aMem startGap).symm
    rw [z]
    exact ⟨by simp [Site.upperIncident, stationOnBoundary, onFace, forward],
      by simpa [Site.upperIncident, Site.x] using startGap⟩
  | finish a =>
    obtain ⟨pre, runs_eq, index⟩ := shape
    have last : station.val = (word runs).length + 1 := by
      rw [number, index, runs_eq, word_length_offset pre a []]
      simp [word]
    obtain ⟨_, finishGap⟩ := lookup_finish valid last ⟨pre, runs_eq⟩
    have aMem : a ∈ runs := by simp [runs_eq]
    have ordered := List.all_eq_true.mp (ordered_of_check valid) a aMem
    have endNe := (a.start_ne_finish ordered).symm
    refine ⟨?_, by simpa [Site.upperIncident, Site.x, endNe, last] using finishGap⟩
    have nz := nonzero (by omega)
    cases ha : a.forward
    · simp [stationOnBoundary, nz, last, Site.upperIncident, onFace, ha]
      omega
    · simp [stationOnBoundary, nz, last, Site.upperIncident, onFace, ha]
  | turn a b =>
    obtain ⟨pre, rest, runs_eq, index⟩ := shape
    obtain ⟨⟨prior, next, code⟩, _⟩ := lookup_turn valid runs_eq (number.trans index)
    have nz := nonzero (by omega)
    have bound := gapIndex_bound next
    have notLast : station.val ≠ (word runs).length + 1 := by omega
    have aMem : a ∈ runs := by rw [runs_eq]; exact List.mem_append_right _ List.mem_cons_self
    have aOrdered := List.all_eq_true.mp (ordered_of_check valid) a aMem
    have endNe := (a.start_ne_finish aOrdered).symm
    have join := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, rest, runs_eq⟩)
    have equal : a.finish = b.start := by simp [joins] at join; exact join.1.1
    have turn : a.forward ≠ b.forward := by simp [joins] at join; exact join.1.2
    have backward : b.forward = !a.forward := by
      cases ha : a.forward <;> cases hb : b.forward <;> simp [ha, hb] at turn ⊢
    have heading := goingRight_of_gapIndex valid aMem prior
    by_cases east : b.height < a.height
    · exact ⟨by simp [stationOnBoundary, nz, notLast, code, east, heading, Site.upperIncident],
        by simpa [Site.upperIncident, Site.x, east, endNe] using prior⟩
    · exact ⟨by simp [stationOnBoundary, nz, notLast, code, east, heading, Site.upperIncident, backward],
        by simpa [Site.upperIncident, Site.x, east, equal] using next⟩

/-- On the lower face of the lower incident run, the starting station
has coordinate zero modulo the boundary period. At all other stations
the lower-face coordinate is already in range. -/
theorem encodeSite_lowerBoundary {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) :
    let s := p.val.1
    let station := (encodeSite runs p).station
    let r := s.lowerIncident
    stationOnBoundary (word runs) station =
      some (onFace (word runs).length (2 * station.val) (!r.forward) % (4 * ((word runs).length + 1))) ∧
    gapIndex r s.x runs = some (if s.x = r.start then station.val else station.val - 1) := by
  obtain ⟨⟨s, i⟩, mem⟩ := p
  let p : {p // p ∈ indexedSites runs} := ⟨(s, i), mem⟩
  let station := (encodeSite runs p).station
  let n := (word runs).length
  change stationOnBoundary (word runs) station =
    some (onFace n (2 * station.val) (!s.lowerIncident.forward) % (4 * (n + 1))) ∧
    gapIndex s.lowerIncident s.x runs =
      some (if s.x = s.lowerIncident.start then station.val else station.val - 1)
  have number : station.val = i := rfl
  have nonzero (pos : 0 < station.val) : station ≠ 0 := fun h => by
    rw [h] at pos
    exact Nat.lt_irrefl 0 pos
  have modulo (pos : 0 < station.val) (f : Bool) :
      onFace n (2 * station.val) f % (4 * (n + 1)) = onFace n (2 * station.val) f := by
    have bound : station.val < n + 2 := station.isLt
    apply Nat.mod_eq_of_lt
    cases f
    · change 4 * (n + 1) - 2 * station.val < 4 * (n + 1)
      exact Nat.sub_lt (by omega) (by omega)
    · change 2 * station.val < 4 * (n + 1)
      omega
  have shape := indexedSites_shape mem
  cases s with
  | start a =>
    obtain ⟨rs, index⟩ := shape
    have zero : station.val = 0 := number.trans index
    have z : station = 0 := Fin.ext zero
    obtain ⟨_, startGap⟩ := lookup_start valid zero rs
    rw [z]
    refine ⟨?_, by simpa [Site.lowerIncident, Site.x] using startGap⟩
    cases ha : a.forward <;> simp [Site.lowerIncident, stationOnBoundary, onFace, ha]
  | finish a =>
    obtain ⟨pre, runs_eq, index⟩ := shape
    have last : station.val = n + 1 := by
      dsimp [n]
      rw [number, index, runs_eq, word_length_offset pre a []]
      simp [word]
    obtain ⟨_, finishGap⟩ := lookup_finish valid last ⟨pre, runs_eq⟩
    have aMem : a ∈ runs := by simp [runs_eq]
    have ordered := List.all_eq_true.mp (ordered_of_check valid) a aMem
    have endNe := (a.start_ne_finish ordered).symm
    refine ⟨?_, by simpa [Site.lowerIncident, Site.x, endNe, last, n] using finishGap⟩
    have pos : 0 < station.val := by omega
    rw [modulo pos]
    have last' : station.val = (word runs).length + 1 := last
    cases ha : a.forward
    · simp [stationOnBoundary, nonzero pos, last', Site.lowerIncident, onFace, ha]
    · simp [stationOnBoundary, nonzero pos, last', Site.lowerIncident, onFace, ha, n]
      omega
  | turn a b =>
    obtain ⟨pre, rest, runs_eq, index⟩ := shape
    obtain ⟨⟨prior, next, code⟩, _⟩ := lookup_turn valid runs_eq (number.trans index)
    have pos : 0 < station.val := by omega
    have bound := gapIndex_bound next
    have notLast : station.val ≠ (word runs).length + 1 := by omega
    have aMem : a ∈ runs := by rw [runs_eq]; exact List.mem_append_right _ List.mem_cons_self
    have aOrdered := List.all_eq_true.mp (ordered_of_check valid) a aMem
    have endNe := (a.start_ne_finish aOrdered).symm
    have join := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, rest, runs_eq⟩)
    have equal : a.finish = b.start := by simp [joins] at join; exact join.1.1
    have turn : a.forward ≠ b.forward := by simp [joins] at join; exact join.1.2
    have backward : b.forward = !a.forward := by
      cases ha : a.forward <;> cases hb : b.forward <;> simp [ha, hb] at turn ⊢
    have heading := goingRight_of_gapIndex valid aMem prior
    rw [modulo pos]
    by_cases east : b.height < a.height
    · exact ⟨by simp [stationOnBoundary, nonzero pos, notLast, code, east, heading, Site.lowerIncident, backward, n],
        by simpa [Site.lowerIncident, Site.x, east, equal] using next⟩
    · exact ⟨by simp [stationOnBoundary, nonzero pos, notLast, code, east, heading, Site.lowerIncident, n],
        by simpa [Site.lowerIncident, Site.x, east, endNe] using prior⟩

/-- The run at the upper boundary of the strip leaving the port. -/
def Site.portTop (s : Site) (runs : List Run) : Port → Option Run
  | .lower => some s.lowerIncident
  | .upper | .opposite => s.above runs

/-- The run at the lower boundary of the strip leaving the port. -/
def Site.portBottom (s : Site) (runs : List Run) : Port → Option Run
  | .upper => some s.upperIncident
  | .lower | .opposite => s.below runs

def Site.portRightward (s : Site) : Port → Bool
  | .upper | .lower => s.incidentRightward
  | .opposite => !s.incidentRightward

/-- A mouth read from an encoded candidate has the same direction and
contacts as the corresponding geometric port. -/
theorem encodeSite_mouth {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) :
    let s := p.val.1
    ∃ m, mouth (word runs) (encodeSite runs p) port = some m ∧
      MouthEncodes runs s.x (s.portTop runs port) (s.portBottom runs port) (s.portRightward port) m := by
  obtain ⟨u, l, inc, up, down⟩ := encodeSite_incidentGaps valid p
  have top := encodeSite_topGap runs p
  have bottom := encodeSite_bottomGap runs p
  cases port with
  | upper =>
    exact ⟨⟨p.val.1.incidentRightward, (encodeSite runs p).topGap, some u, (encodeSite runs p).difference⟩,
      by simp [mouth, inc], ⟨rfl, top, up.symm⟩⟩
  | lower =>
    exact ⟨⟨p.val.1.incidentRightward, some l, (encodeSite runs p).bottomGap, 0⟩,
      by simp [mouth, inc], ⟨rfl, down.symm, bottom⟩⟩
  | opposite =>
    exact ⟨⟨!p.val.1.incidentRightward, (encodeSite runs p).topGap, (encodeSite runs p).bottomGap,
      (encodeSite runs p).difference⟩, by simp [mouth, inc], ⟨rfl, top, bottom⟩⟩

private theorem Run.start_on_directed_side (r : Run) :
    r.start = if r.forward then r.left else r.right := by
  cases h : r.forward
  · have le : r.finish ≤ r.start := by simpa [Run.forward] using h
    simp [Run.right, Nat.max_eq_left le]
  · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using h)
    simp [Run.left, Nat.min_eq_left le]

private theorem Run.finish_on_directed_side (r : Run) :
    r.finish = if !r.forward then r.left else r.right := by
  cases h : r.forward
  · have le : r.finish ≤ r.start := by simpa [Run.forward] using h
    simp [Run.left, Nat.min_eq_right le]
  · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using h)
    simp [Run.right, Nat.max_eq_right le]

theorem Site.incident_endpoints {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (mem : (s, i) ∈ indexedSites runs) :
    let endpoint := fun r : Run => s.x = if s.incidentRightward then r.left else r.right
    endpoint s.upperIncident ∧ endpoint s.lowerIncident := by
  cases s with
  | start a => exact ⟨a.start_on_directed_side, a.start_on_directed_side⟩
  | finish a => exact ⟨a.finish_on_directed_side, a.finish_on_directed_side⟩
  | turn a b =>
    obtain ⟨pre, post, runs_eq, _⟩ := indexedSites_shape mem
    have pair : (a, b) ∈ runs.zip runs.tail := (adjacent_iff ..).mpr ⟨pre, post, runs_eq⟩
    have conn := joins_of_check valid pair
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at conn
    have dir : b.forward = !a.forward := by cases ha : a.forward <;> cases hb : b.forward <;> simp_all
    have first := a.finish_on_directed_side
    have second : a.finish = if !a.forward then b.left else b.right := by
      simpa [dir, conn.1.1] using b.start_on_directed_side
    by_cases east : b.height < a.height
    · exact ⟨by simpa [Site.upperIncident, east, Site.x, Site.incidentRightward] using first,
        by simpa [Site.lowerIncident, east, Site.x, Site.incidentRightward] using second⟩
    · exact ⟨by simpa [Site.upperIncident, east, Site.x, Site.incidentRightward] using second,
        by simpa [Site.lowerIncident, east, Site.x, Site.incidentRightward] using first⟩

private theorem Site.lowerIncident_mem {runs : List Run} {s : Site} {i : Nat}
    (mem : (s, i) ∈ indexedSites runs) : s.lowerIncident ∈ runs := by
  have shape := indexedSites_shape mem
  cases s with
  | start a => obtain ⟨⟨rs, rfl⟩, _⟩ := shape; exact List.mem_cons_self
  | finish a => obtain ⟨pre, rfl, _⟩ := shape; exact List.mem_append_right _ List.mem_cons_self
  | turn a b =>
    obtain ⟨pre, post, rfl, _⟩ := shape
    change (if b.height < a.height then b else a) ∈ _
    split
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_append_right _ List.mem_cons_self

/-- The leftmost station chosen from a valid diagram passes the opening
orientation test in the recurrence. -/
theorem stationFacesRight_of_leftmost {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (left : stationRank runs p.val.1.x = 0) :
    stationFacesRight (word runs) (encodeSite runs p).station = true := by
  let s := p.val.1
  let r := s.lowerIncident
  have rm : r ∈ runs := Site.lowerIncident_mem p.property
  have ord := List.all_eq_true.mp (ordered_of_check valid) r rm
  have endpoints := Site.endpoint_sites rm valid
  obtain ⟨⟨a, ha, ea, _⟩, ⟨b, hb, eb, _⟩⟩ := endpoints
  have leftmost := (stationRank_zero_iff runs s.x).mp left
  have leStart : s.x ≤ r.start := ea ▸ leftmost a ha
  have leFinish : s.x ≤ r.finish := eb ▸ leftmost b hb
  have side := (Site.incident_endpoints valid p.property).2
  change s.x = (if s.incidentRightward then r.left else r.right) at side
  have dir : s.incidentRightward = true := by
    cases e : s.incidentRightward
    · have ne := r.start_ne_finish ord
      simp [e, Run.right] at side
      omega
    · rfl
  obtain ⟨u, l, gap, _, _⟩ := encodeSite_incidentGaps valid p
  simp [stationFacesRight, gap, show p.val.1.incidentRightward = true from dir]

/-- The candidate specifies the measured state of a contacted upper gap.
At an incident run it uses the endpoint rule for the side the port faces. -/
theorem encodeSite_gapState {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) {r : Run}
    (upper : p.val.1.portTop runs port = some r) :
    let s := p.val.1
    r.EncodesGapState runs s.x (if s.portRightward port then r.left else r.right)
      (endpointState (encodeSiteState runs p) port) := by
  cases port with
  | upper => exact encodeSiteState_prefixState runs p upper
  | opposite => exact encodeSiteState_prefixState runs p upper
  | lower =>
    have eq := Option.some.inj upper
    subst r
    exact (Site.incident_endpoints valid p.property).2

private theorem indexed_clearCut {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) : ClearCut runs p.val.1.x := by
  apply Site.clearCut valid
  rw [← indexedSites_sites]
  exact List.mem_map_of_mem p.property

/-- A facing finite strip in a valid ray diagram passes the edge check
on the candidates encoded at its two stations. -/
theorem Facing.checkEncodedPorts {runs : List Run} {top bottom : Run}
    (valid : check runs = true) (p q : {p // p ∈ indexedSites runs}) (a b : Port)
    (face : Facing runs top bottom p.val.1.x q.val.1.x) (order : p.val.1.x ≤ q.val.1.x)
    (pRight : p.val.1.portRightward a = true) (qLeft : q.val.1.portRightward b = false)
    (pTop : p.val.1.portTop runs a = some top) (qTop : q.val.1.portTop runs b = some top)
    (pBottom : p.val.1.portBottom runs a = some bottom) (qBottom : q.val.1.portBottom runs b = some bottom) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b = true := by
  obtain ⟨pm, pCode, pEnc⟩ := encodeSite_mouth valid p a
  obtain ⟨qm, qCode, qEnc⟩ := encodeSite_mouth valid q b
  have before := encodeSite_gapState valid p a pTop
  have after := encodeSite_gapState valid q b qTop
  simp only [pTop, qTop, pBottom, qBottom, pRight, qLeft] at pEnc qEnc before after
  have checked := face.checkEncodedStrip valid order (indexed_clearCut valid p) (indexed_clearCut valid q)
    pEnc qEnc before after
  change mouth (word runs) (encodeSiteState runs p).gluing a = some pm at pCode
  change mouth (word runs) (encodeSiteState runs q).gluing b = some qm at qCode
  simpa only [checkPortsWithCoverage, pCode, qCode, pEnc.direction, ↓reduceIte] using checked

/-- An exposed strip in a valid ray diagram passes the edge check on
the candidates encoded at its two stations. -/
theorem ExposedBelow.checkEncodedPorts {runs : List Run} {top : Run}
    (valid : check runs = true) (p q : {p // p ∈ indexedSites runs}) (a b : Port)
    (strip : ExposedBelow runs top p.val.1.x q.val.1.x) (order : p.val.1.x < q.val.1.x)
    (pRight : p.val.1.portRightward a = true) (qLeft : q.val.1.portRightward b = false)
    (pTop : p.val.1.portTop runs a = some top) (qTop : q.val.1.portTop runs b = some top)
    (pBottom : p.val.1.portBottom runs a = none) (qBottom : q.val.1.portBottom runs b = none) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b = true := by
  obtain ⟨pm, pCode, pEnc⟩ := encodeSite_mouth valid p a
  obtain ⟨qm, qCode, qEnc⟩ := encodeSite_mouth valid q b
  have before := encodeSite_gapState valid p a pTop
  have after := encodeSite_gapState valid q b qTop
  simp only [pTop, qTop, pBottom, qBottom, pRight, qLeft] at pEnc qEnc before after
  have checked := strip.checkEncodedStrip valid order (indexed_clearCut valid p) (indexed_clearCut valid q)
    pEnc qEnc before after
  change mouth (word runs) (encodeSiteState runs p).gluing a = some pm at pCode
  change mouth (word runs) (encodeSiteState runs q).gluing b = some qm at qCode
  simpa only [checkPortsWithCoverage, pCode, qCode, pEnc.direction, ↓reduceIte] using checked

theorem checkEncodedPorts_unboundedAbove {runs : List Run} (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) (a b : Port) (order : p.val.1.x ≤ q.val.1.x)
    (pRight : p.val.1.portRightward a = true) (qLeft : q.val.1.portRightward b = false)
    (pTop : p.val.1.portTop runs a = none) (qTop : q.val.1.portTop runs b = none)
    {bottom : Option Run} (pBottom : p.val.1.portBottom runs a = bottom)
    (qBottom : q.val.1.portBottom runs b = bottom) (mem : ∀ r, bottom = some r → r ∈ runs) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b = true := by
  obtain ⟨pm, pCode, pEnc⟩ := encodeSite_mouth valid p a
  obtain ⟨qm, qCode, qEnc⟩ := encodeSite_mouth valid q b
  simp only [pTop, qTop, pBottom, qBottom, pRight, qLeft] at pEnc qEnc
  change mouth (word runs) (encodeSiteState runs p).gluing a = some pm at pCode
  change mouth (word runs) (encodeSiteState runs q).gluing b = some qm at qCode
  have checked := checkEncodedStrip_unboundedAbove valid order (indexed_clearCut valid p)
    (indexed_clearCut valid q) mem pEnc qEnc (endpointState (encodeSiteState runs p) a)
    (endpointState (encodeSiteState runs q) b)
  simpa only [checkPortsWithCoverage, pCode, qCode, pEnc.direction, ↓reduceIte] using checked

private theorem existing_gap {runs : List Run} {r : Run} {x : Nat} (mem : r ∈ runs)
    {gap : Option (Fin ((word runs).length + 1))} (eq : gap.map Fin.val = gapIndex r x runs) :
    ∃ g, gap = some g ∧ gapIndex r x runs = some g.val := by
  cases gap with
  | none =>
    obtain ⟨i, hi⟩ := gapIndex_exists mem x
    simp [hi] at eq
  | some g => exact ⟨g, rfl, eq.symm⟩

/-- Two boundaries that end at the same turn give the oracle's finite cap.
Its synthetic mouth encodes the two runs on the inside of the turn. -/
theorem finiteCap_of_turn {runs : List Run} (valid : check runs = true) {a b : Run} {i x : Nat}
    (mem : (Site.turn a b, i) ∈ indexedSites runs) {m : Mouth (word runs).length}
    (enc : MouthEncodes runs x (some (Site.upperIncident (.turn a b)))
      (some (Site.lowerIncident (.turn a b))) a.forward m) :
    ∃ cap, finiteCap (word runs) m = some cap ∧
      MouthEncodes runs a.finish (some (Site.upperIncident (.turn a b)))
        (some (Site.lowerIncident (.turn a b))) (!a.forward) cap := by
  obtain ⟨pre, rest, runs_eq, index⟩ := indexedSites_shape mem
  let s := (encodeSite runs ⟨(.turn a b, i), mem⟩).station
  have sVal : s.val = i := rfl
  have pos : s.val ≠ 0 := by omega
  obtain ⟨prior, after, turn⟩ := (lookup_turn valid runs_eq (sVal.trans index)).1
  have pair : (a, b) ∈ runs.zip runs.tail := (adjacent_iff ..).mpr ⟨pre, rest, runs_eq⟩
  have joined := joins_of_check valid pair
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at joined
  have aMem : a ∈ runs := by rw [runs_eq]; exact List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ runs := by rw [runs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let endOf := fun g => runEnd (word runs) g m.rightward
  have scanPrior {g : Fin ((word runs).length + 1)} (contact : gapIndex a x runs = some g.val) :
      (endOf g).station = s ∧ (endOf g).gap.val = s.val - 1 := by
    have scan := runEnd_of_gapIndex valid aMem contact m.rightward
    change gapIndex a (if m.rightward = a.forward then a.finish else a.start) runs = some (endOf g).gap.val ∧
      (endOf g).station.val = (endOf g).gap.val + (if m.rightward = a.forward then 1 else 0) at scan
    simp only [enc.direction, ↓reduceIte] at scan
    have ge := Option.some.inj (scan.1.symm.trans prior)
    exact ⟨Fin.ext (by have := scan.2; omega), ge⟩
  have scanAfter {g : Fin ((word runs).length + 1)} (contact : gapIndex b x runs = some g.val) :
      (endOf g).station = s ∧ (endOf g).gap.val = s.val := by
    have scan := runEnd_of_gapIndex valid bMem contact m.rightward
    change gapIndex b (if m.rightward = b.forward then b.finish else b.start) runs = some (endOf g).gap.val ∧
      (endOf g).station.val = (endOf g).gap.val + (if m.rightward = b.forward then 1 else 0) at scan
    simp only [enc.direction, joined.1.2, ↓reduceIte, Nat.add_zero] at scan
    rw [← joined.1.1] at scan
    have ge := Option.some.inj (scan.1.symm.trans after)
    exact ⟨Fin.ext (scan.2.trans ge), ge⟩
  by_cases east : b.height < a.height
  · have upper : Site.upperIncident (.turn a b) = a := by simp [Site.upperIncident, east]
    have lower : Site.lowerIncident (.turn a b) = b := by simp [Site.lowerIncident, east]
    have top := enc.top
    have bottom := enc.bottom
    rw [upper] at top
    rw [lower] at bottom
    obtain ⟨u, hu, au⟩ := existing_gap aMem top
    obtain ⟨l, hl, bl⟩ := existing_gap bMem bottom
    obtain ⟨us, ug⟩ := scanPrior au
    obtain ⟨ls, lg⟩ := scanAfter bl
    have step : (endOf u).gap.val + 1 = s.val := by omega
    refine ⟨⟨!m.rightward, some (endOf u).gap, some (endOf l).gap, 0⟩, ?_, ?_⟩
    · simp [finiteCap, hu, hl, endOf, show (runEnd (word runs) u m.rightward).station = s from us,
        show (runEnd (word runs) l m.rightward).station = s from ls, turn, east,
        show (runEnd (word runs) u m.rightward).gap.val + 1 = s.val from step,
        show (runEnd (word runs) l m.rightward).gap.val = s.val from lg]
    · exact ⟨by simp [enc.direction], by simp [upper, ug, prior], by simp [lower, lg, after]⟩
  · have upper : Site.upperIncident (.turn a b) = b := by simp [Site.upperIncident, east]
    have lower : Site.lowerIncident (.turn a b) = a := by simp [Site.lowerIncident, east]
    have top := enc.top
    have bottom := enc.bottom
    rw [upper] at top
    rw [lower] at bottom
    obtain ⟨u, hu, bu⟩ := existing_gap bMem top
    obtain ⟨l, hl, al⟩ := existing_gap aMem bottom
    obtain ⟨us, ug⟩ := scanAfter bu
    obtain ⟨ls, lg⟩ := scanPrior al
    have step : (endOf l).gap.val + 1 = s.val := by omega
    refine ⟨⟨!m.rightward, some (endOf u).gap, some (endOf l).gap, 0⟩, ?_, ?_⟩
    · simp [finiteCap, hu, hl, endOf, show (runEnd (word runs) u m.rightward).station = s from us,
        show (runEnd (word runs) l m.rightward).station = s from ls, turn, east,
        show (runEnd (word runs) l m.rightward).gap.val + 1 = s.val from step,
        show (runEnd (word runs) u m.rightward).gap.val = s.val from ug]
    · exact ⟨by simp [enc.direction], by simp [upper, ug, after], by simp [lower, lg, prior]⟩

/-- A finite strip that ends at a turn passes the cap test on the encoded
candidate at its other end, in either physical direction. -/
theorem checkFiniteCap_of_geometry {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) {a b : Run} {i : Nat}
    (turnMem : (Site.turn a b, i) ∈ indexedSites runs)
    (dir : p.val.1.portRightward port = a.forward)
    (upper : p.val.1.portTop runs port = some (Site.turn a b).upperIncident)
    (lower : p.val.1.portBottom runs port = some (Site.turn a b).lowerIncident)
    (geometry : let top := (Site.turn a b).upperIncident
      let bottom := (Site.turn a b).lowerIncident
      if a.forward then Facing runs top bottom p.val.1.x a.finish ∧ p.val.1.x ≤ a.finish
      else Facing runs top bottom a.finish p.val.1.x ∧ a.finish ≤ p.val.1.x) :
    checkFiniteCap (word runs) (encodeSiteState runs p) port = true := by
  let top := (Site.turn a b).upperIncident
  let bottom := (Site.turn a b).lowerIncident
  obtain ⟨m, code, enc⟩ := encodeSite_mouth valid p port
  rw [dir, upper, lower] at enc
  obtain ⟨cap, capCode, capEnc⟩ := finiteCap_of_turn valid turnMem enc
  have capEnd := (Site.incident_endpoints valid turnMem).1
  change a.finish = (if !a.forward then top.left else top.right) at capEnd
  have capClear : ClearCut runs a.finish := indexed_clearCut valid ⟨(.turn a b, i), turnMem⟩
  have mouthClear := indexed_clearCut valid p
  have state := encodeSite_gapState valid p port upper
  dsimp only [] at state
  rw [dir] at state
  change mouth (word runs) (encodeSiteState runs p).gluing port = some m at code
  cases forward : a.forward
  · obtain ⟨face, order⟩ : Facing runs top bottom a.finish p.val.1.x ∧ a.finish ≤ p.val.1.x := by
      simpa [forward] using geometry
    have ce : MouthEncodes runs a.finish (some top) (some bottom) true cap := by
      simpa [forward] using capEnc
    have me : MouthEncodes runs p.val.1.x (some top) (some bottom) false m := by
      rwa [forward] at enc
    have capStart : top.EncodesGapState runs a.finish top.left none := by simpa [Run.EncodesGapState, forward] using capEnd
    have check := face.checkEncodedStrip valid order capClear mouthClear ce me capStart
      (by simpa [forward] using state)
    simpa only [checkFiniteCap, code, capCode, me.direction, Bool.false_eq_true, ↓reduceIte] using check
  · obtain ⟨face, order⟩ : Facing runs top bottom p.val.1.x a.finish ∧ p.val.1.x ≤ a.finish := by
      simpa [forward] using geometry
    have ce : MouthEncodes runs a.finish (some top) (some bottom) false cap := by
      simpa [forward] using capEnc
    have me : MouthEncodes runs p.val.1.x (some top) (some bottom) true m := by
      rwa [forward] at enc
    have capFinish : top.EncodesGapState runs a.finish top.right none := by simpa [Run.EncodesGapState, forward] using capEnd
    have check := face.checkEncodedStrip valid order mouthClear capClear me ce
      (by simpa [forward] using state) capFinish
    simpa only [checkFiniteCap, code, capCode, me.direction, ↓reduceIte] using check

/-- The exposed strip leading from the lower slit to a port passes the
opening-cap check. -/
theorem ExposedBelow.checkCapAtOpening {runs : List Run} (valid : check runs = true)
    (root p : {p // p ∈ indexedSites runs}) (port : Port)
    (leftmost : stationRank runs root.val.1.x = 0)
    (strip : ExposedBelow runs root.val.1.lowerIncident root.val.1.x p.val.1.x)
    (order : root.val.1.x < p.val.1.x) (direction : p.val.1.portRightward port = false)
    (upper : p.val.1.portTop runs port = some root.val.1.lowerIncident)
    (lower : p.val.1.portBottom runs port = none) :
    checkCap (word runs) (encodeSite runs root).station (encodeSiteState runs p) port = true := by
  obtain ⟨u, l, inc, _, down⟩ := encodeSite_incidentGaps valid root
  have faces := stationFacesRight_of_leftmost valid root leftmost
  have dir : root.val.1.incidentRightward = true := by simpa [stationFacesRight, inc] using faces
  have start := (Site.incident_endpoints valid root.property).2
  have initial : root.val.1.lowerIncident.EncodesGapState runs root.val.1.x
      root.val.1.lowerIncident.left none := by simpa [Run.EncodesGapState, dir] using start
  let slit : Mouth (word runs).length := ⟨true, some l, none, 0⟩
  have slitEnc : MouthEncodes runs root.val.1.x (some root.val.1.lowerIncident) none true slit :=
    ⟨rfl, down.symm, rfl⟩
  obtain ⟨m, code, enc⟩ := encodeSite_mouth valid p port
  rw [upper, lower, direction] at enc
  have finish := encodeSite_gapState valid p port upper
  simp only [direction, Bool.false_eq_true, ↓reduceIte] at finish
  have checked := strip.checkEncodedStrip valid order (indexed_clearCut valid root)
    (indexed_clearCut valid p) slitEnc enc initial finish
  have noLower : m.lower.isNone = true := by
    have eq := enc.bottom
    cases h : m.lower <;> simp [h] at eq ⊢
  change mouth (word runs) (encodeSiteState runs p).gluing port = some m at code
  have opening : checkOpeningStrip (word runs) (encodeSite runs root).station (encodeSiteState runs p) port = true := by
    simp only [checkOpeningStrip, code, inc, dir, noLower, Bool.true_and]
    exact checked
  simp [checkCap, opening]

/-- The empty side of an extreme station and the omitted lower slit of
the opening do not need a second mouth. -/
theorem checkCap_of_extreme {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (exterior : Fin ((word runs).length + 2)) (port : Port)
    (extreme : (∀ t ∈ Site.ofRuns runs, p.val.1.x ≤ t.x) ∨
      (∀ t ∈ Site.ofRuns runs, t.x ≤ p.val.1.x))
    (emptySide : port = .opposite ∨ (port = .lower ∧ (encodeSite runs p).station = exterior)) :
    checkCap (word runs) exterior (encodeSiteState runs p) port = true := by
  have mem : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  obtain ⟨top, bottom⟩ := (Site.unbounded_iff_extreme mem valid).mpr extreme
  have topCode := encodeSite_topGap runs p
  have bottomCode := encodeSite_bottomGap runs p
  have upperNone : (encodeSite runs p).topGap = none := by simpa [top] using topCode
  have lowerNone : (encodeSite runs p).bottomGap = none := by simpa [bottom] using bottomCode
  rcases emptySide with rfl | ⟨rfl, opening⟩
  · simp [checkCap, encodeSiteState, upperNone, lowerNone]
  · simp [checkCap, encodeSiteState, upperNone, lowerNone, opening]

end MapFolding.RayDiagram
