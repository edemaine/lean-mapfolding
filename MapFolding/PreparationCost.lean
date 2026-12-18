import MapFolding.GluingSearch

/-! Preparing the station prefix-count table used by the search. Each
entry of the table is computed by the existing strict-prefix scan. -/

namespace MapFolding.GluingCandidate

open Cslib.Algorithms.Lean

private abbrev Work := TimeM Nat

private def scanStations (word : List Junction) (exterior : Fin (word.length + 2)) :
    List (Fin (word.length + 2)) → Work (List (Fin (word.length + 2) × Nat))
  | [] => pure []
  | s :: rest => do
    -- Read the opening and station coordinates, including direction
    -- prefixes, then rotate the station coordinate.
    TimeM.tick (32 * (word.length + 1))
    let tail ← scanStations word exterior rest
    return match openStation word exterior s with
      | none => tail
      | some x => (s, x) :: tail

@[simp] private theorem scanStations_ret (word : List Junction) (exterior : Fin (word.length + 2))
    (indices : List (Fin (word.length + 2))) :
    (scanStations word exterior indices).ret =
      indices.filterMap (fun s => (openStation word exterior s).map (s, ·)) := by
  induction indices with
  | nil => rfl
  | cons s rest ih => cases h : openStation word exterior s <;> simp [scanStations, h, ih]

@[simp] private theorem scanStations_time (word : List Junction) (exterior : Fin (word.length + 2))
    (indices : List (Fin (word.length + 2))) :
    (scanStations word exterior indices).time = indices.length * (32 * (word.length + 1)) := by
  induction indices with
  | nil => simp [scanStations]
  | cons s rest ih =>
    simp only [scanStations, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private def countPrefixWork (x : Nat) : List Nat → Work Nat
  | [] => pure 0
  | p :: rest => do
    TimeM.tick 2
    return (← countPrefixWork x rest) + if p < x then 1 else 0

@[simp] private theorem countPrefixWork_ret (x : Nat) (points : List Nat) :
    (countPrefixWork x points).ret = points.countP (fun p => p < x) := by
  induction points with
  | nil => rfl
  | cons p rest ih => simp [countPrefixWork, List.countP_cons, ih]

@[simp] private theorem countPrefixWork_time (x : Nat) (points : List Nat) :
    (countPrefixWork x points).time = 2 * points.length := by
  induction points with
  | nil => simp [countPrefixWork]
  | cons p rest ih => simp [countPrefixWork, ih]; omega

private def countsWork (points : List Nat) : Work BoundaryCut.StationCounts := do
  let limit := points.foldl max 0
  -- Read the maximum and length, enumerate the coordinates, then store
  -- the strict prefix counts in the array.
  TimeM.tick (2 * points.length + 2 * (limit + 1))
  let counts ← (List.range (limit + 1)).mapM (fun x => countPrefixWork x points)
  return ⟨counts.toArray, points.length⟩

private theorem prefixMapWork_ret (points keys : List Nat) :
    (keys.mapM fun x => countPrefixWork x points).ret = keys.map (fun x => points.countP (fun p => p < x)) := by
  induction keys with
  | nil => rfl
  | cons key keys ih => simp [List.mapM_cons, ih]

private theorem prefixMapWork_time (points keys : List Nat) :
    (keys.mapM fun x => countPrefixWork x points).time = keys.length * (2 * points.length) := by
  induction keys with
  | nil => simp
  | cons key keys ih => simp [List.mapM_cons, ih, Nat.succ_mul, Nat.add_comm]

@[simp] private theorem countsWork_ret (points : List Nat) :
    (countsWork points).ret = BoundaryCut.StationCounts.build points := by
  simp [countsWork, prefixMapWork_ret]
  rfl

private theorem countsWork_time (points : List Nat) :
    (countsWork points).time =
      2 * points.length + (points.foldl max 0 + 1) * (2 * (points.length + 1)) := by
  simp only [countsWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    prefixMapWork_time, List.length_range]
  rw [Nat.mul_add 2 points.length 1, Nat.mul_one, Nat.mul_add _ (2 * points.length) 2,
    Nat.mul_comm 2 (points.foldl max 0 + 1)]
  omega

/-- Build the station entries and strict prefix counts together, so
the root scan can reuse the entries. -/
def stationDataWork (word : List Junction) (exterior : Fin (word.length + 2)) :
    Work (List (Fin (word.length + 2) × Nat) × BoundaryCut.StationCounts) := do
  let entries ← scanStations word exterior (List.finRange (word.length + 2))
  TimeM.tick entries.length
  let counts ← countsWork (entries.map Prod.snd)
  return (entries, counts)

@[simp] theorem stationDataWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (stationDataWork word exterior).ret =
      (stationEntries word exterior, BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)) := by
  simp [stationDataWork, stationEntries]

/-- Build the shared station table from the compass word. -/
def stationTableWork (word : List Junction) (exterior : Fin (word.length + 2)) :
    Work BoundaryCut.StationCounts := Prod.snd <$> stationDataWork word exterior

theorem stationTableWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (stationTableWork word exterior).ret =
      BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd) := by
  simp [stationTableWork]

/-- The direct station-table construction uses a quadratic amount of
work, including the station-coordinate lookups. -/
theorem stationTableWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (stationTableWork word exterior).time ≤
      (word.length + 2) * (32 * (word.length + 1) + 3) +
        (4 * (word.length + 1) + 1) * (2 * (word.length + 3)) := by
  let entries := stationEntries word exterior
  let points := entries.map Prod.snd
  have entriesLen : entries.length ≤ word.length + 2 := by
    simpa only [entries, stationEntries, List.length_finRange] using
      List.length_filterMap_le (f := fun s => (openStation word exterior s).map (s, ·))
        (l := List.finRange (word.length + 2))
  have pointBound (x : Nat) (mem : x ∈ points) : x ≤ 4 * (word.length + 1) := by
    obtain ⟨⟨s, coordinate⟩, atS, rfl⟩ := List.mem_map.mp mem
    exact (openStation_bounds (mem_stationEntries.mp atS)).2
  have maxBound (xs : List Nat) (acc : Nat) (ha : acc ≤ 4 * (word.length + 1))
      (small : ∀ x ∈ xs, x ≤ 4 * (word.length + 1)) : xs.foldl max acc ≤ 4 * (word.length + 1) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons x rest ih =>
      exact ih _ (max_le ha (small x List.mem_cons_self)) (fun x h => small x (List.mem_cons_of_mem _ h))
  have limit := maxBound points 0 (Nat.zero_le _) pointBound
  have product : (points.foldl max 0 + 1) * (2 * (points.length + 1)) ≤
      (4 * (word.length + 1) + 1) * (2 * (word.length + 3)) := by
    apply Nat.mul_le_mul (Nat.succ_le_succ limit)
    simp only [points, List.length_map]
    omega
  simp only [stationTableWork, TimeM.time_map, stationDataWork, TimeM.time_bind,
    scanStations_time, scanStations_ret, List.length_finRange, TimeM.time_tick, countsWork_time,
    TimeM.time_pure, add_zero]
  change (word.length + 2) * (32 * (word.length + 1)) +
    (entries.length + (2 * points.length + (points.foldl max 0 + 1) * (2 * (points.length + 1)))) ≤ _
  rw [Nat.mul_add (word.length + 2) (32 * (word.length + 1)) 3]
  simp only [points, List.length_map] at product ⊢
  omega

private def variants {word : List Junction} {exterior : Fin (word.length + 2)}
    (v : Prepared word exterior) : List (Prepared word exterior) :=
  [false, true].flatMap fun covered =>
    (List.finRange 8).map fun mask => {v with covered := covered, mask := mask}

private def checkCandidatesWork (word : List Junction) (exterior : Fin (word.length + 2)) :
    List (ExteriorCandidate word.length) → Work (List (Prepared word exterior))
  | [] => pure []
  | g :: rest => do
    -- Compute the boundary coordinates from the word and order the
    -- three cut feet. This is done once per raw candidate.
    TimeM.tick (96 * (word.length + 1))
    let tail ← checkCandidatesWork word exterior rest
    match Prepared.withMask word exterior g false 0 with
    | none => return tail
    | some v =>
      TimeM.tick 64
      return variants v ++ tail

@[simp] private theorem checkCandidatesWork_ret (word : List Junction) (exterior : Fin (word.length + 2))
    (codes : List (ExteriorCandidate word.length)) :
    (checkCandidatesWork word exterior codes).ret =
      (codes.filterMap fun g => Prepared.withMask word exterior g false 0).flatMap variants := by
  induction codes with
  | nil => rfl
  | cons g rest ih =>
    cases h : Prepared.withMask word exterior g false 0 <;> simp [checkCandidatesWork, h, ih]

private theorem checkCandidatesWork_bound (word : List Junction) (exterior : Fin (word.length + 2))
    (codes : List (ExteriorCandidate word.length)) :
    (checkCandidatesWork word exterior codes).time ≤ codes.length * (160 * (word.length + 1)) := by
  induction codes with
  | nil => simp [checkCandidatesWork]
  | cons g rest ih =>
    cases h : Prepared.withMask word exterior g false 0 <;>
      (simp only [checkCandidatesWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, h, add_zero,
        List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega)

/-- Prepare the candidate array with the same enumeration and filtering
as the solver. -/
def candidateTableWork (word : List Junction) (exterior : Fin (word.length + 2)) :
    Work (Array (Prepared word exterior)) := do
  let raw := ExteriorCandidate.all word.length
  -- Generate the four nested ranges and their candidate records.
  TimeM.tick (8 * raw.length)
  let candidates ← checkCandidatesWork word exterior raw
  TimeM.tick candidates.length
  return candidates.toArray

theorem candidateTableWork_ret (word : List Junction) (exterior : Fin (word.length + 2)) :
    (candidateTableWork word exterior).ret = (Prepared.all word exterior).toArray := by
  rw [Prepared.all_eq_withDefault]
  simp only [candidateTableWork, TimeM.ret_bind, TimeM.ret_pure, checkCandidatesWork_ret]
  rfl

/-- Checking the quartic candidate enumeration uses at most a
degree-five number of word and record operations per exterior opening. -/
theorem candidateTableWork_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (candidateTableWork word exterior).time ≤
      (36 * (word.length + 1) ^ 4) * (160 * (word.length + 1) + 8) +
        576 * (word.length + 1) ^ 4 := by
  let raw := ExteriorCandidate.all word.length
  have rawBound := ExteriorCandidate.length_all_bound word.length
  have checked := checkCandidatesWork_bound word exterior raw
  have prepared := Prepared.length_all_bound word exterior
  have lengthEq := congrArg Array.size (candidateTableWork_ret word exterior)
  simp only [candidateTableWork, TimeM.ret_bind, TimeM.ret_pure, List.size_toArray] at lengthEq
  simp only [candidateTableWork, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    lengthEq]
  have limit := Nat.mul_le_mul_right (160 * (word.length + 1) + 8) rawBound
  rw [Nat.mul_add, Nat.mul_comm _ 8] at limit
  dsimp only [raw] at checked
  omega

end MapFolding.GluingCandidate
