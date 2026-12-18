import MapFolding.RunOccupancy
import MapFolding.WordWalls
import MapFolding.GapEndPairing

/-! The ends of each run are determined by the word. Their positions in
a horizontal station order give the run's first and last sweep slabs. -/

namespace MapFolding.GluingCandidate

theorem gapRun_surjective (word : List Junction) : Function.Surjective (gapRun word) := by
  intro a
  have reaches (i : Nat) (bound : i ≤ word.length) (hi : a.val ≤ runNumber word i) :
      ∃ g, gapRun word g = a := by
    induction i with
    | zero =>
      refine ⟨0, Fin.ext ?_⟩
      change 0 = a.val
      exact (Nat.le_zero.mp hi).symm
    | succ i ih =>
      by_cases earlier : a.val ≤ runNumber word i
      · exact ih (by omega) earlier
      · refine ⟨⟨i + 1, by omega⟩, Fin.ext ?_⟩
        change runNumber word (i + 1) = a.val
        have step := runNumber_step (word := word) (i := i) (by omega)
        split at step <;> omega
  exact reaches word.length (Nat.le_refl _) (Nat.le_of_lt_succ a.isLt)

/-- The first and last gaps of a run, in the traversal order of the word. -/
def firstRunGap {word : List Junction} (g : Fin (word.length + 1)) : Fin (word.length + 1) :=
  (runEnd word g (!goingRight word g.val)).gap

def lastRunGap {word : List Junction} (g : Fin (word.length + 1)) : Fin (word.length + 1) :=
  (runEnd word g (goingRight word g.val)).gap

private theorem firstRunGap_end {word : List Junction} (g : Fin (word.length + 1)) :
    (runEnd word g (!goingRight word g.val)).station = (firstRunGap g).castSucc := by
  have side := runEnd_side word g (!goingRight word g.val)
  have opposite : (!goingRight word g.val) ≠ goingRight word g.val := by
    cases goingRight word g.val <;> decide
  simp only [opposite, ite_false] at side
  exact Fin.ext side.2

private theorem lastRunGap_end {word : List Junction} (g : Fin (word.length + 1)) :
    (runEnd word g (goingRight word g.val)).station = (lastRunGap g).succ := by
  have side := runEnd_side word g (goingRight word g.val)
  simp only [ite_true] at side
  exact Fin.ext side.2

theorem firstRunGap_isStation {word : List Junction} (g : Fin (word.length + 1)) :
    IsStation word (firstRunGap g).castSucc :=
  firstRunGap_end g ▸ runEnd_isStation word g _

theorem lastRunGap_isStation {word : List Junction} (g : Fin (word.length + 1)) :
    IsStation word (lastRunGap g).succ :=
  lastRunGap_end g ▸ runEnd_isStation word g _

/-- The physical left endpoint of the run containing a gap. -/
def runLeftPoint {word : List Junction} (g : Fin (word.length + 1)) : {s // IsStation word s} :=
  if goingRight word g.val then ⟨(firstRunGap g).castSucc, firstRunGap_isStation g⟩
  else ⟨(lastRunGap g).succ, lastRunGap_isStation g⟩

/-- The physical right endpoint of the run containing a gap. -/
def runRightPoint {word : List Junction} (g : Fin (word.length + 1)) : {s // IsStation word s} :=
  if goingRight word g.val then ⟨(lastRunGap g).succ, lastRunGap_isStation g⟩
  else ⟨(firstRunGap g).castSucc, firstRunGap_isStation g⟩

theorem firstRunGap_same {word : List Junction} (g : Fin (word.length + 1)) :
    gapRun word (firstRunGap g) = gapRun word g :=
  Fin.ext (runEnd_same_run word g _)

theorem lastRunGap_same {word : List Junction} (g : Fin (word.length + 1)) :
    gapRun word (lastRunGap g) = gapRun word g :=
  Fin.ext (runEnd_same_run word g _)

/-- No gap of the same run lies beyond a run-end scan. -/
theorem gap_in_run {word : List Junction} {g h : Fin (word.length + 1)}
    (same : gapRun word h = gapRun word g) : firstRunGap g ≤ h ∧ h ≤ lastRunGap g := by
  have first := congrArg Fin.val (same.trans (firstRunGap_same g).symm)
  have last := congrArg Fin.val ((lastRunGap_same g).trans same.symm)
  constructor
  · by_contra! before
    exact no_station_inside_run first before (Nat.le_refl _) (firstRunGap_isStation g)
  · by_contra! after
    have inside : (lastRunGap g).succ.val ≤ h.val := by
      simpa only [Fin.val_succ] using Nat.succ_le_of_lt after
    exact no_station_inside_run last (Nat.lt_succ_self _) inside (lastRunGap_isStation g)

theorem runEndpoints_ordered_of_gaps {word : List Junction} {x : WordPoint word → Nat}
    (order : ∀ g, x (gapLeft word g) < x (gapRight word g)) (g : Fin (word.length + 1)) :
    x (runLeftPoint g).val < x (runRightPoint g).val := by
  obtain ⟨lo, hi⟩ := gap_in_run (g := g) rfl
  have same : gapRun word (firstRunGap g) = gapRun word (lastRunGap g) :=
    (firstRunGap_same g).trans (lastRunGap_same g).symm
  have direction : goingRight word (firstRunGap g).val = goingRight word g.val :=
    congrArg (fun a : RunIndex word => a.val % 2 == 0) (firstRunGap_same g)
  have coordinates := Horizontal.run_coordinate_order_of_gaps order (lo.trans hi) (congrArg Fin.val same)
  rw [direction] at coordinates
  cases side : goingRight word g.val <;> simpa [runLeftPoint, runRightPoint, side] using coordinates

/-- Coordinate order along a run, including equal points. -/
theorem Horizontal.weak_order_on_run_of_gaps {word : List Junction} {x : WordPoint word → Nat}
    (order : ∀ g, x (gapLeft word g) < x (gapRight word g))
    {first last : Fin (word.length + 1)} (same : runNumber word first.val = runNumber word last.val)
    {s u : WordPoint word} (lo : first.val ≤ s.val) (hi : u.val ≤ last.val + 1) (su : s.val ≤ u.val) :
    if goingRight word first.val then x s ≤ x u else x u ≤ x s := by
  by_cases eq : s = u
  · subst u
    split <;> exact Nat.le_refl _
  have strict : s.val < u.val := Nat.lt_of_le_of_ne su (fun h => eq (Fin.ext h))
  let g : Fin (word.length + 1) := ⟨s.val, by have := last.isLt; omega⟩
  let k : Fin (word.length + 1) := ⟨u.val - 1, by have := last.isLt; omega⟩
  have between (i : Nat) (lower : first.val ≤ i) (upper : i ≤ last.val) :
      runNumber word i = runNumber word first.val :=
    Nat.le_antisymm ((runNumber_mono word upper).trans_eq same.symm) (runNumber_mono word lower)
  have gSame := between g.val lo (by dsimp [g]; omega)
  have kSame := between k.val (by dsimp [k]; omega) (by dsimp [k]; omega)
  have coordinates := Horizontal.run_coordinate_order_of_gaps order (first := g) (last := k)
    (by dsimp [g, k]; omega) (gSame.trans kSame.symm)
  have direction : goingRight word g.val = goingRight word first.val :=
    congrArg (fun n : Nat => n % 2 == 0) gSame
  have start : g.castSucc = s := Fin.ext rfl
  have finish : k.succ = u := Fin.ext (by dsimp [k]; omega)
  rw [start, finish, direction] at coordinates
  cases d : goingRight word first.val <;>
    simp only [d, Bool.false_eq_true, ite_false, ite_true] at coordinates ⊢ <;> exact coordinates.le

/-- Each gap lies between the endpoints of its run. -/
theorem Horizontal.gap_in_run_span_of_gaps {word : List Junction} {x : WordPoint word → Nat}
    (order : ∀ g, x (gapLeft word g) < x (gapRight word g)) (g : Fin (word.length + 1)) :
    x (runLeftPoint g).val ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x (runRightPoint g).val := by
  have same := (firstRunGap_same g).trans (lastRunGap_same g).symm
  have direction : goingRight word (firstRunGap g).val = goingRight word g.val :=
    congrArg (fun a : RunIndex word => a.val % 2 == 0) (firstRunGap_same g)
  obtain ⟨first, last⟩ := gap_in_run (g := g) rfl
  have left := Horizontal.weak_order_on_run_of_gaps order (congrArg Fin.val same) (s := (firstRunGap g).castSucc) (u := g.castSucc)
    (Nat.le_refl _) (Nat.le_succ_of_le last) first
  have right := Horizontal.weak_order_on_run_of_gaps order (congrArg Fin.val same) (s := g.succ) (u := (lastRunGap g).succ)
    (Nat.le_succ_of_le first) (Nat.le_refl _) (Nat.succ_le_succ last)
  cases side : goingRight word g.val
  · simpa [runLeftPoint, runRightPoint, gapLeft, gapRight, direction, side] using And.intro right left
  · simpa [runLeftPoint, runRightPoint, gapLeft, gapRight, direction, side] using And.intro left right

theorem runEndpoints_ordered {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b) (g : Fin (word.length + 1)) :
    x (runLeftPoint g).val < x (runRightPoint g).val :=
  runEndpoints_ordered_of_gaps (fun i => order _ _ (.gap i)) g

/-- The two scans of a run have the same endpoints from any gap on it. -/
theorem run_endpoints_eq {word : List Junction} {g h : Fin (word.length + 1)}
    (same : gapRun word g = gapRun word h) :
    runLeftPoint g = runLeftPoint h ∧ runRightPoint g = runRightPoint h := by
  have first : firstRunGap g = firstRunGap h := by
    apply le_antisymm
    · exact (gap_in_run ((firstRunGap_same h).trans same.symm)).1
    · exact (gap_in_run ((firstRunGap_same g).trans same)).1
  have last : lastRunGap g = lastRunGap h := by
    apply le_antisymm
    · exact (gap_in_run ((lastRunGap_same g).trans same)).2
    · exact (gap_in_run ((lastRunGap_same h).trans same.symm)).2
  have direction : goingRight word g.val = goingRight word h.val :=
    congrArg (fun a : RunIndex word => a.val % 2 == 0) same
  simp [runLeftPoint, runRightPoint, direction, first, last]

/-- An incident gap starts or ends its run at the station from which it
is read. -/
theorem incidentGaps_at_run_end {word : List Junction} {s : WordPoint word}
    {dir : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word s = some (dir, up, down)) (above : Bool) :
    let g := if above then up else down
    s = if dir then (runLeftPoint g).val else (runRightPoint g).val := by
  let g := if above then up else down
  obtain ⟨position, code⟩ := incident_wall_position read above
  have station : IsStation word s := stationOnBoundary_exists.mpr ⟨_, code⟩
  obtain ⟨first, last⟩ := gap_in_run (g := g) rfl
  change (firstRunGap g).val ≤ g.val at first
  change g.val ≤ (lastRunGap g).val at last
  change wallPosition g dir true = 2 * s.val at position
  change s = if dir then (runLeftPoint g).val else (runRightPoint g).val
  by_cases forward : dir = goingRight word g.val
  · have atS : s.val = g.val := by simp [wallPosition, forward] at position; omega
    have atFirst : (firstRunGap g).val = s.val := by
      by_contra ne
      exact no_station_inside_run (congrArg Fin.val (firstRunGap_same g)) (by omega) (by omega) station
    have eq : s = (firstRunGap g).castSucc := Fin.ext atFirst.symm
    cases hd : goingRight word g.val <;> simpa [forward, hd, runLeftPoint, runRightPoint] using eq
  · have atS : s.val = g.val + 1 := by simp [wallPosition, forward] at position; omega
    have atLast : (lastRunGap g).val + 1 = s.val := by
      by_contra ne
      exact no_station_inside_run (congrArg Fin.val (lastRunGap_same g).symm) (by omega) (by omega) station
    have eq : s = (lastRunGap g).succ := Fin.ext atLast.symm
    cases hd : goingRight word g.val <;> cases side : dir <;>
      simp [hd, side, runLeftPoint, runRightPoint] at forward ⊢ <;> exact eq

private theorem incGaps_spec {word : List Junction} {s : WordPoint word}
    {dir : Bool} {up down : Fin (word.length + 1)}
    (read : incidentGaps word s = some (dir, up, down)) :
    IsStation word s ∧ (up ≠ down → gapRun word up ≠ gapRun word down) ∧
    ∀ h, h = up ∨ h = down ↔ h.castSucc = s ∨ h.succ = s := by
  by_cases start : s.val = 0
  · have eq : s = 0 := Fin.ext start
    subst s
    obtain ⟨rfl, rfl, rfl⟩ : (true, (0 : Fin (word.length + 1)), (0 : Fin (word.length + 1))) =
        (dir, up, down) := Option.some.inj read
    refine ⟨Or.inl rfl, fun ne => (ne rfl).elim, fun h => ?_⟩
    simp only [or_self, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
    omega
  by_cases finish : s.val = word.length + 1
  · obtain ⟨rfl, rfl, rfl⟩ : (!goingRight word word.length, Fin.last word.length, Fin.last word.length) =
        (dir, up, down) := by simpa [incidentGaps, start, finish] using read
    refine ⟨Or.inr (Or.inl finish), fun ne => (ne rfl).elim, fun h => ?_⟩
    simp only [or_self, Fin.ext_iff, Fin.val_last, Fin.val_castSucc, Fin.val_succ, finish]
    have := h.isLt
    omega
  · have inside := s.isLt
    have bound : s.val - 1 < word.length := by omega
    let j : Fin word.length := ⟨s.val - 1, bound⟩
    have eq : s.val = j.val + 1 := by dsimp [j]; omega
    have lookup : word[s.val - 1]? = some word[j.val] := List.getElem?_eq_getElem bound
    simp only [incidentGaps, start, finish, ite_false, dite_false, lookup] at read
    have step := runNumber_step j.isLt
    cases letter : word[j.val] with
    | north | south => simp [letter] at read
    | east | west =>
      simp only [letter, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl, rfl⟩ := read
      refine ⟨by simp [IsStation, lookup, letter], ?_, fun h => ?_⟩
      · intro _ same
        have vals := congrArg Fin.val same
        simp [letter, toRay] at step
        simp only [gapRun, Fin.val_mk] at vals
        rw [eq, Nat.add_sub_cancel] at vals
        omega
      · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega

/-- An incident run has the station at the corresponding run endpoint.
The patch faces into the run. -/
theorem stationPatch_endpoints {word : List Junction} {c : GluingCandidate word.length}
    {patch : StationPatch word} (decoded : stationPatch word c = some patch) :
    (∀ w ∈ patch.incident, ∃ a, w = SlabWall.run a) ∧ patch.incident.Nodup ∧
    (∀ g : Fin (word.length + 1), SlabWall.run (gapRun word g) ∈ patch.incident →
      (c.station = (firstRunGap g).castSucc ∧ patch.rightward = goingRight word g.val) ∨
      (c.station = (lastRunGap g).succ ∧ patch.rightward = !goingRight word g.val)) ∧
    (∀ g : Fin (word.length + 1), c.station = (firstRunGap g).castSucc ∨ c.station = (lastRunGap g).succ →
      SlabWall.run (gapRun word g) ∈ patch.incident) := by
  cases read : incidentGaps word c.station with
  | none => simp [stationPatch, read] at decoded
  | some data =>
    obtain ⟨dir, up, down⟩ := data
    have fields := decoded
    simp [stationPatch, read] at fields
    have side : patch.rightward = dir := by
      exact congrArg StationPatch.rightward fields.symm
    have list : patch.incident =
        if up = down then [.run (gapRun word down)] else [.run (gapRun word down), .run (gapRun word up)] := by
      exact congrArg StationPatch.incident fields.symm
    obtain ⟨station, distinct, adjacent⟩ := incGaps_spec read
    have member (a : RunIndex word) : SlabWall.run a ∈ patch.incident ↔
        ∃ h, (h = up ∨ h = down) ∧ gapRun word h = a := by
      rw [list]
      by_cases same : up = down
      · subst up
        simp [eq_comm]
      · simp only [ite_eq_right same, List.mem_cons, List.not_mem_nil, or_false, SlabWall.run.injEq]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨down, Or.inr rfl, rfl⟩
          · exact ⟨up, Or.inl rfl, rfl⟩
        · rintro ⟨h, endpoint, run⟩
          rcases endpoint with rfl | rfl
          · exact Or.inr run.symm
          · exact Or.inl run.symm
    refine ⟨?_, ?_, fun g => ?_, fun g => ?_⟩
    · intro w
      rw [list]
      split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> aesop
    · rw [list]
      split
      · simp
      · rename_i neq
        simp [Ne.symm (distinct neq)]
    · rw [member]
      rintro ⟨h, atStation, same⟩
      have orientation : goingRight word h.val = goingRight word g.val :=
        congrArg (fun a : RunIndex word => a.val % 2 == 0) same
      have wall : wallPosition h dir true = 2 * c.station.val := by
        rcases atStation with rfl | rfl
        · exact (incident_wall_position read true).1
        · exact (incident_wall_position read false).1
      obtain ⟨lo, hi⟩ := gap_in_run same
      change (firstRunGap g).val ≤ h.val at lo
      change h.val ≤ (lastRunGap g).val at hi
      by_cases forward : dir = goingRight word h.val
      · have atStart : c.station.val = h.val := by
          simp [wallPosition, forward] at wall
          omega
        have first : (firstRunGap g).val = c.station.val := by
          by_contra! ne
          have sameFirst := congrArg Fin.val ((firstRunGap_same g).trans same.symm)
          exact no_station_inside_run sameFirst (by omega) (by omega) station
        exact Or.inl ⟨Fin.ext first.symm, side.trans (forward.trans orientation)⟩
      · have atFinish : c.station.val = h.val + 1 := by
          simp [wallPosition, forward] at wall
          omega
        have last : (lastRunGap g).val + 1 = c.station.val := by
          by_contra! ne
          have sameLast := congrArg Fin.val (same.trans (lastRunGap_same g).symm)
          exact no_station_inside_run sameLast (by omega) (by omega) station
        have backward : dir = !goingRight word h.val := by
          cases d : dir <;> cases h : goingRight word h.val <;> simp [d, h] at forward ⊢
        exact Or.inr ⟨Fin.ext last.symm, side.trans (backward.trans (congrArg Bool.not orientation))⟩
    · rw [member]
      rintro (eq | eq)
      · exact ⟨firstRunGap g, (adjacent _).mpr (Or.inl eq.symm), firstRunGap_same g⟩
      · exact ⟨lastRunGap g, (adjacent _).mpr (Or.inr eq.symm), lastRunGap_same g⟩

/-- Sorting the stations by any coordinates that satisfy the horizontal
constraints determines the run extents required by the vertical sweep. -/
theorem exists_runExtents_of_station_order {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3} {x : WordPoint word → Nat}
    (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {last : Nat} (stations : Fin last ≃ {s // IsStation word s})
    (sorted : StrictMono fun i => x (stations i).val)
    (cuts : Fin last → GluingCandidate word.length) (patch : Fin last → StationPatch word)
    (location : ∀ i, (cuts i).station = (stations i).val)
    (decoded : ∀ i, stationPatch word (cuts i) = some (patch i)) :
    ∃ left right, StationPatch.RunExtents patch left right := by
  classical
  choose gap gapRun_eq using gapRun_surjective word
  let first (a : RunIndex word) := stations.symm
    ⟨(firstRunGap (gap a)).castSucc, firstRunGap_isStation (gap a)⟩
  let lastGap (a : RunIndex word) := stations.symm
    ⟨(lastRunGap (gap a)).succ, lastRunGap_isStation (gap a)⟩
  let forward (a : RunIndex word) := goingRight word (gap a).val
  let lo a := if forward a then first a else lastGap a
  let hi a := if forward a then lastGap a else first a
  have index (i : Fin last) (s : {s // IsStation word s}) :
      (cuts i).station = s.val ↔ i = stations.symm s := by
    rw [location, ← stations.apply_eq_iff_eq, stations.apply_symm_apply, Subtype.ext_iff]
  have endpoint (i : Fin last) (a : RunIndex word) :
      SlabWall.run a ∈ (patch i).incident →
        (i = first a ∧ (patch i).rightward = forward a) ∨
        (i = lastGap a ∧ (patch i).rightward = !forward a) := by
    have hit := (stationPatch_endpoints (decoded i)).2.2.1 (gap a)
    rw [gapRun_eq] at hit
    intro member
    exact (hit member).imp
      (fun h => ⟨(index i ⟨_, firstRunGap_isStation _⟩).mp h.1, h.2⟩)
      (fun h => ⟨(index i ⟨_, lastRunGap_isStation _⟩).mp h.1, h.2⟩)
  have atEnd (i : Fin last) (a : RunIndex word) :
      i = first a ∨ i = lastGap a → SlabWall.run a ∈ (patch i).incident := by
    have hit := (stationPatch_endpoints (decoded i)).2.2.2 (gap a)
    rw [gapRun_eq] at hit
    intro which
    exact hit (which.imp ((index i ⟨_, firstRunGap_isStation _⟩).mpr)
      ((index i ⟨_, lastRunGap_isStation _⟩).mpr))
  have ordered (a : RunIndex word) : lo a < hi a := by
    have span : (firstRunGap (gap a)).val ≤ (lastRunGap (gap a)).val :=
      (gap_in_run (g := gap a) rfl).1.trans (gap_in_run (g := gap a) rfl).2
    have same := congrArg Fin.val ((firstRunGap_same (gap a)).trans (lastRunGap_same (gap a)).symm)
    have direction := congrArg (fun r : RunIndex word => r.val % 2 == 0) (firstRunGap_same (gap a))
    change goingRight word (firstRunGap (gap a)).val = forward a at direction
    have coords := Horizontal.run_coordinate_order order span same
    rw [direction] at coords
    apply sorted.lt_iff_lt.mp
    cases h : forward a <;> simpa [lo, hi, first, lastGap, h] using coords
  have physical (i : Fin last) (a : RunIndex word)
      (mem : SlabWall.run a ∈ (patch i).incident) :
      (i = lo a ∧ (patch i).rightward = true) ∨ (i = hi a ∧ (patch i).rightward = false) := by
    cases dir : forward a <;> simpa [lo, hi, dir, or_comm] using endpoint i a mem
  have physicalMem (i : Fin last) (a : RunIndex word) :
      i = lo a ∨ i = hi a → SlabWall.run a ∈ (patch i).incident := by
    cases dir : forward a <;> simpa [lo, hi, dir, or_comm] using atEnd i a
  refine ⟨fun a => (lo a).val + 1, fun a => (hi a).val,
    ⟨fun a => ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt (ordered a), (hi a).isLt⟩,
      fun i => (stationPatch_endpoints (decoded i)).1,
      fun i => (stationPatch_endpoints (decoded i)).2.1, ?_, ?_⟩⟩
  · intro i a
    have atIndex : (lo a).val + 1 = i.val + 1 ↔ i = lo a := by simp [Fin.ext_iff, eq_comm]
    rw [atIndex]
    constructor
    · rintro ⟨dir, mem⟩
      rcases physical i a mem with ⟨eq, _⟩ | ⟨_, away⟩
      · exact eq
      · simp [dir] at away
    · intro eq
      have mem := physicalMem i a (Or.inl eq)
      refine ⟨?_, mem⟩
      rcases physical i a mem with ⟨_, dir⟩ | ⟨other, _⟩
      · exact dir
      · exact ((ordered a).ne (eq.symm.trans other)).elim
  · intro i a
    have atIndex : (hi a).val = i.val ↔ i = hi a := by simp [Fin.ext_iff, eq_comm]
    rw [atIndex]
    constructor
    · rintro ⟨dir, mem⟩
      rcases physical i a mem with ⟨_, away⟩ | ⟨eq, _⟩
      · simp [dir] at away
      · exact eq
    · intro eq
      have mem := physicalMem i a (Or.inr eq)
      refine ⟨?_, mem⟩
      rcases physical i a mem with ⟨other, _⟩ | ⟨_, dir⟩
      · exact ((ordered a).ne (other.symm.trans eq)).elim
      · exact dir

/-- A run is live from the event at its physical left endpoint up to
the event at its physical right endpoint. -/
theorem StationPatch.RunExtents.endpoint_positions {word : List Junction} {last : Nat}
    {stations : Fin last ≃ {s // IsStation word s}} {cuts : Fin last → GluingCandidate word.length}
    {patch : Fin last → StationPatch word} (location : ∀ i, (cuts i).station = (stations i).val)
    (decoded : ∀ i, stationPatch word (cuts i) = some (patch i))
    {left right : RunIndex word → Nat} (extents : StationPatch.RunExtents patch left right)
    (g : Fin (word.length + 1)) :
    left (gapRun word g) = (stations.symm (runLeftPoint g)).val + 1 ∧
      right (gapRun word g) = (stations.symm (runRightPoint g)).val := by
  let a := gapRun word g
  let first := stations.symm ⟨(firstRunGap g).castSucc, firstRunGap_isStation g⟩
  let finish := stations.symm ⟨(lastRunGap g).succ, lastRunGap_isStation g⟩
  have fPoint : (stations first).val = (firstRunGap g).castSucc :=
    congrArg Subtype.val (stations.apply_symm_apply _)
  have lPoint : (stations finish).val = (lastRunGap g).succ :=
    congrArg Subtype.val (stations.apply_symm_apply _)
  have different : (firstRunGap g).castSucc ≠ (lastRunGap g).succ := by
    have firstLe : (firstRunGap g).val ≤ g.val := (gap_in_run (g := g) rfl).1
    have lastLe : g.val ≤ (lastRunGap g).val := (gap_in_run (g := g) rfl).2
    intro eq
    have vals := congrArg Fin.val eq
    simp only [Fin.val_castSucc, Fin.val_succ] at vals
    omega
  have fAt := (location first).trans fPoint
  have lAt := (location finish).trans lPoint
  obtain ⟨_, _, fDir, fMem⟩ := stationPatch_endpoints (decoded first)
  obtain ⟨_, _, lDir, lMem⟩ := stationPatch_endpoints (decoded finish)
  have fIncident := fMem g (Or.inl fAt)
  have lIncident := lMem g (Or.inr lAt)
  have fRight : (patch first).rightward = goingRight word g.val := by
    rcases fDir g fIncident with ⟨_, dir⟩ | ⟨wrong, _⟩
    · exact dir
    · exact (different (fAt.symm.trans wrong)).elim
  have lRight : (patch finish).rightward = !goingRight word g.val := by
    rcases lDir g lIncident with ⟨wrong, _⟩ | ⟨_, dir⟩
    · exact (different (wrong.symm.trans lAt)).elim
    · exact dir
  cases dir : goingRight word g.val with
  | false =>
    simpa only [runLeftPoint, runRightPoint, dir, Bool.false_eq_true, ite_false] using
      And.intro ((extents.starts finish a).mp ⟨by simp [lRight, dir], lIncident⟩)
        ((extents.finishes first a).mp ⟨fRight.trans dir, fIncident⟩)
  | true =>
    simpa only [runLeftPoint, runRightPoint, dir, ite_true] using
      And.intro ((extents.starts first a).mp ⟨fRight.trans dir, fIncident⟩)
        ((extents.finishes finish a).mp ⟨by simp [lRight, dir], lIncident⟩)

/-- A pairing of the gap ends of an accepted tree, ordered by horizontal
coordinates, yields a global height order and finite-gap adjacency. -/
theorem Vertical.exists_heights_of_gap_end_pairing {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {x : WordPoint word → Nat} (order : ∀ a b, Horizontal.Before t a b → x a < x b)
    {last : Nat} (stationAt : Fin last ≃ {v // t.Contains v})
    (sorted : StrictMono fun i =>
      x ((Prepared.all word exterior).get (stationAt i).val).candidate.station)
    (patch : Fin last → StationPatch word)
    (decoded : ∀ i,
      stationPatch word ((Prepared.all word exterior).get (stationAt i).val).state.gluing = some (patch i))
    {β : Type*} [Fintype β] {slot : β → SlabSweep.GapEnd (SlabWall word)}
    (pairs : SlabSweep.GapEnd.Pairing slot)
    (initial : (SlabSweep.GapEnd.Pairing.rightFacing slot 0).Perm [(.bottom, .top)])
    (leaving : ∀ i : Fin last, (SlabSweep.GapEnd.Pairing.leftFacing slot (i.val + 1)).Perm
      (SlabSweep.gaps ((patch i).lower ::
        ((if (patch i).rightward then [] else (patch i).incident) ++ [(patch i).upper]))))
    (entering : ∀ i : Fin last, (SlabSweep.GapEnd.Pairing.rightFacing slot (i.val + 1)).Perm
      (SlabSweep.gaps ((patch i).lower ::
        ((if (patch i).rightward then (patch i).incident else []) ++ [(patch i).upper])))) :
    ∃ left right : RunIndex word → Nat, StationPatch.RunExtents patch left right ∧
      ∃ height : RunIndex word → Nat, Function.Injective height ∧
        (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
        (∀ a b, Below t a b → height a < height b) ∧
        ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ SlabSweep.GapInterval.atSlab pairs.intervals i →
          height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c →
            ¬ (height a < height c ∧ height c < height b) := by
  let cuts (i : Fin last) := ((Prepared.all word exterior).get (stationAt i).val).state.gluing
  let stations := stationAt.trans (acceptedStationEquiv capOK valid)
  obtain ⟨left, right, extents⟩ := exists_runExtents_of_station_order order stations sorted
    cuts patch (fun _ => rfl) decoded
  have start := pairs.atSlab_zero_intervals ▸ initial
  have ends (i : Fin last) : (patch i).IntervalEnds pairs.intervals i.val :=
    ⟨(pairs.endsAt_intervals _).trans (leaving i), (pairs.startsAt_intervals _) ▸ entering i⟩
  exact ⟨left, right, extents,
    exists_heights_of_station_endpoints capOK valid stationAt stationAt.surjective
      patch decoded ends left right extents start⟩

end MapFolding.GluingCandidate
