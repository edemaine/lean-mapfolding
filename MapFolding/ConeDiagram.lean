import MapFolding.ConeStack
import MapFolding.DiagramCompleteness
import MapFolding.SearchCost

/-! Morgan's cone for words with no east turn. Every new run ends beyond
the preceding runs, and all its ray markers lie in that exposed part. -/

namespace MapFolding.RayDiagram

open RayMatching

private def radius (step i : Nat) : Nat := step * i

private def center (step count : Nat) : Nat := radius step count

private def sidePoint (c d : Nat) (right : Bool) : Nat :=
  if right then c + d else c - d

private def station (step count i : Nat) : Nat :=
  sidePoint (center step count) (radius step i) (decide (i % 2 = 1))

private def coneRun (step : Nat) (chunks : List (List Ray))
    (i : Fin chunks.length) : Run :=
  let right := decide (i.val % 2 = 0)
  let c := center step chunks.length
  ⟨station step chunks.length i.val, station step chunks.length (i.val + 1), i.val,
    (chunks.get i).zipIdx.map fun (ray, j) =>
      (sidePoint c (radius step i.val + j + 1) right, ray)⟩

private def cone (step : Nat) (chunks : List (List Ray)) : List Run :=
  List.ofFn (coneRun step chunks)

private theorem radius_succ (step i : Nat) :
    radius step (i + 1) = radius step i + step := by
  simp [radius, Nat.mul_add]

private theorem radius_mono (step : Nat) : Monotone (radius step) :=
  fun _ _ h => Nat.mul_le_mul_left step h

private theorem radius_strict {step : Nat} (pos : 0 < step) : StrictMono (radius step) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h pos

private theorem station_next (step count i : Nat) :
    station step count (i + 1) =
      sidePoint (center step count) (radius step (i + 1)) (decide (i % 2 = 0)) := by
  have parity : (i + 1) % 2 = 1 ↔ i % 2 = 0 := by omega
  have same : (decide ((i + 1) % 2 = 1)) = (decide (i % 2 = 0)) := by
    by_cases h : i % 2 = 0 <;> simp [h, parity]
  simp [station, same]

private theorem station_enclosed (step count : Nat) {i k : Nat} (le : i ≤ k) :
    center step count - radius step k ≤ station step count i ∧
      station step count i ≤ center step count + radius step k := by
  have d := radius_mono step le
  unfold station sidePoint
  split <;> omega

private theorem station_injective {step count : Nat} (pos : 0 < step) {i j : Nat}
    (hi : i ≤ count) (hj : j ≤ count) (same : station step count i = station step count j) :
    i = j := by
  have a : radius step i ≤ center step count := radius_mono step hi
  have b : radius step j ≤ center step count := radius_mono step hj
  have inj := (radius_strict pos).injective
  have zero : radius step 0 = 0 := Nat.mul_zero _
  unfold station sidePoint at same
  split at same <;> split at same <;> apply inj <;> omega

private theorem coneRun_span {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    (pos : 0 < step) :
    (coneRun step chunks i).forward = (decide (i.val % 2 = 0)) := by
  have bound : radius step (i.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := i.isLt; omega)
  have growth := radius_succ step i.val
  have older : radius step i.val ≤ center step chunks.length := by omega
  obtain ⟨startLow, startHigh⟩ := station_enclosed step chunks.length (Nat.le_refl i.val)
  change decide (station step chunks.length i.val < station step chunks.length (i.val + 1)) = _
  rw [station_next]
  by_cases h : i.val % 2 = 0 <;> simp [sidePoint, h] <;> omega

private theorem coneRun_mark {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    {mark : Nat × Ray} (mem : mark ∈ (coneRun step chunks i).marks)
    (fits : (chunks.get i).length < step) :
    ∃ d, radius step i.val < d ∧ d < radius step (i.val + 1) ∧
      mark.1 = sidePoint (center step chunks.length) d (decide (i.val % 2 = 0)) := by
  change mark ∈ ((chunks.get i).zipIdx.map _) at mem
  obtain ⟨⟨ray, j⟩, hj, rfl⟩ := List.mem_map.mp mem
  have index : j < (chunks.get i).length := by simpa using (List.mem_zipIdx hj).2.1
  have growth := radius_succ step i.val
  exact ⟨radius step i.val + j + 1, by omega, by omega, rfl⟩

private theorem coneRun_mark_exposed {step : Nat} {chunks : List (List Ray)}
    {i j : Fin chunks.length} (earlier : i < j) {mark : Nat × Ray}
    (mem : mark ∈ (coneRun step chunks j).marks) (fits : (chunks.get j).length < step) :
    (coneRun step chunks i).covers mark.1 = false := by
  obtain ⟨d, dlo, dhi, point⟩ := coneRun_mark mem fits
  have cap : radius step (j.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := j.isLt; omega)
  have ij : i.val + 1 ≤ j.val := earlier
  obtain ⟨startLow, startHigh⟩ := station_enclosed step chunks.length (show i.val ≤ j.val by omega)
  obtain ⟨finishLow, finishHigh⟩ := station_enclosed step chunks.length ij
  rw [point]
  unfold Run.covers Run.left Run.right
  change (decide (min (station step chunks.length i.val) (station step chunks.length (i.val + 1)) ≤ _) &&
    decide (_ ≤ max (station step chunks.length i.val) (station step chunks.length (i.val + 1)))) = false
  by_cases right : j.val % 2 = 0 <;> simp [sidePoint, right] <;> omega

private theorem adjacent_indices {α : Type} {xs : List α} {a b : α}
    (mem : (a, b) ∈ xs.zip xs.tail) :
    ∃ i, ∃ hi : i < xs.length, ∃ hj : i + 1 < xs.length, xs[i] = a ∧ xs[i + 1] = b := by
  obtain ⟨i, bound, eq⟩ := List.mem_iff_getElem.mp mem
  have span : i < xs.tail.length :=
    (show i < min xs.length xs.tail.length by simpa only [List.length_zip] using bound).trans_le
      (Nat.min_le_right _ _)
  have next : i + 1 < xs.length := by rw [List.length_tail] at span; omega
  rw [List.getElem_zip, List.getElem_tail] at eq
  exact ⟨i, by omega, next, Prod.mk.inj eq⟩

private def moves (right : Bool) (a b : Nat) : Prop :=
  if right then a < b else b < a

private theorem coneRun_finish_moves {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    {d : Nat} (hi : d < radius step (i.val + 1)) :
    moves (decide (i.val % 2 = 0))
      (sidePoint (center step chunks.length) d (decide (i.val % 2 = 0))) (coneRun step chunks i).finish := by
  have cap : radius step (i.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := i.isLt; omega)
  change moves _ _ (station step chunks.length (i.val + 1))
  rw [station_next]
  by_cases right : i.val % 2 = 0 <;> simp [moves, sidePoint, right] <;> omega

private theorem coneRun_points {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    (pos : 0 < step) (fits : (chunks.get i).length < step) :
    (coneRun step chunks i).points.Pairwise (moves (decide (i.val % 2 = 0))) := by
  let r := coneRun step chunks i
  have cap : radius step (i.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := i.isLt; omega)
  obtain ⟨startLow, startHigh⟩ := station_enclosed step chunks.length (Nat.le_refl i.val)
  have capMarks {d : Nat} (mem : d ∈ List.range' 0 (chunks.get i).length) :
      radius step i.val + d + 1 < radius step (i.val + 1) := by
    obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_range'] at eq
    have index : k < (chunks.get i).length := by simpa only [List.length_range'] using hk
    simp at eq
    have growth := radius_succ step i.val
    omega
  have runMarks : r.marks.map Prod.fst =
      (List.range' 0 (chunks.get i).length).map fun j =>
        sidePoint (center step chunks.length) (radius step i.val + j + 1) (decide (i.val % 2 = 0)) := by
    simp only [r, coneRun, List.map_map]
    rw [← List.zipIdx_map_snd, List.map_map]
    rfl
  change (r.start :: (r.marks.map Prod.fst ++ [r.finish])).Pairwise _
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hmark | hend
    · obtain ⟨mark, mem, rfl⟩ := List.mem_map.mp hmark
      obtain ⟨d, dlo, dhi, point⟩ := coneRun_mark mem fits
      change moves _ (station step chunks.length i.val) mark.1
      rw [point]
      by_cases right : i.val % 2 = 0 <;> simp [moves, sidePoint, right] <;> omega
    · obtain rfl : x = r.finish := by simpa using hend
      have growth := radius_succ step i.val
      have older : radius step i.val ≤ center step chunks.length := by omega
      change moves _ (station step chunks.length i.val) (station step chunks.length (i.val + 1))
      rw [station_next]
      by_cases right : i.val % 2 = 0 <;> simp [moves, sidePoint, right] <;> omega
  · rw [runMarks, List.pairwise_map]
    apply (List.pairwise_lt_range' (s := 0) (n := (chunks.get i).length)).imp_of_mem
    intro a b ha hb ab
    have fitA := capMarks ha
    have fitB := capMarks hb
    by_cases right : i.val % 2 = 0 <;> simp [moves, sidePoint, right] <;> omega
  · intro x hx y hy
    obtain ⟨mark, mem, rfl⟩ := List.mem_map.mp hx
    obtain rfl : y = r.finish := by simpa using hy
    obtain ⟨d, _, dhi, point⟩ := coneRun_mark mem fits
    rw [point]
    exact coneRun_finish_moves dhi

private theorem coneRun_ordered {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    (pos : 0 < step) (fits : (chunks.get i).length < step) :
    (coneRun step chunks i).wellOrdered = true := by
  let r := coneRun step chunks i
  have ordered := List.pairwise_iff_getElem.mp (coneRun_points pos fits)
  rw [Run.wellOrdered, List.all_eq_true]
  rintro ⟨a, b⟩ mem
  obtain ⟨k, hk, hn, eqA, eqB⟩ := adjacent_indices mem
  have stepMove := ordered k (k + 1) hk hn (by omega)
  rw [eqA, eqB] at stepMove
  rw [coneRun_span pos]
  by_cases right : i.val % 2 = 0 <;> simpa [moves, right] using stepMove

private theorem first_adjacent_mem_prefix {α : Type} {xs : List α} {x a b : α}
    (mem : (a, b) ∈ (xs ++ [x]).zip (xs ++ [x]).tail) : a ∈ xs := by
  induction xs with
  | nil => simp at mem
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.tail_cons,
        List.zip_nil_right, List.mem_singleton] at mem
      exact List.mem_singleton.mpr (congrArg Prod.fst mem)
    | cons d rest =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at mem
      rcases mem with eq | next
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq))
      · exact List.mem_cons_of_mem _ (ih next)

private theorem coneRun_segment {step : Nat} {chunks : List (List Ray)} {i : Fin chunks.length}
    (pos : 0 < step) (fits : (chunks.get i).length < step) {l u : Nat}
    (mem : (l, u) ∈ (coneRun step chunks i).segments) :
    l < u ∧ (if i.val % 2 = 0 then center step chunks.length + radius step i.val < u
      else l < center step chunks.length - radius step i.val) := by
  let r := coneRun step chunks i
  have dir := coneRun_span (i := i) pos
  have points := coneRun_points pos fits
  have cap : radius step (i.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := i.isLt; omega)
  have growth := radius_succ step i.val
  have order {xs : List Nat} (h : xs.Pairwise (· < ·)) (p : (l, u) ∈ xs.zip xs.tail) : l < u := by
    obtain ⟨j, hj, hn, eq₀, eq₁⟩ := adjacent_indices p
    simpa only [eq₀, eq₁] using List.pairwise_iff_getElem.mp h j (j + 1) hj hn (by omega)
  have beyond {x : Nat} (hx : x ∈ r.marks.map Prod.fst ++ [r.finish]) :
      ∃ d, radius step i.val < d ∧ d ≤ center step chunks.length ∧
        x = sidePoint (center step chunks.length) d (decide (i.val % 2 = 0)) := by
    rcases List.mem_append.mp hx with marked | finish
    · obtain ⟨mark, hm, rfl⟩ := List.mem_map.mp marked
      obtain ⟨d, dlo, dhi, point⟩ := coneRun_mark hm fits
      exact ⟨d, dlo, by omega, point⟩
    · obtain rfl : x = r.finish := by simpa using finish
      exact ⟨radius step (i.val + 1), by omega, cap, station_next _ _ _⟩
  change (l, u) ∈ r.segments at mem
  by_cases right : i.val % 2 = 0
  · have forward : r.forward = true := by simpa [r, right] using dir
    simp only [Run.segments, forward, ite_true] at mem
    have increasing : r.points.Pairwise (· < ·) := by
      rw [show decide (i.val % 2 = 0) = true by simp [right]] at points
      exact points
    have last : u ∈ r.marks.map Prod.fst ++ [r.finish] := (List.of_mem_zip mem).2
    obtain ⟨d, dlo, _, point⟩ := beyond last
    have eq : u = center step chunks.length + d := by simpa [sidePoint, right] using point
    exact ⟨order increasing mem, by simp only [right, ite_true]; omega⟩
  · have forward : r.forward = false := by simpa [r, right] using dir
    simp only [Run.segments, forward, Bool.false_eq_true, ite_false] at mem
    have increasing : r.points.reverse.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]
      rw [show decide (i.val % 2 = 0) = false by simp [right]] at points
      exact points
    have reversed : r.points.reverse = (r.marks.map Prod.fst ++ [r.finish]).reverse ++ [r.start] := by
      change (r.start :: (r.marks.map Prod.fst ++ [r.finish])).reverse = _
      simp
    have last : l ∈ r.marks.map Prod.fst ++ [r.finish] := by
      have inPrefix : l ∈ (r.marks.map Prod.fst ++ [r.finish]).reverse :=
        first_adjacent_mem_prefix (by simpa only [reversed] using mem)
      simpa only [List.mem_reverse] using inPrefix
    obtain ⟨d, dlo, dhi, point⟩ := beyond last
    have eq : l = center step chunks.length - d := by simpa [sidePoint, right] using point
    exact ⟨order increasing mem, by simp only [right, ite_false]; omega⟩

private theorem coneRun_unconstrained {step : Nat} {chunks : List (List Ray)}
    {i : Fin chunks.length} (pos : 0 < step) (fits : (chunks.get i).length < step)
    {l u : Nat} (mem : (l, u) ∈ (coneRun step chunks i).segments) :
    constrained (cone step chunks) (coneRun step chunks i) l u = false := by
  rw [Bool.eq_false_iff]
  intro yes
  obtain ⟨lu, exposed⟩ := coneRun_segment pos fits mem
  have envelope (low : Run) (hl : low ∈ cone step chunks)
      (below : low.height < (coneRun step chunks i).height) :
      center step chunks.length - radius step i.val ≤ low.left ∧
        low.right ≤ center step chunks.length + radius step i.val := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    have le : j.val + 1 ≤ i.val := below
    obtain ⟨startLow, startHigh⟩ := station_enclosed step chunks.length (show j.val ≤ i.val by omega)
    obtain ⟨finishLow, finishHigh⟩ := station_enclosed step chunks.length le
    change _ ≤ min (station step chunks.length j.val) (station step chunks.length (j.val + 1)) ∧
      max (station step chunks.length j.val) (station step chunks.length (j.val + 1)) ≤ _
    omega
  by_cases right : i.val % 2 = 0
  · have hu : center step chunks.length + radius step i.val < u := by simpa [right] using exposed
    obtain ⟨low, hl, below, _, visible⟩ := (constrained_iff _ _ _ _).mp yes (u - 1) (by omega) (by omega)
    have endBound := (envelope low hl below).2
    omega
  · have hl : l < center step chunks.length - radius step i.val := by simpa [right] using exposed
    obtain ⟨low, hlow, below, visible, _⟩ := (constrained_iff _ _ _ _).mp yes l (Nat.le_refl l) lu
    have startBound := (envelope low hlow below).1
    omega

private theorem cone_head {step : Nat} {chunks : List (List Ray)} (ne : chunks ≠ []) :
    (cone step chunks).head? = some (coneRun step chunks ⟨0, by cases chunks <;> simp_all⟩) := by
  cases chunks with
  | nil => contradiction
  | cons chunk chunks => simp [cone, List.ofFn_succ]

private theorem cone_stations {step : Nat} {chunks : List (List Ray)} (ne : chunks ≠ []) :
    stationAbscissas (cone step chunks) =
      List.ofFn (fun i : Fin (chunks.length + 1) => station step chunks.length i.val) := by
  rw [stationAbscissas, cone_head ne]
  simp only [Option.map_some, Option.toList, List.singleton_append]
  rw [List.ofFn_succ]
  change station step chunks.length 0 :: _ = _
  simp only [cone, List.map_ofFn]
  rfl

private theorem cone_heights_pairwise (step : Nat) (chunks : List (List Ray)) :
    (cone step chunks).Pairwise (fun a b => a.height < b.height) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simpa [cone, coneRun] using lt

private theorem cone_marks_miss_stations {step : Nat} {chunks : List (List Ray)} (ne : chunks ≠ [])
    {i : Fin chunks.length} {mark : Nat × Ray}
    (mem : mark ∈ (coneRun step chunks i).marks) (fits : (chunks.get i).length < step) :
    (stationAbscissas (cone step chunks)).contains mark.1 = false := by
  obtain ⟨d, dlo, dhi, point⟩ := coneRun_mark mem fits
  have cap : radius step (i.val + 1) ≤ center step chunks.length :=
    radius_mono step (by have := i.isLt; omega)
  rw [Bool.eq_false_iff, cone_stations ne]
  intro hit
  obtain ⟨j, same⟩ := List.mem_ofFn.mp (List.contains_iff_mem.mp hit)
  have capJ : radius step j.val ≤ center step chunks.length :=
    radius_mono step (by have := j.isLt; omega)
  have diff : radius step j.val ≠ d := by
    by_cases le : j.val ≤ i.val
    · have lower := radius_mono step le
      omega
    · have upper := radius_mono step (show i.val + 1 ≤ j.val by omega)
      omega
  rw [point] at same
  unfold station sidePoint at same
  split at same <;> split at same <;> omega

private theorem cone_centerline {step : Nat} {chunks : List (List Ray)} (ne : chunks ≠ [])
    (pos : 0 < step) (fits : ∀ i : Fin chunks.length, (chunks.get i).length < step) :
    simpleCenterline (cone step chunks) = true := by
  let runs := cone step chunks
  have empty : runs.isEmpty = false := by
    cases chunks <;> simp_all [runs, cone, List.ofFn_succ]
  have first : (runs.head?.map Run.forward).getD false = true := by
    change ((cone step chunks).head?.map Run.forward).getD false = true
    rw [cone_head ne]
    simp [coneRun_span pos]
  have heights : (runs.map Run.height).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (cone_heights_pairwise step chunks).imp Nat.ne_of_lt
  have stations : (stationAbscissas runs).Nodup := by
    change (stationAbscissas (cone step chunks)).Nodup
    rw [cone_stations ne, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt same
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn] at same
    exact lt.ne (station_injective pos (by omega) (by omega) same)
  have ordered : ∀ r ∈ runs, r.wellOrdered = true := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact coneRun_ordered pos (fits i)
  have joined : ∀ p ∈ runs.zip runs.tail, joins runs p.1 p.2 = true := by
    rintro ⟨a, b⟩ mem
    obtain ⟨i, hi, hj, eqA, eqB⟩ := adjacent_indices mem
    simp only [runs, cone, List.getElem_ofFn] at eqA eqB
    rw [← eqA, ← eqB]
    let ia : Fin chunks.length := ⟨i, by simpa [runs, cone] using hi⟩
    let ib : Fin chunks.length := ⟨i+1, by simpa [runs, cone] using hj⟩
    change joins runs (coneRun step chunks ia) (coneRun step chunks ib) = true
    have meeting : (coneRun step chunks ia).finish = (coneRun step chunks ib).start := rfl
    have opposite : (coneRun step chunks ia).forward ≠ (coneRun step chunks ib).forward := by
      rw [coneRun_span pos, coneRun_span pos]
      change decide (i % 2 = 0) ≠ decide ((i + 1) % 2 = 0)
      by_cases parity : i % 2 = 0
      · have flip : (i + 1) % 2 ≠ 0 := by omega
        simp [parity, flip]
      · have flip : (i + 1) % 2 = 0 := by omega
        simp [parity, flip]
    simp [joins, meeting, opposite, show (coneRun step chunks ia).height = i from rfl,
      show (coneRun step chunks ib).height = i + 1 from rfl]
    intro x _
    exact Or.inl (by omega)
  have clear : ∀ r ∈ runs, ∀ mark ∈ r.marks, (stationAbscissas runs).contains mark.1 = false := by
    intro r hr mark hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact cone_marks_miss_stations ne hm (fits i)
  change simpleCenterline runs = true
  simpa [simpleCenterline, empty, first, heights, stations, List.all_eq_true] using
    And.intro (And.intro ordered joined) clear

private theorem cone_check {step : Nat} {chunks : List (List Ray)} (ne : chunks ≠ [])
    (pos : 0 < step) (fits : ∀ i : Fin chunks.length, (chunks.get i).length < step) :
    check (cone step chunks) = true := by
  have matched : matchingRays (cone step chunks) = true := by
    simp only [matchingRays, List.all_eq_true]
    intro r hr mark hm low hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    by_cases lt : j < i
    · have exposed := coneRun_mark_exposed lt hm (fits i)
      simp [exposed]
    · have notBelow : ¬ (coneRun step chunks j).height < (coneRun step chunks i).height := lt
      simp [notBelow]
  have balance : balancedSegments (cone step chunks) = true := by
    simp only [balancedSegments, List.all_eq_true]
    rintro r hr ⟨l, u⟩ mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    rw [coneRun_unconstrained pos (fits i) mem]
    rfl
  simp [check, cone_centerline ne pos fits, matched, balance]


private def rayWord (rays : List Ray) : List Junction :=
  rays.map fun r => if r = .north then .north else .south

private def chunkWord : List (List Ray) → List Junction
  | [] => []
  | rays :: rest => rayWord rays ++ (if rest.isEmpty then [] else [.west]) ++ chunkWord rest

private theorem word_of_ascending (runs : List Run)
    (ascending : runs.Pairwise (fun a b => a.height < b.height)) :
    word runs = chunkWord (runs.map fun r => r.marks.map Prod.snd) := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨higher, tail⟩ := List.pairwise_cons.mp ascending
    have eq := ih tail
    cases rest with
    | nil => simp [word, chunkWord, rayWord, List.map_map, Function.comp_def]
    | cons next rest =>
      have lt : ¬ next.height < r.height := Nat.not_lt_of_ge (higher _ List.mem_cons_self).le
      simp only [word, chunkWord, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        rayWord, List.map_map, Function.comp_def, gt_iff_lt, lt]
      simpa only [word, chunkWord, rayWord, List.map_cons, List.map_map, Function.comp_def] using
        congrArg (fun w => r.marks.map (fun m => if m.2 = .north then .north else .south) ++
          [.west] ++ w) eq

private theorem cone_word (step : Nat) (chunks : List (List Ray)) :
    word (cone step chunks) = chunkWord chunks := by
  rw [word_of_ascending _ (cone_heights_pairwise step chunks)]
  congr 1
  apply List.ext_getElem
  · simp [cone]
  · intro i hi hj
    simp only [cone, List.getElem_map, List.getElem_ofFn, coneRun, List.map_map]
    change ((chunks[i]).zipIdx.map Prod.fst) = chunks[i]
    exact List.zipIdx_map_fst _ _

private theorem exists_chunks (w : List Junction) (noEast : .east ∉ w) :
    ∃ chunks : List (List Ray), chunks ≠ [] ∧ chunkWord chunks = w := by
  induction w with
  | nil => exact ⟨[[]], by simp, rfl⟩
  | cons k tail ih =>
    have rest : .east ∉ tail := fun mem => noEast (List.mem_cons_of_mem _ mem)
    obtain ⟨chunks, ne, eq⟩ := ih rest
    cases k with
    | east => exact (noEast List.mem_cons_self).elim
    | west =>
      have nonempty : chunks.isEmpty = false := by cases chunks <;> simp_all
      exact ⟨[] :: chunks, by simp, by simp [chunkWord, rayWord, nonempty, eq]⟩
    | north =>
      cases chunks with
      | nil => contradiction
      | cons rays chunks =>
        refine ⟨(.north :: rays) :: chunks, by simp, ?_⟩
        simpa [chunkWord, rayWord] using congrArg (List.cons .north) eq
    | south =>
      cases chunks with
      | nil => contradiction
      | cons rays chunks =>
        refine ⟨(.south :: rays) :: chunks, by simp, ?_⟩
        simpa [chunkWord, rayWord] using congrArg (List.cons .south) eq

private theorem length_le_markerCount {chunks : List (List Ray)} {rays : List Ray}
    (mem : rays ∈ chunks) : rays.length ≤ (chunks.map List.length).sum := by
  induction chunks with
  | nil => simp at mem
  | cons chunk chunks ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have le := ih mem
      simp only [List.map_cons, List.sum_cons]
      omega

/-- An ascending cone ends beyond the spans of all preceding runs. -/
theorem exists_of_no_east_with_extreme_finish (w : List Junction) (noEast : .east ∉ w) :
    ∃ past last, word (past ++ [last]) = w ∧ check (past ++ [last]) = true ∧
      (∀ r ∈ past, r.height < last.height) ∧
      ∀ r ∈ past, if last.forward then r.right ≤ last.finish else last.finish ≤ r.left := by
  obtain ⟨chunks, ne, reads⟩ := exists_chunks w noEast
  let step := (chunks.map List.length).sum + 1
  have fits (i : Fin chunks.length) : (chunks.get i).length < step :=
    Nat.lt_succ_of_le (length_le_markerCount (List.get_mem chunks i))
  let runs := cone step chunks
  have nonempty : runs ≠ [] := by simpa [runs, cone] using ne
  let past := runs.dropLast
  let last := runs.getLast nonempty
  have eq : past ++ [last] = runs := List.dropLast_append_getLast nonempty
  have asc := cone_heights_pairwise step chunks
  change runs.Pairwise (fun a b => a.height < b.height) at asc
  rw [← eq] at asc
  have high r hr := (List.pairwise_append.mp asc).2.2 r hr last (by simp)
  refine ⟨past, last, ?_, ?_, high, ?_⟩
  · rw [eq]
    exact (cone_word _ _).trans reads
  · rw [eq]
    exact cone_check ne (by omega) fits

  · intro r hr
    have memR : r ∈ runs := by rw [← eq]; exact List.mem_append_left _ hr
    have memLast : last ∈ runs := by rw [← eq]; simp
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp memR
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp memLast
    have lt : a.val < b.val := by simpa only [← ha, ← hb, coneRun] using high r hr
    have oldStart := station_enclosed step chunks.length (show a.val ≤ b.val + 1 by omega)
    have oldFinish := station_enclosed step chunks.length (show a.val + 1 ≤ b.val + 1 by omega)
    rw [← ha, ← hb, coneRun_span (by omega)]
    change (if decide (b.val % 2 = 0) then
      max (station step chunks.length a.val) (station step chunks.length (a.val + 1)) ≤
        station step chunks.length (b.val + 1)
      else station step chunks.length (b.val + 1) ≤
        min (station step chunks.length a.val) (station step chunks.length (a.val + 1)))
    rw [station_next step chunks.length b.val]
    by_cases heading : b.val % 2 = 0
    · simpa only [heading, decide_true, ↓reduceIte, sidePoint] using max_le oldStart.2 oldFinish.2
    · simpa only [heading, decide_false, ↓reduceIte, Bool.false_eq_true, sidePoint] using
        le_min oldStart.1 oldFinish.1

/-- An ascending cone ends at a highest run. This choice of endpoint
permits composition with a descending diagram. -/
theorem exists_of_no_east_with_highest_finish (w : List Junction) (noEast : .east ∉ w) :
    ∃ past last, word (past ++ [last]) = w ∧ check (past ++ [last]) = true ∧
      ∀ r ∈ past, r.height < last.height := by
  obtain ⟨past,last,read,valid,highest,_⟩ := exists_of_no_east_with_extreme_finish w noEast
  exact ⟨past,last,read,valid,highest⟩

/-- Every compass word with no east turn has a valid cone ray diagram. -/
theorem exists_of_no_east (w : List Junction) (noEast : .east ∉ w) :
    ∃ runs, word runs = w ∧ check runs = true := by
  obtain ⟨past, last, reads, checked, _⟩ := exists_of_no_east_with_highest_finish w noEast
  exact ⟨past ++ [last], reads, checked⟩

end MapFolding.RayDiagram

namespace MapFolding

/-- The stack and ray-diagram models agree for the no-east cone case. -/
theorem flatFoldable_iff_rayDiagram_of_no_east {m : Nat} (first : Bool)
    (letters : Fin m → Junction) (noEast : ∀ j, letters j ≠ .east) :
    FlatFoldable (Assignment.fromJunctions first letters) ↔
      ∃ runs, RayDiagram.word runs = (List.finRange m).map letters ∧
        RayDiagram.check runs = true := by
  have missing : .east ∉ (List.finRange m).map letters := by
    intro mem
    obtain ⟨j, _, eq⟩ := List.mem_map.mp mem
    exact noEast j eq
  exact ⟨fun _ => RayDiagram.exists_of_no_east _ missing, fun _ => flatFoldable_of_no_east _ _ noEast⟩

/-- This case is accepted by the polynomial-time implementation. -/
theorem GluingCandidate.solveWordCached_of_no_east (w : List Junction) (noEast : .east ∉ w) :
    GluingCandidate.solveWordCached w = true := by
  obtain ⟨runs, rfl, valid⟩ := RayDiagram.exists_of_no_east w noEast
  rw [GluingCandidate.solveWordCached_eq]
  exact RayDiagram.solveWord_of_diagram valid

/-- On no-east words the cached algorithm decides static flat foldability
for either choice of the first seam label. -/
theorem GluingCandidate.solveWordCached_iff_flatFoldable_of_no_east (w : List Junction)
    (first : Bool) (noEast : .east ∉ w) :
    GluingCandidate.solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  ⟨fun _ => flatFoldable_of_no_east first w.get (fun j eq => noEast (eq ▸ List.get_mem w j)),
    fun _ => GluingCandidate.solveWordCached_of_no_east w noEast⟩

end MapFolding
