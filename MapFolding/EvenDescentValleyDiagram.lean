import MapFolding.RaySplice

/-! A ray diagram for a valley with an even descent chain. Ascending
runs reach beyond all lower runs in the direction of traversal. -/

namespace MapFolding.RayDiagram

open RayMatching

private def station (k m i : Nat) : Nat :=
  if i = 0 then m + 2
  else if i ≤ k then
    if i % 2 = 0 then m + i + 2 else m + 2 * k + 7 - i
  else if i % 2 = 0 then m - (i - (k + 1)) else m + 2 * k + 7 + (i - (k + 1))

private def height (k i : Nat) : Nat := if i ≤ k then k - i else i

private def finalMark (k m : Nat) : Nat :=
  if m % 2 = 0 then 2 * m + 2 * k + 6 else 1

private def turnRun (k m : Nat) (a b : Ray) (i : Fin (k + m + 1)) : Run :=
  ⟨station k m i.val, station k m (i.val + 1), height k i.val,
    if i.val = 0 then [(m + 3, a)] else if i.val = k + m then [(finalMark k m, b)] else []⟩

private def turnRuns (k m : Nat) (a b : Ray) : List Run := List.ofFn (turnRun k m a b)

private theorem station_injective {k m i j : Nat} (hi : i ≤ k + m + 1) (hj : j ≤ k + m + 1)
    (eq : station k m i = station k m j) : i = j := by
  unfold station at eq
  split_ifs at eq <;> omega

private theorem outward {k m i j : Nat} (even : k % 2 = 0) (after : k < i)
    (bound : i ≤ k + m) (earlier : j ≤ i) :
    if i % 2 = 0 then station k m j + 2 ≤ station k m (i + 1)
    else station k m (i + 1) + 2 ≤ station k m j := by
  unfold station
  split_ifs <;> first | contradiction | omega

private theorem final_station {k m : Nat} (even : k % 2 = 0) :
    station k m (k + m + 1) = if m % 2 = 0 then 2 * m + 2 * k + 7 else 0 := by
  unfold station
  split_ifs <;> first | contradiction | omega

private theorem run_forward {k m : Nat} (even : k % 2 = 0) (a b : Ray) (i : Fin (k + m + 1)) :
    (turnRun k m a b i).forward = decide (i.val % 2 = 0) := by
  have h := i.isLt
  simp only [turnRun, Run.forward]
  apply decide_eq_decide.mpr
  unfold station
  split_ifs <;> first | contradiction | omega

private theorem run_ordered {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray) (i : Fin (k + m + 1)) :
    (turnRun k m a b i).wellOrdered = true := by
  have bound := i.isLt
  rw [Run.wellOrdered, run_forward even]
  simp only [Run.points, turnRun]
  by_cases zero : i.val = 0
  · simp [zero, station]
    (split_ifs <;> simp_all); omega
  by_cases last : i.val = k + m
  · have mParity : (k + m) % 2 = m % 2 := by omega
    rw [ite_eq_right zero, ite_eq_left last, last, mParity, final_station even]
    simp [finalMark]
    unfold station
    split_ifs <;> simp_all <;> omega
  · by_cases parity : i.val % 2 = 0 <;> simp [zero, last, parity] <;> unfold station <;>
      split_ifs <;> first | contradiction | omega

private theorem stations_eq (k m : Nat) (a b : Ray) :
    stationAbscissas (turnRuns k m a b) = List.ofFn (fun i : Fin (k + m + 2) => station k m i.val) := by
  have head : (turnRuns k m a b).head? = some (turnRun k m a b 0) := by
    simp [turnRuns, List.ofFn_succ]
  rw [stationAbscissas, head]
  simp only [Option.map_some, Option.toList, List.singleton_append, turnRuns, List.map_ofFn]
  conv_rhs => rw [List.ofFn_succ]
  rfl

private theorem no_repeated_stations (k m : Nat) (a b : Ray) :
    (stationAbscissas (turnRuns k m a b)).Nodup := by
  rw [stations_eq, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj ij same
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn] at same
  exact ij.ne (station_injective (by omega) (by omega) same)

private theorem run_marks {k m : Nat} {a b : Ray} {i : Fin (k + m + 1)} {p : Nat × Ray}
    (hm : p ∈ (turnRun k m a b i).marks) :
    (i.val = 0 ∧ p = (m + 3, a)) ∨ (i.val = k + m ∧ p = (finalMark k m, b)) := by
  simp only [turnRun] at hm
  split_ifs at hm <;> simp_all

private theorem run_left_bound {k m : Nat} (even : k % 2 = 0) (a b : Ray) (i : Fin (k + m + 1))
    (above : 0 < i.val) (before : i.val ≤ k) :
    m + 4 ≤ (turnRun k m a b i).left := by
  have next : i.val + 1 ≤ k + 1 := by omega
  simp only [turnRun, Run.left, le_min_iff]
  unfold station
  split_ifs <;> first | contradiction | omega

private theorem path {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray) :
    RunConnections (turnRuns k m a b) := by
  refine ⟨no_repeated_stations k m a b, ?_, ?_⟩
  · intro r s mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have hj : i + 1 < (turnRuns k m a b).length := by
      simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
      omega
    rw [List.getElem_zip, List.getElem_tail] at eq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp eq
    have later : i + 1 < k + m + 1 := by simpa [turnRuns] using hj
    simp only [turnRuns, List.getElem_ofFn, joins, turnRun, beq_self_eq_true, Bool.true_and]
    change ((turnRun k m a b ⟨i, by omega⟩).forward != (turnRun k m a b ⟨i + 1, later⟩).forward) &&
      (turnRuns k m a b).all _ = true
    rw [run_forward even, run_forward even]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [bne_iff_ne, ne_eq, decide_eq_decide]
      omega
    · apply List.all_eq_true.mpr
      intro t ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      have bound := j.isLt
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro both
      obtain ⟨between, covers⟩ := Bool.and_eq_true_iff.mp both
      have between := of_decide_eq_true between
      change min (height k i) (height k (i + 1)) < height k j.val ∧
        height k j.val < max (height k i) (height k (i + 1)) at between
      have middle : i = k ∧ j.val < k := by
        unfold height at between
        split_ifs at between <;> omega
      obtain ⟨atK, jBefore⟩ := middle
      have below (x : Nat) (hx : x ≤ k) : station k m x < m + 2 * k + 7 := by
        unfold station
        split_ifs <;> omega
      have atRight : station k m (i + 1) ≤ max (station k m j.val) (station k m (j.val + 1)) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp covers).2
      have stationEq : station k m (k + 1) = m + 2 * k + 7 := by
        simp [station, show (k + 1) % 2 ≠ 0 by omega]
      rw [atK, stationEq] at atRight
      exact (max_lt (below j.val (by omega)) (below (j.val + 1) (by omega))).not_ge atRight
  · intro r hr p hm hit
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    rw [stations_eq] at hit
    obtain ⟨j, eq⟩ := List.mem_ofFn.mp hit
    have bound := j.isLt
    rcases run_marks hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> change station k m j.val = _ at eq
    · unfold station at eq
      split_ifs at eq <;> omega
    · by_cases final : j.val = k + m + 1
      · rw [final, final_station even] at eq
        simp only [finalMark] at eq
        split_ifs at eq ; omega
      · have margin := outward even (i := k + m) (j := j.val) (by omega) le_rfl (by omega)
        rw [final_station even, eq] at margin
        simp only [finalMark] at margin
        split_ifs at margin<;> omega

private theorem earlier_than_ascent {k i j : Nat} (after : k < i)
    (lower : height k j < height k i) : j < i := by
  unfold height at lower
  split_ifs at lower <;> omega

private theorem exposed_ascent {k m : Nat} (even : k % 2 = 0) (a b : Ray)
    (i j : Fin (k + m + 1)) (after : k < i.val) (low : (turnRun k m a b j).height < (turnRun k m a b i).height) :
    if i.val % 2 = 0 then (turnRun k m a b j).right + 2 ≤ (turnRun k m a b i).finish
    else (turnRun k m a b i).finish + 2 ≤ (turnRun k m a b j).left := by
  have earlier : j.val < i.val := earlier_than_ascent after low
  have bound : i.val ≤ k + m := Nat.le_of_lt_succ i.isLt
  have first := outward even after bound (show j.val ≤ i.val by omega)
  have last := outward even after bound (show j.val + 1 ≤ i.val by omega)
  by_cases dir : i.val % 2 = 0 <;>
    simp only [dir, ite_true, ite_false, turnRun, Run.right, Run.left] at first last ⊢ <;> omega

private theorem matched_lower {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray)
    (i : Fin (k + m + 1)) (p : Nat × Ray) (marked : p ∈ (turnRun k m a b i).marks)
    (s : Run) (low : s ∈ belowHeight (turnRuns k m a b) (turnRun k m a b i).height) :
    s.covers p.1 = false := by
  obtain ⟨mem, lower⟩ := mem_belowHeight.mp low
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
  rcases run_marks marked with ⟨first, rfl⟩ | ⟨last, rfl⟩
  · have heightLower : height k j.val < height k 0 := by simpa only [turnRun, first] using lower
    have internal : 0 < j.val ∧ j.val ≤ k := by
      simp [height] at heightLower
      split_ifs at heightLower <;> omega
    have bound := run_left_bound even a b j internal.1 internal.2
    have no : ¬ (turnRun k m a b j).left ≤ m + 3 := by omega
    simp [Run.covers, no]
  · have exposed := exposed_ascent even a b i j (by omega) lower
    have finish : (turnRun k m a b i).finish = if m % 2 = 0 then 2 * m + 2 * k + 7 else 0 := by
      simp only [turnRun, last, Nat.add_assoc]
      simpa only [Nat.add_assoc] using final_station (m := m) even
    have parity : i.val % 2 = m % 2 := by omega
    rw [finish, parity] at exposed
    by_cases forward : m % 2 = 0
    · simp only [forward, ite_true, finalMark] at exposed ⊢
      have no : ¬ 2 * m + 2 * k + 6 ≤ (turnRun k m a b j).right := by omega
      simp [Run.covers, no]
    · simp only [forward, ite_false, finalMark] at exposed ⊢
      have no : ¬ (turnRun k m a b j).left ≤ 1 := by omega
      simp [Run.covers, no]

private theorem blank_lower {k m : Nat} {a b : Ray} {i j : Fin (k + m + 1)}
    (positive : 0 < m) (descending : i.val ≤ k)
    (low : (turnRun k m a b j).height < (turnRun k m a b i).height) :
    (turnRun k m a b j).marks = [] := by
  change height k j.val < height k i.val at low
  have steps : 0 < j.val ∧ j.val ≤ k := by
    unfold height at low
    split_ifs at low <;> omega
  have last : j.val ≠ k + m := by omega
  simp [turnRun, steps.1.ne', last]

private theorem segment_near_finish {k m : Nat} (even : k % 2 = 0) (a b : Ray)
    (i : Fin (k + m + 1)) (after : k < i.val) (lo hi : Nat)
    (mem : (lo, hi) ∈ (turnRun k m a b i).segments) :
    if i.val % 2 = 0 then (turnRun k m a b i).finish ≤ hi + 1
    else lo ≤ (turnRun k m a b i).finish + 1 := by
  have nzero : i.val ≠ 0 := by omega
  have heading := run_forward even a b i
  let r := turnRun k m a b i
  have bound := i.isLt
  by_cases last : i.val = k + m
  · have finish : r.finish = if m % 2 = 0 then 2 * m + 2 * k + 7 else 0 := by
      simpa only [r, turnRun, last] using final_station (m := m) even
    have parity : i.val % 2 = m % 2 := by omega
    have points : r.points = [r.start, finalMark k m, r.finish] := by
      simp [r, Run.points, turnRun, last, show ¬ (k = 0 ∧ m = 0) by omega]
    change (lo, hi) ∈ r.segments at mem
    change r.forward = decide (i.val % 2 = 0) at heading
    rw [Run.segments, heading, points, parity] at mem
    by_cases dir : m % 2 = 0 <;> simp [dir, parity] at mem ⊢ <;>
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r, finalMark, dir, finish]
  · have points : r.points = [r.start, r.finish] := by
      simp [r, Run.points, turnRun, nzero, last]
    change (lo, hi) ∈ r.segments at mem
    change r.forward = decide (i.val % 2 = 0) at heading
    rw [Run.segments, heading, points] at mem
    by_cases dir : i.val % 2 = 0 <;> simp_all [r]

private theorem run_balanced {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray) (i : Fin (k + m + 1))
    (lo hi : Nat) (mem : (lo, hi) ∈ (turnRun k m a b i).segments)
    (covered : constrained (belowHeight (turnRuns k m a b) (turnRun k m a b i).height)
      (turnRun k m a b i) lo hi = true) :
    visibleBalance (belowHeight (turnRuns k m a b) (turnRun k m a b i).height)
      (turnRun k m a b i) lo hi = 0 := by
  let s := turnRun k m a b i
  let lower := belowHeight (turnRuns k m a b) s.height
  by_cases desc : i.val ≤ k
  · have internal (r : Run) (mem : r ∈ lower) : r.marks = [] := by
      obtain ⟨all, below⟩ := mem_belowHeight.mp mem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp all
      exact blank_lower positive desc below
    let contribution (r : Run) :=
      balanceWhere (fun p => lo < p.1 && p.1 < hi && visible lower r s p.1) r.marks
    change (lower.map contribution).sum = 0
    have noContributions : lower.map contribution = lower.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro r hr
      simp [contribution, internal r hr, balanceWhere, balance]
    rw [noContributions]
    simp
  · have after : k < i.val := by omega
    have length := Run.segment_lt (run_ordered even positive a b i) mem
    have margin := segment_near_finish even a b i after lo hi mem
    have covers := (constrained_iff _ _ _ _).mp covered
    by_cases dir : i.val % 2 = 0
    · obtain ⟨r, hr, _, _, inside⟩ := covers (hi - 1) (by omega) (by omega)
      obtain ⟨all, below⟩ := mem_belowHeight.mp hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp all
      have exposed := exposed_ascent even a b i j after below
      simp only [dir, ite_true] at margin exposed
      omega
    · obtain ⟨r, hr, _, inside, _⟩ := covers lo le_rfl length
      obtain ⟨all, below⟩ := mem_belowHeight.mp hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp all
      have exposed := exposed_ascent even a b i j after below
      simp only [dir, ite_false] at margin exposed
      omega

private theorem conditions {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray) :
    RunConditions (turnRuns k m a b) := by
  apply (RunConditions.iff_checks_against_lower _).mpr
  refine ⟨?_, ?_⟩
  · rw [turnRuns, List.map_ofFn, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj less eq
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, Function.comp_apply, turnRun] at eq
    unfold height at eq
    split_ifs at eq <;> omega
  · intro r mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨run_ordered even positive a b i, fun p marked s low cover =>
      (Bool.false_ne_true ((matched_lower even positive a b i p marked s low).symm.trans cover)).elim,
      run_balanced even positive a b i⟩

private theorem checked {k m : Nat} (even : k % 2 = 0) (positive : 0 < m) (a b : Ray) :
    check (turnRuns k m a b) = true := by
  apply (path even positive a b).check (conditions even positive a b)
  simp only [turnRuns, List.ofFn_succ, List.head?_cons, Option.map_some, Option.getD_some]
  rw [run_forward even]
  rfl

private def rayJunction (r : Ray) : Junction := if r = .north then .north else .south

private def markedWord (r : Run) : List Junction :=
  r.marks.map fun p => rayJunction p.2

private theorem read_ascents (runs : List Run) (last : Run)
    (ascending : (runs ++ [last]).Pairwise (fun a b => a.height < b.height))
    (blank : ∀ t ∈ runs, t.marks = []) :
    word (runs ++ [last]) = List.replicate runs.length .west ++ markedWord last := by
  induction runs with
  | nil => simp [word, markedWord, rayJunction]
  | cons r rest ih =>
    have noMarks := blank r List.mem_cons_self
    have restBlank := fun t ht => blank t (List.mem_cons_of_mem _ ht)
    obtain ⟨higher, ordered⟩ := List.pairwise_cons.mp ascending
    have reads := ih ordered restBlank
    cases rest with
    | nil =>
      have up := higher last (by simp)
      simp [word, noMarks, markedWord, rayJunction, Nat.not_lt_of_ge up.le]
    | cons s rest =>
      have up := higher s (by simp)
      simp only [List.cons_append, word, noMarks, List.map_nil, List.nil_append, gt_iff_lt,
        Nat.not_lt_of_ge up.le, ite_false, List.length_cons, List.replicate_succ, List.cons_append]
      exact congrArg (List.cons .west) reads

private theorem read_descents (r : Run) (rest : List Run) (s : Run) (tail : List Run)
    (descending : (r :: rest).Pairwise (fun a b => b.height < a.height))
    (blank : ∀ t ∈ rest, t.marks = [])
    (above : ∀ t ∈ r :: rest, t.height < s.height) :
    word (r :: (rest ++ s :: tail)) =
      markedWord r ++ (List.replicate rest.length .east ++ .west :: word (s :: tail)) := by
  induction rest generalizing r with
  | nil =>
    have up := above r List.mem_cons_self
    simp only [List.nil_append, word, gt_iff_lt, Nat.not_lt_of_ge up.le, ite_false,
      List.length_nil, List.replicate_zero, List.append_assoc]
    rfl
  | cons next rest ih =>
    obtain ⟨prior, desc⟩ := List.pairwise_cons.mp descending
    have hs := prior next List.mem_cons_self
    have noMarks := blank next List.mem_cons_self
    have read := ih next desc (fun t mem => blank t (List.mem_cons_of_mem _ mem))
      (fun t mem => above t (List.mem_cons_of_mem _ mem))
    conv_lhs =>
      rw [List.cons_append, word]
      simp only [gt_iff_lt, hs, ite_true]
    change markedWord r ++ [.east] ++ word (next :: (rest ++ s :: tail)) = _
    rw [read]
    simp [markedWord, noMarks, List.replicate_succ, List.append_assoc]

private theorem turnRuns_read (k m : Nat) (positive : 0 < m) (a b : Ray) : word (turnRuns k m a b) =
    rayJunction a :: (List.replicate k .east ++ (List.replicate m .west ++ [rayJunction b])) := by
  let first := turnRun k m a b 0
  let mid := List.ofFn (fun i : Fin k => turnRun k m a b ⟨i.val + 1, by omega⟩)
  let climb := List.ofFn (fun i : Fin (m - 1) => turnRun k m a b ⟨k + 1 + i.val, by omega⟩)
  let last := turnRun k m a b ⟨k + m, by omega⟩
  have pref : first :: mid = List.ofFn (fun j : Fin (k + 1) => turnRun k m a b ⟨j.val, by omega⟩) := by
    rw [List.ofFn_succ]
    rfl
  have split : turnRuns k m a b = (first :: mid) ++ (climb ++ [last]) := by
    rw [pref]
    apply List.ext_getElem
    · simp [turnRuns, climb]; omega
    · intro i hi hj
      simp only [turnRuns, List.getElem_ofFn]
      by_cases before : i < k + 1
      · rw [List.getElem_append_left (by simpa using before), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt before)]
        simp only [List.length_ofFn]
        by_cases mid : i - (k + 1) < m - 1
        · rw [List.getElem_append_left (by simpa [climb] using mid)]
          simp only [climb, List.getElem_ofFn]
          congr 1
          apply Fin.ext
          simp
          omega
        · have ilast : i = k + m := by
            simp only [turnRuns, List.length_ofFn] at hi
            omega
          rw [List.getElem_append_right (by simpa [climb] using Nat.le_of_not_gt mid)]
          have index : i - (k + 1) - climb.length = 0 := by simp [climb, ilast]; omega
          simp [last, ilast]
  have desc : (first :: mid).Pairwise (fun a b => b.height < a.height) := by
    rw [pref, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, turnRun, height, ite_eq_left (show i ≤ k by omega),
      ite_eq_left (show j ≤ k by omega)]
    omega
  have blank : ∀ r ∈ mid, r.marks = [] := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have := j.isLt
    simp [turnRun, show j.val + 1 ≠ k + m by omega]
  have increasing : (climb ++ [last]).Pairwise (fun r s => r.height < s.height) := by
    apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · simp only [climb, List.pairwise_iff_getElem]
      intro i j hi hj earlier
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn, turnRun, height, ite_eq_right (by omega : ¬ k + 1 + i ≤ k),
        ite_eq_right (by omega : ¬ k + 1 + j ≤ k)]
      omega
    · intro r hr s hs
      obtain rfl := List.mem_singleton.mp hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have bound := j.isLt
      simp [last, turnRun, height, show ¬ k + 1 + j.val ≤ k by omega,
        show ¬ k + m ≤ k by omega]
      omega
  have climbBlank : ∀ r ∈ climb, r.marks = [] := by
    intro r mem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    have bound := j.isLt
    simp [turnRun, show k + 1 + j.val ≠ k + m by omega]
  obtain ⟨s, tail, path⟩ := List.exists_cons_of_ne_nil (l := climb ++ [last]) (by simp)
  have above : ∀ r ∈ first :: mid, r.height < s.height := by
    rw [pref]
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have sj := j.isLt
    have member : s ∈ climb ++ [last] := by rw [path]; exact List.mem_cons_self
    rcases List.mem_append.mp member with old | lastMem
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp old
      simp [turnRun, height, show j.val ≤ k by omega, show ¬ k + 1 + i.val ≤ k by omega]
      omega
    · obtain rfl := List.mem_singleton.mp lastMem
      simp [last, turnRun, height, show j.val ≤ k by omega, show ¬ k + m ≤ k by omega]
      omega
  have lastMark : markedWord last = [rayJunction b] := by
    simp [markedWord, last, turnRun, show ¬ (k = 0 ∧ m = 0) by omega]
  have firstMark : markedWord first = [rayJunction a] := by simp [markedWord, first, turnRun]
  have rises := read_ascents climb last increasing climbBlank
  rw [split, path, List.cons_append, read_descents first mid s tail desc blank above, ← path, rises,
    firstMark, lastMark]
  have eq : List.replicate m Junction.west = .west :: List.replicate (m - 1) .west := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    rfl
  simp [mid, climb, eq]

/-- A ray-bounded valley with an even descent chain admits a ray diagram
for any positive number of ascents. -/
theorem exists_check_even_turn_chains (k m : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (positive : 0 < m) (even : k % 2 = 0) :
    ∃ runs, word runs = left :: (List.replicate k .east ++ (List.replicate m .west ++ [right])) ∧
      check runs = true := by
  cases left <;> cases right <;> try contradiction
  · exact ⟨turnRuns k m .north .north, turnRuns_read k m positive .north .north, checked even positive .north .north⟩
  · exact ⟨turnRuns k m .north .south, turnRuns_read k m positive .north .south, checked even positive .north .south⟩
  · exact ⟨turnRuns k m .south .north, turnRuns_read k m positive .south .north, checked even positive .south .north⟩
  · exact ⟨turnRuns k m .south .south, turnRuns_read k m positive .south .south, checked even positive .south .south⟩

/-- Specialize the even-chain construction to one ascent. -/
theorem exists_check_even_descent_valley (k : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (even : k % 2 = 0) :
    ∃ runs, word runs = left :: (List.replicate k .east ++ [.west, right]) ∧ check runs = true :=
  exists_check_even_turn_chains k 1 rayL rayR (by decide) even

end MapFolding.RayDiagram
