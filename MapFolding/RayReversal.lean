import MapFolding.RayNormalization
import MapFolding.RaySplice
import MapFolding.WordReversal

/-! Reverse the traversal of a checked ray diagram. Reflect the
abscissas when needed to keep its first run pointing right. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The horizontal coordinate map in a reversed traversal. -/
def reverseX (bound : Nat) (mirror : Bool) (x : Nat) : Nat :=
  if mirror then bound - x else x

private def reverseMark (bound : Nat) (mirror : Bool) (mark : Mark) : Mark :=
  (reverseX bound mirror mark.1, mark.2)

/-- Reverse one run, optionally reflecting its abscissas. -/
def reverseRun (bound : Nat) (mirror : Bool) (r : Run) : Run :=
  ⟨reverseX bound mirror r.finish, reverseX bound mirror r.start, r.height,
    (r.marks.map (reverseMark bound mirror)).reverse⟩

/-- Reverse the traversal of a drawing without choosing its initial heading. -/
def reverseRuns (runs : List Run) (bound : Nat) (mirror : Bool) : List Run :=
  runs.reverse.map (reverseRun bound mirror)

@[simp] private theorem reverse_height (bound : Nat) (mirror : Bool) (r : Run) :
    (reverseRun bound mirror r).height = r.height := rfl

private theorem zip_tail_snoc {α : Type*} (xs : List α) (a : α) :
    (xs ++ [a]).zip (xs ++ [a]).tail =
      xs.zip xs.tail ++ xs.getLast?.toList.map (fun x => (x, a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y xs => simpa [List.getLast?_cons_cons] using congrArg (List.cons (x, y)) ih

private theorem zip_tail_reverse {α : Type*} (xs : List α) :
    xs.reverse.zip xs.reverse.tail = ((xs.zip xs.tail).map Prod.swap).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      rw [List.reverse_cons, zip_tail_snoc, ih]
      simp [List.tail_cons, List.zip_cons_cons, List.getLast?_reverse]

private theorem reverseWord_snoc_run (runs : List Run) (r : Run) :
    word (runs ++ [r]) = word runs ++
      (runs.getLast?.toList.map fun last => if r.height < last.height then .east else .west) ++
      word [r] := by
  induction runs with
  | nil => simp [word]
  | cons a runs ih =>
    cases runs with
    | nil => simp [word]
    | cons b rest =>
      let labels := a.marks.map (fun m => if m.2 = .north then Junction.north else .south)
      let turn := if b.height < a.height then Junction.east else .west
      have left : word ((a :: b :: rest) ++ [r]) =
          labels ++ [turn] ++ word ((b :: rest) ++ [r]) := rfl
      have right : word (a :: b :: rest) = labels ++ [turn] ++ word (b :: rest) := rfl
      rw [left, right, ih]
      simp only [List.append_assoc, List.getLast?_cons_cons]

private theorem reverse_points (bound : Nat) (mirror : Bool) (r : Run) :
    (reverseRun bound mirror r).points = (r.points.map (reverseX bound mirror)).reverse := by
  simp [Run.points, reverseRun, reverseMark, List.map_reverse, List.map_map, Function.comp_def,
    List.reverse_append]

section

variable {runs : List Run} {bound : Nat} {mirror : Bool}

private theorem reverse_bounds {r : Run} (hStart : r.start ≤ bound) (hFinish : r.finish ≤ bound) :
    ((reverseRun bound mirror r).left, (reverseRun bound mirror r).right) =
      if mirror then (bound - r.right, bound - r.left) else (r.left, r.right) := by
  cases mirror with
  | false => simp [reverseRun, reverseX, Run.left, Run.right, min_comm, max_comm]
  | true =>
    change (min (bound - r.finish) (bound - r.start), max (bound - r.finish) (bound - r.start)) =
      (bound - max r.start r.finish, bound - min r.start r.finish)
    rcases le_total r.start r.finish with before | after
    · rw [min_eq_left (by omega), max_eq_right (by omega), max_eq_right before, min_eq_left before]
    · rw [min_eq_right (by omega), max_eq_left (by omega), max_eq_left after, min_eq_right after]

private theorem reverse_forward {r : Run} (hStart : r.start ≤ bound) (hFinish : r.finish ≤ bound)
    (different : r.start ≠ r.finish) :
    (reverseRun bound mirror r).forward = if mirror then r.forward else !r.forward := by
  cases mirror <;> apply Bool.eq_iff_iff.mpr <;>
    simp [Run.forward, reverseRun, reverseX] <;> omega

private theorem reverse_covers {r : Run} (hStart : r.start ≤ bound) (hFinish : r.finish ≤ bound)
    {x : Nat} (hx : x ≤ bound) :
    (reverseRun bound mirror r).covers (reverseX bound mirror x) = r.covers x := by
  have left := congrArg Prod.fst (reverse_bounds (mirror := mirror) hStart hFinish)
  have right := congrArg Prod.snd (reverse_bounds (mirror := mirror) hStart hFinish)
  have lo : r.left ≤ bound := (min_le_left _ _).trans hStart
  have hi : r.right ≤ bound := max_le hStart hFinish
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq]
  cases mirror <;> simp only [reverseX, Bool.false_eq_true, ↓reduceIte] at left right ⊢ <;> omega

private theorem reverse_segments {r : Run} (hStart : r.start ≤ bound) (hFinish : r.finish ≤ bound)
    (different : r.start ≠ r.finish) :
    (reverseRun bound mirror r).segments =
      if mirror then r.segments.reverse.map (fun (a,b) => (bound - b, bound - a)) else r.segments := by
  have pts : (reverseRun bound mirror r).pointsLeftToRight =
      if mirror then r.pointsLeftToRight.reverse.map (fun x => bound - x) else r.pointsLeftToRight := by
    have identity : reverseX bound false = id := rfl
    cases mirror <;> cases heading : r.forward <;>
      simp [Run.pointsLeftToRight, reverse_forward (mirror := _) hStart hFinish different, heading,
        reverse_points, identity, reverseX, List.map_reverse]
  change (reverseRun bound mirror r).pointsLeftToRight.zip (reverseRun bound mirror r).pointsLeftToRight.tail =
    if mirror then r.segments.reverse.map (fun (a,b) => (bound - b, bound - a)) else r.segments
  rw [pts]
  cases mirror
  · rfl
  · simp only [↓reduceIte, ← List.map_tail, List.zip_map, zip_tail_reverse, ← List.map_reverse, List.map_map]
    rfl

private theorem reverse_wellOrdered {r : Run} (ordered : r.wellOrdered = true)
    (within : ∀ x ∈ r.points, x ≤ bound) :
    (reverseRun bound mirror r).wellOrdered = true := by
  have hStart := within r.start (by simp [Run.points])
  have hFinish := within r.finish (by simp [Run.points])
  have dir := reverse_forward (mirror := mirror) hStart hFinish (r.start_ne_finish ordered)
  unfold Run.wellOrdered at ordered ⊢
  dsimp only at ordered ⊢
  rw [dir, reverse_points, ← List.map_reverse, ← List.map_tail, List.zip_map, zip_tail_reverse]
  simp only [List.all_map, List.all_reverse]
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ mem
  have atA := within a (List.of_mem_zip mem).1
  have atB := within b (List.mem_of_mem_tail (List.of_mem_zip mem).2)
  have before := List.all_eq_true.mp ordered (a, b) mem
  cases mirror <;> cases heading : r.forward <;> simp [reverseX, heading] at before ⊢ <;> omega

variable (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)

include within

private theorem reverse_covers_at {r : Run} (mem : r ∈ runs) {x : Nat} (hx : x ≤ bound) :
    (reverseRun bound mirror r).covers (reverseX bound mirror x) = r.covers x :=
  reverse_covers (within r mem _ (by simp [Run.points]))
    (within r mem _ (by simp [Run.points])) hx

private theorem reverse_mark_mem {r : Run} (mem : r ∈ runs) {m : Mark} (hx : m.1 ≤ bound) :
    reverseMark bound mirror m ∈ (reverseRun bound mirror r).marks ↔ m ∈ r.marks := by
  change reverseMark bound mirror m ∈ (r.marks.map (reverseMark bound mirror)).reverse ↔ _
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, eq⟩
    have aBound := within r mem a.1 (by simp [Run.points, List.mem_map_of_mem ha])
    have sameX := congrArg Prod.fst eq
    have xEq : a.1 = m.1 := by
      cases mirror <;> simp [reverseMark, reverseX] at sameX <;> omega
    have sameColor := congrArg Prod.snd eq
    change a.2 = m.2 at sameColor
    exact (Prod.ext xEq sameColor) ▸ ha
  · intro hm
    exact ⟨m, hm, rfl⟩

private theorem reverse_matching (matched : matchingRays runs = true) :
    matchingRays (reverseRuns runs bound mirror) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  have oldR := List.mem_reverse.mp hr
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨mark, oldMark, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
  have xBound := within r oldR mark.1 (by simp [Run.points, List.mem_map_of_mem oldMark])
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨low, hlow, rfl⟩ := List.mem_map.mp ht
  have oldLow := List.mem_reverse.mp hlow
  have label : (reverseRun bound mirror low).marks.contains (reverseMark bound mirror mark) =
      low.marks.contains mark := Bool.eq_iff_iff.mpr
        (by simpa only [List.contains_iff_mem] using reverse_mark_mem within oldLow xBound)
  change (if decide (low.height < r.height) &&
      (reverseRun bound mirror low).covers (reverseX bound mirror mark.1) then _ else true) = true
  rw [reverse_covers_at within oldLow xBound, label]
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp matched r oldR) mark oldMark) low oldLow

private theorem reverse_constrained (r : Run) {a b : Nat} (ha : a ≤ bound) (hb : b ≤ bound) :
    constrained (reverseRuns runs bound mirror) (reverseRun bound mirror r)
      (if mirror then bound - b else a) (if mirror then bound - a else b) =
        constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  have edges (s : Run) (hs : s ∈ runs) := reverse_bounds (bound := bound) (mirror := mirror) (r := s)
    (within s hs _ (by simp [Run.points])) (within s hs _ (by simp [Run.points]))
  have lower (s : Run) (hs : s ∈ runs) : s.left ≤ bound := within s hs s.left (by
    unfold Run.left
    rw [Nat.min_def]
    split <;> simp [Run.points])
  have upper (s : Run) (hs : s ∈ runs) : s.right ≤ bound := within s hs s.right (by
    unfold Run.right
    rw [Nat.max_def]
    split <;> simp [Run.points])
  constructor
  · intro covered x lo hi
    let probe := if mirror then bound - (x + 1) else x
    have atLeft : (if mirror then bound - b else a) ≤ probe := by
      cases mirror <;> simp [probe] <;> omega
    have atRight : probe < (if mirror then bound - a else b) := by
      cases mirror <;> simp [probe] <;> omega
    obtain ⟨t, ht, height, l, u⟩ := covered probe atLeft atRight
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have old := List.mem_reverse.mp hs
    have eqL := congrArg Prod.fst (edges s old)
    have eqR := congrArg Prod.snd (edges s old)
    dsimp only at eqL eqR
    rw [eqL] at l
    rw [eqR] at u
    have sLow := lower s old
    have sHigh := upper s old
    refine ⟨s, old, height, ?_, ?_⟩ <;>
      cases mirror <;> (simp only [probe, Bool.false_eq_true, ↓reduceIte] at l u; omega)
  · intro covered x lo hi
    let probe := if mirror then bound - (x + 1) else x
    have atLeft : a ≤ probe := by cases mirror <;> simp_all [probe] <;> omega
    have atRight : probe < b := by cases mirror <;> simp_all [probe] <;> omega
    obtain ⟨s, hs, height, l, u⟩ := covered probe atLeft atRight
    have eqL := congrArg Prod.fst (edges s hs)
    have eqR := congrArg Prod.snd (edges s hs)
    dsimp only at eqL eqR
    have sLow := lower s hs
    have sHigh := upper s hs
    refine ⟨reverseRun bound mirror s, List.mem_map_of_mem (List.mem_reverse.mpr hs), height, ?_, ?_⟩
    · rw [eqL]
      cases mirror
      · exact l
      · simp only [probe, ↓reduceIte] at l u lo hi ⊢
        omega
    · rw [eqR]
      cases mirror
      · exact u
      · simp only [probe, ↓reduceIte] at l u lo hi ⊢
        omega

private theorem reverse_visible {low high : Run} (hh : high ∈ runs)
    {x : Nat} (hx : x ≤ bound) :
    visible (reverseRuns runs bound mirror) (reverseRun bound mirror low) (reverseRun bound mirror high)
      (reverseX bound mirror x) = visible runs low high x := by
  have blocks :
      (reverseRuns runs bound mirror).any (fun s => low.height < s.height && s.height < high.height &&
        s.covers (reverseX bound mirror x)) =
      runs.any (fun s => low.height < s.height && s.height < high.height && s.covers x) := by
    unfold reverseRuns
    rw [List.any_map, List.any_reverse]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_apply]
    apply exists_congr
    intro s
    apply and_congr_right
    intro hs
    change (decide (low.height < s.height) && decide (s.height < high.height) &&
      (reverseRun bound mirror s).covers (reverseX bound mirror x)) = true ↔ _
    rw [reverse_covers_at within hs hx]
  change (decide (low.height < high.height) &&
      (reverseRun bound mirror high).covers (reverseX bound mirror x) &&
      !(reverseRuns runs bound mirror).any (fun s =>
        low.height < s.height && s.height < high.height && s.covers (reverseX bound mirror x))) =
    (decide (low.height < high.height) && high.covers x &&
      !runs.any (fun s => low.height < s.height && s.height < high.height && s.covers x))
  rw [reverse_covers_at within hh hx, blocks]

private theorem reverse_balance {r : Run} (hr : r ∈ runs) {a b : Nat} (ha : a ≤ bound) (hb : b ≤ bound) :
    visibleBalance (reverseRuns runs bound mirror) (reverseRun bound mirror r)
      (if mirror then bound - b else a) (if mirror then bound - a else b) = visibleBalance runs r a b := by
  have sumReversed (f : Run → Int) :
      ((reverseRuns runs bound mirror).map f).sum = (runs.map (f ∘ reverseRun bound mirror)).sum := by
    simp only [reverseRuns, List.map_map, List.map_reverse, List.sum_reverse]
  unfold visibleBalance
  rw [sumReversed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  simp only [Function.comp_apply, balanceWhere, reverseRun, List.filter_reverse, List.map_reverse,
    balance_reverse, List.filter_map, List.map_map, Function.comp_def, reverseMark]
  apply congrArg balance
  change ((s.marks.filter fun m =>
    (if mirror then bound - b else a) < reverseX bound mirror m.1 &&
      reverseX bound mirror m.1 < (if mirror then bound - a else b) &&
        visible (reverseRuns runs bound mirror) (reverseRun bound mirror s) (reverseRun bound mirror r)
          (reverseX bound mirror m.1)).map Prod.snd) = _
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro m hm
  have hx := within s hs m.1 (by simp [Run.points, List.mem_map_of_mem hm])
  rw [reverse_visible within hr hx]
  cases mirror
  · rfl
  · have left : bound - b < bound - m.1 ↔ m.1 < b := by omega
    have right : bound - m.1 < bound - a ↔ a < m.1 := by omega
    simp only [reverseX, ↓reduceIte]
    rw [show decide (bound - b < bound - m.1) = decide (m.1 < b) from
        Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using left),
      show decide (bound - m.1 < bound - a) = decide (a < m.1) from
        Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using right),
      Bool.and_comm (decide (m.1 < b)) (decide (a < m.1))]

private theorem reverse_balanced (conditions : RunConditions runs) :
    balancedSegments (reverseRuns runs bound mirror) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨r, hrev, rfl⟩ := List.mem_map.mp hs
  have hr := List.mem_reverse.mp hrev
  have ord := List.all_eq_true.mp conditions.ordered r hr
  have start := within r hr r.start (by simp [Run.points])
  have finish := within r hr r.finish (by simp [Run.points])
  have carry (a b : Nat) (segment : (a, b) ∈ r.segments) :
      (!constrained (reverseRuns runs bound mirror) (reverseRun bound mirror r)
        (if mirror then bound - b else a) (if mirror then bound - a else b) ||
        visibleBalance (reverseRuns runs bound mirror) (reverseRun bound mirror r)
          (if mirror then bound - b else a) (if mirror then bound - a else b) == 0) = true := by
    obtain ⟨atA, atB⟩ := r.segment_endpoints_mem segment
    have ha := within r hr a atA
    have hb := within r hr b atB
    rw [reverse_constrained within _ ha hb, reverse_balance within hr ha hb]
    exact List.all_eq_true.mp (List.all_eq_true.mp conditions.balanced r hr) (a, b) segment
  apply List.all_eq_true.mpr
  intro pair mem
  rw [reverse_segments start finish (r.start_ne_finish ord)] at mem
  cases reflect : mirror
  · simp only [reflect, Bool.false_eq_true, ↓reduceIte] at mem
    simpa only [reflect, Bool.false_eq_true, ↓reduceIte] using carry pair.1 pair.2 mem
  · simp only [reflect, ↓reduceIte] at mem
    obtain ⟨⟨a, b⟩, segment, rfl⟩ := List.mem_map.mp mem
    simpa only [reflect, ↓reduceIte] using carry a b (List.mem_reverse.mp segment)

private theorem station_bound {x : Nat} (mem : x ∈ stationAbscissas runs) : x ≤ bound := by
  rcases List.mem_append.mp mem with start | finish
  · cases runs with
    | nil => simp at start
    | cons r rest =>
      have eq : x = r.start := by simpa using start
      rw [eq]
      exact within r List.mem_cons_self _ (by simp [Run.points])
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp finish
    exact within r hr _ (by simp [Run.points])

private theorem reverse_join {a b : Run} (ha : a ∈ runs) (hb : b ∈ runs)
    (oa : a.wellOrdered = true) (ob : b.wellOrdered = true) (joined : joins runs a b = true) :
    joins (reverseRuns runs bound mirror) (reverseRun bound mirror b) (reverseRun bound mirror a) = true := by
  have aStart := within a ha a.start (by simp [Run.points])
  have aFinish := within a ha a.finish (by simp [Run.points])
  have bStart := within b hb b.start (by simp [Run.points])
  have bFinish := within b hb b.finish (by simp [Run.points])
  have ad := reverse_forward (mirror := mirror) aStart aFinish (a.start_ne_finish oa)
  have bd := reverse_forward (mirror := mirror) bStart bFinish (b.start_ne_finish ob)
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at joined ⊢
  obtain ⟨⟨meet, dir⟩, clear⟩ := joined
  have same : (reverseRun bound mirror b).finish = (reverseRun bound mirror a).start :=
    congrArg (reverseX bound mirror) meet.symm
  refine ⟨⟨same, ?_⟩, ?_⟩
  · rw [ad, bd]
    cases mirror <;> simp [Ne.symm dir]
  · apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    have hcOld := List.mem_reverse.mp hc
    change (!(decide (min b.height a.height < c.height ∧ c.height < max b.height a.height) &&
      (reverseRun bound mirror c).covers (reverseX bound mirror b.start))) = true
    rw [reverse_covers_at within hcOld bStart, ← meet, min_comm, max_comm]
    exact List.all_eq_true.mp clear c hcOld

omit within in
private theorem stationAbscissas_eq_starts (runs : List Run)
    (meet : ∀ a b : Run, (a, b) ∈ runs.zip runs.tail → a.finish = b.start) :
    stationAbscissas runs = runs.map Run.start ++ (runs.getLast?.map Run.finish).toList := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    cases rest with
    | nil => rfl
    | cons s rest =>
      have head := meet r s (by simp)
      have tail := ih (fun a b mem => meet a b (List.mem_cons_of_mem _ mem))
      change r.start :: r.finish :: (s :: rest).map Run.finish =
        r.start :: ((s :: rest).map Run.start ++ ((s :: rest).getLast?.map Run.finish).toList)
      rw [head]
      exact congrArg (List.cons r.start) tail

omit within in
private theorem reverse_stations
    (meet : ∀ a b : Run, (a, b) ∈ runs.zip runs.tail → a.finish = b.start) :
    stationAbscissas (reverseRuns runs bound mirror) =
      (stationAbscissas runs).reverse.map (reverseX bound mirror) := by
  rw [stationAbscissas_eq_starts runs meet]
  cases last : runs.getLast? <;>
    simp [stationAbscissas, reverseRuns, reverseRun, List.head?_reverse, List.map_map,
      Function.comp_def, List.reverse_append, List.map_reverse, last]

private theorem reverse_run_conditions (conditions : RunConditions runs) :
    RunConditions (reverseRuns runs bound mirror) := by
  refine ⟨?_, ?_, reverse_matching within conditions.matched, reverse_balanced within conditions⟩
  · apply List.all_eq_true.mpr
    intro s mem
    obtain ⟨r, hrev, rfl⟩ := List.mem_map.mp mem
    have hr := List.mem_reverse.mp hrev
    exact reverse_wellOrdered (List.all_eq_true.mp conditions.ordered r hr) (within r hr)
  · simpa [reverseRuns, reverseRun, List.map_map, List.map_reverse, Function.comp_def] using conditions.heights

private theorem reverse_unoriented_conditions (path : RunConnections runs) (conditions : RunConditions runs) :
    RunConnections (reverseRuns runs bound mirror) ∧ RunConditions (reverseRuns runs bound mirror) := by
  have meet (a b : Run) (mem : (a, b) ∈ runs.zip runs.tail) : a.finish = b.start := by
    have ok := path.connectors a b mem
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1.1
  have stationOrder := reverse_stations (mirror := mirror) (bound := bound) meet
  have injective {x y : Nat} (hx : x ≤ bound) (hy : y ≤ bound)
      (eq : reverseX bound mirror x = reverseX bound mirror y) : x = y := by
    cases mirror <;> simp [reverseX] at eq <;> omega
  refine ⟨⟨?_, ?_, ?_⟩, reverse_run_conditions within conditions⟩
  · rw [stationOrder]
    exact List.Nodup.map_on
      (fun _ hx _ hy eq => injective (station_bound within (List.mem_reverse.mp hx))
        (station_bound within (List.mem_reverse.mp hy)) eq) (List.nodup_reverse.mpr path.stations)
  · have joined : ((reverseRuns runs bound mirror).zip (reverseRuns runs bound mirror).tail).all
        (fun (a,b) => joins (reverseRuns runs bound mirror) a b) = true := by
      unfold reverseRuns
      rw [← List.map_tail, List.zip_map, zip_tail_reverse]
      simp only [List.all_map, List.all_reverse]
      apply List.all_eq_true.mpr
      rintro ⟨a, b⟩ mem
      have ha := (List.of_mem_zip mem).1
      have hb := List.mem_of_mem_tail (List.of_mem_zip mem).2
      exact reverse_join within ha hb (List.all_eq_true.mp conditions.ordered a ha)
        (List.all_eq_true.mp conditions.ordered b hb) (path.connectors a b mem)
    exact fun a b mem => List.all_eq_true.mp joined (a,b) mem
  · intro s mem
    obtain ⟨r, hrev, rfl⟩ := List.mem_map.mp mem
    have hr := List.mem_reverse.mp hrev
    intro m hm
    obtain ⟨old, hmOld, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    have outside := path.marks r hr old hmOld
    have oldBound := within r hr old.1 (by simp [Run.points, List.mem_map_of_mem hmOld])
    have newOutside : (reverseMark bound mirror old).1 ∉ stationAbscissas (reverseRuns runs bound mirror) := by
      rw [stationOrder]
      intro present
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp present
      have station := List.mem_reverse.mp hx
      exact outside ((injective (station_bound within station) oldBound eq) ▸ station)
    exact newOutside

end

private theorem reflected_runs_within {runs : List Run} (bound : Nat) :
    ∀ r ∈ reverseRuns runs bound true, ∀ x ∈ r.points, x ≤ bound := by
  intro r mem p point
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  rw [reverse_points] at point
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp point)
  exact Nat.sub_le bound q

private theorem reverse_reflected_runs (runs : List Run) (bound : Nat) :
    reverseRuns (reverseRuns runs bound true) bound false =
      runs.map (Run.reindex (fun p => bound - p) id) := by
  simp only [reverseRuns, List.map_reverse, List.reverse_reverse, List.map_map]
  apply List.map_congr_left
  intro r _
  simp [Function.comp_def, reverseRun, reverseMark, reverseX, Run.reindex, List.map_reverse, List.map_map]
  intros
  rfl

/-- Reflection preserves the horizontal run checks independently of
the endpoint and connector conditions. -/
theorem RunConditions.reflect_horizontal {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (conditions : RunConditions runs) :
    RunConditions (runs.map (Run.reindex (fun p => bound - p) id)) := by
  have reflected := reverse_run_conditions (mirror := true) within conditions
  exact reverse_reflected_runs runs bound ▸
    reverse_run_conditions (mirror := false) (reflected_runs_within bound) reflected

/-- Reflecting the horizontal coordinates preserves all unoriented
diagram checks and keeps the centerline traversal direction in the word. -/
theorem reflect_horizontal_conditions {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections runs) (conditions : RunConditions runs) :
    let reflected := runs.map (Run.reindex (fun p => bound - p) id)
    RunConnections reflected ∧ RunConditions reflected := by
  obtain ⟨path', conditions'⟩ := reverse_unoriented_conditions (mirror := true) within path conditions
  exact reverse_reflected_runs runs bound ▸
    reverse_unoriented_conditions (mirror := false) (reflected_runs_within bound) path' conditions'

/-- Horizontal reflection changes neither the ray labels nor the
directions of the vertical turns. -/
theorem word_reflect_horizontal (runs : List Run) (bound : Nat) :
    word (runs.map (Run.reindex (fun p => bound - p) id)) = word runs := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp [word, Run.reindex, List.map_map, Function.comp_def]
      intros
      rfl
    | cons s rest =>
      have read :
          word ((r :: s :: rest).map (Run.reindex (fun p => bound - p) id)) =
            word [r.reindex (fun p => bound - p) id] ++
              [if s.height < r.height then .east else .west] ++
                word ((s :: rest).map (Run.reindex (fun p => bound - p) id)) := by
        simp [word, Run.reindex, List.append_assoc]
      rw [read, ih]
      simp [word, Run.reindex, List.map_map, Function.comp_def]
      intros
      rfl

/-- A diagram with a left-going first run becomes checked when
reflected horizontally, preserving its word and traversal order. -/
theorem check_reflect_horizontal_of_left_heading {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections runs) (conditions : RunConditions runs)
    (nonempty : runs ≠ []) (heading : (runs.head?.map Run.forward).getD false = false) :
    check (runs.map (Run.reindex (fun p => bound - p) id)) = true := by
  obtain ⟨rotated, valid⟩ := reflect_horizontal_conditions within path conditions
  apply rotated.check valid
  cases runs with
  | nil => contradiction
  | cons r rest =>
    have mem : r ∈ r :: rest := List.mem_cons_self
    have start := within r mem r.start (by simp [Run.points])
    have finish := within r mem r.finish (by simp [Run.points])
    have ordered := List.all_eq_true.mp conditions.ordered r mem
    have ne := r.start_ne_finish ordered
    have left : r.finish ≤ r.start := by simpa [Run.forward] using heading
    have right : bound - r.start < bound - r.finish := by omega
    simp [Run.reindex, Run.forward, right]

/-- Normalize to a right-going first run by reflecting the abscissas
when the first run points left. -/
def orientRight (runs : List Run) (bound : Nat) : List Run :=
  if (runs.head?.map Run.forward).getD false then runs
  else runs.map (Run.reindex (fun p => bound - p) id)

theorem word_orientRight (runs : List Run) (bound : Nat) :
    word (orientRight runs bound) = word runs := by
  unfold orientRight
  split
  · rfl
  · exact word_reflect_horizontal runs bound

theorem check_orientRight {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections runs) (conditions : RunConditions runs) (nonempty : runs ≠ []) :
    check (orientRight runs bound) = true := by
  unfold orientRight
  split
  · exact path.check conditions ‹_›
  · exact check_reflect_horizontal_of_left_heading within path conditions nonempty (Bool.eq_false_iff.mpr ‹_›)

/-- Orientation normalization retains the gap indices and applies the
same horizontal coordinate map to the two ends of each gap. -/
theorem orientRight_traversalData (runs : List Run) (bound : Nat) :
    let coordinate := if (runs.head?.map Run.forward).getD false then id else (fun p => bound - p)
    (Segment.all (orientRight runs bound)).map (fun s => (s.run.height, s.traversalEndpoints)) =
      ((Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))).map
        (fun (h, p, q) => (h, coordinate p, coordinate q)) := by
  dsimp only
  let data (rs : List Run) := (Segment.all rs).map (fun s => (s.run.height, s.traversalEndpoints))
  change data (orientRight runs bound) = _
  by_cases forward : (runs.head?.map Run.forward).getD false = true
  · have eq : orientRight runs bound = runs := by simp [orientRight, forward]
    rw [eq]
    simp only [forward, ite_true, id, List.map_map]
    rfl
  · have eq : orientRight runs bound = runs.map (Run.reindex (fun p => bound - p) id) := by
      simp [orientRight, forward]
    rw [eq]
    unfold data
    simp only [forward, Bool.false_eq_true, ite_false, Segment.all_traversalData, List.flatMap_map, List.map_flatMap]
    apply congrArg (fun f : Run → List (Nat × Nat × Nat) => runs.flatMap f)
    funext r
    change (((r.reindex (fun p => bound - p) id).points.zip (r.reindex (fun p => bound - p) id).points.tail).map
      (fun v => (r.height, v))) = _
    have points : (r.reindex (fun p => bound - p) id).points = r.points.map (fun p => bound - p) := by
      simp only [Run.points, Run.reindex, List.map_cons, List.map_append, List.map_map, List.map_nil]
      rfl
    simp only [points, ← List.map_tail, List.zip_map, List.map_map]
    rfl

private theorem reverse_single_word (bound : Nat) (mirror : Bool) (r : Run) :
    word [reverseRun bound mirror r] = reverseWord (word [r]) := by
  simp only [word, reverseRun, List.append_nil, reverseWord, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨x, ray⟩ _
  cases ray <;> rfl

private theorem reverse_runs_word (bound : Nat) (mirror : Bool) {runs : List Run}
    (distinct : (runs.map Run.height).Nodup) : word (reverseRuns runs bound mirror) = reverseWord (word runs) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    have heights := List.nodup_cons.mp distinct
    have append : reverseRuns (a :: rest) bound mirror =
        reverseRuns rest bound mirror ++ [reverseRun bound mirror a] := by simp [reverseRuns]
    rw [append, reverseWord_snoc_run, reverse_single_word, ih heights.2]
    cases rest with
    | nil => simp [reverseRuns, word, reverseWord]
    | cons b rest =>
      have last : (reverseRuns (b :: rest) bound mirror).getLast? = some (reverseRun bound mirror b) := by
        simp [reverseRuns, List.getLast?_reverse]
      have different : b.height ≠ a.height := fun eq =>
        heights.1 (eq ▸ List.mem_map_of_mem (f := Run.height) List.mem_cons_self)
      have turn : (if a.height < b.height then Junction.east else .west) =
          (if b.height < a.height then Junction.east else .west).reverseTurn := by
        by_cases lower : b.height < a.height
        · simp [lower, lower.not_gt, Junction.reverseTurn]
        · have upper : a.height < b.height := by omega
          simp [lower, upper, Junction.reverseTurn]
      have first : word (a :: b :: rest) = word [a] ++
          [if b.height < a.height then .east else .west] ++ word (b :: rest) := by simp [word]
      rw [last, first, reverseWord_append, reverseWord_append]
      have label : reverseWord [if b.height < a.height then .east else .west] =
          [if a.height < b.height then .east else .west] := by simp [reverseWord, turn]
      rw [label]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.append_assoc]
      rfl

/-- Reverse traversal at a specified horizontal reflection. Its
first direction is recorded in place of normalizing it to the right. -/
theorem exists_reverse_oriented {past : List Run} {last : Run} (bound : Nat) (mirror : Bool)
    (checked : check (past ++ [last]) = true)
    (within : ∀ r ∈ past ++ [last], ∀ x ∈ r.points, x ≤ bound) :
    ∃ head tail, word (head :: tail) = reverseWord (word (past ++ [last])) ∧
      RunConnections (head :: tail) ∧ RunConditions (head :: tail) ∧
      head.height = last.height ∧
      head.forward = (if mirror then last.forward else !last.forward) ∧
      (∀ r ∈ tail, ∃ s ∈ past, r.height = s.height) ∧
      ∀ r ∈ head :: tail, ∃ s ∈ past ++ [last], r.height = s.height ∧
        (r.left, r.right) = if mirror then (bound - s.right, bound - s.left) else (s.left, s.right) := by
  let head := reverseRun bound mirror last
  let tail := past.reverse.map (reverseRun bound mirror)
  have eq : reverseRuns (past ++ [last]) bound mirror = head :: tail := by simp [reverseRuns, head, tail]
  obtain ⟨path, conditions⟩ := reverse_unoriented_conditions (bound := bound) (mirror := mirror) within
      (RunConnections.of_check checked) (RunConditions.of_check checked)
  rw [eq] at path conditions
  have ml : last ∈ past ++ [last] := by simp
  have ordered := List.all_eq_true.mp (ordered_of_check checked) last ml
  refine ⟨head, tail, eq ▸ reverse_runs_word bound mirror (heights_nodup_of_check checked),
    path, conditions, rfl, reverse_forward (within last ml last.start (by simp [Run.points]))
      (within last ml last.finish (by simp [Run.points])) (last.start_ne_finish ordered), ?_, ?_⟩
  · intro r mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    exact ⟨s, List.mem_reverse.mp hs, rfl⟩
  · intro r mem
    rw [← eq] at mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
    have orig := List.mem_reverse.mp hs
    exact ⟨s, orig, rfl, reverse_bounds (within s orig s.start (by simp [Run.points]))
      (within s orig s.finish (by simp [Run.points]))⟩

/-- Reverse a drawing using a specified horizontal bound. Its last run
determines whether normalization of the reversed traversal reflects the abscissas. -/
theorem check_reverseRuns_of_last
    {past : List Run} {last : Run} {bound : Nat}
    (within : ∀ r ∈ past ++ [last], ∀ x ∈ r.points, x ≤ bound)
    (path : RunConnections (past ++ [last])) (conditions : RunConditions (past ++ [last])) :
    check (reverseRuns (past ++ [last]) bound last.forward) = true := by
  let mirror := last.forward
  let result := reverseRuns (past ++ [last]) bound mirror
  obtain ⟨reversed, valid⟩ := reverse_unoriented_conditions (mirror := mirror) within path conditions
  have ordered := List.all_eq_true.mp conditions.ordered last (by simp)
  have dir := reverse_forward (mirror := mirror) (within last (by simp) _ (by simp [Run.points]))
    (within last (by simp) _ (by simp [Run.points])) (last.start_ne_finish ordered)
  have starts : (result.head?.map Run.forward).getD false = true := by
    have heading : (reverseRun bound mirror last).forward = true := by
      rw [dir]
      dsimp [mirror]
      by_cases h : last.forward = true <;> simp [h]
    simpa [result, reverseRuns] using heading
  exact reversed.check valid starts

/-- The bounds and direction of a run after reversal. -/
theorem reverseRun_bounds_and_direction (r : Run) (bound : Nat) (mirror : Bool)
    (start : r.start ≤ bound) (finish : r.finish ≤ bound) (ordered : r.wellOrdered = true) :
    ((reverseRun bound mirror r).left, (reverseRun bound mirror r).right) =
      (if mirror then (bound - r.right, bound - r.left) else (r.left, r.right)) ∧
    (reverseRun bound mirror r).forward = (if mirror then r.forward else !r.forward) :=
  ⟨reverse_bounds start finish, reverse_forward start finish (r.start_ne_finish ordered)⟩

theorem word_reverseRuns_of_conditions {runs : List Run} (bound : Nat) (mirror : Bool)
    (conditions : RunConditions runs) : word (reverseRuns runs bound mirror) = reverseWord (word runs) :=
  reverse_runs_word bound mirror conditions.heights

private theorem exists_checked_reverseRuns {runs : List Run}
    (nonempty : runs ≠ []) (path : RunConnections runs) (conditions : RunConditions runs) :
    ∃ bound mirror, check (reverseRuns runs bound mirror) = true ∧
      word (reverseRuns runs bound mirror) = reverseWord (word runs) ∧
      ∀ r ∈ runs, ∀ x ∈ r.points, x ≤ bound := by
  obtain ⟨past, last, rfl⟩ : ∃ past last, runs = past ++ [last] :=
    ⟨runs.dropLast, runs.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  let bound := (abscissas (past ++ [last])).toFinset.sup id
  have within (r : Run) (mem : r ∈ past ++ [last]) (x : Nat) (point : x ∈ r.points) : x ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, mem, point⟩))
  exact ⟨bound, last.forward, check_reverseRuns_of_last within path conditions,
    word_reverseRuns_of_conditions bound last.forward conditions, within⟩

/-- A nonempty diagram satisfying the unoriented checks admits a
checked drawing of its reverse word, regardless of its first heading. -/
theorem exists_check_reverseWord_of_conditions {runs : List Run}
    (nonempty : runs ≠ []) (path : RunConnections runs) (conditions : RunConditions runs) :
    ∃ result : List Run, word result = reverseWord (word runs) ∧ check result = true := by
  obtain ⟨bound,mirror,valid,read,_⟩ := exists_checked_reverseRuns nonempty path conditions
  exact ⟨reverseRuns runs bound mirror,read,valid⟩

/-- A checked ray diagram can be read from the other end. Reflect
the abscissas if the reversed first run would otherwise point left. -/
theorem exists_check_reverseWord {runs : List Run} (checked : check runs = true) :
    ∃ result : List Run, word result = reverseWord (word runs) ∧ check result = true := by
  have nonempty : runs ≠ [] := fun eq => by rw [eq] at checked; cases checked
  exact exists_check_reverseWord_of_conditions nonempty (RunConnections.of_check checked) (RunConditions.of_check checked)

/-- Reversing a checked drawing with a highest first run gives a checked
drawing whose last run has the same height. -/
theorem exists_check_reverseWord_of_highest_start {head : Run} {tail : List Run}
    (checked : check (head :: tail) = true) (highest : ∀ r ∈ tail, r.height < head.height) :
    ∃ pre last, check (pre ++ [last]) = true ∧ word (pre ++ [last]) = reverseWord (word (head :: tail)) ∧
      ∀ r ∈ pre, r.height < last.height := by
  let full := head :: tail
  have nonempty : full ≠ [] := List.cons_ne_nil _ _
  let finish := full.getLast nonempty
  let bound := (abscissas full).toFinset.sup id
  let mirror := finish.forward
  let pre := tail.reverse.map (reverseRun bound mirror)
  let last := reverseRun bound mirror head
  have reads : reverseRuns full bound mirror = pre ++ [last] := by
    simp [full,reverseRuns,pre,last]
  have within (r : Run) (mem : r ∈ full) (x : Nat) (point : x ∈ r.points) : x ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,mem,point⟩))
  have ends : full = full.dropLast ++ [finish] := (List.dropLast_append_getLast nonempty).symm
  have finishMem : finish ∈ full := List.getLast_mem _
  have runCheck : check (reverseRuns full bound mirror) = true := by
    obtain ⟨schedule,data⟩ := reverse_unoriented_conditions (mirror := mirror) within
      (RunConnections.of_check checked) (RunConditions.of_check checked)
    have ordered := List.all_eq_true.mp (ordered_of_check checked) finish finishMem
    have startDir := reverse_forward (mirror := mirror)
      (within finish finishMem _ (by simp [Run.points]))
      (within finish finishMem _ (by simp [Run.points])) (finish.start_ne_finish ordered)
    have start : ((reverseRuns full bound mirror).head?.map Run.forward).getD false = true := by
      rw [ends]
      simp only [reverseRuns,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.map_cons,List.head?_cons,Option.map_some,Option.getD_some,startDir]
      dsimp [mirror]
      by_cases direction : finish.forward = true <;> simp [direction]
    exact schedule.check data start
  refine ⟨pre,last,reads ▸ runCheck,reads ▸ reverse_runs_word bound mirror (heights_nodup_of_check checked),?_⟩
  intro r mem
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
  exact highest p (List.mem_reverse.mp pm)


/-- Reversing traversal reverses the list of gaps and interchanges
their start and finish, reflecting abscissas when the heading requires it. -/
theorem reverseRuns_traversalData (runs : List Run) (bound : Nat) (mirror : Bool) :
    (Segment.all (reverseRuns runs bound mirror)).map (fun s => (s.height, s.traversalEndpoints)) =
      (((Segment.all runs).map (fun s => (s.height, s.traversalEndpoints))).map
        (fun (h,p,q) => (h,reverseX bound mirror q,reverseX bound mirror p))).reverse := by
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  simp only [Segment.height,Segment.all_traversalData]
  change (runs.reverse.map (reverseRun bound mirror)).flatMap data =
    ((runs.flatMap data).map (fun (h,p,q) => (h,reverseX bound mirror q,reverseX bound mirror p))).reverse
  rw [List.flatMap_map,List.map_flatMap,List.reverse_flatMap]
  apply congrArg (fun f : Run → List (Nat × Nat × Nat) => runs.reverse.flatMap f)
  funext r
  unfold data
  rw [reverse_points,← List.map_reverse,← List.map_tail,List.zip_map,zip_tail_reverse]
  simp only [reverse_height,List.map_map,List.map_reverse]
  rfl

/-- A reversed checked drawing with its relation to the original traversal
indices and its final run. -/
theorem exists_check_reverseRuns_with_traversalData {head : Run} {tail : List Run}
    (checked : check (head :: tail) = true) :
    ∃ (pre : List Run) (last : Run) (bound : Nat) (mirror : Bool),
      check (pre ++ [last]) = true ∧
      pre ++ [last] = reverseRuns (head :: tail) bound mirror ∧
      word (pre ++ [last]) = reverseWord (word (head :: tail)) ∧
      (last.marks = [] ↔ head.marks = []) ∧
      (∀ r ∈ head :: tail, ∀ x ∈ r.points, x ≤ bound) ∧
      (Segment.all (pre ++ [last])).map (fun s => (s.height,s.traversalEndpoints)) =
        (((Segment.all (head :: tail)).map (fun s => (s.height,s.traversalEndpoints))).map
          (fun (h,p,q) => (h,if mirror then bound-q else q,if mirror then bound-p else p))).reverse := by
  let runs := head :: tail
  obtain ⟨bound,mirror,valid,read,within⟩ := exists_checked_reverseRuns (show runs ≠ [] by simp [runs])
    (RunConnections.of_check checked) (RunConditions.of_check checked)
  have final : reverseRuns runs bound mirror =
      tail.reverse.map (reverseRun bound mirror) ++ [reverseRun bound mirror head] := by
    simp [reverseRuns,runs]
  refine ⟨_,_,bound,mirror,final ▸ valid,final.symm,final ▸ read,?_,within,?_⟩
  · simp [reverseRun]
  · rw [← final]
    exact reverseRuns_traversalData runs bound mirror

theorem exists_check_reverseWord_with_traversalData {head : Run} {tail : List Run}
    (checked : check (head :: tail) = true) :
    ∃ (pre : List Run) (last : Run) (bound : Nat) (mirror : Bool),
      check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = reverseWord (word (head :: tail)) ∧
      (last.marks = [] ↔ head.marks = []) ∧
      (∀ r ∈ head :: tail, ∀ x ∈ r.points, x ≤ bound) ∧
      (Segment.all (pre ++ [last])).map (fun s => (s.height,s.traversalEndpoints)) =
        (((Segment.all (head :: tail)).map (fun s => (s.height,s.traversalEndpoints))).map
          (fun (h,p,q) => (h,if mirror then bound-q else q,if mirror then bound-p else p))).reverse := by
  obtain ⟨pre,last,bound,mirror,valid,_,wordEq,marks,within,data⟩ :=
    exists_check_reverseRuns_with_traversalData checked
  exact ⟨pre,last,bound,mirror,valid,wordEq,marks,within,data⟩

/-- Reversing an extreme start yields a checked diagram with an
extreme finish, even if the original first run points left. -/
theorem exists_check_reverseWord_of_extreme_start {head : Run} {tail : List Run}
    (path : RunConnections (head :: tail)) (conditions : RunConditions (head :: tail))
    (extreme : ∀ s ∈ tail, if head.forward then head.start < s.left else s.right < head.start) :
    ∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = reverseWord (word (head :: tail)) ∧
      ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨bound,mirror,valid,read,within⟩ := exists_checked_reverseRuns (by simp) path conditions
  let last := reverseRun bound mirror head
  let pre := tail.reverse.map (reverseRun bound mirror)
  have eq : reverseRuns (head :: tail) bound mirror = pre ++ [last] := by
    simp [reverseRuns,pre,last]
  have startBound : head.start ≤ bound := within head (by simp) _ (by simp [Run.points])
  have finishBound : head.finish ≤ bound := within head (by simp) _ (by simp [Run.points])
  have ordered := List.all_eq_true.mp conditions.ordered head (by simp)
  have dir : last.forward = (if mirror then head.forward else !head.forward) :=
    reverse_forward startBound finishBound (head.start_ne_finish ordered)
  refine ⟨pre,last,eq ▸ valid,eq ▸ read,fun s sm => ?_⟩
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp sm
  have inTail := List.mem_reverse.mp mem
  have rStart : r.start ≤ bound := within r (by simp [inTail]) _ (by simp [Run.points])
  have rFinish : r.finish ≤ bound := within r (by simp [inTail]) _ (by simp [Run.points])
  have edges := reverse_bounds (bound := bound) (mirror := mirror) rStart rFinish
  have lo := congrArg Prod.fst edges
  have hi := congrArg Prod.snd edges
  change (reverseRun bound mirror r).left = _ at lo
  change (reverseRun bound mirror r).right = _ at hi
  have rightBound : r.right ≤ bound := max_le rStart rFinish
  have leftBound : r.left ≤ bound := (min_le_left _ _).trans rStart
  have atEnd : last.finish = if mirror then bound - head.start else head.start := rfl
  have old := extreme r inTail
  rw [dir,atEnd,lo,hi]
  cases reflect : mirror <;> cases heading : head.forward <;>
    simp [reflect,heading] at old ⊢ <;> omega

/-- Reversing an extreme finish makes the start strictly beyond the
spans of the remaining runs. -/
theorem exists_check_reverseWord_of_extreme_finish {pre : List Run} {last : Run}
    (checked : check (pre ++ [last]) = true)
    (extreme : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ∃ (head : Run) (tail : List Run), check (head :: tail) = true ∧
      word (head :: tail) = reverseWord (word (pre ++ [last])) ∧
      ∀ s ∈ tail, if head.forward then head.start < s.left else s.right < head.start := by
  have conditions := RunConditions.of_check checked
  obtain ⟨bound,mirror,valid,read,within⟩ := exists_checked_reverseRuns (by simp)
    (RunConnections.of_check checked) conditions
  let head := reverseRun bound mirror last
  let tail := pre.reverse.map (reverseRun bound mirror)
  have eq : reverseRuns (pre ++ [last]) bound mirror = head :: tail := by
    simp [reverseRuns,head,tail]
  have startBound : last.start ≤ bound := within last (by simp) _ (by simp [Run.points])
  have finishBound : last.finish ≤ bound := within last (by simp) _ (by simp [Run.points])
  have ordered := List.all_eq_true.mp conditions.ordered last (by simp)
  have dir : head.forward = (if mirror then last.forward else !last.forward) :=
    reverse_forward startBound finishBound (last.start_ne_finish ordered)
  refine ⟨head,tail,eq ▸ valid,eq ▸ read,fun s sm => ?_⟩
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp sm
  have inPre := List.mem_reverse.mp mem
  have rStart : r.start ≤ bound := within r (by simp [inPre]) _ (by simp [Run.points])
  have rFinish : r.finish ≤ bound := within r (by simp [inPre]) _ (by simp [Run.points])
  have edges := reverse_bounds (bound := bound) (mirror := mirror) rStart rFinish
  have lo := congrArg Prod.fst edges
  have hi := congrArg Prod.snd edges
  change (reverseRun bound mirror r).left = _ at lo
  change (reverseRun bound mirror r).right = _ at hi
  have rightBound : r.right ≤ bound := max_le rStart rFinish
  have leftBound : r.left ≤ bound := (min_le_left _ _).trans rStart
  have atStart : head.start = if mirror then bound - last.finish else last.finish := rfl
  have old := extreme r inPre
  rw [dir,atStart,lo,hi]
  cases reflect : mirror <;> cases heading : last.forward <;>
    simp [heading] at old ⊢ <;> omega

end MapFolding.RayDiagram
