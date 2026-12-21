import MapFolding.SingleCrossingSlice

/-! Connector clearance for multiple excursions at a separator. -/

namespace MapFolding.RayDiagram

private def stepIndicator (x p : Nat) : Int := if p ≤ x then 1 else 0

private def windingAt (path : List Run) (x y : Nat) : Int :=
  (path.map fun r => if r.height < y then stepIndicator x r.start - stepIndicator x r.finish else 0).sum

private theorem sum_endpoint_differences {a b : Run} {middle : List Run} (start finish : Run → Int)
    (agrees : ∀ u v, (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail → finish u = start v) :
    ((a :: (middle ++ [b])).map (fun r => start r - finish r)).sum = start a - finish b := by
  induction middle generalizing a with
  | nil =>
    have link := agrees a b (by simp)
    simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cons r tail ih =>
    have link := agrees a r (by simp)
    have rest := ih (a := r) (fun u v edge => agrees u v (List.mem_cons_of_mem _ edge))
    change (start a - finish a) + ((r :: (tail ++ [b])).map (fun r => start r - finish r)).sum = _
    rw [rest]
    omega

private theorem windingAt_difference (path : List Run) (lo hi y : Nat) :
    windingAt path hi y - windingAt path lo y =
      (path.map (fun r =>
        (if r.height < y then stepIndicator hi r.start - stepIndicator lo r.start else 0) -
        (if r.height < y then stepIndicator hi r.finish - stepIndicator lo r.finish else 0))).sum := by
  induction path with
  | nil => simp [windingAt]
  | cons r rest ih =>
    by_cases below : r.height < y <;>
      simp only [windingAt, List.map_cons, List.sum_cons, below, ite_true, ite_false] at ih ⊢ <;> omega

private theorem join_coordinates_and_clear {runs : List Run} {u v : Run}
    (joined : joins runs u v = true) :
    u.finish = v.start ∧
      ∀ r ∈ runs, min u.height v.height < r.height → r.height < max u.height v.height →
        r.covers u.finish = false := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
  refine ⟨joined.1.1, fun r mem low high => ?_⟩
  have free := List.all_eq_true.mp joined.2 r mem
  simpa only [low, high, true_and, decide_true, Bool.true_and, Bool.not_eq_true'] using free

/-- A horizontal run disjoint from the joins of a right-hand excursion
sees the same signed crossing count at both of its endpoints. -/
private theorem windingAt_eq_of_horizontal {a b q : Run} {middle : List Run} {line : Nat}
    (start : a.start = line) (finish : b.finish = line) (inside : line ≤ q.left)
    (distinct : ∀ r ∈ a :: (middle ++ [b]), r.height ≠ q.height)
    (joined : ∀ u v, (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail → joins [q] u v = true) :
    windingAt (a :: (middle ++ [b])) q.left q.height =
      windingAt (a :: (middle ++ [b])) q.right q.height := by
  let delta (p : Nat) := stepIndicator q.right p - stepIndicator q.left p
  let startTerm (r : Run) := if r.height < q.height then delta r.start else 0
  let finishTerm (r : Run) := if r.height < q.height then delta r.finish else 0
  have connect (u v : Run) (edge : (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail) :
      finishTerm u = startTerm v := by
    obtain ⟨meet, clear⟩ := join_coordinates_and_clear (joined u v edge)
    have hu := distinct u (List.of_mem_zip edge).1
    have hv := distinct v (List.mem_of_mem_tail (List.of_mem_zip edge).2)
    have width : q.left ≤ q.right := by unfold Run.left Run.right; omega
    have missed (free : q.covers u.finish = false) : delta u.finish = 0 := by
      simp only [Run.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at free
      unfold delta stepIndicator
      split <;> split <;> omega
    by_cases uLow : u.height < q.height <;> by_cases vLow : v.height < q.height
    · simp [finishTerm, startTerm, uLow, vLow, meet]
    · simp [finishTerm, startTerm, uLow, vLow, missed (clear q (by simp) (by omega) (by omega))]
    · simp [finishTerm, startTerm, uLow, vLow, ← meet, missed (clear q (by simp) (by omega) (by omega))]
    · simp [finishTerm, startTerm, uLow, vLow]
  have width : q.left ≤ q.right := by unfold Run.left Run.right; omega
  have right : line ≤ q.right := inside.trans width
  have zero : delta line = 0 := by simp [delta, stepIndicator, inside, right]
  have begin : startTerm a = 0 := by simp [startTerm, start, zero]
  have endAt : finishTerm b = 0 := by simp [finishTerm, finish, zero]
  have differences := windingAt_difference (a :: (middle ++ [b])) q.left q.right q.height
  change _ - _ = ((a :: (middle ++ [b])).map (fun r => startTerm r - finishTerm r)).sum at differences
  rw [sum_endpoint_differences startTerm finishTerm connect, begin, endAt] at differences
  omega

private theorem windingAt_eq_of_vertical {path : List Run} {u v : Run}
    (distinct : ∀ r ∈ path, r.height ≠ u.height ∧ r.height ≠ v.height)
    (joined : joins path u v = true) :
    windingAt path u.finish u.height = windingAt path v.start v.height := by
  obtain ⟨meet, clear⟩ := join_coordinates_and_clear joined
  simp only [windingAt, ← meet]
  congr 1
  apply List.map_congr_left
  intro r mem
  obtain ⟨hu, hv⟩ := distinct r mem
  by_cases uLow : r.height < u.height <;> by_cases vLow : r.height < v.height
  · simp [uLow, vLow]
  · have free := clear r mem (by omega) (by omega)
    simp only [Run.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at free
    unfold Run.left Run.right at free
    have equal : (r.start ≤ u.finish) ↔ (r.finish ≤ u.finish) := by omega
    simp [uLow, vLow, stepIndicator, equal]
  · have free := clear r mem (by omega) (by omega)
    simp only [Run.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at free
    unfold Run.left Run.right at free
    have equal : (r.start ≤ u.finish) ↔ (r.finish ≤ u.finish) := by omega
    simp [uLow, vLow, stepIndicator, equal]
  · simp [uLow, vLow]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem state_constant_along_path {a b : Run} {middle : List Run} (state : Run → Nat → Int)
    (horizontal : ∀ r ∈ a :: (middle ++ [b]), state r r.start = state r r.finish)
    (vertical : ∀ u v, (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail →
      state u u.finish = state v v.start) :
    state a a.start = state b b.finish := by
  induction middle generalizing a with
  | nil =>
    exact (horizontal a (by simp)).trans ((vertical a b (by simp)).trans (horizontal b (by simp)))
  | cons r tail ih =>
    exact (horizontal a (by simp)).trans ((vertical a r (by simp)).trans
      (ih (fun s mem => horizontal s (List.mem_cons_of_mem _ mem))
        (fun u v edge => vertical u v (List.mem_cons_of_mem _ edge))))

private theorem joins_mono {a b : Run} {s t : List Run} (sub : s ⊆ t) (connected : joins t a b = true) :
    joins s a b = true := by
  simp only [joins, Bool.and_eq_true] at connected ⊢
  exact ⟨connected.1, List.all_eq_true.mpr fun r mem => List.all_eq_true.mp connected.2 r (sub mem)⟩

private theorem windingAt_boundary {a b : Run} {middle : List Run} {line : Nat}
    (aStart : a.start = line) (aFinish : line < a.finish)
    (bStart : line < b.start) (bFinish : b.finish = line) (inside : ∀ r ∈ middle, line < r.left) (y : Nat) :
    windingAt (a :: (middle ++ [b])) line y =
      (if a.height < y then 1 else 0) - (if b.height < y then 1 else 0) := by
  let step (r : Run) := if r.height < y then stepIndicator line r.start - stepIndicator line r.finish else 0
  have silent (r : Run) (mem : r ∈ middle) : step r = 0 := by
    have gap := inside r mem
    unfold Run.left at gap
    have start : line < r.start := by omega
    have finish : line < r.finish := by omega
    simp [step, stepIndicator, start.not_ge, finish.not_ge]
  have quiet : (middle.map step).sum = 0 := by
    induction middle with
    | nil => rfl
    | cons r tail ih =>
      simp only [List.map_cons, List.sum_cons, silent r List.mem_cons_self, zero_add]
      exact ih (fun s mem => inside s (List.mem_cons_of_mem _ mem)) (fun s mem => silent s (List.mem_cons_of_mem _ mem))
  change ((a :: (middle ++ [b])).map step).sum = _
  rw [List.map_cons, List.map_append, List.sum_cons, List.sum_append, quiet]
  by_cases lowerA : a.height < y <;> by_cases lowerB : b.height < y <;>
    simp [step, stepIndicator, aStart, aFinish.not_ge, bStart.not_ge, bFinish, lowerA, lowerB]

/-- Two disjoint excursions on the right of a cut have nonalternating
boundary heights. The signed crossing count of the first excursion is
constant along the second. -/
theorem nonalternating_of_right_excursions
    {a b c d : Run} {middle other : List Run} {line : Nat}
    (aStart : a.start = line) (aFinish : line < a.finish)
    (bStart : line < b.start) (bFinish : b.finish = line) (inside : ∀ r ∈ middle, line < r.left)
    (cStart : c.start = line) (dFinish : d.finish = line)
    (right : ∀ r ∈ c :: (other ++ [d]), line ≤ r.left)
    (distinct : ∀ r ∈ a :: (middle ++ [b]), ∀ s ∈ c :: (other ++ [d]), r.height ≠ s.height)
    (firstJoins : ∀ u v, (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail →
      joins (c :: (other ++ [d])) u v = true)
    (secondJoins : ∀ u v, (u,v) ∈ (c :: (other ++ [d])).zip (c :: (other ++ [d])).tail →
      joins (a :: (middle ++ [b])) u v = true) :
    ¬ Alternates a.height b.height c.height d.height := by
  let path := a :: (middle ++ [b])
  let otherPath := c :: (other ++ [d])
  let state (r : Run) (point : Nat) := windingAt path point r.height
  have horiz (q : Run) (member : q ∈ otherPath) : state q q.start = state q q.finish := by
    have eq := windingAt_eq_of_horizontal aStart bFinish (right q member) (fun r mem => distinct r mem q member)
      (fun u v edge => joins_mono (fun r hr => (List.mem_singleton.mp hr).symm ▸ member) (firstJoins u v edge))
    unfold Run.left Run.right at eq
    rcases le_total q.start q.finish with toRight | toLeft
    · simpa [state, path, min_eq_left toRight, max_eq_right toRight] using eq
    · simpa [state, path, min_eq_right toLeft, max_eq_left toLeft] using eq.symm
  have vert (u v : Run) (edge : (u,v) ∈ otherPath.zip otherPath.tail) :
      state u u.finish = state v v.start :=
    windingAt_eq_of_vertical (fun r mem =>
      ⟨distinct r mem u (List.of_mem_zip edge).1, distinct r mem v (List.mem_of_mem_tail (List.of_mem_zip edge).2)⟩)
      (secondJoins u v edge)
  have equal := state_constant_along_path state horiz vert
  dsimp only [state] at equal
  rw [cStart, dFinish, windingAt_boundary aStart aFinish bStart bFinish inside,
    windingAt_boundary aStart aFinish bStart bFinish inside] at equal
  intro alternate
  unfold Alternates at alternate
  split at equal <;> split at equal <;> split at equal <;> split at equal <;> omega

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- A contiguous excursion that stays strictly right of a line between
its two crossings of that line. -/
structure RightExcursion (runs : List Run) (line : Nat) where
  pre : List Run
  enter : Run
  middle : List Run
  leave : Run
  post : List Run
  parts : runs = pre ++ enter :: (middle ++ leave :: post)
  entering : enter.start < line ∧ line < enter.finish
  leaving : leave.finish < line ∧ line < leave.start
  inside : ∀ r ∈ middle, line < r.left

namespace RightExcursion

variable {runs : List Run} {line : Nat}

def path (ex : RightExcursion runs line) : List Run :=
  ex.enter :: (ex.middle ++ [ex.leave])

theorem path_subset (ex : RightExcursion runs line) : ex.path ⊆ runs := by
  intro r mem
  rw [ex.parts]
  simp only [path, List.mem_append, List.mem_cons] at mem ⊢
  tauto

private theorem adjacent (ex : RightExcursion runs line) {s t : Run}
    (edge : (s,t) ∈ ex.path.zip ex.path.tail) : (s,t) ∈ runs.zip runs.tail := by
  rw [ex.parts, zip_tail_at_crossing]
  apply List.mem_append_right
  rw [show ex.enter :: (ex.middle ++ ex.leave :: ex.post) = (ex.enter :: ex.middle) ++ ex.leave :: ex.post from rfl,
    zip_tail_at_crossing]
  exact List.mem_append_left _ edge

private def clippedPath (ex : RightExcursion runs line) (bound : Nat) : List Run :=
  ex.path.map fun r => r.clipped line bound

private theorem positive (ex : RightExcursion runs line) (valid : check runs = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) {r : Run} (mem : r ∈ ex.path) :
    max line r.left < min bound r.right := by
  have hi := within r (ex.path_subset mem)
  have width := r.start_ne_finish (List.all_eq_true.mp (ordered_of_check valid) r (ex.path_subset mem))
  simp only [path, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | central | rfl
  · have forward := ex.entering
    unfold Run.left Run.right at *
    omega
  · have loc := ex.inside r central
    unfold Run.left Run.right at *
    omega
  · have backward := ex.leaving
    unfold Run.left Run.right at *
    omega

private theorem clippedPath_subset (ex : RightExcursion runs line) (valid : check runs = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) : ex.clippedPath bound ⊆ slice runs line bound := by
  intro r mem
  obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
  exact mem_slice.mpr ⟨s, ex.path_subset sm, ex.positive valid within sm, rfl⟩

private theorem clipped_joins (ex : RightExcursion runs line) (valid : check runs = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) {s t : Run}
    (edge : (s,t) ∈ (ex.clippedPath bound).zip (ex.clippedPath bound).tail) :
    joins (slice runs line bound) s t = true := by
  unfold clippedPath at edge
  rw [← List.map_tail, List.zip_map] at edge
  obtain ⟨⟨u,v⟩, source, eq⟩ := List.mem_map.mp edge
  obtain ⟨equals, _⟩ := join_coordinates_and_clear (joins_of_check valid (ex.adjacent source))
  have um := (List.of_mem_zip source).1
  have vm := (List.of_mem_zip source).2
  have hi := within u (ex.path_subset um)
  have low : line ≤ v.start := by
    change v ∈ ex.middle ++ [ex.leave] at vm
    rcases List.mem_append.mp vm with mid | last
    · exact (ex.inside v mid).le.trans (min_le_left _ _)
    · exact (List.mem_singleton.mp last).symm ▸ ex.leaving.2.le
  change (u.clipped line bound, v.clipped line bound) = (s,t) at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact joins_slice_of_positive valid (ex.adjacent source) (equals.symm ▸ low) ((le_max_right _ _).trans hi)
    (ex.positive valid within um) (ex.positive valid within (List.mem_of_mem_tail vm))

private theorem clipped_endpoints (ex : RightExcursion runs line) {bound : Nat}
    (within : ∀ r ∈ runs, r.right ≤ bound) :
    (ex.enter.clipped line bound).start = line ∧ line < (ex.enter.clipped line bound).finish ∧
    line < (ex.leave.clipped line bound).start ∧ (ex.leave.clipped line bound).finish = line := by
  have atEnter := ex.entering
  have atLeave := ex.leaving
  have goesRight : ex.enter.forward = true := decide_eq_true (by omega)
  have goesLeft : ex.leave.forward = false := decide_eq_false (by omega)
  have enterBound := within ex.enter (ex.path_subset (by simp [path]))
  have leaveBound := within ex.leave (ex.path_subset (by simp [path]))
  simp only [Run.clipped, goesRight, goesLeft, ite_true, Bool.false_eq_true, ite_false]
  unfold Run.left Run.right at enterBound leaveBound ⊢
  omega

/-- Two disjoint right excursions in a checked drawing have
nonalternating crossing heights. -/
theorem nonalternating (ex other : RightExcursion runs line) (valid : check runs = true)
    (disjoint : ∀ r ∈ ex.path, r ∉ other.path) :
    ¬ Alternates ex.enter.height ex.leave.height other.enter.height other.leave.height := by
  classical
  let bound := (runs.map Run.right).toFinset.sup id
  have within (r : Run) (mem : r ∈ runs) : r.right ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, mem, rfl⟩))
  let clip (r : Run) := r.clipped line bound
  have clipPath (p : RightExcursion runs line) :
      p.clippedPath bound = clip p.enter :: (p.middle.map clip ++ [clip p.leave]) := by
    simp [clippedPath, path, clip]
  have distinct (r : Run) (rm : r ∈ ex.clippedPath bound) (s : Run) (sm : s ∈ other.clippedPath bound) :
      r.height ≠ s.height := by
    obtain ⟨r₀, rMem, rfl⟩ := List.mem_map.mp rm
    obtain ⟨s₀, sMem, rfl⟩ := List.mem_map.mp sm
    simp only [Run.clipped_height]
    intro equal
    have eq := List.inj_on_of_nodup_map (heights_nodup_of_check valid)
      (ex.path_subset rMem) (other.path_subset sMem) equal
    exact disjoint r₀ rMem (eq.symm ▸ sMem)
  have inside (r : Run) (mem : r ∈ ex.middle.map clip) : line < r.left := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    have inPath : s ∈ ex.path := by simp [path, sm]
    change line < (s.clipped line bound).left
    rw [(Run.clipped_bounds (ex.positive valid within inPath)).1]
    exact (ex.inside s sm).trans_le (le_max_right _ _)
  have right (s : Run) (mem : s ∈ other.clippedPath bound) : line ≤ s.left := by
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
    rw [(Run.clipped_bounds (other.positive valid within rm)).1]
    exact le_max_left _ _
  have firstJoins (u v : Run) (edge : (u,v) ∈ (ex.clippedPath bound).zip (ex.clippedPath bound).tail) :
      joins (other.clippedPath bound) u v = true :=
    joins_mono (other.clippedPath_subset valid within) (ex.clipped_joins valid within edge)
  have secondJoins (u v : Run) (edge : (u,v) ∈ (other.clippedPath bound).zip (other.clippedPath bound).tail) :
      joins (ex.clippedPath bound) u v = true :=
    joins_mono (ex.clippedPath_subset valid within) (other.clipped_joins valid within edge)
  have ⟨aStart, aFinish, bStart, bFinish⟩ := ex.clipped_endpoints within
  have ⟨cStart, _, _, dFinish⟩ := other.clipped_endpoints within
  rw [clipPath ex, clipPath other] at distinct firstJoins secondJoins
  rw [clipPath other] at right
  have no := nonalternating_of_right_excursions aStart aFinish bStart bFinish inside cStart dFinish right
    distinct firstJoins secondJoins
  simpa only [clip, Run.clipped_height] using no

end RightExcursion

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- For nonalternating matched heights, putting each connector at the
smaller of its two heights places nested connectors strictly farther
right. A height fixed by the matching is an unmatched terminal port. -/
theorem min_mate_lt_of_between {mate : Nat → Nat} (involutive : Function.Involutive mate)
    (nonalternating : ∀ a b, ¬ Alternates a (mate a) b (mate b)) {a b : Nat}
    (lower : min a (mate a) < b) (upper : b < max a (mate a)) :
    min a (mate a) < min b (mate b) := by
  have different : mate b ≠ min a (mate a) := by
    intro eq
    have mateEq := congrArg mate eq
    rw [involutive b] at mateEq
    rcases le_total a (mate a) with le | le
    · rw [min_eq_left le] at mateEq
      omega
    · rw [min_eq_right le, involutive a] at mateEq
      omega
  have greater : min a (mate a) < mate b := by
    by_contra! low
    have strict := lt_of_le_of_ne low different
    apply nonalternating a b
    unfold Alternates
    right
    rw [min_eq_right (strict.le.trans lower.le), max_eq_left (strict.le.trans lower.le)]
    exact ⟨strict, lower, upper⟩
  exact lt_min lower greater

/-- Caps ending at the smaller of their two matched heights leave
their vertical connectors clear. The original runs start to the right
of each connector. -/
theorem joins_of_nonalternating_caps {core caps : List Run} {mate : Nat → Nat} {a b : Run}
    (involutive : Function.Involutive mate)
    (nonalternating : ∀ a b, ¬ Alternates a (mate a) b (mate b))
    (leftEdge : ∀ r ∈ caps, r.left = min r.height (mate r.height))
    (outside : ∀ r ∈ core, a.finish < r.left)
    (paired : mate a.height = b.height)
    (endpoint : a.finish = min a.height b.height) (meet : a.finish = b.start)
    (reverse : a.forward ≠ b.forward) :
    joins (core ++ caps) a b = true := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨meet, reverse⟩, List.all_eq_true.mpr ?_⟩
  intro r mem
  by_cases between : min a.height b.height < r.height ∧ r.height < max a.height b.height
  · have out : a.finish < r.left := by
      rcases List.mem_append.mp mem with old | cap
      · exact outside r old
      · rw [endpoint, leftEdge r cap, ← paired]
        exact min_mate_lt_of_between involutive nonalternating
          (by rw [paired]; exact between.1) (by rw [paired]; exact between.2)
    simp [between, Run.covers, out.not_ge]
  · simp only [between, decide_false, Bool.false_and, Bool.not_false]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- A finite pairing of port heights. An omitted height is fixed, so
a terminal cap does not need a partner. -/
def portMate : List (Nat × Nat) → Nat → Nat
  | [], a => a
  | (a,b) :: pairs, p => if p = a then b else if p = b then a else portMate pairs p

private theorem portMate_eq_of_unused {pairs : List (Nat × Nat)} {p : Nat}
    (unused : p ∉ pairs.flatMap (fun (a,b) => [a,b])) : portMate pairs p = p := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    obtain ⟨a,b⟩ := pair
    have left : p ≠ a := fun equal => unused (by simp [equal])
    have right : p ≠ b := fun equal => unused (by simp [equal])
    simp [portMate, left, right, ih (fun member => unused (by simp [member]))]

theorem portMate_at_pair {pairs : List (Nat × Nat)}
    (distinct : (pairs.flatMap (fun (a,b) => [a,b])).Nodup) {a b : Nat} (mem : (a,b) ∈ pairs) :
    portMate pairs a = b ∧ portMate pairs b = a := by
  induction pairs with
  | nil => simp at mem
  | cons pair pairs ih =>
    obtain ⟨c,d⟩ := pair
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with same | old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have ne : a ≠ b := fun eq => distinct.1 (by simp [eq])
      simp [portMate, ne.symm]
    · have atA : a ∈ pairs.flatMap (fun (a,b) => [a,b]) := List.mem_flatMap.mpr ⟨(a,b),old,by simp⟩
      have atB : b ∈ pairs.flatMap (fun (a,b) => [a,b]) := List.mem_flatMap.mpr ⟨(a,b),old,by simp⟩
      have ac : a ≠ c := fun eq => distinct.1 (List.mem_cons_of_mem _ (eq ▸ atA))
      have ad : a ≠ d := fun eq => distinct.2.1 (eq ▸ atA)
      have bc : b ≠ c := fun eq => distinct.1 (List.mem_cons_of_mem _ (eq ▸ atB))
      have bd : b ≠ d := fun eq => distinct.2.1 (eq ▸ atB)
      simpa [portMate, ac, ad, bc, bd] using ih distinct.2.2 old

private theorem portMate_pair_or_fixed {pairs : List (Nat × Nat)}
    (distinct : (pairs.flatMap (fun (a,b) => [a,b])).Nodup) (p : Nat) :
    portMate pairs p = p ∨ (p, portMate pairs p) ∈ pairs ∨ (portMate pairs p, p) ∈ pairs := by
  by_cases member : p ∈ pairs.flatMap (fun (a,b) => [a,b])
  · obtain ⟨⟨a,b⟩, mem, endpoint⟩ := List.mem_flatMap.mp member
    obtain ⟨ab, ba⟩ := portMate_at_pair distinct mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
    rcases endpoint with rfl | rfl
    · exact Or.inr (Or.inl (ab.symm ▸ mem))
    · exact Or.inr (Or.inr (ba.symm ▸ mem))
  · exact Or.inl (portMate_eq_of_unused member)

theorem portMate_involutive {pairs : List (Nat × Nat)}
    (distinct : (pairs.flatMap (fun (a,b) => [a,b])).Nodup) :
    Function.Involutive (portMate pairs) := by
  intro p
  rcases portMate_pair_or_fixed distinct p with fixed | left | right
  · rw [fixed, fixed]
  · exact (portMate_at_pair distinct left).2
  · exact (portMate_at_pair distinct right).1

private theorem nonalternating_pair_members {pairs : List (Nat × Nat)}
    (separate : pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d))
    {p q : Nat × Nat} (pm : p ∈ pairs) (qm : q ∈ pairs) : ¬ Alternates p.1 p.2 q.1 q.2 := by
  induction pairs with
  | nil => simp at pm
  | cons k tail ih =>
    rw [List.pairwise_cons] at separate
    rcases List.mem_cons.mp pm with atP | pm
    · subst p
      rcases List.mem_cons.mp qm with atQ | qm
      · subst q
        unfold Alternates
        omega
      · exact separate.1 q qm
    · rcases List.mem_cons.mp qm with atQ | qm
      · subst q
        intro interleaved
        exact separate.1 p pm (by simpa only [Alternates, or_comm] using interleaved)
      · exact ih separate.2 pm qm


/-- A list of disjoint, nonalternating pairs induces a nonalternating
pairing function on all heights. -/
theorem portMate_nonalternating {pairs : List (Nat × Nat)}
    (distinct : (pairs.flatMap (fun (a,b) => [a,b])).Nodup)
    (separate : pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d)) :
    ∀ a b, ¬ Alternates a (portMate pairs a) b (portMate pairs b) := by
  intro a b interleaved
  rcases portMate_pair_or_fixed distinct a with fixed | left | right <;>
    rcases portMate_pair_or_fixed distinct b with fixed' | left' | right'
  all_goals try (simp only [fixed, fixed', Alternates, min_self, max_self] at interleaved; omega)
  all_goals try (simp only [fixed, Alternates, min_self, max_self] at interleaved; omega)
  all_goals try (simp only [fixed', Alternates, min_self, max_self] at interleaved; omega)
  · exact nonalternating_pair_members separate left left' interleaved
  · exact nonalternating_pair_members separate left right'
      (by simpa only [Alternates, min_comm b, max_comm b] using interleaved)
  · exact nonalternating_pair_members separate right left'
      (by simpa only [Alternates, min_comm a, max_comm a] using interleaved)
  · exact nonalternating_pair_members separate right right'
      (by simpa only [Alternates, min_comm a, max_comm a, min_comm b, max_comm b] using interleaved)

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem reversed_port_height_nonalternating {a b c d top : Nat}
    (aBound : a ≤ top) (bBound : b ≤ top) (cBound : c ≤ top) (dBound : d ≤ top)
    (apart : ¬ Alternates a b c d) :
    ¬ Alternates (top + 1 + (top - a)) (top + 1 + (top - b))
      (top + 1 + (top - c)) (top + 1 + (top - d)) := by
  unfold Alternates at apart ⊢
  omega

/-- The cap heights supplied by disjoint excursions in a checked
drawing form disjoint and nonalternating pairs. -/
theorem RightExcursion.cap_port_pairs {runs : List Run} {line top : Nat}
    (valid : check runs = true) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (excursions : List (RightExcursion runs line))
    (disjoint : excursions.Pairwise (fun e f => ∀ r ∈ e.path, r ∉ f.path)) :
    let level (h : Nat) := top + 1 + (top - h)
    let pairs := excursions.map (fun e => (level e.enter.height, level e.leave.height))
    (pairs.flatMap (fun (a,b) => [a,b])).Nodup ∧ pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) := by
  let level (h : Nat) := top + 1 + (top - h)
  let pair (e : RightExcursion runs line) := (level e.enter.height, level e.leave.height)
  have enter (e : RightExcursion runs line) : e.enter ∈ e.path := by simp [RightExcursion.path]
  have leave (e : RightExcursion runs line) : e.leave ∈ e.path := by simp [RightExcursion.path]
  have injective {r s : Run} (rm : r ∈ runs) (sm : s ∈ runs) (equal : level r.height = level s.height) : r = s := by
    apply List.inj_on_of_nodup_map (heights_nodup_of_check valid) rm sm
    have rBound := bounded r rm
    have sBound := bounded s sm
    dsimp [level] at equal
    omega
  change (((excursions.map pair).flatMap fun (a,b) => [a,b]).Nodup) ∧ _
  constructor
  · induction excursions with
    | nil => simp
    | cons e rest ih =>
      rw [List.pairwise_cons] at disjoint
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have atLeft (r : Run) (mem : r ∈ e.path) :
          level r.height ∉ (rest.map pair).flatMap (fun (a,b) => [a,b]) := by
        intro old
        obtain ⟨_, edge, eq⟩ := List.mem_flatMap.mp old
        obtain ⟨f, fm, rfl⟩ := List.mem_map.mp edge
        change level r.height ∈ [level f.enter.height, level f.leave.height] at eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at eq
        have own := e.path_subset mem
        rcases eq with atEnter | atLeave
        · have same := injective own (f.path_subset (enter f)) atEnter
          exact disjoint.1 f fm r mem (same.symm ▸ enter f)
        · have same := injective own (f.path_subset (leave f)) atLeave
          exact disjoint.1 f fm r mem (same.symm ▸ leave f)
      have different : level e.enter.height ≠ level e.leave.height := by
        intro eq
        have same := injective (e.path_subset (enter e)) (e.path_subset (leave e)) eq
        have begins := e.entering.1
        have ends := e.leaving.2
        rw [same] at begins
        exact (lt_asymm begins ends)
      change (level e.enter.height ∉ level e.leave.height :: _) ∧
        (level e.leave.height ∉ _) ∧ _
      exact ⟨fun mem => (List.mem_cons.mp mem).elim different (atLeft _ (enter e)),
        atLeft _ (leave e), ih disjoint.2⟩
  · change (excursions.map pair).Pairwise _
    apply List.pairwise_map.mpr
    apply disjoint.imp
    intro e f separate
    exact reversed_port_height_nonalternating (bounded _ (e.path_subset (enter e)))
      (bounded _ (e.path_subset (leave e))) (bounded _ (f.path_subset (enter f)))
      (bounded _ (f.path_subset (leave f))) (e.nonalternating f valid separate)

end MapFolding.RayDiagram
