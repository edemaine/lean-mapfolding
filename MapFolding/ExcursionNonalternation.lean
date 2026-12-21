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

private theorem positive (ex : RightExcursion runs line) (ordered : runs.all Run.wellOrdered = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) {r : Run} (mem : r ∈ ex.path) :
    max line r.left < min bound r.right := by
  have hi := within r (ex.path_subset mem)
  have width := r.start_ne_finish (List.all_eq_true.mp ordered r (ex.path_subset mem))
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

private theorem clippedPath_subset (ex : RightExcursion runs line) (ordered : runs.all Run.wellOrdered = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) : ex.clippedPath bound ⊆ slice runs line bound := by
  intro r mem
  obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
  exact mem_slice.mpr ⟨s, ex.path_subset sm, ex.positive ordered within sm, rfl⟩

private theorem clipped_joins (ex : RightExcursion runs line) (path : RunConnections runs) (ordered : runs.all Run.wellOrdered = true)
    {bound : Nat} (within : ∀ r ∈ runs, r.right ≤ bound) {s t : Run}
    (edge : (s,t) ∈ (ex.clippedPath bound).zip (ex.clippedPath bound).tail) :
    joins (slice runs line bound) s t = true := by
  unfold clippedPath at edge
  rw [← List.map_tail, List.zip_map] at edge
  obtain ⟨⟨u,v⟩, source, eq⟩ := List.mem_map.mp edge
  obtain ⟨equals, _⟩ := join_coordinates_and_clear (path.connectors _ _ (ex.adjacent source))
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
  exact joins_slice_of_join (path.connectors _ _ (ex.adjacent source)) (equals.symm ▸ low) ((le_max_right _ _).trans hi)
    (ex.positive ordered within um) (ex.positive ordered within (List.mem_of_mem_tail vm))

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
theorem nonalternating_of_conditions (ex other : RightExcursion runs line) (connections : RunConnections runs) (valid : RunConditions runs)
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
    have eq := List.inj_on_of_nodup_map (valid.heights)
      (ex.path_subset rMem) (other.path_subset sMem) equal
    exact disjoint r₀ rMem (eq.symm ▸ sMem)
  have inside (r : Run) (mem : r ∈ ex.middle.map clip) : line < r.left := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    have inPath : s ∈ ex.path := by simp [path, sm]
    change line < (s.clipped line bound).left
    rw [(Run.clipped_bounds (ex.positive valid.ordered within inPath)).1]
    exact (ex.inside s sm).trans_le (le_max_right _ _)
  have right (s : Run) (mem : s ∈ other.clippedPath bound) : line ≤ s.left := by
    obtain ⟨r, rm, rfl⟩ := List.mem_map.mp mem
    rw [(Run.clipped_bounds (other.positive valid.ordered within rm)).1]
    exact le_max_left _ _
  have firstJoins (u v : Run) (edge : (u,v) ∈ (ex.clippedPath bound).zip (ex.clippedPath bound).tail) :
      joins (other.clippedPath bound) u v = true :=
    joins_mono (other.clippedPath_subset valid.ordered within) (ex.clipped_joins connections valid.ordered within edge)
  have secondJoins (u v : Run) (edge : (u,v) ∈ (other.clippedPath bound).zip (other.clippedPath bound).tail) :
      joins (ex.clippedPath bound) u v = true :=
    joins_mono (ex.clippedPath_subset valid.ordered within) (other.clipped_joins connections valid.ordered within edge)
  have ⟨aStart, aFinish, bStart, bFinish⟩ := ex.clipped_endpoints within
  have ⟨cStart, _, _, dFinish⟩ := other.clipped_endpoints within
  rw [clipPath ex, clipPath other] at distinct firstJoins secondJoins
  rw [clipPath other] at right
  have no := nonalternating_of_right_excursions aStart aFinish bStart bFinish inside cStart dFinish right
    distinct firstJoins secondJoins
  simpa only [clip, Run.clipped_height] using no

/-- Two disjoint right excursions in a checked drawing have
nonalternating crossing heights. -/
theorem nonalternating (ex other : RightExcursion runs line) (valid : check runs = true)
    (disjoint : ∀ r ∈ ex.path, r ∉ other.path) :
    ¬ Alternates ex.enter.height ex.leave.height other.enter.height other.leave.height := by
  exact ex.nonalternating_of_conditions other (RunConnections.of_check valid) (RunConditions.of_check valid) disjoint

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

/-- A paired height appears as one endpoint of its pair. -/
theorem portMate_pair_or_fixed {pairs : List (Nat × Nat)}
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
theorem RightExcursion.cap_port_pairs_of_conditions {runs : List Run} {line top : Nat}
    (path : RunConnections runs) (valid : RunConditions runs) (bounded : ∀ r ∈ runs, r.height ≤ top)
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
    apply List.inj_on_of_nodup_map (valid.heights) rm sm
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
      (bounded _ (f.path_subset (leave f))) (e.nonalternating_of_conditions f path valid separate)


/-- The cap heights supplied by disjoint excursions in a checked
drawing form disjoint and nonalternating pairs. -/
theorem RightExcursion.cap_port_pairs {runs : List Run} {line top : Nat}
    (valid : check runs = true) (bounded : ∀ r ∈ runs, r.height ≤ top)
    (excursions : List (RightExcursion runs line))
    (disjoint : excursions.Pairwise (fun e f => ∀ r ∈ e.path, r ∉ f.path)) :
    let level (h : Nat) := top + 1 + (top - h)
    let pairs := excursions.map (fun e => (level e.enter.height, level e.leave.height))
    (pairs.flatMap (fun (a,b) => [a,b])).Nodup ∧ pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) := by
  exact RightExcursion.cap_port_pairs_of_conditions (RunConnections.of_check valid)
    (RunConditions.of_check valid) bounded excursions disjoint
end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- Two cap ends share a far coordinate exactly when their heights
are equal or matched. -/
theorem min_mate_eq_iff {mate : Nat → Nat} (involutive : Function.Involutive mate) (a b : Nat) :
    min a (mate a) = min b (mate b) ↔ a = b ∨ mate a = b := by
  constructor
  · intro eq
    rcases le_total a (mate a) with aLow | aHigh <;> rcases le_total b (mate b) with bLow | bHigh
    · exact Or.inl ((min_eq_left aLow).symm.trans (eq.trans (min_eq_left bLow)))
    · have same := (min_eq_left aLow).symm.trans (eq.trans (min_eq_right bHigh))
      exact Or.inr ((congrArg mate same).trans (involutive b))
    · exact Or.inr ((min_eq_right aHigh).symm.trans (eq.trans (min_eq_left bLow)))
    · have same := (min_eq_right aHigh).symm.trans (eq.trans (min_eq_right bHigh))
      exact Or.inl ((involutive a).symm.trans ((congrArg mate same).trans (involutive b)))
  · rintro (rfl | rfl)
    · rfl
    · rw [involutive a, min_comm]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram.RightExcursion

variable {runs : List Run} {line : Nat}

private theorem index_enter (e : RightExcursion runs line) (nodup : runs.Nodup) :
    runs.idxOf e.enter = e.pre.length := by
  have apart := (List.nodup_append.mp (e.parts ▸ nodup)).2.2
  have outside : e.enter ∉ e.pre := by
    intro mem
    exact apart e.enter mem e.enter List.mem_cons_self rfl
  exact (congrArg (List.idxOf e.enter) e.parts).trans (by simp [List.idxOf_append_of_notMem outside])

private theorem index_leave (e : RightExcursion runs line) (nodup : runs.Nodup) :
    runs.idxOf e.leave = e.pre.length + e.middle.length + 1 := by
  have read : runs = (e.pre ++ e.enter :: e.middle) ++ e.leave :: e.post := by
    exact e.parts.trans (by simp only [List.append_assoc, List.cons_append])
  have apart := (List.nodup_append.mp (read ▸ nodup)).2.2
  have outside : e.leave ∉ e.pre ++ e.enter :: e.middle := by
    intro mem
    exact apart e.leave mem e.leave List.mem_cons_self rfl
  refine (congrArg (List.idxOf e.leave) read).trans ?_
  rw [List.idxOf_append_of_notMem outside]
  simp
  omega

private theorem index_middle (e : RightExcursion runs line) (nodup : runs.Nodup) {r : Run} (mem : r ∈ e.middle) :
    e.pre.length < runs.idxOf r ∧ runs.idxOf r < e.pre.length + e.middle.length + 1 := by
  have read : runs = (e.pre ++ [e.enter]) ++ (e.middle ++ e.leave :: e.post) := by
    exact e.parts.trans (by simp only [List.append_assoc, List.singleton_append])
  have apart := (List.nodup_append.mp (read ▸ nodup)).2.2
  have outside : r ∉ e.pre ++ [e.enter] := by
    intro prior
    exact apart r prior r (List.mem_append_left _ mem) rfl
  have idx := List.idxOf_lt_length_of_mem mem
  rw [congrArg (List.idxOf r) read, List.idxOf_append_of_notMem outside, List.idxOf_append_of_mem mem]
  simp only [List.length_append, List.length_singleton]
  omega

private theorem index_in_path (e : RightExcursion runs line) (nodup : runs.Nodup) {r : Run} (mem : r ∈ e.path) :
    runs.idxOf e.enter ≤ runs.idxOf r ∧ runs.idxOf r ≤ runs.idxOf e.leave := by
  simp only [path, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | middle | rfl
  · rw [e.index_enter nodup, e.index_leave nodup]
    omega
  · have sides := e.index_middle nodup middle
    rw [e.index_enter nodup, e.index_leave nodup]
    omega
  · rw [e.index_enter nodup, e.index_leave nodup]
    omega

private theorem mem_middle_of_index (e : RightExcursion runs line) (nodup : runs.Nodup) {r : Run}
    (mem : r ∈ runs) (begin : runs.idxOf e.enter < runs.idxOf r) (ends : runs.idxOf r < runs.idxOf e.leave) :
    r ∈ e.middle := by
  have caseSplit := mem
  rw [e.parts] at caseSplit
  simp only [List.mem_append, List.mem_cons] at caseSplit
  rcases caseSplit with prior | rfl | central | rfl | later
  · have idx := List.idxOf_lt_length_of_mem prior
    have same : runs.idxOf r = e.pre.idxOf r := by
      exact (congrArg (List.idxOf r) e.parts).trans (List.idxOf_append_of_mem prior)
    rw [same, e.index_enter nodup] at begin
    omega
  · exact (Nat.lt_irrefl _ begin).elim
  · exact central
  · exact (Nat.lt_irrefl _ ends).elim
  · have read : runs = (e.pre ++ e.enter :: (e.middle ++ [e.leave])) ++ e.post := by
      exact e.parts.trans (by simp only [List.append_assoc, List.cons_append, List.nil_append])
    have apart := (List.nodup_append.mp (read ▸ nodup)).2.2
    have outside : r ∉ e.pre ++ e.enter :: (e.middle ++ [e.leave]) :=
      fun earlier => apart r earlier r later rfl
    rw [e.index_leave nodup, congrArg (List.idxOf r) read, List.idxOf_append_of_notMem outside] at ends
    simp only [List.length_append, List.length_cons] at ends
    omega

private theorem left_enter (e : RightExcursion runs line) : e.enter.left < line :=
  (min_le_left _ _).trans_lt e.entering.1

private theorem index_injective {r s : Run} (rm : r ∈ runs) (sm : s ∈ runs)
    (same : runs.idxOf r = runs.idxOf s) : r = s := by
  have eqR := List.getElem?_idxOf rm
  have eqS := List.getElem?_idxOf sm
  rw [same] at eqR
  exact Option.some.inj (eqR.symm.trans eqS)

private theorem no_intersection_of_enter_before (e f : RightExcursion runs line) (nodup : runs.Nodup)
    (earlier : runs.idxOf e.enter < runs.idxOf f.enter) (r : Run) (rm : r ∈ e.path) (sm : r ∈ f.path) :
    False := by
  have endBound := (e.index_in_path nodup rm).2
  have startBound := (f.index_in_path nodup sm).1
  have beforeFinish := startBound.trans endBound
  rcases lt_or_eq_of_le beforeFinish with before | same
  · have inside := e.mem_middle_of_index nodup (f.path_subset (by simp [path])) earlier before
    exact (lt_asymm (e.inside f.enter inside) f.left_enter)
  · have eq := index_injective (f.path_subset (by simp [path])) (e.path_subset (by simp [path])) same
    have enterLeft := f.entering.1
    rw [eq] at enterLeft
    exact lt_asymm enterLeft e.leaving.2

/-- Right excursions that enter at different runs are disjoint.
Their consecutive crossing intervals cannot overlap in traversal. -/
theorem disjoint_of_enter_ne (e f : RightExcursion runs line) (nodup : runs.Nodup) (distinct : e.enter ≠ f.enter) :
    ∀ r ∈ e.path, r ∉ f.path := by
  intro r rm fm
  have different : runs.idxOf e.enter ≠ runs.idxOf f.enter := fun same =>
    distinct (index_injective (e.path_subset (by simp [path])) (f.path_subset (by simp [path])) same)
  rcases lt_or_gt_of_ne different with before | after
  · exact e.no_intersection_of_enter_before f nodup before r rm fm
  · exact f.no_intersection_of_enter_before e nodup after r fm rm

end MapFolding.RayDiagram.RightExcursion

namespace MapFolding.RayDiagram

private theorem first_of_filtered {α : Type} (p : α → Bool) {xs filtered : List α} {a : α}
    (read : xs.filter p = a :: filtered) :
    ∃ pre post, xs = pre ++ a :: post ∧ (∀ r ∈ pre, p r = false) ∧ p a = true := by
  induction xs with
  | nil => simp at read
  | cons h tail ih =>
    cases keep : p h
    · obtain ⟨pre, post, eq, none, kept⟩ := ih (by simpa [keep] using read)
      refine ⟨h :: pre, post, by rw [eq]; rfl, ?_, kept⟩
      intro r mem
      rcases List.mem_cons.mp mem with rfl | before
      · exact keep
      · exact none r before
    · simp only [List.filter_cons, keep, ite_true, List.cons.injEq] at read
      obtain ⟨rfl, _⟩ := read
      exact ⟨[], tail, rfl, by simp, keep⟩

/-- Consecutive retained elements in a filtered list bound a contiguous
interval of discarded elements in the original list. -/
private theorem factor_of_filtered_adjacent {α : Type} (p : α → Bool) {xs : List α} {a b : α}
    (edge : (a,b) ∈ (xs.filter p).zip (xs.filter p).tail) :
    ∃ pre between post, xs = pre ++ a :: (between ++ b :: post) ∧
      p a = true ∧ p b = true ∧ ∀ r ∈ between, p r = false := by
  induction xs with
  | nil => simp at edge
  | cons h tail ih =>
    have lift (adj : (a,b) ∈ (tail.filter p).zip (tail.filter p).tail) :
        ∃ pre between post, h :: tail = pre ++ a :: (between ++ b :: post) ∧
          p a = true ∧ p b = true ∧ ∀ r ∈ between, p r = false := by
      obtain ⟨pre, between, post, eq, aKept, bKept, discarded⟩ := ih adj
      exact ⟨h :: pre, between, post, by rw [eq]; rfl, aKept, bKept, discarded⟩
    cases keep : p h
    · exact lift (by simpa [keep] using edge)
    · simp only [List.filter_cons, keep, ite_true] at edge
      cases read : tail.filter p with
      | nil => simp [read] at edge
      | cons c more =>
        rw [read] at edge
        change (a,b) ∈ (h,c) :: (c :: more).zip more at edge
        rcases List.mem_cons.mp edge with first | rest
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
          obtain ⟨between, post, rfl, discarded, kept⟩ := first_of_filtered p read
          exact ⟨[], between, post, rfl, keep, kept, discarded⟩
        · exact lift (by rwa [read])

private theorem adjacent_original {α : Type} (pre post : List α) (a b : α) :
    (a,b) ∈ (pre ++ a :: b :: post).zip (pre ++ a :: b :: post).tail := by
  rw [zip_tail_at_crossing]
  exact List.mem_append_right _ (by simp)

private theorem adjacent_leading {α : Type} (pre between post : List α) (a b : α) (r : α) :
    (a,r) ∈ (pre ++ a :: (r :: between ++ b :: post)).zip (pre ++ a :: (r :: between ++ b :: post)).tail := by
  simpa only [List.cons_append] using adjacent_original pre (between ++ b :: post) a r

private theorem last_adjacent {α : Type} (pre between post : List α) (a b : α)
    (nonempty : between ≠ []) :
    (between.getLast nonempty, b) ∈
      (pre ++ a :: (between ++ b :: post)).zip (pre ++ a :: (between ++ b :: post)).tail := by
  let last := between.getLast nonempty
  have read : between = between.dropLast ++ [last] := (List.dropLast_append_getLast nonempty).symm
  have full : pre ++ a :: (between ++ b :: post) = (pre ++ a :: between.dropLast) ++ last :: b :: post := by
    conv_lhs => rw [read]
    simp [List.append_assoc]
  rw [full]
  exact adjacent_original _ _ _ _

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem meets_of_connections {full : List Run} (path : RunConnections full) {a b : Run}
    (edge : (a,b) ∈ full.zip full.tail) : a.finish = b.start := by
  have joined := path.connectors _ _ edge
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
  exact joined.1.1

private theorem removed_left_side {full : List Run} {line : Nat} (ordered : full.all Run.wellOrdered = true)
    (noEndpoint : ∀ r ∈ full, r.left ≠ line) {r : Run} (mem : r ∈ full)
    (removed : (decide (max 0 r.left < min line r.right)) = false) :
    line < r.left := by
  have width := r.start_ne_finish (List.all_eq_true.mp ordered r mem)
  have no := noEndpoint r mem
  have missing : ¬ max 0 r.left < min line r.right := of_decide_eq_false removed
  unfold Run.left Run.right at *
  omega

private theorem source_adjacent_left {pre between post : List Run} {a b : Run} {line : Nat}
    (path : RunConnections (pre ++ a :: (between ++ b :: post)))
    (leftA : a.left < line) (leftB : b.left < line)
    (far : ∀ r ∈ between, line < r.left) (fresh : a.finish ≠ line) :
    let full := pre ++ a :: (between ++ b :: post)
    ((a,b) ∈ full.zip full.tail ∧ a.finish < line) ∨
    ∃ e : RightExcursion full line, e.enter = a ∧ e.leave = b := by
  let full := pre ++ a :: (between ++ b :: post)
  change ((a,b) ∈ full.zip full.tail ∧ a.finish < line) ∨ _
  suffices
      ((a,b) ∈ full.zip full.tail ∧ a.finish < line) ∨
      (line < a.finish ∧ line < b.start) by
    rcases this with internal | right
    · exact Or.inl internal
    · refine Or.inr ⟨⟨pre,a,between,b,post,rfl,?_,?_,far⟩,rfl,rfl⟩
      · unfold Run.left at leftA
        omega
      · unfold Run.left at leftB
        omega
  cases shape : between with
  | nil =>
    have pair : (a,b) ∈ full.zip full.tail := by simpa [full, shape] using adjacent_original pre post a b
    have meeting := meets_of_connections path pair
    rcases lt_or_gt_of_ne fresh with before | after
    · exact Or.inl ⟨pair, before⟩
    · exact Or.inr ⟨after, meeting ▸ after⟩
  | cons r tail =>
    have entering : (a,r) ∈ full.zip full.tail := by simpa [full, shape] using adjacent_leading pre tail post a b r
    have nonempty : between ≠ [] := by simp [shape]
    let last := between.getLast nonempty
    have leaving : (last,b) ∈ full.zip full.tail := last_adjacent pre between post a b nonempty
    have rightFirst := (far r (shape.symm ▸ List.mem_cons_self)).trans_le (min_le_left _ _)
    have rightLast := (far last (List.getLast_mem nonempty)).trans_le (min_le_right _ _)
    exact Or.inr ⟨(meets_of_connections path entering).symm ▸ rightFirst, (meets_of_connections path leaving) ▸ rightLast⟩

/-- Consecutive runs in a left slice either retain their old connector,
or end at two ports of a right excursion of the original drawing. -/
theorem adjacent_left_slice_of_conditions {runs : List Run} {line : Nat} (path : RunConnections runs) (ordered : runs.all Run.wellOrdered = true)
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    {r s : Run} (edge : (r,s) ∈ (slice runs 0 line).zip (slice runs 0 line).tail) :
    (r.finish < line ∧ s.start < line ∧ joins (slice runs 0 line) r s = true) ∨
      (r.finish = line ∧ s.start = line ∧
        ∃ e : RightExcursion runs line, e.enter.height = r.height ∧ e.leave.height = s.height) := by
  let keep (t : Run) : Bool := max 0 t.left < min line t.right
  let clip (t : Run) := t.clipped 0 line
  change (r,s) ∈ ((runs.filter keep).map clip).zip ((runs.filter keep).map clip).tail at edge
  rw [← List.map_tail, List.zip_map] at edge
  obtain ⟨⟨a,b⟩, source, eq⟩ := List.mem_map.mp edge
  change (clip a, clip b) = (r,s) at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨pre, between, post, pieces, aKept, bKept, discarded⟩ := factor_of_filtered_adjacent keep source
  have aWidth : max 0 a.left < min line a.right := of_decide_eq_true aKept
  have bWidth : max 0 b.left < min line b.right := of_decide_eq_true bKept
  have aLeft : a.left < line := (le_max_right _ _).trans_lt (aWidth.trans_le (min_le_left _ _))
  have bLeft : b.left < line := (le_max_right _ _).trans_lt (bWidth.trans_le (min_le_left _ _))
  have absentA : a.finish ≠ line := by
    intro atLine
    apply fresh
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,by rw [pieces]; simp,atLine⟩)
  have otherSide (t : Run) (tm : t ∈ between) : line < t.left :=
    removed_left_side ordered noLeft (by rw [pieces]; simp [tm]) (discarded t tm)
  have facts := source_adjacent_left (pre := pre) (post := post)
    (pieces ▸ path) aLeft bLeft otherSide absentA
  rcases facts with ⟨pair, inside⟩ | ⟨e, en, le⟩
  · have connected : (a,b) ∈ runs.zip runs.tail := pieces.symm ▸ pair
    have joined := joins_slice_of_join (path.connectors _ _ connected) (Nat.zero_le a.finish) inside.le aWidth bWidth
    have aBefore : (clip a).finish < line := by
      unfold clip Run.clipped
      cases go : a.forward
      · have left : a.left = a.finish := by
          exact min_eq_right (Nat.le_of_not_gt (of_decide_eq_false go))
        simp [left, inside]
      · have right : a.right = a.finish := max_eq_right (of_decide_eq_true go).le
        simp [right, inside, Nat.min_eq_right inside.le]
    have touch : (clip a).finish = (clip b).start := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp joined).1).1 |> beq_iff_eq.mp
    exact Or.inl ⟨aBefore, touch ▸ aBefore, joined⟩
  · have aPort : a.start < line ∧ line < a.finish := en ▸ e.entering
    have bPort : b.finish < line ∧ line < b.start := le ▸ e.leaving
    have aForward : a.forward = true := decide_eq_true (aPort.1.trans aPort.2)
    have bForward : b.forward = false := decide_eq_false (bPort.1.trans bPort.2).not_gt
    have aBound : (clip a).finish = line := by
      simp [clip, Run.clipped, aForward, Run.right, min_eq_left (aPort.2.trans_le (le_max_right _ _)).le]
    have bBound : (clip b).start = line := by
      simp [clip, Run.clipped, bForward, Run.right, min_eq_left (bPort.2.trans_le (le_max_left _ _)).le]
    refine Or.inr ⟨aBound,bBound,?_⟩
    let e' : RightExcursion runs line := pieces.symm ▸ e
    have sameEn : e'.enter = e.enter := by
      change (pieces.symm ▸ e : RightExcursion runs line).enter = _
      cases pieces
      rfl
    have sameLe : e'.leave = e.leave := by
      change (pieces.symm ▸ e : RightExcursion runs line).leave = _
      cases pieces
      rfl
    exact ⟨e', (congrArg Run.height (sameEn.trans en)).trans (Run.clipped_height _ _ _).symm,
      (congrArg Run.height (sameLe.trans le)).trans (Run.clipped_height _ _ _).symm⟩

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- Consecutive runs in a left slice either retain their old connector,
or end at two ports of a right excursion of the original drawing. -/
theorem adjacent_left_slice {runs : List Run} {line : Nat} (checked : check runs = true)
    (fresh : line ∉ stationAbscissas runs) (noLeft : ∀ r ∈ runs, r.left ≠ line)
    {r s : Run} (edge : (r,s) ∈ (slice runs 0 line).zip (slice runs 0 line).tail) :
    (r.finish < line ∧ s.start < line ∧ joins (slice runs 0 line) r s = true) ∨
      (r.finish = line ∧ s.start = line ∧
        ∃ e : RightExcursion runs line, e.enter.height = r.height ∧ e.leave.height = s.height) := by
  exact adjacent_left_slice_of_conditions (RunConnections.of_check checked) (ordered_of_check checked)
    fresh noLeft edge

private theorem zip_tail_fst_sublist {α : Type} (xs : List α) :
    ((xs.zip xs.tail).map Prod.fst).Sublist xs := by
  induction xs with
  | nil => simp
  | cons r tail ih =>
    cases tail with
    | nil => simp
    | cons s rest => exact ih.cons_cons r

/-- The pairs of consecutive boundary ports in a left slice. -/
def leftSlicePortEdges (runs : List Run) (line : Nat) : List (Run × Run) :=
  let core := slice runs 0 line
  (core.zip core.tail).filter fun (a,b) => a.finish = line && b.start = line

/-- The cap pairing is read directly from the adjacency list of the
left slice. Opposite-side excursions give its nonalternating pairs. -/
theorem leftSlice_port_pairs_of_conditions {runs : List Run} {line top : Nat}
    (path : RunConnections runs) (original : RunConditions runs) (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (valid : RunConditions (slice runs 0 line))
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    let level (h : Nat) := top + 1 + (top - h)
    let pairs := (leftSlicePortEdges runs line).map (fun (a,b) => (level a.height, level b.height))
    (pairs.flatMap (fun (a,b) => [a,b])).Nodup ∧ pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) := by
  classical
  let core := slice runs 0 line
  let edges := leftSlicePortEdges runs line
  let level (h : Nat) := top + 1 + (top - h)
  let levelPair (p : Run × Run) := (level p.1.height, level p.2.height)
  have existence (p : {p // p ∈ edges}) :
      ∃ e : RightExcursion runs line, e.enter.height = p.val.1.height ∧ e.leave.height = p.val.2.height := by
    have mem := List.mem_filter.mp p.property
    obtain ⟨hitA, _⟩ := Bool.and_eq_true_iff.mp mem.2
    have cut : p.val.1.finish = line := of_decide_eq_true hitA
    rcases adjacent_left_slice_of_conditions path original.ordered fresh noLeft mem.1 with ⟨before, _, _⟩ | ⟨_, _, ex⟩
    · exact (before.ne cut).elim
    · exact ex
  choose excursion labels using existence
  let all := edges.attach.map excursion
  have distinctStarts : (edges.map Prod.fst).Nodup :=
    (List.filter_sublist.map _).nodup ((zip_tail_fst_sublist core).nodup valid.heights.of_map)
  have projectionNodup : (edges.attach.map fun e => e.val.1).Nodup := by
    rw [List.attach_map_val]
    exact distinctStarts
  have different : edges.attach.Pairwise (fun p q => p.val.1 ≠ q.val.1) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp projectionNodup)
  have disjoint : all.Pairwise (fun e f => ∀ r ∈ e.path, r ∉ f.path) := by
    apply List.pairwise_map.mpr
    refine different.imp (fun {p q} distinct => ?_)
    apply RightExcursion.disjoint_of_enter_ne _ _ (original.heights).of_map
    intro same
    apply distinct
    have pm := (List.of_mem_zip (List.mem_filter.mp p.property).1).1
    have qm := (List.of_mem_zip (List.mem_filter.mp q.property).1).1
    exact List.inj_on_of_nodup_map valid.heights pm qm
      ((labels p).1.symm.trans ((congrArg Run.height same).trans (labels q).1))
  have samePairs : (all.map fun e => (level e.enter.height, level e.leave.height)) = edges.map levelPair := by
    rw [← List.attach_map_val (l := edges) (f := levelPair)]
    simp only [all, List.map_map]
    apply List.map_congr_left
    intro p _
    exact Prod.ext (congrArg level (labels p).1) (congrArg level (labels p).2)
  have out := RightExcursion.cap_port_pairs_of_conditions path original bounded all disjoint
  change (((all.map fun e => (level e.enter.height, level e.leave.height)).flatMap (fun (a,b) => [a,b])).Nodup) ∧
    (all.map fun e => (level e.enter.height, level e.leave.height)).Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) at out
  rw [samePairs] at out
  exact out

/-- The cap pairing is read directly from the adjacency list of the
left slice. Opposite-side excursions give its nonalternating pairs. -/
theorem leftSlice_port_pairs {runs : List Run} {line top : Nat}
    (checked : check runs = true) (fresh : line ∉ stationAbscissas runs)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) (valid : RunConditions (slice runs 0 line))
    (bounded : ∀ r ∈ runs, r.height ≤ top) :
    let level (h : Nat) := top + 1 + (top - h)
    let pairs := (leftSlicePortEdges runs line).map (fun (a,b) => (level a.height, level b.height))
    (pairs.flatMap (fun (a,b) => [a,b])).Nodup ∧ pairs.Pairwise (fun (a,b) (c,d) => ¬ Alternates a b c d) := by
  exact leftSlice_port_pairs_of_conditions (RunConnections.of_check checked) (RunConditions.of_check checked)
    fresh noLeft valid bounded

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

/-- Clipping a run to a left window takes the minimum of each
traversal endpoint and the right boundary of the window. -/
theorem clipped_left_endpoints {r : Run} {line : Nat}
    (positive : max 0 r.left < min line r.right) :
    (r.clipped 0 line).start = min line r.start ∧ (r.clipped 0 line).finish = min line r.finish := by
  have lo : r.left < line := (le_max_right _ _).trans_lt (positive.trans_le (min_le_left _ _))
  cases go : r.forward
  · have dir : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false go)
    have small : r.finish ≤ line := by simpa [Run.left, min_eq_right dir] using lo.le
    simp [Run.clipped, go, Run.left, Run.right, min_eq_right dir, max_eq_left dir, min_eq_right small]
  · have dir : r.start ≤ r.finish := (of_decide_eq_true go).le
    have small : r.start ≤ line := by simpa [Run.left, min_eq_left dir] using lo.le
    simp [Run.clipped, go, Run.left, Run.right, min_eq_left dir, max_eq_right dir, min_eq_right small]

/-- The first left-slice run starts either at the original starting
station or at a cut port, where the original traversal enters from the right. -/
theorem head_leftSlice_of_conditions {runs : List Run} {line : Nat} (path : RunConnections runs) (ordered : runs.all Run.wellOrdered = true)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) {r : Run} (head : (slice runs 0 line).head? = some r) :
    (∃ a, runs.head? = some a ∧ a.start < line ∧ r = a.clipped 0 line) ∨ r.start = line := by
  let keep (s : Run) : Bool := max 0 s.left < min line s.right
  let clip (s : Run) := s.clipped 0 line
  have head : ((runs.filter keep).map clip).head? = some r := head
  cases read : runs.filter keep with
  | nil => simp [read] at head
  | cons a tail =>
    have clipEq : clip a = r := by simpa [read] using head
    have clipWidth : max 0 a.left < min line a.right := by
      have retained : a ∈ runs.filter keep := by simp [read]
      exact of_decide_eq_true (List.mem_filter.mp retained).2
    have start : r.start = min line a.start := clipEq ▸ (clipped_left_endpoints clipWidth).1
    by_cases outside : line ≤ a.start
    · exact Or.inr (start.trans (min_eq_left outside))
    have before : a.start < line := Nat.lt_of_not_ge outside
    obtain ⟨pre,post,parts,discarded,_⟩ := first_of_filtered keep read
    cases pre with
    | nil => exact Or.inl ⟨a, by simp [parts], before, clipEq.symm⟩
    | cons b bs =>
      let prior := b :: bs
      have nonempty : prior ≠ [] := by simp [prior]
      let last := prior.getLast nonempty
      have final : prior = prior.dropLast ++ [last] := (List.dropLast_append_getLast nonempty).symm
      have source : runs = prior.dropLast ++ last :: a :: post := by
        have piece : runs = prior ++ a :: post := parts
        rw [piece]
        conv_lhs => rw [final]
        simp [List.append_assoc]
      have lastMem : last ∈ prior := List.getLast_mem nonempty
      have retained : last ∈ runs := by rw [parts]; exact List.mem_append_left _ lastMem
      have right := removed_left_side ordered noLeft retained (discarded last lastMem)
      have joins : last.finish = a.start := meets_of_connections path (source.symm ▸ adjacent_original _ _ _ _)
      exact (lt_asymm ((right.trans_le (min_le_right _ _)).trans_eq joins) before).elim

/-- The first left-slice run starts either at the original starting
station or at a cut port, where the original traversal enters from the right. -/
theorem head_leftSlice {runs : List Run} {line : Nat} (checked : check runs = true)
    (noLeft : ∀ r ∈ runs, r.left ≠ line) {r : Run} (head : (slice runs 0 line).head? = some r) :
    (∃ a, runs.head? = some a ∧ a.start < line ∧ r = a.clipped 0 line) ∨ r.start = line := by
  exact head_leftSlice_of_conditions (RunConnections.of_check checked) (ordered_of_check checked) noLeft head

end MapFolding.RayDiagram
