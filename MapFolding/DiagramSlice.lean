import MapFolding.SegmentGlue

/-! Restrict the ray and segment conditions to a horizontal window.
Boundary markers become endpoints of the clipped runs. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- The clipping boundary does not pass strictly through a segment. -/
def IsSeparator (runs : List Run) (x : Nat) : Prop :=
  ∀ r ∈ runs, ∀ a b, (a, b) ∈ r.segments → ¬ (a < x ∧ x < b)

/-- Clip the endpoints and retain only markers in the interior of the window.
This run is used only when its intersection with the window has positive length. -/
def Run.clipped (r : Run) (lo hi : Nat) : Run :=
  let a := max lo r.left
  let b := min hi r.right
  if r.forward then
    ⟨a, b, r.height, r.marks.filter (fun m => lo < m.1 && m.1 < hi)⟩
  else
    ⟨b, a, r.height, r.marks.filter (fun m => lo < m.1 && m.1 < hi)⟩

@[simp] theorem Run.clipped_height (r : Run) (lo hi : Nat) : (r.clipped lo hi).height = r.height := by
  unfold Run.clipped
  split <;> rfl

@[simp] theorem Run.clipped_marks (r : Run) (lo hi : Nat) :
    (r.clipped lo hi).marks = r.marks.filter (fun m => lo < m.1 && m.1 < hi) := by
  unfold Run.clipped
  split <;> rfl

theorem Run.clipped_bounds {r : Run} {lo hi : Nat} (positive : max lo r.left < min hi r.right) :
    (r.clipped lo hi).left = max lo r.left ∧ (r.clipped lo hi).right = min hi r.right ∧
      (r.clipped lo hi).forward = r.forward := by
  unfold Run.clipped
  have le := Nat.le_of_lt positive
  cases forward : r.forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.min_eq_right le, Nat.max_eq_left le, by simp [Run.forward, Nat.not_lt_of_ge le]⟩
  · simp only [↓reduceIte]
    exact ⟨Nat.min_eq_left le, Nat.max_eq_right le, by simp [Run.forward, positive]⟩

theorem Run.clipped_ordered {r : Run} {lo hi : Nat} (ordered : r.wellOrdered = true)
    (positive : max lo r.left < min hi r.right) : (r.clipped lo hi).wellOrdered = true := by
  let s := r.clipped lo hi
  obtain ⟨left, right, direction⟩ := Run.clipped_bounds positive
  have middle : s.marksLeftToRight.Pairwise (fun a b => a.1 < b.1) := by
    have filtered := (r.marks_increasing ordered).sublist (List.filter_sublist
      (p := fun m : Mark => lo < m.1 && m.1 < hi))
    cases h : r.forward <;>
      simpa [s, Run.marksLeftToRight, direction, h, List.filter_reverse] using filtered
  have inside (m : Mark) (mem : m ∈ s.marks) : s.left < m.1 ∧ m.1 < s.right := by
    have kept : m ∈ r.marks ∧ lo < m.1 ∧ m.1 < hi := by simpa [s] using mem
    have inner := r.mark_inside ordered kept.1
    change (r.clipped lo hi).left < m.1 ∧ m.1 < (r.clipped lo hi).right
    rw [left, right]
    omega
  have midInside (p : Nat) (mem : p ∈ s.marksLeftToRight.map Prod.fst) : s.left < p ∧ p < s.right := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    exact inside m (by cases h : s.forward <;> simpa [Run.marksLeftToRight, h] using hm)
  have sorted : s.pointsLeftToRight.Pairwise (· < ·) := by
    rw [s.pointsLeftToRight_eq, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_map.mpr middle, by simp, ?_⟩
    · intro p mem
      rcases List.mem_append.mp mem with mark | finish
      · exact (midInside p mark).1
      · simpa [s, List.mem_singleton.mp finish, left, right] using positive
    · intro p mem q finish
      simpa [List.mem_singleton.mp finish] using (midInside p mem).2
  apply List.all_eq_true.mpr
  intro p member
  obtain ⟨a, b⟩ := p
  cases h : s.forward
  · have reverse : s.points.Pairwise (fun a b => b < a) := List.pairwise_reverse.mp
      (by simpa [Run.pointsLeftToRight, h] using sorted)
    simpa only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using rel_of_adjacent reverse member
  · have forward : s.points.Pairwise (· < ·) := by simpa [Run.pointsLeftToRight, h] using sorted
    simpa only [h, ↓reduceIte, decide_eq_true_eq] using rel_of_adjacent forward member

/-- Positive-length pieces of the original runs within the window. Their list
order is inherited from the original centerline traversal. -/
def slice (runs : List Run) (lo hi : Nat) : List Run :=
  (runs.filter fun r => max lo r.left < min hi r.right).map fun r => r.clipped lo hi

/-- The conditions on horizontal runs shared by a diagram and its slices.
Clipping can break the centerline into multiple paths. -/
structure RunConditions (runs : List Run) : Prop where
  ordered : runs.all Run.wellOrdered = true
  heights : (runs.map Run.height).Nodup
  matched : matchingRays runs = true
  balanced : balancedSegments runs = true

theorem RunConditions.of_check {runs : List Run} (valid : check runs = true) : RunConditions runs :=
  ⟨ordered_of_check valid, heights_nodup_of_check valid,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2, (Bool.and_eq_true_iff.mp valid).2⟩

theorem mem_slice {runs : List Run} {lo hi : Nat} {s : Run} :
    s ∈ slice runs lo hi ↔ ∃ r ∈ runs, max lo r.left < min hi r.right ∧ r.clipped lo hi = s := by
  simp [slice, and_assoc]

private theorem all_ordered_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true) (lo hi : Nat) :
    (slice runs lo hi).all Run.wellOrdered = true := by
  apply List.all_eq_true.mpr
  intro s mem
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  exact Run.clipped_ordered (List.all_eq_true.mp ordered r old) positive

private theorem heights_nodup_slice {runs : List Run} (heights : (runs.map Run.height).Nodup) (lo hi : Nat) :
    ((slice runs lo hi).map Run.height).Nodup := by
  simp only [slice, List.map_map, Function.comp_def, Run.clipped_height]
  exact heights.sublist (List.filter_sublist.map _)

/-- Inside the window, clipping preserves which lower runs cover each
unit interval, including units that start at the left boundary. -/
theorem constrained_slice {runs : List Run} {r : Run} {lo hi a b : Nat}
    (left : lo ≤ a) (right : b ≤ hi) :
    constrained (slice runs lo hi) (r.clipped lo hi) a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor
  · intro covered x ax xb
    obtain ⟨s, mem, below, sx, xs⟩ := covered x ax xb
    obtain ⟨t, old, positive, rfl⟩ := mem_slice.mp mem
    obtain ⟨l, h, _⟩ := Run.clipped_bounds positive
    rw [l] at sx
    rw [h] at xs
    exact ⟨t, old, by simpa only [Run.clipped_height] using below, by omega, by omega⟩
  · intro covered x ax xb
    obtain ⟨t, old, below, tx, xt⟩ := covered x ax xb
    have positive : max lo t.left < min hi t.right := by omega
    obtain ⟨l, h, _⟩ := Run.clipped_bounds positive
    refine ⟨t.clipped lo hi, mem_slice.mpr ⟨t, old, positive, rfl⟩, ?_, ?_, ?_⟩
    · simpa only [Run.clipped_height] using below
    · rw [l]
      omega
    · rw [h]
      omega

private theorem Run.clipped_covers {r : Run} {lo hi x : Nat} (positive : max lo r.left < min hi r.right)
    (l : lo ≤ x) (h : x ≤ hi) : (r.clipped lo hi).covers x = r.covers x := by
  obtain ⟨left, right, _⟩ := Run.clipped_bounds positive
  apply Bool.eq_iff_iff.mpr
  simp only [Run.covers, left, right, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Every retained ray still meets a matching ray on each run below it. -/
theorem matchingRays_slice {runs : List Run} (matched : matchingRays runs = true) (lo hi : Nat) :
    matchingRays (slice runs lo hi) = true := by
  simp only [matchingRays, List.all_eq_true]
  intro top topMem m hm bottom bottomMem
  obtain ⟨t, topOld, _, rfl⟩ := mem_slice.mp topMem
  obtain ⟨b, bottomOld, positive, rfl⟩ := mem_slice.mp bottomMem
  have kept : m ∈ t.marks ∧ lo < m.1 ∧ m.1 < hi := by simpa using hm
  rw [Run.clipped_height, Run.clipped_height, Run.clipped_covers positive
    (Nat.le_of_lt kept.2.1) (Nat.le_of_lt kept.2.2)]
  by_cases reaches : b.height < t.height ∧ b.covers m.1 = true
  · have same := match_of_matchingRays matched topOld bottomOld kept.1 reaches.1 reaches.2
    simp [reaches.1, reaches.2, same, kept.2.1, kept.2.2]
  · by_cases below : b.height < t.height
    · have uncovered : b.covers m.1 = false := Bool.eq_false_iff.mpr fun cover => reaches ⟨below, cover⟩
      simp [uncovered]
    · simp [below]

private theorem any_covers_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    {lo hi x : Nat} (l : lo < x) (h : x < hi) (p : Nat → Bool) :
    (slice runs lo hi).any (fun r => p r.height && r.covers x) =
      runs.any (fun r => p r.height && r.covers x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨s, mem, hp, cover⟩
    obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
    rw [Run.clipped_covers positive (Nat.le_of_lt l) (Nat.le_of_lt h)] at cover
    exact ⟨r, old, by simpa only [Run.clipped_height] using hp, cover⟩
  · rintro ⟨r, old, hp, cover⟩
    have nonempty := r.start_ne_finish (List.all_eq_true.mp ordered r old)
    have width : r.left < r.right := by
      unfold Run.left Run.right
      omega
    have span : r.left ≤ x ∧ x ≤ r.right := by simpa [Run.covers] using cover
    have positive : max lo r.left < min hi r.right := by omega
    refine ⟨r.clipped lo hi, mem_slice.mpr ⟨r, old, positive, rfl⟩, ?_, ?_⟩
    · simpa only [Run.clipped_height] using hp
    · rwa [Run.clipped_covers positive (Nat.le_of_lt l) (Nat.le_of_lt h)]

/-- A retained turn keeps its connector clearance when both incident
runs meet the window and the turn lies within its boundaries. -/
theorem joins_slice_of_join {runs : List Run} {a b : Run}
    (joinsOld : joins runs a b = true) {lo hi : Nat} (left : lo ≤ a.finish) (right : a.finish ≤ hi)
    (aPositive : max lo a.left < min hi a.right) (bPositive : max lo b.left < min hi b.right) :
    joins (slice runs lo hi) (a.clipped lo hi) (b.clipped lo hi) = true := by
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at joinsOld
  obtain ⟨⟨same, reverse⟩, clear⟩ := joinsOld
  have finish : (a.clipped lo hi).finish = a.finish := by
    by_cases direction : a.start < a.finish
    · have forward : a.forward = true := by simp [Run.forward, direction]
      simp [Run.clipped, forward, Run.right, Nat.max_eq_right (Nat.le_of_lt direction),
        Nat.min_eq_right right]
    · have forward : a.forward = false := by simp [Run.forward, direction]
      simp [Run.clipped, forward, Run.left, Nat.min_eq_right (Nat.le_of_not_gt direction),
        Nat.max_eq_right left]
  have start : (b.clipped lo hi).start = b.start := by
    rw [same] at left right
    by_cases direction : b.start < b.finish
    · have forward : b.forward = true := by simp [Run.forward, direction]
      simp [Run.clipped, forward, Run.left, Nat.min_eq_left (Nat.le_of_lt direction),
        Nat.max_eq_right left]
    · have forward : b.forward = false := by simp [Run.forward, direction]
      simp [Run.clipped, forward, Run.right, Nat.max_eq_left (Nat.le_of_not_gt direction),
        Nat.min_eq_right right]
  simp only [joins, Bool.and_eq_true, beq_iff_eq, finish, start, (Run.clipped_bounds aPositive).2.2,
    (Run.clipped_bounds bPositive).2.2, Run.clipped_height]
  refine ⟨⟨same, reverse⟩, List.all_eq_true.mpr ?_⟩
  intro c mem
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  rw [Run.clipped_height, Run.clipped_covers positive left right]
  exact List.all_eq_true.mp clear r old

/-- A retained turn keeps its connector clearance when both incident
runs meet the window and the turn lies within its boundaries. -/
theorem joins_slice_of_positive {runs : List Run} (valid : check runs = true) {a b : Run}
    (pair : (a, b) ∈ runs.zip runs.tail) {lo hi : Nat} (left : lo ≤ a.finish) (right : a.finish ≤ hi)
    (aPositive : max lo a.left < min hi a.right) (bPositive : max lo b.left < min hi b.right) :
    joins (slice runs lo hi) (a.clipped lo hi) (b.clipped lo hi) = true := by
  exact joins_slice_of_join (joins_of_check valid pair) left right aPositive bPositive

/-- A turn strictly inside the window retains both incident pieces and
the clearance of its vertical connector. -/
theorem joins_slice {runs : List Run} (valid : check runs = true) {a b : Run}
    (pair : (a, b) ∈ runs.zip runs.tail) {lo hi : Nat} (left : lo < a.finish) (right : a.finish < hi) :
    a.clipped lo hi ∈ slice runs lo hi ∧ b.clipped lo hi ∈ slice runs lo hi ∧
      joins (slice runs lo hi) (a.clipped lo hi) (b.clipped lo hi) = true := by
  have aMem := (List.of_mem_zip pair).1
  have bMem := List.mem_of_mem_tail (List.of_mem_zip pair).2
  have aNe := a.start_ne_finish (List.all_eq_true.mp (ordered_of_check valid) a aMem)
  have bNe := b.start_ne_finish (List.all_eq_true.mp (ordered_of_check valid) b bMem)
  have joinsOld := joins_of_check valid pair
  simp only [joins, Bool.and_eq_true, beq_iff_eq] at joinsOld
  obtain ⟨⟨same, reverse⟩, clear⟩ := joinsOld
  have aPositive : max lo a.left < min hi a.right := by
    unfold Run.left Run.right
    omega
  have bPositive : max lo b.left < min hi b.right := by
    unfold Run.left Run.right
    omega
  exact ⟨mem_slice.mpr ⟨a, aMem, aPositive, rfl⟩, mem_slice.mpr ⟨b, bMem, bPositive, rfl⟩,
    joins_slice_of_positive valid pair (Nat.le_of_lt left) (Nat.le_of_lt right) aPositive bPositive⟩

/-- A marker strictly in the window first sees the same run above it. -/
theorem visible_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    {lo hi x : Nat} (l : lo < x) (h : x < hi) (lower : Run) {upper : Run}
    (positive : max lo upper.left < min hi upper.right) :
    visible (slice runs lo hi) (lower.clipped lo hi) (upper.clipped lo hi) x =
      visible runs lower upper x := by
  simp only [visible, Run.clipped_height,
    Run.clipped_covers positive (Nat.le_of_lt l) (Nat.le_of_lt h)]
  rw [any_covers_slice ordered l h (fun y => lower.height < y && y < upper.height)]

/-- The balance of any interval inside the window is unchanged by clipping. -/
theorem visibleBalance_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    {r : Run} {lo hi a b : Nat} (left : lo ≤ a) (right : b ≤ hi)
    (positive : max lo r.left < min hi r.right) :
    visibleBalance (slice runs lo hi) (r.clipped lo hi) a b = visibleBalance runs r a b := by
  let old (t : Run) (m : Mark) := a < m.1 && m.1 < b && visible runs t r m.1
  let new (t : Run) (m : Mark) := a < m.1 && m.1 < b &&
    visible (slice runs lo hi) (t.clipped lo hi) (r.clipped lo hi) m.1
  have same (t : Run) : balanceWhere (new t) (t.clipped lo hi).marks = balanceWhere (old t) t.marks := by
    unfold balanceWhere
    rw [Run.clipped_marks, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro m _
    by_cases inside : a < m.1 ∧ m.1 < b
    · have l := Nat.lt_of_le_of_lt left inside.1
      have h := Nat.lt_of_lt_of_le inside.2 right
      simp [old, new, inside.1, inside.2, l, h, visible_slice ordered l h t positive]
    · by_cases l : a < m.1
      · have h : ¬ m.1 < b := fun h => inside ⟨l, h⟩
        simp [old, new, h]
      · simp [old, new, l]
  have zero (t : Run) (mem : t ∈ runs) (gone : ¬ max lo t.left < min hi t.right) :
      balanceWhere (old t) t.marks = 0 := by
    have none : t.marks.filter (old t) = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => by
      obtain ⟨mark, counted⟩ := List.mem_filter.mp hm
      have inner := t.mark_inside (List.all_eq_true.mp ordered t mem) mark
      simp only [old, Bool.and_eq_true, decide_eq_true_eq] at counted
      omega
    simp [balanceWhere, none, balance]
  have sum (source : List Run) (included : ∀ t ∈ source, t ∈ runs) :
      ((source.filter fun t => max lo t.left < min hi t.right).map
          fun t => balanceWhere (new t) (t.clipped lo hi).marks).sum =
        (source.map fun t => balanceWhere (old t) t.marks).sum := by
    induction source with
    | nil => rfl
    | cons t tail ih =>
      have rest := ih (fun u hu => included u (List.mem_cons_of_mem _ hu))
      by_cases kept : max lo t.left < min hi t.right
      · simp only [List.filter_cons, kept, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, same t, rest]
      · simp only [List.filter_cons, kept, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, zero t (included t List.mem_cons_self) kept, Int.zero_add, rest]
  unfold visibleBalance
  conv =>
    lhs
    unfold slice
    rw [List.map_map]
  have oldEq (t : Run) : (fun (x, _) => a < x && x < b && visible runs t r x) = old t := by
    funext m
    obtain ⟨_, _⟩ := m
    rfl
  have newEq (t : Run) : (fun (x, _) => a < x && x < b &&
      visible (slice runs lo hi) (t.clipped lo hi) (r.clipped lo hi) x) = new t := by
    funext m
    obtain ⟨_, _⟩ := m
    rfl
  simp only [Function.comp_def, oldEq]
  change ((runs.filter fun t => max lo t.left < min hi t.right).map
    fun t => balanceWhere (fun (x, _) => a < x && x < b &&
      visible (slice runs lo hi) (t.clipped lo hi) (r.clipped lo hi) x) (t.clipped lo hi).marks).sum = _
  simpa only [newEq] using sum runs (fun _ h => h)

private theorem adjacent_covering {xs : List Nat} {x a : Nat} (first : a ≤ x)
    (later : ∃ b ∈ xs, x < b) :
    ∃ l u, (l, u) ∈ (a :: xs).zip xs ∧ l ≤ x ∧ x < u := by
  induction xs generalizing a with
  | nil => simp at later
  | cons b xs ih =>
    by_cases hb : x < b
    · exact ⟨a, b, List.mem_cons_self, first, hb⟩
    · have rest : ∃ c ∈ xs, x < c := by
        obtain ⟨c, mem, lt⟩ := later
        exact ⟨c, (List.mem_cons.mp mem).resolve_left (fun eq => hb (eq ▸ lt)), lt⟩
      obtain ⟨l, u, mem, low, high⟩ := ih (Nat.le_of_not_gt hb) rest
      exact ⟨l, u, List.mem_cons_of_mem _ mem, low, high⟩

/-- Every unit in a run belongs to a segment. -/
theorem Run.segment_covering_unit {r : Run} {x : Nat} (lo : r.left ≤ x) (hi : x < r.right) :
    ∃ a b, (a, b) ∈ r.segments ∧ a ≤ x ∧ x < b := by
  change ∃ a b, (a, b) ∈ r.pointsLeftToRight.zip r.pointsLeftToRight.tail ∧ a ≤ x ∧ x < b
  rw [r.pointsLeftToRight_eq]
  exact adjacent_covering lo ⟨r.right, by simp, hi⟩

/-- The physical endpoints belong to the run's point list. -/
theorem Run.edge_points (r : Run) : r.left ∈ r.points ∧ r.right ∈ r.points := by
  rw [← Run.mem_pointsLeftToRight, ← Run.mem_pointsLeftToRight, r.pointsLeftToRight_eq]
  simp

private theorem Run.separator_point {runs : List Run} {r : Run} {x : Nat}
    (separator : IsSeparator runs x) (member : r ∈ runs) (lo : r.left ≤ x) (hi : x ≤ r.right) :
    x ∈ r.points := by
  rcases Nat.lt_or_eq_of_le hi with short | rfl
  · obtain ⟨a, b, segment, left, right⟩ := r.segment_covering_unit lo short
    have eq : a = x := by
      rcases Nat.lt_or_eq_of_le left with before | eq
      · exact (separator r member a b segment ⟨before, right⟩).elim
      · exact eq
    exact eq ▸ (Run.segment_endpoints_mem segment).1
  · exact r.edge_points.2

private theorem Run.mem_clipped_points {r : Run} {lo hi x : Nat}
    (ordered : r.wellOrdered = true) (positive : max lo r.left < min hi r.right)
    (old : x ∈ r.points) (loX : lo ≤ x) (hiX : x ≤ hi) : x ∈ (r.clipped lo hi).points := by
  let s := r.clipped lo hi
  obtain ⟨l, h, _⟩ := Run.clipped_bounds positive
  have bounds := r.point_between_edges ordered old
  have left : s.left ≤ x := by change (r.clipped lo hi).left ≤ x; rw [l]; omega
  have right : x ≤ s.right := by change x ≤ (r.clipped lo hi).right; rw [h]; omega
  rcases Nat.lt_or_eq_of_le left with left | atLeft
  · rcases Nat.lt_or_eq_of_le right with right | atRight
    · have leftBound : max lo r.left < x := l ▸ left
      have rightBound : x < min hi r.right := h ▸ right
      obtain ⟨m, mark, rfl⟩ := r.marker_of_interior_point old (by omega) (by omega)
      have kept : m ∈ s.marks := by simp [s, mark, show lo < m.1 by omega, show m.1 < hi by omega]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem kept))
    · exact atRight ▸ s.edge_points.2
  · exact atLeft ▸ s.edge_points.1

private theorem Run.original_of_clipped_interior {r : Run} {lo hi x : Nat}
    (mem : x ∈ (r.clipped lo hi).points)
    (left : (r.clipped lo hi).left < x) (right : x < (r.clipped lo hi).right) : x ∈ r.points := by
  obtain ⟨m, mark, rfl⟩ := (r.clipped lo hi).marker_of_interior_point mem left right
  have old : m ∈ r.marks ∧ lo < m.1 ∧ m.1 < hi := by simpa using mark
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem old.1))

/-- For separator boundaries, clipping keeps exactly the run points inside the
closed window, with any boundary markers treated as endpoints. -/
theorem Run.clipped_points_iff {runs : List Run} {r : Run} {lo hi x : Nat}
    (ordered : r.wellOrdered = true) (member : r ∈ runs) (separateLeft : IsSeparator runs lo)
    (separateRight : IsSeparator runs hi) (positive : max lo r.left < min hi r.right) :
    x ∈ (r.clipped lo hi).points ↔ x ∈ r.points ∧ lo ≤ x ∧ x ≤ hi := by
  let s := r.clipped lo hi
  have orderedClip := Run.clipped_ordered ordered positive
  obtain ⟨l, h, _⟩ := Run.clipped_bounds positive
  constructor
  · intro mem
    have bounds := s.point_between_edges orderedClip mem
    change (r.clipped lo hi).left ≤ x ∧ x ≤ (r.clipped lo hi).right at bounds
    rw [l, h] at bounds
    have loX : lo ≤ x := by omega
    have hiX : x ≤ hi := by omega
    refine ⟨?_, loX, hiX⟩
    rcases Nat.lt_or_eq_of_le bounds.1 with left | atLeft
    · rcases Nat.lt_or_eq_of_le bounds.2 with right | atRight
      · exact Run.original_of_clipped_interior mem (l.symm ▸ left) (h.symm ▸ right)
      · rw [atRight]
        by_cases short : r.right ≤ hi
        · simpa only [Nat.min_eq_right short] using r.edge_points.2
        · rw [Nat.min_eq_left (Nat.le_of_not_ge short)]
          exact Run.separator_point separateRight member (by omega) (Nat.le_of_not_ge short)
    · rw [← atLeft]
      by_cases past : lo ≤ r.left
      · simpa only [Nat.max_eq_right past] using r.edge_points.1
      · rw [Nat.max_eq_left (Nat.le_of_not_ge past)]
        exact Run.separator_point separateLeft member (Nat.le_of_not_ge past) (by omega)
  · rintro ⟨old, loX, hiX⟩
    exact Run.mem_clipped_points ordered positive old loX hiX

/-- Two distinct points in order with no intermediate point delimit a segment. -/
theorem Run.segment_of_points {r : Run} (ordered : r.wellOrdered = true) {a b : Nat}
    (lo : a ∈ r.points) (hi : b ∈ r.points) (positive : a < b)
    (empty : ∀ x ∈ r.points, ¬ (a < x ∧ x < b)) : (a, b) ∈ r.segments := by
  have left := (r.point_between_edges ordered lo).1
  have right := Nat.lt_of_lt_of_le positive (r.point_between_edges ordered hi).2
  obtain ⟨l, u, segment, lower, upper⟩ := r.segment_covering_unit left right
  have atLeft : l = a := by
    rcases Nat.lt_or_eq_of_le lower with lt | same
    · exact (r.no_point_inside_segment ordered segment lo ⟨lt, upper⟩).elim
    · exact same
  subst l
  have atRight : u = b := by
    rcases Nat.lt_trichotomy u b with before | same | after
    · exact (empty u (Run.segment_endpoints_mem segment).2 ⟨upper, before⟩).elim
    · exact same
    · exact (r.no_point_inside_segment ordered segment hi ⟨positive, after⟩).elim
  exact atRight ▸ segment

/-- A segment with positive intersection with a window contributes exactly
that interval to the clipped run, even if a boundary passes through it. -/
theorem Run.clip_segment {r : Run} {lo hi a b : Nat} (ordered : r.wellOrdered = true)
    (segment : (a, b) ∈ r.segments) (nonempty : max lo a < min hi b) :
    (max lo a, min hi b) ∈ (r.clipped lo hi).segments := by
  obtain ⟨aMem, bMem⟩ := Run.segment_endpoints_mem segment
  have aBounds := r.point_between_edges ordered aMem
  have bBounds := r.point_between_edges ordered bMem
  have positive : max lo r.left < min hi r.right := by omega
  obtain ⟨l, h, _⟩ := Run.clipped_bounds positive
  have leftMem : max lo a ∈ (r.clipped lo hi).points := by
    by_cases inside : lo ≤ a
    · rw [Nat.max_eq_right inside]
      exact Run.mem_clipped_points ordered positive aMem inside (by omega)
    · have eq : (r.clipped lo hi).left = max lo a := by rw [l]; omega
      exact eq ▸ (r.clipped lo hi).edge_points.1
  have rightMem : min hi b ∈ (r.clipped lo hi).points := by
    by_cases inside : b ≤ hi
    · rw [Nat.min_eq_right inside]
      exact Run.mem_clipped_points ordered positive bMem (by omega) inside
    · have eq : (r.clipped lo hi).right = min hi b := by rw [h]; omega
      exact eq ▸ (r.clipped lo hi).edge_points.2
  refine Run.segment_of_points (Run.clipped_ordered ordered positive) leftMem rightMem nonempty ?_
  intro x hp inside
  have left : (r.clipped lo hi).left < x := by rw [l]; omega
  have right : x < (r.clipped lo hi).right := by rw [h]; omega
  exact r.no_point_inside_segment ordered segment (Run.original_of_clipped_interior hp left right)
    ⟨by omega, by omega⟩

/-- The segments of a clipped run are exactly the positive intersections
of its original segments with the window. -/
theorem Run.clipped_segments_iff_intersects {r : Run} {lo hi a b : Nat}
    (ordered : r.wellOrdered = true) (positive : max lo r.left < min hi r.right) :
    (a, b) ∈ (r.clipped lo hi).segments ↔
      ∃ c d, (c, d) ∈ r.segments ∧ a = max lo c ∧ b = min hi d ∧ a < b := by
  constructor
  · intro segment
    obtain ⟨left, right, _⟩ := Run.clipped_bounds positive
    have orderedClip := Run.clipped_ordered ordered positive
    have edges := (r.clipped lo hi).point_between_edges orderedClip (Run.segment_endpoints_mem segment).1
    have width := Run.segment_lt orderedClip segment
    have finish := ((r.clipped lo hi).point_between_edges orderedClip (Run.segment_endpoints_mem segment).2).2
    rw [left, right] at edges
    rw [right] at finish
    obtain ⟨c, d, original, lc, rd⟩ := r.segment_covering_unit (x := a) (by omega) (by omega)
    have yields : max lo c < min hi d := by omega
    have clipped := Run.clip_segment ordered original (lo := lo) (hi := hi) yields
    have same : (a, b) = (max lo c, min hi d) := by
      by_cases eq : (a, b) = (max lo c, min hi d)
      · exact eq
      · have separated := (r.clipped lo hi).segments_separated orderedClip segment clipped eq
        omega
    exact ⟨c, d, original, congrArg Prod.fst same, congrArg Prod.snd same, width⟩
  · rintro ⟨c, d, segment, rfl, rfl, width⟩
    exact Run.clip_segment ordered segment width

/-- A cut between markers splits a straddling segment into two segments of
the sliced runs. Full coverage is the conjunction of the two coverage tests,
and the original visible balance is the sum of the two visible balances. -/
theorem split_segment_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    {r : Run} (mem : r ∈ runs) {lo hi a cut b : Nat} (segment : (a, b) ∈ r.segments)
    (loA : lo ≤ a) (aCut : a < cut) (cutB : cut < b) (bHi : b ≤ hi) (clear : ClearCut runs cut) :
    let leftRuns := slice runs lo cut
    let rightRuns := slice runs cut hi
    let left := r.clipped lo cut
    let right := r.clipped cut hi
    left ∈ leftRuns ∧ right ∈ rightRuns ∧ (a, cut) ∈ left.segments ∧ (cut, b) ∈ right.segments ∧
      constrained runs r a b =
        (constrained leftRuns left a cut && constrained rightRuns right cut b) ∧
      visibleBalance runs r a b =
        visibleBalance leftRuns left a cut + visibleBalance rightRuns right cut b := by
  have runOrder := List.all_eq_true.mp ordered r mem
  obtain ⟨aMem, bMem⟩ := Run.segment_endpoints_mem segment
  have ab := r.point_between_edges runOrder aMem
  have bb := r.point_between_edges runOrder bMem
  have positiveLeft : max lo r.left < min cut r.right := by omega
  have positiveRight : max cut r.left < min hi r.right := by omega
  have leftSeg : (a, cut) ∈ (r.clipped lo cut).segments := by
    have nonempty : max lo a < min cut b := by omega
    simpa only [Nat.max_eq_right loA, Nat.min_eq_left (Nat.le_of_lt cutB)] using
      Run.clip_segment runOrder segment nonempty
  have rightSeg : (cut, b) ∈ (r.clipped cut hi).segments := by
    have nonempty : max cut a < min hi b := by omega
    simpa only [Nat.max_eq_left (Nat.le_of_lt aCut), Nat.min_eq_right bHi] using
      Run.clip_segment runOrder segment nonempty
  refine ⟨mem_slice.mpr ⟨r, mem, positiveLeft, rfl⟩,
    mem_slice.mpr ⟨r, mem, positiveRight, rfl⟩, leftSeg, rightSeg, ?_, ?_⟩
  · rw [constrained_slice loA (Nat.le_refl _), constrained_slice (Nat.le_refl _) bHi]
    exact constrained_split runs r (Nat.le_of_lt aCut) (Nat.le_of_lt cutB)
  · rw [visibleBalance_slice ordered loA (Nat.le_refl _) positiveLeft,
      visibleBalance_slice ordered (Nat.le_refl _) bHi positiveRight]
    exact visibleBalance_split runs r (Nat.le_of_lt aCut) (Nat.le_of_lt cutB) clear

/-- Cutting at separators retains exactly the original segments inside the window. -/
theorem Run.clipped_segments_iff {runs : List Run} {r : Run} {lo hi a b : Nat}
    (ordered : r.wellOrdered = true) (member : r ∈ runs) (separateLeft : IsSeparator runs lo)
    (separateRight : IsSeparator runs hi) (positive : max lo r.left < min hi r.right) :
    (a, b) ∈ (r.clipped lo hi).segments ↔ (a, b) ∈ r.segments ∧ lo ≤ a ∧ b ≤ hi := by
  have orderedClip := Run.clipped_ordered ordered positive
  have points {x : Nat} := Run.clipped_points_iff (x := x) ordered member separateLeft separateRight positive
  constructor
  · intro clipped
    obtain ⟨atA, atB⟩ := Run.segment_endpoints_mem clipped
    obtain ⟨oldA, left, _⟩ := points.mp atA
    obtain ⟨oldB, _, right⟩ := points.mp atB
    refine ⟨r.segment_of_points ordered oldA oldB (Run.segment_lt orderedClip clipped) ?_, left, right⟩
    intro x hx inside
    exact Run.no_point_inside_segment orderedClip clipped
      (points.mpr ⟨hx, by omega, by omega⟩) inside
  · rintro ⟨old, left, right⟩
    obtain ⟨atA, atB⟩ := Run.segment_endpoints_mem old
    have width := r.segment_lt ordered old
    apply Run.segment_of_points orderedClip (points.mpr ⟨atA, left, by omega⟩)
      (points.mpr ⟨atB, by omega, right⟩) width
    intro x hx inside
    exact r.no_point_inside_segment ordered old (points.mp hx).1 inside

/-- Each retained segment inherits the original coverage and balance test. -/
theorem balancedSegments_slice {runs : List Run} (ordered : runs.all Run.wellOrdered = true)
    (balanced : balancedSegments runs = true) {lo hi : Nat}
    (separateLeft : IsSeparator runs lo) (separateRight : IsSeparator runs hi) :
    balancedSegments (slice runs lo hi) = true := by
  simp only [balancedSegments, List.all_eq_true]
  intro s mem
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  rintro ⟨a, b⟩ clipped
  obtain ⟨segment, left, right⟩ :=
    (Run.clipped_segments_iff (List.all_eq_true.mp ordered r old) old separateLeft separateRight positive).mp clipped
  rw [constrained_slice left right, visibleBalance_slice ordered left right positive]
  cases covered : constrained runs r a b
  · rfl
  · simp [balance_of_balancedSegments balanced old segment covered]

/-- Slicing between separators preserves the conditions on the horizontal
runs. The result can itself be sliced at further separators. -/
theorem RunConditions.slice {runs : List Run} (valid : RunConditions runs) {lo hi : Nat}
    (separateLeft : IsSeparator runs lo) (separateRight : IsSeparator runs hi) :
    RunConditions (RayDiagram.slice runs lo hi) :=
  ⟨all_ordered_slice valid.ordered lo hi, heights_nodup_slice valid.heights lo hi,
    matchingRays_slice valid.matched lo hi,
    balancedSegments_slice valid.ordered valid.balanced separateLeft separateRight⟩

/-- A window preserves balance if every segment shortened by clipping
is uncovered in the window. -/
theorem balancedSegments_slice_of_uncovered_clips {runs : List Run}
    (ordered : runs.all Run.wellOrdered = true) (balanced : balancedSegments runs = true)
    {lo hi : Nat}
    (uncovered : ∀ r ∈ runs, ∀ a b, (a, b) ∈ r.segments → max lo a < min hi b →
      a < lo ∨ hi < b → constrained runs r (max lo a) (min hi b) = false) :
    balancedSegments (slice runs lo hi) = true := by
  simp only [balancedSegments, List.all_eq_true]
  intro s mem
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  rintro ⟨a, b⟩ clipped
  obtain ⟨c, d, segment, rfl, rfl, width⟩ :=
    (Run.clipped_segments_iff_intersects (List.all_eq_true.mp ordered r old) positive).mp clipped
  rw [constrained_slice (Nat.le_max_left ..) (Nat.min_le_left ..),
    visibleBalance_slice ordered (Nat.le_max_left ..) (Nat.min_le_left ..) positive]
  by_cases shortened : c < lo ∨ hi < d
  · simp only [uncovered r old c d segment width shortened, Bool.not_false, Bool.true_or]
  · have left : max lo c = c := Nat.max_eq_right (by omega)
    have right : min hi d = d := Nat.min_eq_right (by omega)
    rw [left, right]
    exact List.all_eq_true.mp (List.all_eq_true.mp balanced r old) (c, d) segment

/-- A cut splitting segments but crossing no lower run in either
adjacent unit preserves the horizontal run conditions on both sides. -/
theorem RunConditions.slice_at_isolated_cut {runs : List Run} (valid : RunConditions runs)
    {lo cut hi : Nat} (before : lo < cut) (after : cut < hi)
    (loSeparate : IsSeparator runs lo) (hiSeparate : IsSeparator runs hi)
    (isolated : ∀ r ∈ runs, ∀ a b, (a, b) ∈ r.segments → a < cut → cut < b →
      ∀ low ∈ runs, low.height < r.height →
        ¬ (low.left ≤ cut - 1 ∧ cut - 1 < low.right) ∧ ¬ (low.left ≤ cut ∧ cut < low.right)) :
    RunConditions (RayDiagram.slice runs lo cut) ∧ RunConditions (RayDiagram.slice runs cut hi) := by
  have conditions {a b : Nat} (balance : balancedSegments (RayDiagram.slice runs a b) = true) :
      RunConditions (RayDiagram.slice runs a b) :=
    ⟨all_ordered_slice valid.ordered a b, heights_nodup_slice valid.heights a b,
      matchingRays_slice valid.matched a b, balance⟩
  constructor <;> apply conditions <;> apply balancedSegments_slice_of_uncovered_clips valid.ordered valid.balanced
  · intro r rm a b segment positive clipped
    have crossRight : cut < b := clipped.resolve_left (fun h => loSeparate r rm a b segment ⟨h, by omega⟩)
    have crossLeft : a < cut := by omega
    rw [Bool.eq_false_iff]
    intro constrained
    obtain ⟨low, lm, lower, hl, hr⟩ := (constrained_iff ..).mp constrained (cut - 1) (by omega) (by omega)
    exact (isolated r rm a b segment crossLeft crossRight low lm lower).1 ⟨hl, hr⟩
  · intro r rm a b segment positive clipped
    have crossLeft : a < cut := clipped.resolve_right (fun h => hiSeparate r rm a b segment ⟨by omega, h⟩)
    have crossRight : cut < b := by omega
    rw [Bool.eq_false_iff]
    intro constrained
    obtain ⟨low, lm, lower, hl, hr⟩ := (constrained_iff ..).mp constrained cut (by omega) (by omega)
    exact (isolated r rm a b segment crossLeft crossRight low lm lower).2 ⟨hl, hr⟩

/-- Any original separator remains a separator after slicing. -/
theorem IsSeparator.slice {runs : List Run} {x lo hi : Nat} (separator : IsSeparator runs x)
    (ordered : runs.all Run.wellOrdered = true)
    (separateLeft : IsSeparator runs lo) (separateRight : IsSeparator runs hi) :
    IsSeparator (RayDiagram.slice runs lo hi) x := by
  intro s mem a b segment
  obtain ⟨r, old, positive, rfl⟩ := mem_slice.mp mem
  have original := (Run.clipped_segments_iff (List.all_eq_true.mp ordered r old) old
    separateLeft separateRight positive).mp segment
  exact separator r old a b original.1

end MapFolding.RayDiagram
