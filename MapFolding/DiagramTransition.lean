import MapFolding.DiagramStrip
import MapFolding.RunSlice

/-! The coverage flag and signed balance carried by the strip checker are
the corresponding quantities on the prefix of a gap in a ray diagram. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem gap_fold (ms : List Mark) (x acc : Nat) :
    let last := ms.foldl (fun left m => if m.1 < x then max left m.1 else left) acc
    acc ≤ last ∧ (∀ m ∈ ms, m.1 < x → m.1 ≤ last) ∧
      (last = acc ∨ ∃ m ∈ ms, m.1 < x ∧ last = m.1) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    let next := if m.1 < x then max acc m.1 else acc
    obtain ⟨first, bound, atEnd⟩ := ih next
    have step : acc ≤ next := by
      by_cases hx : m.1 < x <;> simp [next, hx]
    refine ⟨Nat.le_trans step first, ?_, ?_⟩
    · intro p hp hit
      rcases List.mem_cons.mp hp with rfl | tail
      · exact Nat.le_trans (by simp [next, hit]) first
      · exact bound p tail hit
    · rcases atEnd with atNext | ⟨p, tail, hit, eq⟩
      · by_cases hit : m.1 < x
        · by_cases big : acc ≤ m.1
          · exact Or.inr ⟨m, List.mem_cons_self, hit, by simpa [next, hit, Nat.max_eq_right big] using atNext⟩
          · exact Or.inl (by simpa [next, hit, Nat.max_eq_left (by omega : m.1 ≤ acc)] using atNext)
        · exact Or.inl (by simpa [next, hit] using atNext)
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ tail, hit, eq⟩

private theorem Run.gapStart_spec (r : Run) (x : Nat) :
    r.left ≤ r.gapStart x ∧ (∀ m ∈ r.marks, m.1 < x → m.1 ≤ r.gapStart x) ∧
      (r.gapStart x = r.left ∨ ∃ m ∈ r.marks, m.1 < x ∧ r.gapStart x = m.1) :=
  gap_fold r.marks x r.left

theorem Run.gapStart_le (r : Run) {x : Nat} (hx : r.left ≤ x) : r.gapStart x ≤ x := by
  rcases (r.gapStart_spec x).2.2 with eq | ⟨m, _, lt, eq⟩
  · simpa [eq] using hx
  · simpa [eq] using Nat.le_of_lt lt

private theorem Run.gapStart_lt (r : Run) {x : Nat} (hx : r.left < x) : r.gapStart x < x := by
  rcases (r.gapStart_spec x).2.2 with eq | ⟨m, _, lt, eq⟩
  · simpa [eq] using hx
  · simpa [eq] using lt

private theorem Run.before_gapStart (r : Run) {x : Nat} {m : Mark} (mem : m ∈ r.marks)
    (lt : m.1 < x) : m.1 ≤ r.gapStart x :=
  (r.gapStart_spec x).2.1 m mem lt

private theorem Run.gapStart_eq_of_empty (r : Run) {left right : Nat} (order : left ≤ right)
    (empty : ∀ m ∈ r.marks, left ≤ m.1 → right ≤ m.1) :
    r.gapStart right = r.gapStart left := by
  apply Nat.le_antisymm
  · rcases (r.gapStart_spec right).2.2 with eq | ⟨m, mem, lt, eq⟩
    · rw [eq]; exact (r.gapStart_spec left).1
    · rw [eq]
      exact r.before_gapStart mem (by by_contra! h; exact Nat.not_lt_of_ge (empty m mem h) lt)
  · rcases (r.gapStart_spec left).2.2 with eq | ⟨m, mem, lt, eq⟩
    · rw [eq]; exact (r.gapStart_spec right).1
    · rw [eq]; exact r.before_gapStart mem (Nat.lt_of_lt_of_le lt order)

private theorem Run.gapStart_eq_mark (r : Run) {x : Nat} {m : Mark}
    (hx : r.left ≤ m.1) (mem : m ∈ r.marks) (lt : m.1 < x)
    (last : ∀ p ∈ r.marks, p.1 < x → p.1 ≤ m.1) : r.gapStart x = m.1 := by
  refine Nat.le_antisymm ?_ (r.before_gapStart mem lt)
  rcases (r.gapStart_spec x).2.2 with eq | ⟨p, hp, hit, eq⟩
  · rwa [eq]
  · rw [eq]; exact last p hp hit

/-- Full coverage and visible balance on an interval of a run. -/
def Run.gapState (runs : List Run) (r : Run) (left right : Nat) : GapState :=
  ⟨constrained runs r left right, visibleBalance runs r left right⟩

theorem Run.gapState_append (runs : List Run) (r : Run) {left cut right : Nat}
    (hl : left ≤ cut) (hr : cut ≤ right) (clear : ClearCut runs cut) :
    (r.gapState runs left cut).append (r.gapState runs cut right) = r.gapState runs left right := by
  unfold Run.gapState GapState.append
  rw [constrained_split runs r hl hr, visibleBalance_split runs r hl hr clear]

/-- The prefix of the current marker gap, measured from its left boundary. -/
def Run.prefixState (runs : List Run) (r : Run) (x : Nat) : GapState :=
  r.gapState runs (r.gapStart x) x

theorem encodeSiteState_prefixState (runs : List Run) (p : {p // p ∈ indexedSites runs})
    {r : Run} (upper : p.val.1.above runs = some r) :
    (⟨(encodeSiteState runs p).covered, (encodeSiteState runs p).gluing.difference⟩ : GapState) =
      r.prefixState runs p.val.1.x := by
  simp [encodeSiteState, Run.prefixState, Run.gapState, Site.cutCovered, Site.cutBalance, upper]

theorem Run.prefixState_initial (runs : List Run) (r : Run) :
    r.prefixState runs r.left = GapState.initial := by
  have start : r.gapStart r.left = r.left :=
    Nat.le_antisymm (r.gapStart_le (Nat.le_refl _)) (r.gapStart_spec r.left).1
  have covered : constrained runs r r.left r.left = true :=
    (constrained_iff ..).mpr (by intro; omega)
  have net : visibleBalance runs r r.left r.left = 0 := by
    unfold visibleBalance
    have zero (s : Run) : balanceWhere (fun (x, _) => r.left < x && x < r.left && visible runs s r x) s.marks = 0 := by
      have empty : s.marks.filter (fun (x, _) => r.left < x && x < r.left && visible runs s r x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m _ hit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
        omega
      simp [balanceWhere, empty, balance]
    induction runs with
    | nil => rfl
    | cons s ss ih => simp [zero]
  simp [Run.prefixState, Run.gapState, start, covered, net, GapState.initial]

private def linearPoints (r : Run) : List Nat :=
  r.left :: r.marksLeftToRight.map Prod.fst ++ [r.right]

private theorem linearPoints_segments (r : Run) :
    r.segments = (linearPoints r).zip (linearPoints r).tail := by
  have eq (f : Bool) (heading : r.forward = f) :
      (if r.forward then r.points else r.points.reverse) = linearPoints r := by
    cases f
    · have le : r.finish ≤ r.start := by simpa [Run.forward] using heading
      simp [linearPoints, Run.left, Run.right, Run.points, Run.marksLeftToRight, heading,
        Nat.min_eq_right le, Nat.max_eq_left le, List.reverse_append, List.map_reverse]
    · have le : r.start ≤ r.finish := Nat.le_of_lt (by simpa [Run.forward] using heading)
      simp [linearPoints, Run.left, Run.right, Run.points, Run.marksLeftToRight, heading,
        Nat.min_eq_left le, Nat.max_eq_right le]
  unfold Run.segments
  rw [eq _ rfl]

private theorem Run.left_lt_right (r : Run) (ordered : r.wellOrdered = true) : r.left < r.right := by
  have diff := r.start_ne_finish ordered
  simp [Run.left, Run.right, Nat.min_def, Nat.max_def]
  split <;> omega

private theorem Run.mem_increasing (r : Run) {m : Mark} :
    m ∈ r.marksLeftToRight ↔ m ∈ r.marks := by
  cases dir : r.forward <;> simp [Run.marksLeftToRight, dir]

private theorem linearPoints_sorted (r : Run) (order : r.wellOrdered = true) :
    (linearPoints r).Pairwise (· < ·) := by
  unfold linearPoints
  apply List.pairwise_cons.mpr
  constructor
  · intro p mem
    rcases List.mem_append.mp mem with ray | endp
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp ray
      exact (r.mark_inside order ((r.mem_increasing).mp mm)).1
    · rw [List.mem_singleton.mp endp]
      exact r.left_lt_right order
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (r.marks_increasing order), by simp, ?_⟩
    intro p mem q endp
    obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mem
    rw [List.mem_singleton.mp endp]
    exact (r.mark_inside order ((r.mem_increasing).mp mm)).2

private theorem adj_for_rank {α : Type*} (rank : α → Nat) {xs : List α} {a b : α}
    (sorted : xs.Pairwise (fun x y => rank x < rank y)) (ha : a ∈ xs) (hb : b ∈ xs)
    (ab : rank a < rank b) (noneBetween : ∀ x ∈ xs, rank a < rank x → rank x < rank b → False) :
    (a, b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨after, tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp ha with eq | ha
    · subst x
      have tailMem := (List.mem_cons.mp hb).resolve_left (fun eq => ab.ne (congrArg rank eq.symm))
      cases xs with
      | nil => simp at tailMem
      | cons y ys =>
        rcases List.mem_cons.mp tailMem with eq | later
        · exact eq ▸ List.mem_cons_self
        · exact (noneBetween y (by simp) (after y List.mem_cons_self)
            ((List.pairwise_cons.mp tail).1 b later)).elim
    · have tailMem := (List.mem_cons.mp hb).resolve_left (fun eq => by
        have xa := after a ha
        exact (xa.trans ab).ne (congrArg rank eq.symm))
      have adj := ih tail ha tailMem (fun p mp => noneBetween p (List.mem_cons_of_mem _ mp))
      cases xs with
      | nil => simp at ha
      | cons y ys => exact List.mem_cons_of_mem _ adj

private theorem adj_of_clear {xs : List Nat} {a b : Nat} (sorted : xs.Pairwise (· < ·))
    (ha : a ∈ xs) (hb : b ∈ xs) (ab : a < b) (noneBetween : ∀ x ∈ xs, a < x → x < b → False) :
    (a, b) ∈ xs.zip xs.tail :=
  adj_for_rank id sorted ha hb ab noneBetween

theorem Run.segment_shape {r : Run} (order : r.wellOrdered = true)
    {l u : Nat} (mem : (l, u) ∈ r.segments) :
    l < u ∧ (l = r.left ∨ ∃ m ∈ r.marks, m.1 = l) ∧
      (u = r.right ∨ ∃ m ∈ r.marks, m.1 = u) ∧
      (∀ m ∈ r.marks, l < m.1 → m.1 < u → False) := by
  rw [linearPoints_segments] at mem
  obtain ⟨pre, post, values⟩ := (adjacent_iff _ _ _).mp mem
  have sorted := linearPoints_sorted r order
  rw [values] at sorted
  obtain ⟨_, middle, before⟩ := List.pairwise_append.mp sorted
  have lu := (List.pairwise_cons.mp middle).1 u List.mem_cons_self
  obtain ⟨lMem, uTail⟩ := List.of_mem_zip mem
  have uMem := List.mem_of_mem_tail uTail
  have describe (q : Nat) (mem : q ∈ linearPoints r) :
      q = r.left ∨ q = r.right ∨ ∃ m ∈ r.marks, m.1 = q := by
    rcases List.mem_cons.mp mem with start | rest
    · exact Or.inl start
    rcases List.mem_append.mp rest with ray | finish
    · obtain ⟨m, marked, abscissa⟩ := List.mem_map.mp ray
      exact Or.inr (Or.inr ⟨m, r.mem_increasing.mp marked, abscissa⟩)
    · exact Or.inr (Or.inl (List.mem_singleton.mp finish))
  have inside (q : Nat) (mem : q ∈ linearPoints r) : r.left ≤ q ∧ q ≤ r.right := by
    rcases describe q mem with rfl | rfl | ⟨m, marked, rfl⟩
    · exact ⟨le_rfl, (r.left_lt_right order).le⟩
    · exact ⟨(r.left_lt_right order).le, le_rfl⟩
    · exact ⟨(r.mark_inside order marked).1.le, (r.mark_inside order marked).2.le⟩
  refine ⟨lu, ?_, ?_, fun m marked lm mu => ?_⟩
  · rcases describe l lMem with start | finish | ray
    · exact Or.inl start
    · exact (lu.not_ge (finish ▸ (inside u uMem).2)).elim
    · exact Or.inr ray
  · rcases describe u uMem with start | finish | ray
    · exact (lu.not_ge (start ▸ (inside l lMem).1)).elim
    · exact Or.inl finish
    · exact Or.inr ray
  have inList : m.1 ∈ linearPoints r :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (r.mem_increasing.mpr marked)))
  rw [values] at inList
  rcases List.mem_append.mp inList with preMem | tail
  · exact lm.not_gt (before _ preMem _ List.mem_cons_self)
  · simp only [List.mem_cons] at tail
    rcases tail with eq | eq | tail
    · exact lm.ne eq.symm
    · exact mu.ne eq
    · exact mu.not_gt ((List.pairwise_cons.mp (List.pairwise_cons.mp middle).2).1 _ tail)

private theorem Run.gapStart_segment (r : Run) (order : r.wellOrdered = true)
    {x y : Nat} (clear : ∀ m ∈ r.marks, m.1 ≠ x)
    (endp : y = r.right ∨ ∃ m ∈ r.marks, m.1 = y) (positive : r.gapStart x < y)
    (noMarkers : ∀ m ∈ r.marks, x < m.1 → m.1 < y → False) :
    (r.gapStart x, y) ∈ r.segments := by
  have memMark (m : Mark) (mem : m ∈ r.marks) : m.1 ∈ linearPoints r := by
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (r.mem_increasing.mpr mem)))
  rw [linearPoints_segments]
  refine adj_of_clear (linearPoints_sorted r order) ?_ ?_ positive ?_
  · rcases (r.gapStart_spec x).2.2 with eq | ⟨m, mem, _, eq⟩
    · simp [linearPoints, eq]
    · rw [eq]; exact memMark m mem
  · rcases endp with eq | ⟨m, mem, eq⟩
    · simp [linearPoints, eq]
    · rw [← eq]; exact memMark m mem
  · intro a mem after before
    rcases List.mem_cons.mp mem with lo | rest
    · have start := (r.gapStart_spec x).1
      omega
    rcases List.mem_append.mp rest with ray | hi
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp ray
      have hit := r.mem_increasing.mp mm
      have diff := clear m hit
      by_cases near : m.1 < x
      · have start := r.before_gapStart hit near
        omega
      · exact noMarkers m hit (by omega) before
    · have le : y ≤ r.right := by
        rcases endp with eq | ⟨m, mem, eq⟩
        · rw [eq]
        · rw [← eq]
          exact Nat.le_of_lt (r.mark_inside order mem).2
      have eq := List.mem_singleton.mp hi
      omega

private theorem Run.gapState_valid (r : Run) {runs : List Run} (valid : check runs = true)
    (mem : r ∈ runs) {left right : Nat} (segment : (left, right) ∈ r.segments) :
    (r.gapState runs left right).valid = true := by
  by_cases coverage : constrained runs r left right = true
  · have zero := balance_of_check valid mem segment coverage
    simp [Run.gapState, GapState.valid, zero]
  · simp [Run.gapState, GapState.valid, Bool.eq_false_iff.mpr coverage]

private theorem Run.prefixState_last (r : Run) {runs : List Run} (valid : check runs = true)
    (mem : r ∈ runs) : (r.prefixState runs r.right).valid = true := by
  have order := List.all_eq_true.mp (ordered_of_check valid) r mem
  have clears (m : Mark) (mm : m ∈ r.marks) : m.1 ≠ r.right :=
    Nat.ne_of_lt (r.mark_inside order mm).2
  exact r.gapState_valid valid mem (r.gapStart_segment order clears (Or.inl rfl)
    (r.gapStart_lt (r.left_lt_right order)) (by omega))

def windowMarks (r : Run) (left right : Nat) : List Mark :=
  r.marksLeftToRight.filter (fun m => left < m.1 && m.1 < right)

theorem mem_windowMarks {r : Run} {left right : Nat} {m : Mark} :
    m ∈ windowMarks r left right ↔ m ∈ r.marks ∧ left < m.1 ∧ m.1 < right := by
  simp [windowMarks, List.mem_filter, r.mem_increasing, Bool.and_eq_true]

theorem sorted_windowMarks {r : Run} (order : r.wellOrdered = true) (left right : Nat) :
    (windowMarks r left right).Pairwise (fun a b => a.1 < b.1) :=
  (r.marks_increasing order).sublist List.filter_sublist

private theorem gapBalance_leftToRight (r : Run) (a b : Nat) :
    gapBalance a b r.marksLeftToRight = gapBalance a b r.marks := by
  cases dir : r.forward <;>
    simp [gapBalance, balanceWhere, Run.marksLeftToRight, dir, List.filter_reverse,
      List.map_reverse, balance_reverse]

private theorem balance_window (r : Run) (l u : Nat) :
    balance ((windowMarks r l u).map Prod.snd) = gapBalance l u r.marks := by
  rw [← gapBalance_leftToRight]
  rfl

private theorem leading_window {top bottom : Run} {left right : Nat} {first : Mark} {rest : List Mark}
    (head : windowMarks top left right = first :: rest) :
    leading (first :: rest) (windowMarks bottom left right) = gapBalance left first.1 bottom.marks := by
  have mem : first ∈ windowMarks top left right := by rw [head]; exact List.mem_cons_self
  have bound := (mem_windowMarks.mp mem).2.2
  rw [← gapBalance_leftToRight]
  simp only [leading, gapBalance, balanceWhere, windowMarks, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem trailing_window {top bottom : Run} {left right : Nat} {last : Mark}
    (endp : (windowMarks top left right).getLast? = some last) :
    trailing (windowMarks top left right) (windowMarks bottom left right) =
      gapBalance last.1 right bottom.marks := by
  have mem := List.mem_of_getLast? endp
  have bound := (mem_windowMarks.mp mem).2.1
  rw [← gapBalance_leftToRight]
  simp only [trailing, endp]
  simp only [gapBalance, balanceWhere, windowMarks, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem last_majorizes {xs : List Mark} (sorted : xs.Pairwise (fun a b => a.1 < b.1))
    {last : Mark} (endp : xs.getLast? = some last) {m : Mark} (mem : m ∈ xs) : m.1 ≤ last.1 := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    cases xs with
    | nil => simp_all
    | cons b xs =>
      have event : (b :: xs).getLast? = some last := by simpa using endp
      have ⟨before, tail⟩ := List.pairwise_cons.mp sorted
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_of_lt (before last (List.mem_of_getLast? event))
      · exact ih tail event later

private theorem Run.gapStart_eq_window_last {r : Run} {left right : Nat}
    (order : r.wellOrdered = true) {last : Mark}
    (endp : (windowMarks r left right).getLast? = some last) : r.gapStart right = last.1 := by
  have mem := List.mem_of_getLast? endp
  obtain ⟨rm, lo, hi⟩ := mem_windowMarks.mp mem
  apply r.gapStart_eq_mark (Nat.le_of_lt (r.mark_inside order rm).1) rm hi
  intro p pm hright
  by_cases hleft : left < p.1
  · exact last_majorizes (sorted_windowMarks order left right) endp (mem_windowMarks.mpr ⟨pm, hleft, hright⟩)
  · omega

private theorem Run.gapStart_eq_window_empty {r : Run} {left right : Nat} (lr : left ≤ right)
    (clear : ∀ m ∈ r.marks, m.1 ≠ left) (empty : windowMarks r left right = []) :
    r.gapStart right = r.gapStart left := by
  apply r.gapStart_eq_of_empty lr
  intro m mem low
  by_contra! high
  have above : left < m.1 := Nat.lt_of_le_of_ne low (Ne.symm (clear m mem))
  have hm : m ∈ windowMarks r left right := mem_windowMarks.mpr ⟨mem, above, high⟩
  simp [empty] at hm

private theorem Run.window_first_segment {r : Run} {left right : Nat} (order : r.wellOrdered = true)
    (lower : r.left ≤ left) (clear : ∀ m ∈ r.marks, m.1 ≠ left) {first : Mark} {rest : List Mark}
    (head : windowMarks r left right = first :: rest) :
    (r.gapStart left, first.1) ∈ r.segments := by
  have mf : first ∈ windowMarks r left right := by rw [head]; exact List.mem_cons_self
  obtain ⟨rm, lo, hi⟩ := mem_windowMarks.mp mf
  apply r.gapStart_segment order clear (Or.inr ⟨first, rm, rfl⟩)
    (Nat.lt_of_le_of_lt (r.gapStart_le lower) lo)
  intro m mm above below
  have nw : m ∈ windowMarks r left right := mem_windowMarks.mpr ⟨mm, above, Nat.lt_trans below hi⟩
  rw [head] at nw
  have sorted := sorted_windowMarks order left right
  rw [head] at sorted
  rcases List.mem_cons.mp nw with rfl | tail
  · omega
  · have after := (List.pairwise_cons.mp sorted).1 m tail
    omega

theorem Facing.intervalState_of_geometry {runs : List Run} {top bottom : Run} {left right : Nat}
    (face : Facing runs top bottom left right) (distinct : (runs.map Run.height).Nodup)
    (ordered : ∀ r ∈ runs, r.wellOrdered = true)
    {l u : Nat} (ll : left ≤ l) (ur : u ≤ right) :
    top.gapState runs l u = ⟨true, gapBalance l u bottom.marks⟩ := by
  have cover : constrained runs top l u = true := (constrained_iff ..).mpr fun x lx xu =>
    ⟨bottom, face.bottom_mem, face.below, by have := face.bottom_left; omega,
      by have := face.bottom_right; omega⟩
  simp [Run.gapState, cover, face.visibleBalance_eq_of_geometry distinct ordered ll ur]

private theorem Facing.intervalState {runs : List Run} {top bottom : Run} {left right : Nat}
    (face : Facing runs top bottom left right) (valid : check runs = true)
    {l u : Nat} (ll : left ≤ l) (ur : u ≤ right) :
    top.gapState runs l u = ⟨true, gapBalance l u bottom.marks⟩ :=
  face.intervalState_of_geometry (heights_nodup_of_check valid) (List.all_eq_true.mp (ordered_of_check valid)) ll ur

/-- The transition through a finite strip in a valid diagram agrees with
the coverage and visible balance measured at both cuts. -/
theorem Facing.prefixTransition {runs : List Run} {top bottom : Run} {left right : Nat}
    (face : Facing runs top bottom left right) (valid : check runs = true) (lr : left ≤ right)
    (clearLeft : ClearCut runs left) :
    let strip := Facing.extract top bottom left right
    checkFiniteTransition (top.prefixState runs left) (top.prefixState runs right)
      strip.top strip.bottom = true := by
  let ts := windowMarks top left right
  let bs := windowMarks bottom left right
  have order := List.all_eq_true.mp (ordered_of_check valid) top face.top_mem
  have appendPrefix : ∀ u, left ≤ u →
      (top.prefixState runs left).append (top.gapState runs left u) =
        top.gapState runs (top.gapStart left) u := fun u hu =>
      top.gapState_append runs (top.gapStart_le face.top_left) hu clearLeft
  have arranged := (GluingStrip.check_iff _).mp (face.check_extract valid)
  change Arrangable (-(-leading ts bs)) (trailing ts bs) (ts.map Prod.snd) (bs.map Prod.snd) at arranged
  rw [Int.neg_neg] at arranged
  change checkFiniteTransition (top.prefixState runs left) (top.prefixState runs right)
    (ts.map Prod.snd) (bs.map Prod.snd) = true
  rw [checkFiniteTransition_iff]
  cases head : ts with
  | nil =>
    change windowMarks top left right = [] at head
    change top.prefixState runs right = (top.prefixState runs left).append ⟨true, balance (bs.map Prod.snd)⟩
    rw [show balance (bs.map Prod.snd) = _ from balance_window bottom left right,
      ← face.intervalState valid (Nat.le_refl _) (Nat.le_refl _), appendPrefix right lr]
    unfold Run.prefixState
    rw [top.gapStart_eq_window_empty lr (clearLeft top face.top_mem) head]
  | cons first rest =>
    have hd : windowMarks top left right = first :: rest := head
    have mem : first ∈ windowMarks top left right := by rw [hd]; exact List.mem_cons_self
    have inside := (mem_windowMarks.mp mem).2
    have lead := leading_window (bottom := bottom) hd
    have finishes : ((top.prefixState runs left).append ⟨true, leading (first :: rest) bs⟩).valid = true := by
      change ((top.prefixState runs left).append ⟨true, leading (first :: rest) (windowMarks bottom left right)⟩).valid = true
      rw [lead, ← face.intervalState valid (Nat.le_refl _) (Nat.le_of_lt inside.2),
        appendPrefix first.1 (Nat.le_of_lt inside.1)]
      exact top.gapState_valid valid face.top_mem (top.window_first_segment order
        face.top_left (clearLeft top face.top_mem) hd)
    have nonempty : ts ≠ [] := by simp [head]
    let last := ts.getLast nonempty
    have eq : ts.getLast? = some last := List.getLast?_eq_some_getLast nonempty
    have endp : (windowMarks top left right).getLast? = some last := eq
    have lastMem := mem_windowMarks.mp (List.mem_of_getLast? endp)
    have trail := trailing_window (bottom := bottom) endp
    have after : top.prefixState runs right = ⟨true, trailing ts bs⟩ := by
      rw [Run.prefixState, top.gapStart_eq_window_last order endp, trail]
      exact face.intervalState valid (Nat.le_of_lt lastMem.2.1) (Nat.le_refl _)
    rw [after]
    change true = true ∧ ∃ d, ((top.prefixState runs left).append ⟨true, d⟩).valid = true ∧
      Arrangable d (trailing ts bs) ((first :: rest).map Prod.snd) (bs.map Prod.snd)
    exact ⟨rfl, leading (first :: rest) bs, finishes, by simpa only [head] using arranged⟩

private theorem gapBalance_window {r : Run} {left right l u : Nat} (ll : left ≤ l) (ur : u ≤ right) :
    gapBalance l u (windowMarks r left right) = gapBalance l u r.marks := by
  rw [← gapBalance_leftToRight]
  simp only [gapBalance, balanceWhere, windowMarks, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem Run.gapStart_eq_segment_left {r : Run} (order : r.wellOrdered = true)
    {l u cut : Nat} (segment : (l, u) ∈ r.segments) (before : l ≤ cut) (after : cut ≤ u)
    (clear : ∀ m ∈ r.marks, m.1 ≠ cut) : r.gapStart cut = l := by
  obtain ⟨_, left, _, none⟩ := r.segment_shape order segment
  obtain ⟨start, _, last⟩ := r.gapStart_spec cut
  apply Nat.le_antisymm
  · rcases last with eq | ⟨m, mem, lower, eq⟩
    · rw [eq]
      rcases left with rfl | ⟨m, mem, rfl⟩
      · exact le_rfl
      · exact (r.mark_inside order mem).1.le
    · rw [eq]
      by_contra! higher
      exact none m mem higher (lower.trans_le after)
  · rcases left with rfl | ⟨m, mem, eq⟩
    · exact start
    · rw [← eq]
      exact r.before_gapStart mem (lt_of_le_of_ne (by rwa [eq]) (clear m mem))

/-- The prefix at the end of a run is precisely the state of its last
segment, including a run with no markers. -/
theorem Run.prefixState_at_final_segment {runs : List Run} {r : Run}
    (order : r.wellOrdered = true) {l : Nat} (segment : (l, r.right) ∈ r.segments) :
    r.prefixState runs r.right = r.gapState runs l r.right := by
  have before := (r.segment_shape order segment).1.le
  have clear (m : Mark) (mem : m ∈ r.marks) : m.1 ≠ r.right := (r.mark_inside order mem).2.ne
  unfold Run.prefixState
  rw [r.gapStart_eq_segment_left order segment before le_rfl clear]

/-- The finite-strip check computes the prefix state at the right cut
and validates every segment ending at a marker inside the strip. -/
theorem Facing.soundTransition {runs : List Run} {top bottom : Run} {left right : Nat}
    (face : Facing runs top bottom left right) (distinct : (runs.map Run.height).Nodup)
    (ordered : ∀ r ∈ runs, r.wellOrdered = true) (lr : left ≤ right) (clear : ClearCut runs left)
    {after : GapState}
    (checked : PositionedTransition (top.prefixState runs left) after
      (windowMarks top left right) (windowMarks bottom left right)) :
    after = top.prefixState runs right ∧
      ∀ l u, (l, u) ∈ top.segments → left < u → u < right → (top.gapState runs l u).valid = true := by
  let ts := windowMarks top left right
  let bs := windowMarks bottom left right
  have order := ordered top face.top_mem
  have clearTop := clear top face.top_mem
  have appendPrefix : ∀ u, left ≤ u →
      (top.prefixState runs left).append (top.gapState runs left u) =
        top.gapState runs (top.gapStart left) u := fun u hu =>
    top.gapState_append runs (top.gapStart_le face.top_left) hu clear
  have interval (l u : Nat) (ll : left ≤ l) (ur : u ≤ right) :
      top.gapState runs l u = ⟨true, gapBalance l u bottom.marks⟩ :=
    face.intervalState_of_geometry distinct ordered ll ur
  have rightMark (l u : Nat) (seg : (l, u) ∈ top.segments) (inside : u < right) :
      ∃ m ∈ top.marks, m.1 = u := by
    rcases (top.segment_shape order seg).2.2.1 with endp | marker
    · exact (inside.not_ge (endp ▸ face.top_right)).elim
    · exact marker
  cases head : ts with
  | nil =>
    change windowMarks top left right = [] at head
    rw [head] at checked
    refine ⟨?_, ?_⟩
    · have eq := checked.2
      change after = (top.prefixState runs left).append ⟨true, balance (bs.map Prod.snd)⟩ at eq
      rw [eq, show balance (bs.map Prod.snd) = _ from balance_window bottom left right,
        ← interval left right le_rfl le_rfl, appendPrefix right lr]
      unfold Run.prefixState
      rw [top.gapStart_eq_window_empty lr clearTop head]
    · intro l u segment lo hi
      obtain ⟨m, mem, eq⟩ := rightMark l u segment hi
      have inWindow := mem_windowMarks.mpr ⟨mem, eq.symm ▸ lo, eq.symm ▸ hi⟩
      rw [head] at inWindow
      contradiction
  | cons first rest =>
    change windowMarks top left right = first :: rest at head
    rw [head] at checked
    obtain ⟨_, covered, lead, trail, internal⟩ := checked
    have firstMem : first ∈ windowMarks top left right := by rw [head]; exact List.mem_cons_self
    have firstInside := (mem_windowMarks.mp firstMem).2
    have firstValid : (top.gapState runs (top.gapStart left) first.1).valid = true := by
      change ((top.prefixState runs left).append
        ⟨true, leading (first :: rest) (windowMarks bottom left right)⟩).valid = true at lead
      rw [leading_window (bottom := bottom) head, ← interval left first.1 le_rfl firstInside.2.le,
        appendPrefix first.1 firstInside.1.le] at lead
      exact lead
    refine ⟨?_, fun l u segment lower upper => ?_⟩
    · have ne : windowMarks top left right ≠ [] := by simp [head]
      let last := (windowMarks top left right).getLast ne
      have lastEnd : (windowMarks top left right).getLast? = some last := List.getLast?_eq_some_getLast ne
      have lastInside := (mem_windowMarks.mp (List.mem_of_getLast? lastEnd)).2
      have trailEq := trailing_window (bottom := bottom) lastEnd
      rw [head] at trailEq
      rw [Run.prefixState, top.gapStart_eq_window_last order lastEnd, interval last.1 right lastInside.1.le le_rfl,
        ← trailEq, trail]
      cases after
      simp_all
    · obtain ⟨lu, leftKind, _, noBetween⟩ := top.segment_shape order segment
      obtain ⟨m, mMem, atU⟩ := rightMark l u segment upper
      have mWindow : m ∈ windowMarks top left right := mem_windowMarks.mpr
        ⟨mMem, atU.symm ▸ lower, atU.symm ▸ upper⟩
      by_cases leading : l ≤ left
      · have startEq := top.gapStart_eq_segment_left order segment leading lower.le clearTop
        have firstEq : first.1 = u := by
          have sorted := sorted_windowMarks order left right
          rw [head] at sorted mWindow
          rcases List.mem_cons.mp mWindow with eq | later
          · exact eq ▸ atU
          · have smaller := (List.pairwise_cons.mp sorted).1 _ later
            exact (noBetween first (mem_windowMarks.mp firstMem).1
              (leading.trans_lt firstInside.1) (atU ▸ smaller)).elim
        simpa only [startEq, firstEq] using firstValid
      · have leftLt : left < l := Nat.lt_of_not_ge leading
        obtain ⟨k, kMem, atL⟩ := leftKind.resolve_left (fun eq => leading (eq ▸ face.top_left))
        have kWindow : k ∈ windowMarks top left right := mem_windowMarks.mpr
          ⟨kMem, atL.symm ▸ leftLt, atL.symm ▸ lu.trans upper⟩
        have pair := adj_for_rank Prod.fst (sorted_windowMarks order left right) kWindow mWindow
          (by rwa [atL, atU]) (fun q qMem lo hi =>
            noBetween q (mem_windowMarks.mp qMem).1 (by simpa only [atL] using lo)
              (by simpa only [atU] using hi))
        rw [head] at pair
        have zero := internal _ pair
        rw [atL, atU, gapBalance_window leftLt.le upper.le] at zero
        rw [interval l u leftLt.le upper.le, zero]
        rfl

/-- The lower boundary of the strip is unbounded. No lower run covers a
unit interval within the strip. -/
structure ExposedBelow (runs : List Run) (top : Run) (left right : Nat) : Prop where
  top_mem : top ∈ runs
  top_left : top.left ≤ left
  top_right : right ≤ top.right
  clear : ∀ low ∈ runs, low.height < top.height → ∀ x, left ≤ x → x < right →
    ¬ (low.left ≤ x ∧ x < low.right)

theorem ExposedBelow.intervalState_of_geometry {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (ordered : ∀ r ∈ runs, r.wellOrdered = true)
    {l u : Nat} (ll : left ≤ l) (lu : l < u) (ur : u ≤ right) :
    top.gapState runs l u = ⟨false, 0⟩ := by
  have openGap : constrained runs top l u = false := by
    apply Bool.eq_false_iff.mpr
    intro covered
    obtain ⟨low, mem, height, covers⟩ := (constrained_iff ..).mp covered l (Nat.le_refl _) lu
    exact strip.clear low mem height l ll (Nat.lt_of_lt_of_le lu ur) covers
  let contributes := fun (r : Run) (m : Mark) => l < m.1 && m.1 < u && visible runs r top m.1
  have zero (r : Run) (mem : r ∈ runs) : balanceWhere (contributes r) r.marks = 0 := by
    have empty : r.marks.filter (contributes r) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hit includeMark
      have inside := r.mark_inside (ordered r mem) hit
      simp only [contributes, visible, Bool.and_eq_true, decide_eq_true_eq] at includeMark
      exact strip.clear r mem includeMark.2.1.1 m.1 (by omega) (by omega)
        ⟨Nat.le_of_lt inside.1, inside.2⟩
    simp [balanceWhere, empty, balance]
  have net : visibleBalance runs top l u = 0 := by
    change (runs.map (fun r => balanceWhere (contributes r) r.marks)).sum = 0
    rw [List.map_congr_left (fun r mem => show balanceWhere (contributes r) r.marks = (fun _ : Run => (0 : Int)) r
      from zero r mem)]
    simp
  simp [Run.gapState, openGap, net]

private theorem ExposedBelow.intervalState {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (valid : check runs = true)
    {l u : Nat} (ll : left ≤ l) (lu : l < u) (ur : u ≤ right) :
    top.gapState runs l u = ⟨false, 0⟩ :=
  strip.intervalState_of_geometry (List.all_eq_true.mp (ordered_of_check valid)) ll lu ur

/-- Crossing an exposed strip retains the old balance until a top marker
starts a new gap. The state at the right cut is exactly the measured prefix. -/
theorem ExposedBelow.prefixTransition_of_geometry {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (ordered : ∀ r ∈ runs, r.wellOrdered = true) (lr : left < right)
    (clear : ClearCut runs left) :
    exposedTransition (top.prefixState runs left) ((windowMarks top left right).map Prod.snd) =
      top.prefixState runs right := by
  let ts := windowMarks top left right
  change exposedTransition (top.prefixState runs left) (ts.map Prod.snd) = _
  cases head : ts with
  | nil =>
    change windowMarks top left right = [] at head
    change (top.prefixState runs left).append ⟨false, 0⟩ = _
    rw [← strip.intervalState_of_geometry ordered (Nat.le_refl _) lr (Nat.le_refl _)]
    unfold Run.prefixState
    rw [top.gapState_append runs (top.gapStart_le strip.top_left) (Nat.le_of_lt lr) clear,
      top.gapStart_eq_window_empty (Nat.le_of_lt lr) (clear top strip.top_mem) head]
  | cons first rest =>
    change (⟨false, 0⟩ : GapState) = _
    have order := ordered top strip.top_mem
    have ne : ts ≠ [] := by simp [head]
    let last := ts.getLast ne
    have eq : (windowMarks top left right).getLast? = some last := List.getLast?_eq_some_getLast ne
    have inWindow := (mem_windowMarks.mp (List.mem_of_getLast? eq)).2
    unfold Run.prefixState
    rw [top.gapStart_eq_window_last order eq,
      strip.intervalState_of_geometry ordered (Nat.le_of_lt inWindow.1) inWindow.2 (Nat.le_refl _)]

theorem ExposedBelow.prefixTransition {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (valid : check runs = true) (lr : left < right)
    (clear : ClearCut runs left) :
    exposedTransition (top.prefixState runs left) ((windowMarks top left right).map Prod.snd) =
      top.prefixState runs right :=
  strip.prefixTransition_of_geometry (List.all_eq_true.mp (ordered_of_check valid)) lr clear

/-- A segment ending inside an exposed strip has an uncovered unit
interval and passes the completed-gap test. -/
theorem ExposedBelow.completedSegment {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (ordered : top.wellOrdered = true)
    {l u : Nat} (segment : (l, u) ∈ top.segments) (lo : left < u) (hi : u < right) :
    (top.gapState runs l u).valid = true := by
  have lu := (top.segment_shape ordered segment).1
  have exposed : constrained runs top l u = false := by
    apply Bool.eq_false_iff.mpr
    intro covered
    let cut := max l left
    obtain ⟨r, mem, below, span⟩ := (constrained_iff ..).mp covered cut (le_max_left _ _)
      (max_lt lu lo)
    exact strip.clear r mem below cut (le_max_right _ _) ((max_lt lu lo).trans hi) span
  simp [Run.gapState, GapState.valid, exposed]

/-- The finite contacts of a mouth encode gaps on its geometric boundary
runs. An unbounded boundary has no gap code. -/
structure MouthEncodes (runs : List Run) (cut : Nat) (upper lower : Option Run) (rightward : Bool)
    (mouth : GluingCandidate.Mouth (word runs).length) : Prop where
  direction : mouth.rightward = rightward
  top : mouth.upper.map Fin.val = upper.bind (fun r => gapIndex r cut runs)
  bottom : mouth.lower.map Fin.val = lower.bind (fun r => gapIndex r cut runs)

private def sliceRays (left right : Nat) (boundary : Option Run) : Option (List Ray) :=
  boundary.map (fun r => (windowMarks r left right).map Prod.snd)

private theorem boundarySlice_of_encoding {runs : List Run} {left right : Nat} (valid : check runs = true)
    (lr : left ≤ right) (leftClear : ClearCut runs left) (rightClear : ClearCut runs right)
    {boundary : Option Run} (mem : ∀ r, boundary = some r → r ∈ runs)
    {a b : Option (Fin ((word runs).length + 1))}
    (ga : a.map Fin.val = boundary.bind (fun r => gapIndex r left runs))
    (gb : b.map Fin.val = boundary.bind (fun r => gapIndex r right runs)) :
    GluingCandidate.boundarySlice (word runs) a b = some (sliceRays left right boundary) := by
  cases boundary with
  | none => cases a <;> cases b <;> simp [GluingCandidate.boundarySlice, sliceRays] at ga gb ⊢
  | some r =>
    have rm := mem r rfl
    obtain ⟨i, hi⟩ := gapIndex_exists rm left
    obtain ⟨j, hj⟩ := gapIndex_exists rm right
    cases a with
    | none => simp [hi] at ga
    | some a =>
      cases b with
      | none => simp [hj] at gb
      | some b =>
        simp only [Option.map_some, Option.bind_some] at ga gb
        simp [GluingCandidate.boundarySlice, sliceRays, runSlice_eq valid rm lr
          (leftClear r rm) (rightClear r rm) ga.symm gb.symm, windowMarks]

private theorem readStrip_of_encoding {runs : List Run} {left right : Nat} (valid : check runs = true)
    (lr : left ≤ right) (leftClear : ClearCut runs left) (rightClear : ClearCut runs right)
    {top bottom : Option Run} (tm : ∀ r, top = some r → r ∈ runs)
    (bm : ∀ r, bottom = some r → r ∈ runs)
    {a b : GluingCandidate.Mouth (word runs).length}
    (encA : MouthEncodes runs left top bottom true a)
    (encB : MouthEncodes runs right top bottom false b) :
    GluingCandidate.readStrip (word runs) a b = some (sliceRays left right top, sliceRays left right bottom) := by
  simp [GluingCandidate.readStrip, encA.direction, encB.direction,
    boundarySlice_of_encoding valid lr leftClear rightClear tm encA.top encB.top,
    boundarySlice_of_encoding valid lr leftClear rightClear bm encA.bottom encB.bottom]

/-- A contact carries the measured prefix state. At the start or end of
the run the checker uses the corresponding endpoint rule. -/
def Run.EncodesGapState (runs : List Run) (r : Run) (cut endpoint : Nat)
    (state : Option GapState) : Prop :=
  match state with
  | none => cut = endpoint
  | some s => s = r.prefixState runs cut

private theorem Run.incoming_eq {runs : List Run} {r : Run} {cut : Nat} {state : Option GapState}
    (h : r.EncodesGapState runs cut r.left state) : state.getD GapState.initial = r.prefixState runs cut := by
  cases state with
  | none =>
    change cut = r.left at h
    rw [h, r.prefixState_initial]
    rfl
  | some state => exact h

/-- The actual word oracle accepts a finite geometric strip, including
strips that begin or end at an endpoint of their upper run. -/
theorem Facing.checkEncodedStrip {runs : List Run} {top bottom : Run} {left right : Nat}
    (face : Facing runs top bottom left right) (valid : check runs = true) (lr : left ≤ right)
    (leftClear : ClearCut runs left) (rightClear : ClearCut runs right)
    {a b : GluingCandidate.Mouth (word runs).length}
    (encA : MouthEncodes runs left (some top) (some bottom) true a)
    (encB : MouthEncodes runs right (some top) (some bottom) false b)
    {before after : Option GapState}
    (start : top.EncodesGapState runs left top.left before)
    (finish : top.EncodesGapState runs right top.right after) :
    GluingCandidate.checkFacingWithCoverage (word runs) a b before after = true := by
  have drawn := face.prefixTransition valid lr leftClear
  change checkFiniteTransition (top.prefixState runs left) (top.prefixState runs right)
    ((windowMarks top left right).map Prod.snd) ((windowMarks bottom left right).map Prod.snd) = true at drawn
  have read := readStrip_of_encoding valid lr leftClear rightClear
    (fun r h => Option.some.inj h ▸ face.top_mem) (fun r h => Option.some.inj h ▸ face.bottom_mem) encA encB
  rw [GluingCandidate.checkFacingWithCoverage, read]
  simp only [sliceRays, Option.map_some, Run.incoming_eq start]
  cases after with
  | none =>
    apply (checkFiniteAtEnd_iff ..).mpr
    have endpoint : right = top.right := finish
    exact ⟨_, (checkFiniteTransition_iff ..).mp drawn, by rw [endpoint]; exact top.prefixState_last valid face.top_mem⟩
  | some after =>
    have state : after = top.prefixState runs right := finish
    rw [state]
    exact drawn

/-- The word oracle accepts an exposed geometric strip with measured
prefix states or upper-run endpoints. -/
theorem ExposedBelow.checkEncodedStrip {runs : List Run} {top : Run} {left right : Nat}
    (strip : ExposedBelow runs top left right) (valid : check runs = true) (lr : left < right)
    (leftClear : ClearCut runs left) (rightClear : ClearCut runs right)
    {a b : GluingCandidate.Mouth (word runs).length}
    (encA : MouthEncodes runs left (some top) none true a)
    (encB : MouthEncodes runs right (some top) none false b)
    {before after : Option GapState}
    (start : top.EncodesGapState runs left top.left before)
    (finish : top.EncodesGapState runs right top.right after) :
    GluingCandidate.checkFacingWithCoverage (word runs) a b before after = true := by
  have read := readStrip_of_encoding valid (Nat.le_of_lt lr) leftClear rightClear
    (fun r h => Option.some.inj h ▸ strip.top_mem) (by simp) encA encB
  rw [GluingCandidate.checkFacingWithCoverage, read]
  simp only [sliceRays, Option.map_some, Option.map_none, Run.incoming_eq start,
    strip.prefixTransition valid lr leftClear]
  cases after with
  | none =>
    have endpoint : right = top.right := finish
    rw [endpoint]
    exact top.prefixState_last valid strip.top_mem
  | some after =>
    have state : after = top.prefixState runs right := finish
    rw [state]
    simp

/-- An unbounded upper boundary contributes no rays to match. -/
theorem checkEncodedStrip_unboundedAbove {runs : List Run} {left right : Nat}
    (valid : check runs = true) (lr : left ≤ right)
    (leftClear : ClearCut runs left) (rightClear : ClearCut runs right)
    {bottom : Option Run} (mem : ∀ r, bottom = some r → r ∈ runs)
    {a b : GluingCandidate.Mouth (word runs).length}
    (encA : MouthEncodes runs left none bottom true a)
    (encB : MouthEncodes runs right none bottom false b) (before after : Option GapState) :
    GluingCandidate.checkFacingWithCoverage (word runs) a b before after = true := by
  have read := readStrip_of_encoding valid lr leftClear rightClear (by simp) mem encA encB
  rw [GluingCandidate.checkFacingWithCoverage, read]
  rfl

end MapFolding.RayDiagram
