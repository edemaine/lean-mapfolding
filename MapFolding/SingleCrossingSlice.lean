import MapFolding.CenterlineDrawing
import MapFolding.RaySplice

/-! When a line crosses just one run, clipping separates the diagram
into a prefix and a suffix while preserving the centerline connections. -/

namespace MapFolding.RayDiagram

/-- Splitting a list at an element splits its adjacent pairs at that element. -/
theorem zip_tail_at_crossing {α : Type} (left right : List α) (m : α) :
    (left ++ m :: right).zip (left ++ m :: right).tail =
      (left ++ [m]).zip (left ++ [m]).tail ++ (m :: right).zip (m :: right).tail := by
  induction left with
  | nil => rfl
  | cons a left ih => cases left <;> simp_all

private theorem side_eq_of_uncrossed_run {r : Run} {atX : Nat}
    (separate : r.right < atX ∨ atX < r.left) : (r.start < atX ↔ r.finish < atX) := by
  unfold Run.left Run.right at separate
  omega

private theorem prefix_at_crossing {before : List Run} {r : Run} {atX : Nat}
    (meet : ∀ a b, (a, b) ∈ (before ++ [r]).zip (before ++ [r]).tail → a.finish = b.start)
    (apart : ∀ s ∈ before, s.right < atX ∨ atX < s.left) :
    ∀ s ∈ before, s.start < atX ↔ r.start < atX := by
  induction before with
  | nil => simp
  | cons a rest ih =>
    have tailMeet b c (mem : (b, c) ∈ (rest ++ [r]).zip (rest ++ [r]).tail) :=
      meet b c (by
        cases rest with
        | nil => simp at mem
        | cons b rest => exact List.mem_cons_of_mem _ mem)
    have tail := ih tailMeet (fun s hs => apart s (List.mem_cons_of_mem _ hs))
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · have same := side_eq_of_uncrossed_run (apart s List.mem_cons_self)
      cases rest with
      | nil =>
        have e := meet s r (by simp)
        exact same.trans (e ▸ Iff.rfl)
      | cons b rest =>
        have e := meet s b (by simp)
        rw [e] at same
        exact same.trans (tail b List.mem_cons_self)
    · exact tail s mem

private theorem suffix_at_crossing {after : List Run} {r : Run} {atX : Nat}
    (meet : ∀ a b, (a, b) ∈ (r :: after).zip (r :: after).tail → a.finish = b.start)
    (apart : ∀ s ∈ after, s.right < atX ∨ atX < s.left) :
    ∀ s ∈ after, s.start < atX ↔ r.finish < atX := by
  induction after generalizing r with
  | nil => simp
  | cons a rest ih =>
    have join := meet r a (by simp)
    have side := side_eq_of_uncrossed_run (apart a List.mem_cons_self)
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · rw [join]
    · refine (ih (r := a) ?_ (fun s hs => apart s (List.mem_cons_of_mem _ hs)) s mem).trans ?_
      · intro b c bc
        exact meet b c (List.mem_cons_of_mem _ bc)
      · rw [join]
        exact side.symm

/-- When only one run crosses a line, the runs before it are wholly on
its start side and the runs after it are wholly on its finish side. -/
theorem runs_on_sides_of_single_crossing {before after : List Run} {r : Run} {atX : Nat}
    (checked : check (before ++ r :: after) = true)
    (apart : ∀ s ∈ before ++ after, s.right < atX ∨ atX < s.left) :
    (∀ s ∈ before, if r.start < atX then s.right < atX else atX < s.left) ∧
      (∀ s ∈ after, if r.finish < atX then s.right < atX else atX < s.left) := by
  have pairs (a b) (mem : (a, b) ∈ (before ++ r :: after).zip (before ++ r :: after).tail) :
      a.finish = b.start := by
    have h := joins_of_check checked mem
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  have precedes := prefix_at_crossing (atX := atX) (before := before) (r := r)
    (fun a b mem => pairs a b (by rw [zip_tail_at_crossing]; exact List.mem_append_left _ mem))
    (fun s sm => apart s (List.mem_append_left _ sm))
  have follows := suffix_at_crossing (atX := atX) (after := after) (r := r)
    (fun a b mem => pairs a b (by rw [zip_tail_at_crossing]; exact List.mem_append_right _ mem))
    (fun s sm => apart s (List.mem_append_right _ sm))
  have side (s : Run) (sep : s.right < atX ∨ atX < s.left) {y : Nat}
      (same : s.start < atX ↔ y < atX) : if y < atX then s.right < atX else atX < s.left := by
    unfold Run.right Run.left at sep ⊢
    split <;> omega
  exact ⟨fun s sm => side s (apart s (List.mem_append_left _ sm)) (precedes s sm),
    fun s sm => side s (apart s (List.mem_append_right _ sm)) (follows s sm)⟩

private theorem zip_tail_prefix {α : Type} (front rear : List α) :
    front.zip front.tail ⊆ (front ++ rear).zip (front ++ rear).tail := by
  induction front with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      intro _ mem
      exact (List.mem_cons.mp mem).elim
        (fun e => List.mem_cons.mpr (Or.inl e)) (fun m => List.mem_cons_of_mem _ (ih m))

/-- A traversal crossing a line on precisely two runs returns to
its starting side. The intervening runs stay on the other side. -/
theorem runs_on_sides_of_two_crossings {pre middle post : List Run} {a b : Run} {line : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left) :
    a.forward ≠ b.forward ∧
      (∀ s ∈ pre ++ post, if a.forward then s.right < line else line < s.left) ∧
      ∀ s ∈ middle, if a.forward then line < s.left else s.right < line := by
  let full := pre ++ a :: (middle ++ b :: post)
  have meet (u v : Run) (edge : (u,v) ∈ full.zip full.tail) : u.finish = v.start := by
    have join := joins_of_check checked edge
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at join
    exact join.1.1
  have split : full.zip full.tail =
      (pre ++ [a]).zip (pre ++ [a]).tail ++
      (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail ++
      (b :: post).zip post := by
    have first := zip_tail_at_crossing pre (middle ++ b :: post) a
    have second := zip_tail_at_crossing (a :: middle) post b
    simpa only [full, List.cons_append, List.tail_cons, List.append_assoc] using
      first.trans (congrArg ((pre ++ [a]).zip (pre ++ [a]).tail ++ ·) second)
  have atPre (s : Run) (mem : s ∈ pre) : s.right < line ∨ line < s.left :=
    apart s (List.mem_append_left _ (List.mem_append_left _ mem))
  have atMiddle (s : Run) (mem : s ∈ middle) : s.right < line ∨ line < s.left :=
    apart s (List.mem_append_left _ (List.mem_append_right _ mem))
  have atPost (s : Run) (mem : s ∈ post) : s.right < line ∨ line < s.left :=
    apart s (List.mem_append_right _ mem)
  have firstMeet u v (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) :=
    meet u v (by rw [split]; exact List.mem_append_left _ (List.mem_append_left _ edge))
  have middleMeet u v (edge : (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail) :=
    meet u v (by rw [split]; exact List.mem_append_left _ (List.mem_append_right _ edge))
  have lastMeet u v (edge : (u,v) ∈ (b :: post).zip (b :: post).tail) :=
    meet u v (by rw [split]; exact List.mem_append_right _ edge)
  have headSide := prefix_at_crossing firstMeet atPre
  have tailSide := suffix_at_crossing lastMeet atPost
  have middleSide := suffix_at_crossing (after := middle) (r := a) (atX := line)
    (fun u v edge => middleMeet u v (zip_tail_prefix (a :: middle) [b] edge)) atMiddle
  have across : a.finish < line ↔ b.start < line := by
    cases mid : middle with
    | nil => rw [middleMeet a b (by simp [mid])]
    | cons m tail =>
      have same := prefix_at_crossing (before := m :: tail) (r := b) (atX := line)
        (fun u v edge => middleMeet u v (by simp only [mid]; exact List.mem_cons_of_mem _ edge))
        (fun s sm => atMiddle s (mid.symm ▸ sm)) m List.mem_cons_self
      rw [middleMeet a m (by simp [mid])]
      exact same
  have sameIf {s : Run} (bounds : s.right < line ∨ line < s.left)
      (starts : s.start < line ↔ a.start < line) :
      if a.forward then s.right < line else line < s.left := by
    unfold Run.left Run.right at aCross bounds ⊢
    cases dir : a.forward
    · have le : a.finish ≤ a.start := by simpa [Run.forward] using dir
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have lt : a.start < a.finish := of_decide_eq_true dir
      simp only [ite_true]
      omega
  have opposite : a.forward ≠ b.forward := by
    intro equal
    unfold Run.left Run.right at aCross bCross
    unfold Run.forward at equal
    have same : a.start < a.finish ↔ b.start < b.finish := by
      simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp equal
    omega
  have sameEnds : b.finish < line ↔ a.start < line := by
    unfold Run.left Run.right at aCross bCross
    omega
  refine ⟨opposite, ?_, ?_⟩
  · intro s sm
    rcases List.mem_append.mp sm with before | after
    · exact sameIf (atPre s before) (headSide s before)
    · exact sameIf (atPost s after) ((tailSide s after).trans sameEnds)
  · intro s sm
    have bounds := atMiddle s sm
    have starts := middleSide s sm
    unfold Run.left Run.right at aCross bounds ⊢
    cases dir : a.forward
    · have le : a.finish ≤ a.start := by simpa [Run.forward] using dir
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have lt : a.start < a.finish := of_decide_eq_true dir
      simp only [ite_true]
      omega

/-- Clipping inside known run bounds leaves the run unchanged. -/
theorem Run.clipped_eq_self_of_bounds {r : Run} {lo hi : Nat}
    (ordered : r.wellOrdered = true) (inside : lo ≤ r.left ∧ r.right ≤ hi) :
    r.clipped lo hi = r := by
  have filtered : r.marks.filter (fun m => lo < m.1 && m.1 < hi) = r.marks := by
    apply List.filter_eq_self.mpr
    intro m mm
    have pos := r.mark_inside ordered mm
    simp [inside.1.trans_lt pos.1, pos.2.trans_le inside.2]
  unfold Run.clipped
  rw [Nat.max_eq_right inside.1, Nat.min_eq_right inside.2, filtered]
  cases forward : r.forward
  · have dir := show r.finish ≤ r.start by simpa [Run.forward] using forward
    cases r
    simp [Run.left, Run.right, Nat.min_eq_right dir, Nat.max_eq_left dir]
  · have dir := show r.start ≤ r.finish by
      have lt : r.start < r.finish := by simpa [Run.forward] using forward
      exact lt.le
    cases r
    simp [Run.left, Run.right, Nat.min_eq_left dir, Nat.max_eq_right dir]

/-- Clipping a window containing the start of a uniquely crossing run
retains its preceding runs and shortens only that run. Clipping the
other window retains the following runs. -/
theorem slice_eq_of_single_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right)
    (within : ∀ s ∈ pre ++ r :: post, lo ≤ s.left ∧ s.right ≤ hi)
    (apart : ∀ s ∈ pre ++ post, s.right < line ∨ line < s.left) :
    let first := if r.start < line then (lo, line) else (line, hi)
    let second := if r.start < line then (line, hi) else (lo, line)
    slice (pre ++ r :: post) first.1 first.2 = pre ++ [r.clipped first.1 first.2] ∧
      slice (pre ++ r :: post) second.1 second.2 = r.clipped second.1 second.2 :: post := by
  have sides := runs_on_sides_of_single_crossing checked apart
  have rm : r ∈ pre ++ r :: post := List.mem_append_right _ List.mem_cons_self
  have original := ordered_of_check checked
  have subWindow (rs : List Run) {a b : Nat} (sub : rs ⊆ pre ++ r :: post)
      (inside : ∀ s ∈ rs, a ≤ s.left ∧ s.right ≤ b) : slice rs a b = rs := by
    unfold slice
    have keep : rs.filter (fun s : Run => max a s.left < min b s.right) = rs := by
      apply List.filter_eq_self.mpr
      intro s sm
      have bound := inside s sm
      have width := s.start_ne_finish (List.all_eq_true.mp original s (sub sm))
      have lt : s.left < s.right := by unfold Run.left Run.right; omega
      simp [Nat.max_eq_right bound.1, Nat.min_eq_right bound.2, lt]
    rw [keep]
    calc
      rs.map (fun s => s.clipped a b) = rs.map id := List.map_congr_left (fun s sm =>
        s.clipped_eq_self_of_bounds (List.all_eq_true.mp original s (sub sm)) (inside s sm))
      _ = rs := List.map_id _
  have exclude (rs : List Run) {a b : Nat} (outside : ∀ s ∈ rs, s.right ≤ a ∨ b ≤ s.left) :
      slice rs a b = [] := by
    have rejects : rs.filter (fun s : Run => max a s.left < min b s.right) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s sm h
      have impossible := outside s sm
      have pos : max a s.left < min b s.right := of_decide_eq_true h
      omega
    simp only [slice, rejects, List.map_nil]
  have distribution (as bs : List Run) (a b : Nat) : slice (as ++ bs) a b = slice as a b ++ slice bs a b := by
    simp [slice, List.filter_append]
  have sliceCons (a b : Nat) : slice (r :: post) a b = slice [r] a b ++ slice post a b :=
    distribution [r] post a b
  have leftPiece : slice [r] lo line = [r.clipped lo line] := by
    have bound := within r rm
    have pos : max lo r.left < min line r.right := by omega
    simp only [slice, List.filter_cons, pos, decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil]
  have rightPiece : slice [r] line hi = [r.clipped line hi] := by
    have bound := within r rm
    have pos : max line r.left < min hi r.right := by omega
    simp only [slice, List.filter_cons, pos, decide_true, ite_true, List.filter_nil, List.map_cons, List.map_nil]
  have preMem : pre ⊆ pre ++ r :: post := fun _ m => List.mem_append_left _ m
  have postMem : post ⊆ pre ++ r :: post := fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m)
  change _ ∧ _
  by_cases head : r.start < line
  · have tail : ¬ r.finish < line := by unfold Run.right at cross; omega
    have preLeft (s : Run) (sm : s ∈ pre) : s.right < line := by simpa [head] using sides.1 s sm
    have postRight (s : Run) (sm : s ∈ post) : line < s.left := by simpa [tail] using sides.2 s sm
    simp only [head, ite_true, distribution, sliceCons]
    rw [subWindow pre preMem (fun s sm => ⟨(within _ (preMem sm)).1, (preLeft s sm).le⟩),
      exclude post (fun s sm => Or.inr (postRight s sm).le), leftPiece,
      exclude pre (fun s sm => Or.inl (preLeft s sm).le),
      subWindow post postMem (fun s sm => ⟨(postRight s sm).le, (within _ (postMem sm)).2⟩), rightPiece]
    simp
  · have tail : r.finish < line := by unfold Run.left at cross; omega
    have preRight (s : Run) (sm : s ∈ pre) : line < s.left := by simpa [head] using sides.1 s sm
    have postLeft (s : Run) (sm : s ∈ post) : s.right < line := by simpa [tail] using sides.2 s sm
    simp only [head, ite_false, distribution, sliceCons]
    rw [subWindow pre preMem (fun s sm => ⟨(preRight s sm).le, (within _ (preMem sm)).2⟩),
      exclude post (fun s sm => Or.inl (postLeft s sm).le), rightPiece,
      exclude pre (fun s sm => Or.inr (preRight s sm).le),
      subWindow post postMem (fun s sm => ⟨(within _ (postMem sm)).1, (postLeft s sm).le⟩), leftPiece]
    simp

/-- Clipping at the single crossing preserves the stations and turns
in each piece and introduces one new terminal point in each. -/
theorem RunConnections.slice_at_single_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (checked : RayDiagram.check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right)
    (within : ∀ s ∈ pre ++ r :: post, lo ≤ s.left ∧ s.right ≤ hi)
    (apart : ∀ s ∈ pre ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ r :: post))
    (clear : ClearCut (pre ++ r :: post) line) :
    RunConnections (slice (pre ++ r :: post) lo line) ∧
      RunConnections (slice (pre ++ r :: post) line hi) := by
  let runs := pre ++ r :: post
  let a := if r.start < line then lo else line
  let b := if r.start < line then line else hi
  let c := if r.start < line then line else lo
  let d := if r.start < line then hi else line
  let front := slice runs a b
  let rear := slice runs c d
  have old := RunConnections.of_check checked
  have shapes : front = pre ++ [r.clipped a b] ∧ rear = r.clipped c d :: post := by
    have h := slice_eq_of_single_crossing checked cross within apart
    by_cases start : r.start < line <;> simpa [front, rear, runs, a, b, c, d, start] using h
  have rm : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have bounds := within r rm
  have rfront : max a r.left < min b r.right := by dsimp [a, b]; split <;> omega
  have rrear : max c r.left < min d r.right := by dsimp [c, d]; split <;> omega
  have sides := runs_on_sides_of_single_crossing checked apart
  have frontMem : pre ⊆ runs := fun _ m => List.mem_append_left _ m
  have rearMem : post ⊆ runs := fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m)
  have pBounds (s : Run) (sm : s ∈ pre) : a ≤ s.left ∧ s.right ≤ b := by
    have range := within s (frontMem sm)
    have side := sides.1 s sm
    by_cases start : r.start < line <;> simp [a, b, start] at side ⊢ <;> omega
  have qBounds (s : Run) (sm : s ∈ post) : c ≤ s.left ∧ s.right ≤ d := by
    have range := within s (rearMem sm)
    have side := sides.2 s sm
    dsimp [c, d]
    change (if r.start < line then line else lo) ≤ s.left ∧ s.right ≤ (if r.start < line then hi else line)
    unfold Run.left Run.right at cross
    by_cases start : r.start < line
    · have finish : ¬ r.finish < line := by omega
      simp only [start, ite_true, finish, ite_false] at side ⊢
      omega
    · have finish : r.finish < line := by omega
      simp only [start, ite_false, finish, ite_true] at side ⊢
      omega
  have frontEnd : (r.clipped a b).start = r.start ∧ (r.clipped a b).finish = line := by
    unfold Run.left Run.right at cross bounds
    by_cases start : r.start < line
    · have dir : r.start < r.finish := by omega
      simp [a, b, start, Run.clipped, Run.forward, dir, Run.left, Run.right,
        Nat.min_eq_left dir.le, Nat.max_eq_right dir.le,
        Nat.max_eq_right (show lo ≤ r.start by omega), Nat.min_eq_left (show line ≤ r.finish by omega)]
    · have dir : r.finish < r.start := by omega
      simp [a, b, start, Run.clipped, Run.forward, dir.not_gt, Run.left, Run.right,
        Nat.min_eq_right dir.le, Nat.max_eq_left dir.le,
        Nat.max_eq_left (show r.finish ≤ line by omega), Nat.min_eq_right (show r.start ≤ hi by omega)]
  have rearEnd : (r.clipped c d).start = line ∧ (r.clipped c d).finish = r.finish := by
    unfold Run.left Run.right at cross bounds
    by_cases start : r.start < line
    · have dir : r.start < r.finish := by omega
      simp [c, d, start, Run.clipped, Run.forward, dir, Run.left, Run.right,
        Nat.min_eq_left dir.le, Nat.max_eq_right dir.le,
        Nat.max_eq_left start.le, Nat.min_eq_right (show r.finish ≤ hi by omega)]
    · have dir : r.finish < r.start := by omega
      simp [c, d, start, Run.clipped, Run.forward, dir.not_gt, Run.left, Run.right,
        Nat.min_eq_right dir.le, Nat.max_eq_left dir.le,
        Nat.max_eq_right (show lo ≤ r.finish by omega), Nat.min_eq_left (show line ≤ r.start by omega)]
  have stationsFront : stationAbscissas front = (stationAbscissas runs).take (pre.length + 1) ++ [line] := by
    rw [shapes.1]
    cases pre <;> simp [runs, stationAbscissas, frontEnd]
  have stationsRear : stationAbscissas rear = line :: (stationAbscissas runs).drop (pre.length + 1) := by
    rw [shapes.2]
    cases pre <;> simp [runs, stationAbscissas, rearEnd]
  have marks {l u : Nat} {s : Run} (sm : s ∈ slice runs l u) {m : RayMatching.Mark} (mm : m ∈ s.marks) :
      m.1 ≠ line ∧ m.1 ∉ stationAbscissas runs := by
    obtain ⟨s, previousRun, _, rfl⟩ := mem_slice.mp sm
    rw [Run.clipped_marks] at mm
    have previous := List.mem_of_mem_filter mm
    exact ⟨clear s previousRun m previous, old.marks s previousRun m previous⟩
  have fstMem {pref : List Run} {u v : Run} (pair : (u, v) ∈ (pref ++ [r]).zip (pref ++ [r]).tail) : u ∈ pref := by
    induction pref with
    | nil => simp at pair
    | cons s rest ih =>
      cases rest with
      | nil => simp_all
      | cons t rest =>
        rcases List.mem_cons.mp pair with h | h
        · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst h))
        · exact List.mem_cons_of_mem _ (ih h)
  have sndMem {u v : Run} (pair : (u, v) ∈ (r :: post).zip (r :: post).tail) : v ∈ post :=
    (List.of_mem_zip pair).2
  have mapUnchanged {rs : List Run} {l u : Nat} (sub : rs ⊆ runs)
      (kept : ∀ s ∈ rs, l ≤ s.left ∧ s.right ≤ u) : rs.map (fun s => s.clipped l u) = rs := by
    calc
      _ = rs.map id := List.map_congr_left (fun s sm =>
        s.clipped_eq_self_of_bounds (List.all_eq_true.mp (ordered_of_check checked) s (sub sm)) (kept s sm))
      _ = rs := List.map_id _
  have frontMap : front = (pre ++ [r]).map (fun s => s.clipped a b) := by
    rw [shapes.1, List.map_append, mapUnchanged frontMem pBounds, List.map_singleton]
  have rearMap : rear = (r :: post).map (fun s => s.clipped c d) := by
    rw [shapes.2, List.map_cons, mapUnchanged rearMem qBounds]
  have positive {s : Run} {l u : Nat} (sm : s ∈ runs) (kept : l ≤ s.left ∧ s.right ≤ u) :
      max l s.left < min u s.right := by
    have ne := s.start_ne_finish (List.all_eq_true.mp (ordered_of_check checked) s sm)
    unfold Run.left Run.right at kept ⊢
    omega
  have frontConnections : RunConnections front := by
    constructor
    · rw [stationsFront]
      exact List.nodup_append.mpr ⟨(List.take_sublist _ _).nodup old.stations, by simp,
        fun _ hx _ hy eq => fresh ((eq.trans (List.mem_singleton.mp hy)) ▸ List.mem_of_mem_take hx)⟩
    · intro u v joined
      rw [frontMap, ← List.map_tail, List.zip_map] at joined
      obtain ⟨⟨u₀, v₀⟩, pair, eq⟩ := List.mem_map.mp joined
      cases eq
      have orig : (u₀, v₀) ∈ runs.zip runs.tail := by dsimp [runs]; rw [zip_tail_at_crossing]; exact List.mem_append_left _ pair
      have preU := fstMem pair
      have edge := pBounds u₀ preU
      have endBound : a ≤ u₀.finish ∧ u₀.finish ≤ b := by unfold Run.left Run.right at edge; omega
      have posV : max a v₀.left < min b v₀.right := by
        have mem := (List.of_mem_zip pair).2
        rcases List.mem_append.mp (List.mem_of_mem_tail mem) with hv | hv
        · exact positive (frontMem hv) (pBounds v₀ hv)
        · exact (List.mem_singleton.mp hv).symm ▸ rfront
      exact joins_slice_of_positive checked orig endBound.1 endBound.2
        (positive (frontMem preU) edge) posV
    · intro s sm m mm hm
      have info := marks sm mm
      rw [stationsFront] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact info.2 (List.mem_of_mem_take hm)
      · exact info.1 (List.mem_singleton.mp hm)
  have rearConnections : RunConnections rear := by
    constructor
    · rw [stationsRear, List.nodup_cons]
      exact ⟨fun h => fresh (List.mem_of_mem_drop h), (List.drop_sublist _ _).nodup old.stations⟩
    · intro u v joined
      rw [rearMap, ← List.map_tail, List.zip_map] at joined
      obtain ⟨⟨u₀, v₀⟩, pair, eq⟩ := List.mem_map.mp joined
      cases eq
      have orig : (u₀, v₀) ∈ runs.zip runs.tail := by dsimp [runs]; rw [zip_tail_at_crossing]; exact List.mem_append_right _ pair
      have postV := sndMem pair
      have edge := qBounds v₀ postV
      have join := old.connectors u₀ v₀ orig
      simp only [joins, Bool.and_eq_true, beq_iff_eq] at join
      have endBound : c ≤ u₀.finish ∧ u₀.finish ≤ d := by
        rw [join.1.1]
        unfold Run.left Run.right at edge
        omega
      have posU : max c u₀.left < min d u₀.right :=
        (List.mem_cons.mp (List.of_mem_zip pair).1).elim
          (fun eq => eq.symm ▸ rrear) (fun h => positive (rearMem h) (qBounds u₀ h))
      exact joins_slice_of_positive checked orig endBound.1 endBound.2 posU
        (positive (rearMem postV) edge)
    · intro s sm m mm hm
      have info := marks sm mm
      rw [stationsRear] at hm
      exact (List.mem_cons.mp hm).elim info.1 (fun h => info.2 (List.mem_of_mem_drop h))
  by_cases start : r.start < line
  · exact ⟨by simpa [front, a, b, runs, start] using frontConnections,
      by simpa [rear, c, d, runs, start] using rearConnections⟩
  · exact ⟨by simpa [rear, c, d, runs, start] using rearConnections,
      by simpa [front, a, b, runs, start] using frontConnections⟩

private theorem filter_in_traversal_order {α : Type} (sendFirst : α → Bool) (xs : List α)
    (ordered : xs.Pairwise fun a b => sendFirst b = true → sendFirst a = true) :
    xs.filter sendFirst ++ xs.filter (fun m => !sendFirst m) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp ordered
    cases ha : sendFirst a
    · have empty : rest.filter sendFirst = [] :=
        List.filter_eq_nil_iff.mpr (fun b bm yes => Bool.noConfusion (ha.symm.trans (ahead b bm yes)))
      have all : rest.filter (fun m => !sendFirst m) = rest := by
        apply List.filter_eq_self.mpr
        intro b bm
        have no : sendFirst b = false := Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (ha.symm.trans (ahead b bm yes)))
        simp [no]
      simp [ha, empty, all]
    · simp [ha, ih tail]

/-- Splice the two clipped pieces of one run in traversal order to
recover the original run. -/
theorem Run.splice_clipped_in_traversal_order {r : Run} {lo line hi : Nat}
    (ordered : r.wellOrdered = true) (cross : r.left < line ∧ line < r.right)
    (within : lo ≤ r.left ∧ r.right ≤ hi) (clear : ∀ m ∈ r.marks, m.1 ≠ line) :
    let front := if r.start < line then r.clipped lo line else r.clipped line hi
    let rear := if r.start < line then r.clipped line hi else r.clipped lo line
    front.splice rear = r := by
  have sorted := r.pointsLeftToRight_increasing ordered
  rw [Run.pointsLeftToRight_eq, List.pairwise_cons] at sorted
  have marks := (List.pairwise_append.mp sorted.2).1
  rw [List.pairwise_map] at marks
  have filterLeft : (r.clipped lo line).marks = r.marks.filter (fun m => m.1 < line) := by
    rw [Run.clipped_marks]
    exact List.filter_congr (fun m mm => by simp [within.1.trans_lt (r.mark_inside ordered mm).1])
  have filterRight : (r.clipped line hi).marks = r.marks.filter (fun m => line < m.1) := by
    rw [Run.clipped_marks]
    exact List.filter_congr (fun m mm => by simp [(r.mark_inside ordered mm).2.trans_le within.2])
  have negLeft : r.marks.filter (fun m => !decide (m.1 < line)) = r.marks.filter (fun m => line < m.1) := by
    apply List.filter_congr
    intro m hm
    have ne := clear m hm
    cases Nat.lt_or_ge m.1 line with
    | inl h => simp [h, h.not_gt]
    | inr h =>
      have lt : line < m.1 := by omega
      simp [lt, lt.not_gt]
  have negRight : r.marks.filter (fun m => !decide (line < m.1)) = r.marks.filter (fun m => m.1 < line) := by
    apply List.filter_congr
    intro m hm
    have ne := clear m hm
    cases Nat.lt_or_ge line m.1 with
    | inl h => simp [h, h.not_gt]
    | inr h =>
      have lt : m.1 < line := by omega
      simp [lt, lt.not_gt]
  unfold Run.left Run.right at cross within
  by_cases head : r.start < line
  · have direction : r.start < r.finish := by omega
    have forward : r.forward = true := by simp [Run.forward, direction]
    have asc : r.marks.Pairwise fun a b => a.1 < b.1 := by simpa [Run.marksLeftToRight, forward] using marks
    have split := filter_in_traversal_order (fun m : RayMatching.Mark => m.1 < line) r.marks
      (asc.imp (fun h yes => decide_eq_true (h.trans (of_decide_eq_true yes))))
    rw [negLeft] at split
    have start : (r.clipped lo line).start = r.start := by
      simp [Run.clipped, forward, Run.left, Nat.min_eq_left direction.le,
        Nat.max_eq_right (show lo ≤ r.start by omega)]
    have finish : (r.clipped line hi).finish = r.finish := by
      simp [Run.clipped, forward, Run.right, Nat.max_eq_right direction.le,
        Nat.min_eq_right (show r.finish ≤ hi by omega)]
    simp only [head, ite_true, Run.splice, start, finish,
      Run.clipped_height, filterLeft, filterRight, split]
  · have direction : r.finish < r.start := by omega
    have forward : r.forward = false := by simp [Run.forward, direction.not_gt]
    have desc : r.marks.Pairwise fun a b => b.1 < a.1 := List.pairwise_reverse.mp
      (by simpa [Run.marksLeftToRight, forward] using marks)
    have split := filter_in_traversal_order (fun m : RayMatching.Mark => line < m.1) r.marks
      (desc.imp (fun h yes => decide_eq_true ((of_decide_eq_true yes).trans h)))
    rw [negRight] at split
    have start : (r.clipped line hi).start = r.start := by
      simp [Run.clipped, forward, Run.right, Nat.max_eq_left direction.le,
        Nat.min_eq_right (show r.start ≤ hi by omega)]
    have finish : (r.clipped lo line).finish = r.finish := by
      simp [Run.clipped, forward, Run.left, Nat.min_eq_right direction.le,
        Nat.max_eq_right (show lo ≤ r.finish by omega)]
    simp only [head, ite_false, Run.splice, start, finish,
      Run.clipped_height, filterLeft, filterRight, split]

/-- Reading the two slices in traversal order recovers the original
word, since dividing the crossing run inserts no marked junction. -/
theorem word_slice_append_of_single_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right)
    (within : ∀ s ∈ pre ++ r :: post, lo ≤ s.left ∧ s.right ≤ hi)
    (apart : ∀ s ∈ pre ++ post, s.right < line ∨ line < s.left)
    (clear : ClearCut (pre ++ r :: post) line) :
    let first := if r.start < line then (lo, line) else (line, hi)
    let second := if r.start < line then (line, hi) else (lo, line)
    word (pre ++ r :: post) =
      word (slice (pre ++ r :: post) first.1 first.2) ++ word (slice (pre ++ r :: post) second.1 second.2) := by
  let a := if r.start < line then r.clipped lo line else r.clipped line hi
  let b := if r.start < line then r.clipped line hi else r.clipped lo line
  have rm : r ∈ pre ++ r :: post := List.mem_append_right _ List.mem_cons_self
  have joined : a.splice b = r := Run.splice_clipped_in_traversal_order
    (List.all_eq_true.mp (ordered_of_check checked) r rm) cross (within r rm) (fun m mm => clear r rm m mm)
  have equalHeight : a.height = b.height := by by_cases h : r.start < line <;> simp [a, b, h]
  have read := word_splice pre post equalHeight
  rw [joined] at read
  have slices := slice_eq_of_single_crossing checked cross within apart
  dsimp only at slices ⊢
  rw [slices.1, slices.2]
  by_cases start : r.start < line <;> simpa [a, b, start] using read

/-- Splicing equal-height runs replaces the final and initial gaps at
their join by one gap. Every other gap retains its traversal data. -/
theorem traversal_data_of_splice (pre post : List Run) {a b : Run} {line : Nat}
    (height : a.height = b.height) (meet : a.finish = line ∧ b.start = line) :
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ a.splice b :: post) = prefixData ++ (a.height, start, finish) :: suffixData ∧
      data (pre ++ [a]) = prefixData ++ [(a.height, start, line)] ∧
      data (b :: post) = (a.height, line, finish) :: suffixData := by
  let r := a.splice b
  have rh : r.height = a.height := rfl
  let beginPoints := a.start :: a.marks.map Prod.fst
  let endPoints := b.marks.map Prod.fst ++ [b.finish]
  have beginNonempty : beginPoints ≠ [] := by simp [beginPoints]
  have endNonempty : endPoints ≠ [] := by simp [endPoints]
  let start := beginPoints.getLast beginNonempty
  let finish := endPoints.head endNonempty
  have beginEq : beginPoints = beginPoints.dropLast ++ [start] := (List.dropLast_append_getLast beginNonempty).symm
  have headTail (xs : List Nat) (ne : xs ≠ []) : xs = xs.head ne :: xs.tail := by
    cases xs with
    | nil => contradiction
    | cons => rfl
  have endEq : endPoints = finish :: endPoints.tail := headTail endPoints endNonempty
  have oldPoints : r.points = beginPoints.dropLast ++ start :: finish :: endPoints.tail := by
    have old : r.points = beginPoints ++ endPoints := by
      simp [r, Run.splice, Run.points, beginPoints, endPoints, List.append_assoc]
    calc
      r.points = beginPoints ++ endPoints := old
      _ = _ := by rw (occs := .pos [1]) [beginEq, endEq]; simp
  have firstPoints : a.points = beginPoints.dropLast ++ start :: [line] := by
    have eq : a.points = beginPoints ++ [line] := by simp [Run.points, beginPoints, meet.1]
    calc
      a.points = beginPoints ++ [line] := eq
      _ = _ := by rw (occs := .pos [1]) [beginEq]; simp
  have lastPoints : b.points = line :: finish :: endPoints.tail := by
    have eq : b.points = line :: endPoints := by simp [Run.points, endPoints, meet.2]
    exact eq.trans (congrArg (List.cons line) endEq)
  let data (s : Run) := (s.points.zip s.points.tail).map (s.height, ·)
  let prefixData := pre.flatMap data ++
    ((beginPoints.dropLast ++ [start]).zip (beginPoints.dropLast ++ [start]).tail).map (r.height, ·)
  let suffixData := ((finish :: endPoints.tail).zip endPoints.tail).map (r.height, ·) ++
    post.flatMap data
  refine ⟨prefixData, suffixData, start, finish, ?_, ?_, ?_⟩
  · dsimp only
    rw [Segment.all_traversalData]
    change (pre ++ r :: post).flatMap data = _
    have gaps : data r =
        ((beginPoints.dropLast ++ [start]).zip (beginPoints.dropLast ++ [start]).tail).map (r.height, ·) ++
          (r.height, start, finish) :: ((finish :: endPoints.tail).zip endPoints.tail).map (r.height, ·) := by
      dsimp only [data]
      rw [oldPoints, zip_tail_at_crossing beginPoints.dropLast (finish :: endPoints.tail) start]
      simp
    simp [prefixData, suffixData, gaps, List.append_assoc, rh]
  · dsimp only
    rw [Segment.all_traversalData]
    change (pre ++ [a]).flatMap data = _
    have gaps : data a =
        ((beginPoints.dropLast ++ [start]).zip (beginPoints.dropLast ++ [start]).tail).map (r.height, ·) ++
          [(r.height, start, line)] := by
      dsimp only [data]
      rw [firstPoints, zip_tail_at_crossing beginPoints.dropLast [line] start]
      simp [rh]
    simp [prefixData, gaps, List.append_assoc, rh]
  · dsimp only
    rw [Segment.all_traversalData]
    change (b :: post).flatMap data = _
    simp only [suffixData, List.flatMap_cons, data, lastPoints, List.tail_cons, List.zip_cons_cons, List.map_cons,
      List.cons_append, rh, ← height]

/-- At a single crossing, the traversal data is cut at just one gap.
The last gap of the prefix ends at the cut, and the first gap of the
suffix starts there. All other gaps retain their heights and endpoints. -/
theorem traversal_data_of_single_crossing {pre post : List Run} {r : Run} {lo line hi : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right)
    (within : ∀ s ∈ pre ++ r :: post, lo ≤ s.left ∧ s.right ≤ hi)
    (apart : ∀ s ∈ pre ++ post, s.right < line ∨ line < s.left)
    (clear : ClearCut (pre ++ r :: post) line) :
    let first := if r.start < line then (lo, line) else (line, hi)
    let second := if r.start < line then (line, hi) else (lo, line)
    let data := fun (runs : List Run) => (Segment.all runs).map (fun s => (s.run.height, s.traversalEndpoints))
    ∃ (prefixData suffixData : List (Nat × Nat × Nat)) (start finish : Nat),
      data (pre ++ r :: post) = prefixData ++ (r.height, start, finish) :: suffixData ∧
      data (slice (pre ++ r :: post) first.1 first.2) = prefixData ++ [(r.height, start, line)] ∧
      data (slice (pre ++ r :: post) second.1 second.2) = (r.height, line, finish) :: suffixData := by
  let first := if r.start < line then (lo, line) else (line, hi)
  let second := if r.start < line then (line, hi) else (lo, line)
  let a := r.clipped first.1 first.2
  let b := r.clipped second.1 second.2
  have rm : r ∈ pre ++ r :: post := List.mem_append_right _ List.mem_cons_self
  have joined : a.splice b = r := by
    have splice := Run.splice_clipped_in_traversal_order
      (List.all_eq_true.mp (ordered_of_check checked) r rm) cross (within r rm) (fun m mm => clear r rm m mm)
    by_cases before : r.start < line <;> simpa [a, b, first, second, before] using splice
  have heightA : a.height = r.height := Run.clipped_height ..
  have heightB : b.height = r.height := Run.clipped_height ..
  have meet : a.finish = line ∧ b.start = line := by
    have h := cross
    unfold Run.left Run.right at h
    by_cases before : r.start < line
    · have forward : r.forward = true := by simp [Run.forward]; omega
      simp [a, b, first, second, before, Run.clipped, forward,
        Nat.min_eq_left cross.2.le, Nat.max_eq_left cross.1.le]
    · have forward : r.forward = false := by simp [Run.forward]; omega
      simp [a, b, first, second, before, Run.clipped, forward,
        Nat.min_eq_left cross.2.le, Nat.max_eq_left cross.1.le]
  have shape := slice_eq_of_single_crossing checked cross within apart
  change slice (pre ++ r :: post) first.1 first.2 = pre ++ [a] ∧
    slice (pre ++ r :: post) second.1 second.2 = b :: post at shape
  obtain ⟨prefixData, suffixData, start, finish, full, left, right⟩ :=
    traversal_data_of_splice pre post (heightA.trans heightB.symm) meet
  dsimp only
  rw [shape.1, shape.2]
  rw [joined, heightA] at full
  rw [heightA] at left right
  exact ⟨prefixData, suffixData, start, finish, full, left, right⟩

private theorem junctionAbscissas_mem_points {runs : List Run} {x : Nat}
    (member : x ∈ junctionAbscissas runs) : ∃ r ∈ runs, x ∈ r.points := by
  induction runs with
  | nil => simp [junctionAbscissas] at member
  | cons r rest ih =>
    rcases List.mem_append.mp member with fromHead | fromTail
    · rcases List.mem_append.mp fromHead with mark | finish
      · exact ⟨r, List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_append_left _ mark)⟩
      · have eq : x = r.finish := by cases rest <;> simp_all
        exact ⟨r, List.mem_cons_self, eq.symm ▸ (show r.finish ∈ r.points by simp [Run.points])⟩
    · obtain ⟨s, sm, point⟩ := ih fromTail
      exact ⟨s, List.mem_cons_of_mem _ sm, point⟩

private theorem junctionAbscissas_append_cons (pre post : List Run) (r : Run) :
    junctionAbscissas (pre ++ r :: post) =
      pre.flatMap (fun s => s.marks.map Prod.fst ++ [s.finish]) ++ junctionAbscissas (r :: post) := by
  induction pre with
  | nil => rfl
  | cons s pre ih =>
    have split : junctionAbscissas (s :: (pre ++ r :: post)) =
        (s.marks.map Prod.fst ++ [s.finish]) ++ junctionAbscissas (pre ++ r :: post) := by
      cases pre <;> rfl
    rw [List.cons_append, split, ih]
    simp [List.append_assoc]

/-- The first slice reads exactly the junctions on the start side of
the crossing run, in their original traversal order. -/
theorem junctionAbscissas_first_slice {pre post : List Run} {r : Run} {lo line hi : Nat}
    (checked : check (pre ++ r :: post) = true)
    (cross : r.left < line ∧ line < r.right)
    (within : ∀ s ∈ pre ++ r :: post, lo ≤ s.left ∧ s.right ≤ hi)
    (apart : ∀ s ∈ pre ++ post, s.right < line ∨ line < s.left) :
    let first := if r.start < line then (lo, line) else (line, hi)
    let onStart (x : Nat) : Bool := if r.start < line then x < line else line < x
    junctionAbscissas (slice (pre ++ r :: post) first.1 first.2) =
      (junctionAbscissas (pre ++ r :: post)).filter onStart := by
  dsimp only
  let first := if r.start < line then (lo, line) else (line, hi)
  let onStart (x : Nat) : Bool := if r.start < line then x < line else line < x
  change junctionAbscissas (slice (pre ++ r :: post) first.1 first.2) =
    (junctionAbscissas (pre ++ r :: post)).filter onStart
  have shape : slice (pre ++ r :: post) first.1 first.2 = pre ++ [r.clipped first.1 first.2] :=
    (slice_eq_of_single_crossing checked cross within apart).1
  rw [shape, junctionAbscissas_append_cons, junctionAbscissas_append_cons, List.filter_append]
  have sides := runs_on_sides_of_single_crossing checked apart
  have pt (s : Run) (sm : s ∈ pre ++ r :: post) {x} (hx : x ∈ s.points) : s.left ≤ x ∧ x ≤ s.right :=
    s.point_between_edges (List.all_eq_true.mp (ordered_of_check checked) s sm) hx
  have firstSide : (pre.flatMap (fun s => s.marks.map Prod.fst ++ [s.finish])).filter onStart =
      pre.flatMap (fun s => s.marks.map Prod.fst ++ [s.finish]) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨s, sm, point⟩ := List.mem_flatMap.mp hx
    have bound := pt s (List.mem_append_left _ sm) (List.mem_cons_of_mem _ point)
    have side := sides.1 s sm
    by_cases h : r.start < line
    · have sl : s.right < line := by simpa [h] using side
      simp [onStart, h, bound.2.trans_lt sl]
    · have sl : line < s.left := by simpa [h] using side
      simp [onStart, h, sl.trans_le bound.1]
  have finishes : onStart r.finish = false := by
    unfold Run.left Run.right at cross
    by_cases h : r.start < line
    · have gt : ¬ r.finish < line := by omega
      simp [onStart, h, gt]
    · have lt : ¬ line < r.finish := by omega
      simp [onStart, h, lt]
  have later : (junctionAbscissas post).filter onStart = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx atStart
    obtain ⟨s, sm, point⟩ := junctionAbscissas_mem_points hx
    have bound := pt s (List.mem_append_right _ (List.mem_cons_of_mem _ sm)) point
    have side := sides.2 s sm
    unfold Run.left Run.right at cross
    by_cases h : r.start < line
    · have gt : ¬ r.finish < line := by omega
      have sl : line < s.left := by simpa [gt] using side
      have atX : x < line := by simpa [onStart, h] using atStart
      omega
    · have lt : r.finish < line := by omega
      have sl : s.right < line := by simpa [lt] using side
      have atX : line < x := by simpa [onStart, h] using atStart
      omega
  have clippedMarks : (r.clipped first.1 first.2).marks.map Prod.fst =
      (r.marks.map Prod.fst).filter onStart := by
    rw [Run.clipped_marks, List.filter_map]
    congr 1
    apply List.filter_congr
    intro m mm
    have rm : r ∈ pre ++ r :: post := List.mem_append_right _ List.mem_cons_self
    have range := within r rm
    have inner := r.mark_inside (List.all_eq_true.mp (ordered_of_check checked) r rm) mm
    have lower := range.1.trans_lt inner.1
    have upper := inner.2.trans_le range.2
    by_cases h : r.start < line <;> simp [onStart, first, h, lower, upper]
  have allPositions : junctionAbscissas (r :: post) = r.marks.map Prod.fst ++
      (match post with | [] => [] | _ :: _ => [r.finish]) ++ junctionAbscissas post := by cases post <;> rfl
  have firstPositions : junctionAbscissas [r.clipped first.1 first.2] =
      (r.clipped first.1 first.2).marks.map Prod.fst := by
    simp only [junctionAbscissas, List.append_nil]
  rw [firstSide, firstPositions, allPositions, clippedMarks, List.filter_append, List.filter_append, later]
  cases post <;> simp [finishes]

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

private theorem crossing_sides {r : Run} {line : Nat} (cross : r.left < line ∧ line < r.right) :
    (r.start < line ↔ r.forward = true) ∧ (r.finish < line ↔ r.forward = false) := by
  simp only [Run.forward, decide_eq_true_eq, decide_eq_false_iff_not]
  unfold Run.left Run.right at cross
  omega

private theorem start_side_of_run {s : Run} {line y : Nat}
    (apart : s.right < line ∨ line < s.left) (same : s.start < line ↔ y < line) :
    if y < line then s.right < line else line < s.left := by
  unfold Run.left Run.right at apart ⊢
  split <;> omega

private theorem across_uncrossed_runs {a b : Run} {middle : List Run} {line : Nat}
    (meet : ∀ u v, (u,v) ∈ (a :: (middle ++ [b])).zip (a :: (middle ++ [b])).tail → u.finish = v.start)
    (apart : ∀ s ∈ middle, s.right < line ∨ line < s.left) :
    a.finish < line ↔ b.start < line := by
  cases middle with
  | nil => rw [meet a b (by simp)]
  | cons r tail =>
    rw [meet a r (by simp)]
    exact prefix_at_crossing
      (fun u v edge => meet u v (List.mem_cons_of_mem _ edge)) apart r List.mem_cons_self

/-- At three crossings the two bounded excursions are on opposite
sides, and the initial and terminal runs are on opposite sides. -/
theorem runs_on_sides_of_three_crossings {pre firstMiddle secondMiddle post : List Run}
    {a b c : Run} {line : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (apart : ∀ s ∈ pre ++ firstMiddle ++ secondMiddle ++ post, s.right < line ∨ line < s.left) :
    b.forward = !a.forward ∧ c.forward = a.forward ∧
      (∀ s ∈ pre ++ secondMiddle, if a.forward then s.right < line else line < s.left) ∧
      (∀ s ∈ firstMiddle ++ post, if a.forward then line < s.left else s.right < line) := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let prior := pre ++ [a]
  let first := a :: (firstMiddle ++ [b])
  let second := b :: (secondMiddle ++ [c])
  let suffix := c :: post
  have pieces : full.zip full.tail =
      prior.zip prior.tail ++ (first.zip first.tail ++ (second.zip second.tail ++ suffix.zip suffix.tail)) := by
    have splitPre := zip_tail_at_crossing pre (firstMiddle ++ b :: (secondMiddle ++ c :: post)) a
    have splitFirst := zip_tail_at_crossing (a :: firstMiddle) (secondMiddle ++ c :: post) b
    have splitSecond := zip_tail_at_crossing (b :: secondMiddle) post c
    simp only [List.cons_append] at splitFirst splitSecond
    change (_ : List (Run × Run)) = prior.zip prior.tail ++ _
    rw [show full = pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)) from rfl,
      splitPre, splitFirst, splitSecond]
  have meet (u v : Run) (edge : (u,v) ∈ full.zip full.tail) : u.finish = v.start := by
    have joined := joins_of_check checked edge
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at joined
    exact joined.1.1
  have meetPre u v (edge : (u,v) ∈ prior.zip prior.tail) := meet u v (by
    rw [pieces]; exact List.mem_append_left _ edge)
  have meetFirst u v (edge : (u,v) ∈ first.zip first.tail) := meet u v (by
    rw [pieces]; exact List.mem_append_right _ (List.mem_append_left _ edge))
  have meetSecond u v (edge : (u,v) ∈ second.zip second.tail) := meet u v (by
    rw [pieces]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ edge)))
  have meetPost u v (edge : (u,v) ∈ suffix.zip suffix.tail) := meet u v (by
    rw [pieces]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ edge)))
  have atPre s (mem : s ∈ pre) := apart s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)))
  have atFirst s (mem : s ∈ firstMiddle) := apart s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
  have atSecond s (mem : s ∈ secondMiddle) := apart s (List.mem_append_left _ (List.mem_append_right _ mem))
  have atPost s (mem : s ∈ post) := apart s (List.mem_append_right _ mem)
  obtain ⟨aStart, aFinish⟩ := crossing_sides aCross
  obtain ⟨bStart, bFinish⟩ := crossing_sides bCross
  obtain ⟨cStart, cFinish⟩ := crossing_sides cCross
  have ab := across_uncrossed_runs meetFirst atFirst
  have bc := across_uncrossed_runs meetSecond atSecond
  have bDir : b.forward = !a.forward := by
    have agrees := aFinish.symm.trans (ab.trans bStart)
    cases ad : a.forward <;> cases bd : b.forward <;> simp_all
  have cDir : c.forward = a.forward := by
    have agrees := bFinish.symm.trans (bc.trans cStart)
    cases ad : a.forward <;> cases bd : b.forward <;> cases cd : c.forward <;> simp_all
  refine ⟨bDir, cDir, ?_, ?_⟩
  · intro s mem
    have left : s.start < line ↔ a.start < line := by
      rcases List.mem_append.mp mem with preMem | middleMem
      · exact prefix_at_crossing meetPre atPre s preMem
      · exact (prefix_at_crossing (before := secondMiddle) (r := c)
          (fun u v edge => meetSecond u v (by
            change (u,v) ∈ (b :: (secondMiddle ++ [c])).zip _
            cases secondMiddle with
            | nil => simp at edge
            | cons t ts => exact List.mem_cons_of_mem _ edge))
          atSecond s middleMem).trans (cStart.trans (cDir ▸ aStart.symm))
    have sep : s.right < line ∨ line < s.left := (List.mem_append.mp mem).elim (atPre s) (atSecond s)
    simpa only [aStart] using start_side_of_run sep left
  · intro s mem
    have right : s.start < line ↔ a.finish < line := by
      rcases List.mem_append.mp mem with middleMem | postMem
      · exact (prefix_at_crossing (before := firstMiddle) (r := b)
          (fun u v edge => meetFirst u v (by
            change (u,v) ∈ (a :: (firstMiddle ++ [b])).zip _
            cases firstMiddle with
            | nil => simp at edge
            | cons t ts => exact List.mem_cons_of_mem _ edge))
          atFirst s middleMem).trans ab.symm
      · exact (suffix_at_crossing meetPost atPost s postMem).trans (cFinish.trans (cDir ▸ aFinish.symm))
    have sep : s.right < line ∨ line < s.left := (List.mem_append.mp mem).elim (atFirst s) (atPost s)
    cases dir : a.forward <;> simpa [aFinish, dir] using start_side_of_run sep right

end MapFolding.RayDiagram
