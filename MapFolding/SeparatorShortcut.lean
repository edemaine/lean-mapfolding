import MapFolding.SeparatorExcursion
import MapFolding.SingleCrossingSlice

/-! A return across a two-ray separator can be replaced by a turn
on the side outside the excursion. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem slice_append_runs (a b : List Run) (lo hi : Nat) :
    slice (a ++ b) lo hi = slice a lo hi ++ slice b lo hi := by
  simp [slice]

private theorem slice_eq_of_contained {runs : List Run} {lo hi : Nat}
    (ordered : runs.all Run.wellOrdered = true) (within : ∀ s ∈ runs, lo ≤ s.left ∧ s.right ≤ hi) :
    slice runs lo hi = runs := by
  have keep : runs.filter (fun s : Run => max lo s.left < min hi s.right) = runs := by
    apply List.filter_eq_self.mpr
    intro s mem
    have stays := within s mem
    have ne := s.start_ne_finish (List.all_eq_true.mp ordered s mem)
    have width : s.left < s.right := by unfold Run.left Run.right; omega
    simp [max_eq_right stays.1, min_eq_right stays.2, width]
  simp only [slice, keep]
  calc
    runs.map (fun s => s.clipped lo hi) = runs.map id := List.map_congr_left (fun s sm =>
      Run.clipped_eq_self_of_bounds (List.all_eq_true.mp ordered s sm) (within s sm))
    _ = runs := List.map_id _

private theorem slice_eq_nil_of_outside {runs : List Run} {lo hi : Nat}
    (outside : ∀ s ∈ runs, s.right ≤ lo ∨ hi ≤ s.left) :
    slice runs lo hi = [] := by
  have rejects : runs.filter (fun s : Run => max lo s.left < min hi s.right) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s sm pick
    have positive : max lo s.left < min hi s.right := of_decide_eq_true pick
    have outside := outside s sm
    omega
  simp only [slice, rejects, List.map_nil]

private theorem stations_cons_list (pre tail : List Run) (a : Run) :
    stationAbscissas (pre ++ a :: tail) =
      (pre.head?.map Run.start).getD a.start :: (pre.map Run.finish ++ a.finish :: tail.map Run.finish) := by
  cases pre <;> simp [stationAbscissas]

private theorem first_of_prefix_edge {α : Type} {pre : List α} {a u v : α}
    (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) : u ∈ pre := by
  induction pre with
  | nil => simp at edge
  | cons c tail ih =>
    cases tail with
    | nil => simp_all
    | cons d tail =>
      rcases List.mem_cons.mp edge with leading | later
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst leading))
      · exact List.mem_cons_of_mem _ (ih later)

/-- A run crossing a separator has a marker at that separator. -/
theorem markAt_of_separator_crossing {runs : List Run} {r : Run} {line : Nat}
    (separator : IsSeparator runs line) (mem : r ∈ runs)
    (cross : r.left < line ∧ line < r.right) : ∃ color, (line, color) ∈ r.marks := by
  obtain ⟨l, h, segment, lo, hi⟩ := r.segment_covering_unit cross.1.le cross.2
  have eq : l = line := by
    have excluded := separator r mem l h segment
    omega
  have atLine := eq ▸ (r.segment_endpoints_mem segment).1
  have diff : line ≠ r.start ∧ line ≠ r.finish := by
    unfold Run.left Run.right at cross
    omega
  simp only [Run.points, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at atLine
  rcases atLine with (start | ⟨mark, marked, eq⟩) | finish
  · exact (diff.1 start).elim
  · exact ⟨mark.2, by cases mark; simp_all⟩
  · exact (diff.2 finish).elim

/-- Counting segments gives the size of a nonempty traversal word. -/
theorem word_length_from_run_sizes {runs : List Run} (nonempty : runs ≠ []) :
    (word runs).length + 1 = (runs.map (fun r => r.marks.length + 1)).sum := by
  have data := congrArg List.length (Segment.all_traversalData runs)
  simpa only [List.length_map, Segment.all_length nonempty, List.length_flatMap,
    List.length_zip, Run.points, List.length_cons, List.length_tail, min_eq_right (Nat.sub_le _ _),
    List.length_append, List.length_singleton, List.length_nil, Nat.zero_add, List.length_map, Nat.add_sub_cancel,
      min_eq_right (Nat.le_add_right _ _)] using data

/-- When a window discards the runs of a return excursion, the
two crossing runs connect at the window edge. -/
theorem check_slice_outside_excursion_of_conditions
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (conditions : let lo := if a.forward then 0 else line
      let hi := if a.forward then line else bound
      RunConditions (slice (pre ++ a :: (middle ++ b :: post)) lo hi)) :
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    let out := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    check out = true ∧ out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post := by
  obtain ⟨opposite, beforeAfter, inside⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let a' := a.clipped lo hi
  let b' := b.clipped lo hi
  let out := slice full lo hi
  have old := RunConnections.of_check checked
  have ordered := ordered_of_check checked
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ List.mem_cons_self))
  have preMem : pre ⊆ full := fun _ mem => List.mem_append_left _ mem
  have postMem : post ⊆ full := fun _ mem => List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
  have preOrder : pre.all Run.wellOrdered = true :=
    List.all_eq_true.mpr (fun s mem => List.all_eq_true.mp ordered s (preMem mem))
  have postOrder : post.all Run.wellOrdered = true :=
    List.all_eq_true.mpr (fun s mem => List.all_eq_true.mp ordered s (postMem mem))
  have retained (s : Run) (mem : s ∈ pre ++ post) (fullMem : s ∈ full) :
      lo ≤ s.left ∧ s.right ≤ hi := by
    have side := beforeAfter s mem
    have limit := bounded s fullMem
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega
  have positive {s : Run} (mem : s ∈ full) (limits : lo ≤ s.left ∧ s.right ≤ hi) :
      max lo s.left < min hi s.right := by
    have ne := s.start_ne_finish (List.all_eq_true.mp ordered s mem)
    unfold Run.left Run.right at limits ⊢
    omega
  have removed (s : Run) (mem : s ∈ middle) : s.right ≤ lo ∨ hi ≤ s.left := by
    have side := inside s mem
    cases dir : a.forward <;> simp [lo, hi, dir] at side ⊢ <;> omega
  have crossPositive {s : Run} (cross : s.left < line ∧ line < s.right)
      (mem : s ∈ full) : max lo s.left < min hi s.right := by
    have within := bounded s mem
    cases dir : a.forward <;> simp [lo, hi, dir] <;> omega
  have aPositive := crossPositive aCross aMem
  have bPositive := crossPositive bCross bMem
  have shape : out = pre ++ a' :: b' :: post := by
    have read : full = pre ++ [a] ++ middle ++ [b] ++ post := by simp [full]
    unfold out
    rw [read]
    simp only [slice_append_runs, slice_eq_of_contained preOrder (fun s sm =>
      retained s (List.mem_append_left _ sm) (preMem sm)),
      slice_eq_of_contained postOrder (fun s sm =>
        retained s (List.mem_append_right _ sm) (postMem sm)), slice_eq_nil_of_outside removed]
    simp only [slice, List.filter_cons, aPositive, bPositive, decide_true, ite_true,
      List.filter_nil, List.map_cons, List.map_nil, a', b']
    simp
  have aData : a'.start = a.start ∧ a'.finish = line ∧ a'.forward = a.forward := by
    have range := bounded a aMem
    have ends := Run.clipped_bounds aPositive
    have coords : a'.start = a.start ∧ a'.finish = line := by
      cases dir : a.forward
      · have le : a.finish ≤ a.start := by simpa [Run.forward] using dir
        simp [a', Run.clipped, lo, hi, dir, Run.left, Run.right, min_eq_right le, max_eq_left le] at aCross ⊢
        unfold Run.right at range
        omega
      · have le : a.start ≤ a.finish := (of_decide_eq_true dir : a.start < a.finish).le
        simp [a', Run.clipped, lo, hi, dir, Run.left, Run.right, min_eq_left le, max_eq_right le] at aCross ⊢
        omega
    exact ⟨coords.1, coords.2, ends.2.2⟩
  have bData : b'.start = line ∧ b'.finish = b.finish ∧ b'.forward = b.forward := by
    have range := bounded b bMem
    have ends := Run.clipped_bounds bPositive
    have coords : b'.start = line ∧ b'.finish = b.finish := by
      cases dir : a.forward
      · have travel : b.forward = true := by cases hb : b.forward <;> simp_all
        have le : b.start ≤ b.finish := (of_decide_eq_true travel : b.start < b.finish).le
        simp [b', Run.clipped, lo, hi, dir, travel, Run.left, Run.right, min_eq_left le, max_eq_right le] at bCross ⊢
        unfold Run.right at range
        omega
      · have travel : b.forward = false := by cases hb : b.forward <;> simp_all
        have le : b.finish ≤ b.start := by simpa [Run.forward] using travel
        simp [b', Run.clipped, lo, hi, dir, travel, Run.left, Run.right, min_eq_right le, max_eq_left le] at bCross ⊢
        omega
    exact ⟨coords.1, coords.2, ends.2.2⟩
  have aDir := aData.2.2
  have bDir := bData.2.2
  let initial := (pre.head?.map Run.start).getD a.start :: pre.map Run.finish
  let final := b.finish :: post.map Run.finish
  have outStations : stationAbscissas out = initial ++ line :: final := by
    rw [shape, stations_cons_list]
    simp [initial, final, aData.1, aData.2.1, bData.2.1]
  have oldStations : stationAbscissas full = initial ++ (a.finish :: middle.map Run.finish) ++ final := by
    rw [show full = pre ++ a :: (middle ++ b :: post) from rfl, stations_cons_list]
    simp [initial, final]
  have sub : (initial ++ final).Sublist (stationAbscissas full) := by
    rw [oldStations, List.append_assoc]
    exact (List.Sublist.refl initial).append (List.sublist_append_right _ _)
  have freshTail : line ∉ initial ++ final := fun mem => fresh (sub.subset mem)
  have stations : (stationAbscissas out).Nodup := by
    rw [outStations, List.perm_middle.nodup_iff, List.nodup_cons]
    exact ⟨freshTail, old.stations.sublist sub⟩
  have keptMarks (s : Run) (mem : s ∈ out) (m : Mark) (mm : m ∈ s.marks) :
      m.1 ∉ stationAbscissas out := by
    obtain ⟨prev, pm, _, rfl⟩ := mem_slice.mp mem
    rw [Run.clipped_marks, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at mm
    have ne : m.1 ≠ line := by
      have left := mm.2.1
      have right := mm.2.2
      cases dir : a.forward <;> simp [lo, hi, dir] at left right <;> omega
    intro conflict
    rw [outStations] at conflict
    rcases List.mem_append.mp conflict with early | rest
    · exact old.marks prev pm m mm.1 (sub.subset (List.mem_append_left _ early))
    rcases List.mem_cons.mp rest with edge | late
    · exact ne edge
    · exact old.marks prev pm m mm.1 (sub.subset (List.mem_append_right _ late))
  have newJoin : joins out a' b' = true := by
    simp only [joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, aData.2.1, bData.1,
      aDir, bDir, List.all_eq_true]
    refine ⟨⟨trivial, opposite⟩, ?_⟩
    intro s sm
    rw [shape] at sm
    simp only [List.mem_append, List.mem_cons] at sm
    have clear (side : s ∈ pre ++ post) : s.covers line = false := by
      have free := beforeAfter s side
      cases dir : a.forward <;> simp only [dir, Bool.false_eq_true, ite_false, ite_true] at free
      all_goals
        simp only [Run.covers, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
    rcases sm with before | rfl | rfl | after
    · simp [clear (List.mem_append_left _ before)]
    · simp [min_lt_iff, lt_max_iff, le_total]
    · simp [min_lt_iff, lt_max_iff, le_total]
    · simp [clear (List.mem_append_right _ after)]
  have clipPre (s : Run) (mem : s ∈ pre) : s.clipped lo hi = s :=
    Run.clipped_eq_self_of_bounds (List.all_eq_true.mp preOrder s mem)
      (retained s (List.mem_append_left _ mem) (preMem mem))
  have clipPost (s : Run) (mem : s ∈ post) : s.clipped lo hi = s :=
    Run.clipped_eq_self_of_bounds (List.all_eq_true.mp postOrder s mem)
      (retained s (List.mem_append_right _ mem) (postMem mem))
  have preMap : pre ++ [a'] = (pre ++ [a]).map (fun s => s.clipped lo hi) := by
    have keep : pre.map (fun s => s.clipped lo hi) = pre := by
      rw [show pre.map (fun s => s.clipped lo hi) = pre.map id from List.map_congr_left clipPre]
      simp
    simp [keep, a']
  have postMap : b' :: post = (b :: post).map (fun s => s.clipped lo hi) := by
    have keep : post.map (fun s => s.clipped lo hi) = post := by
      rw [show post.map (fun s => s.clipped lo hi) = post.map id from List.map_congr_left clipPost]
      simp
    simp [keep, b']
  have connectors (u v : Run) (edge : (u,v) ∈ out.zip out.tail) : joins out u v = true := by
    rw [shape, zip_tail_at_crossing, List.tail_cons, List.zip_cons_cons] at edge
    rcases List.mem_append.mp edge with before | middleOrAfter
    · rw [preMap, ← List.map_tail, List.zip_map] at before
      obtain ⟨⟨origU, origV⟩, pair, eq⟩ := List.mem_map.mp before
      cases eq
      have orig : (origU,origV) ∈ full.zip full.tail := by
        rw [show full = pre ++ a :: (middle ++ b :: post) from rfl, zip_tail_at_crossing]
        exact List.mem_append_left _ pair
      have uPre := first_of_prefix_edge pair
      have uBounds := retained origU (List.mem_append_left _ uPre) (preMem uPre)
      have finishBound : lo ≤ origU.finish ∧ origU.finish ≤ hi := by
        unfold Run.left Run.right at uBounds
        omega
      have vPositive : max lo origV.left < min hi origV.right := by
        rcases List.mem_append.mp (List.mem_of_mem_tail (List.of_mem_zip pair).2) with vPre | vLast
        · exact positive (preMem vPre) (retained origV (List.mem_append_left _ vPre) (preMem vPre))
        · exact (List.mem_singleton.mp vLast).symm ▸ aPositive
      exact joins_slice_of_positive checked orig finishBound.1 finishBound.2 (positive (preMem uPre) uBounds) vPositive
    · rcases List.mem_cons.mp middleOrAfter with eq | after
      · cases eq
        exact newJoin
      · change (u,v) ∈ (b' :: post).zip (b' :: post).tail at after
        rw [postMap, ← List.map_tail, List.zip_map] at after
        obtain ⟨⟨origU, origV⟩, pair, eq⟩ := List.mem_map.mp after
        cases eq
        have orig : (origU,origV) ∈ full.zip full.tail := by
          rw [show full = (pre ++ a :: middle) ++ b :: post from by simp [full], zip_tail_at_crossing]
          exact List.mem_append_right _ pair
        have vPost : origV ∈ post := (List.of_mem_zip pair).2
        have vBounds := retained origV (List.mem_append_right _ vPost) (postMem vPost)
        have ends : origU.finish = origV.start := (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (joins_of_check checked orig)).1).1 |> beq_iff_eq.mp
        have finishBound : lo ≤ origU.finish ∧ origU.finish ≤ hi := by
          rw [ends]
          unfold Run.left Run.right at vBounds
          omega
        have uPositive : max lo origU.left < min hi origU.right := by
          rcases List.mem_cons.mp (List.of_mem_zip pair).1 with rfl | uPost
          · exact bPositive
          · exact positive (postMem uPost) (retained origU (List.mem_append_right _ uPost) (postMem uPost))
        exact joins_slice_of_positive checked orig finishBound.1 finishBound.2 uPositive (positive (postMem vPost) vBounds)
  have oldHeading : (full.head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have heading : (out.head?.map Run.forward).getD false = true := by
    rw [shape]
    cases pre <;> simpa [full, aDir] using oldHeading
  exact ⟨(RunConnections.mk stations connectors keptMarks).check conditions heading, shape⟩

/-- Clipping away a return excursion at a separator removes both
boundary rays and produces a shorter checked drawing. -/
theorem check_slice_outside_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post))) :
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    let out := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    check out = true ∧ (word out).length + 2 ≤ (word (pre ++ a :: (middle ++ b :: post))).length := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let a' := a.clipped lo hi
  let b' := b.clipped lo hi
  let out := slice full lo hi
  have ordered := ordered_of_check checked
  have loSep : IsSeparator full lo := by
    intro s mem l h segment straddles
    cases dir : a.forward
    · exact separator s mem l h segment (by simpa [lo, dir] using straddles)
    · have : l < 0 := by simpa [lo, dir] using straddles.1
      omega
  have hiSep : IsSeparator full hi := by
    intro s mem l h segment straddles
    cases dir : a.forward
    · have beyond : bound < h := by simpa [hi, dir] using straddles.2
      have endBound := (s.point_between_edges (List.all_eq_true.mp ordered s mem)
        (s.segment_endpoints_mem segment).2).2
      exact beyond.not_ge (endBound.trans (bounded s mem))
    · exact separator s mem l h segment (by simpa [hi, dir] using straddles)
  obtain ⟨valid, shape⟩ := check_slice_outside_excursion_of_conditions checked bounded
    aCross bCross apart fresh ((RunConditions.of_check checked).slice loSep hiSep)
  change out = pre ++ a' :: b' :: post at shape
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ List.mem_cons_self))
  refine ⟨valid, ?_⟩
  have fewerMarks {s : Run} (sm : s ∈ full) (cross : s.left < line ∧ line < s.right) :
      (s.clipped lo hi).marks.length < s.marks.length := by
    obtain ⟨c, mark⟩ := markAt_of_separator_crossing separator sm cross
    rw [Run.clipped_marks, List.length_filter_lt_length_iff_exists]
    refine ⟨(line, c), mark, ?_⟩
    cases dir : a.forward <;> simp [lo, hi, dir]
  have outSize := word_length_from_run_sizes (runs := out) (by rw [shape]; simp)
  have fullSize := word_length_from_run_sizes (runs := full) (by simp [full])
  have la : a'.marks.length < a.marks.length := fewerMarks aMem aCross
  have lb : b'.marks.length < b.marks.length := fewerMarks bMem bCross
  rw [shape] at outSize
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at outSize
  dsimp only [full] at fullSize
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at fullSize
  change (word out).length + 2 ≤ (word full).length
  rw [shape]
  dsimp only [full]
  omega

private theorem visibleBalance_of_unit_width (runs : List Run) (r : Run) {a b : Nat}
    (width : b ≤ a + 1) : visibleBalance runs r a b = 0 := by
  unfold visibleBalance
  have zero (s : Run) :
      balanceWhere (fun (x, _) => a < x && x < b && visible runs s r x) s.marks = 0 := by
    have empty : s.marks.filter (fun (x, _) => a < x && x < b && visible runs s r x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      rintro ⟨x, m⟩ _ mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at mem
      omega
    simp [balanceWhere, balance, empty]
  simp [zero]

/-- Clipping only unit-length pieces from the shortened segments
preserves balance even when those pieces are constrained. -/
theorem RunConditions.slice_of_unit_clips {runs : List Run} (valid : RunConditions runs)
    {lo hi : Nat}
    (unit : ∀ r ∈ runs, ∀ c d, (c, d) ∈ r.segments → max lo c < min hi d →
      c < lo ∨ hi < d → min hi d ≤ max lo c + 1) :
    RunConditions (RayDiagram.slice runs lo hi) := by
  refine ⟨?_, ?_, matchingRays_slice valid.matched lo hi, ?_⟩
  · apply List.all_eq_true.mpr
    intro s mem
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp mem
    exact Run.clipped_ordered (List.all_eq_true.mp valid.ordered r rm) positive
  · simp only [RayDiagram.slice, List.map_map, Function.comp_def, Run.clipped_height]
    exact valid.heights.sublist (List.filter_sublist.map _)
  · simp only [balancedSegments, List.all_eq_true]
    intro s sm
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp sm
    rintro ⟨a, b⟩ clipped
    obtain ⟨c, d, seg, rfl, rfl, width⟩ :=
      (Run.clipped_segments_iff_intersects (List.all_eq_true.mp valid.ordered r rm) positive).mp clipped
    by_cases cut : c < lo ∨ hi < d
    · simp [visibleBalance_of_unit_width _ _ (unit r rm c d seg width cut)]
    · have left : max lo c = c := max_eq_right (by omega)
      have right : min hi d = d := min_eq_right (by omega)
      rw [constrained_slice (Nat.le_max_left ..) (Nat.min_le_left ..),
        visibleBalance_slice valid.ordered (Nat.le_max_left ..) (Nat.min_le_left ..) positive,
        left, right]
      exact List.all_eq_true.mp (List.all_eq_true.mp valid.balanced r rm) (c,d) seg

/-- A cut one unit into a return excursion retains the two aligned
rays and replaces the rest of the excursion by a turn. Even original
abscissas leave room for the new connector. -/
theorem check_slice_replacing_excursion_by_turn
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (evenPoints : ∀ s ∈ pre ++ a :: (middle ++ b :: post), ∀ p ∈ s.points, p % 2 = 0)
    (evenLine : line % 2 = 0) (positiveLine : 0 < line)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (nontrivial : middle ≠ []) :
    let cut := if a.forward then line + 1 else line - 1
    let lo := if a.forward then 0 else cut
    let hi := if a.forward then cut else bound
    let out := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    check out = true ∧ (word out).length < (word (pre ++ a :: (middle ++ b :: post))).length ∧
      out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post ∧
      (∀ c : Ray, (line,c) ∈ a.marks → (line,c) ∈ (a.clipped lo hi).marks) ∧
      (∀ c : Ray, (line,c) ∈ b.marks → (line,c) ∈ (b.clipped lo hi).marks) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let cut := if a.forward then line + 1 else line - 1
  let lo := if a.forward then 0 else cut
  let hi := if a.forward then cut else bound
  let out := slice full lo hi
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_right _ List.mem_cons_self))
  have pointsEven (s : Run) (mem : s ∈ full) : s.start % 2 = 0 ∧ s.finish % 2 = 0 :=
    ⟨evenPoints s mem s.start (by simp [Run.points]), evenPoints s mem s.finish (by simp [Run.points])⟩
  have endsEven (s : Run) (mem : s ∈ full) : s.left % 2 = 0 ∧ s.right % 2 = 0 := by
    obtain ⟨start, finish⟩ := pointsEven s mem
    unfold Run.left Run.right
    omega
  have oddCut : cut % 2 ≠ 0 := by cases dir : a.forward <;> simp [cut, dir] <;> omega
  have fresh : cut ∉ stationAbscissas full := by
    intro mem
    rw [stationAbscissas, List.mem_append, List.mem_map] at mem
    rcases mem with head | ⟨s, sm, eq⟩
    · cases form : full with
      | nil => simp [form] at head
      | cons s tail =>
        have sm : s ∈ full := form ▸ List.mem_cons_self
        have eq : cut = s.start := by simpa [form] using head
        exact oddCut (eq.symm ▸ (pointsEven s sm).1)
    · exact oddCut (eq ▸ (pointsEven s sm).2)
  have crossing {s : Run} (mem : s ∈ full) (h : s.left < line ∧ line < s.right) :
      s.left < cut ∧ cut < s.right := by
    obtain ⟨left, right⟩ := endsEven s mem
    cases dir : a.forward <;> simp [cut, dir] <;> omega
  have outside (s : Run) (mem : s ∈ pre ++ middle ++ post) : s.right < cut ∨ cut < s.left := by
    have sm : s ∈ full := by
      rcases List.mem_append.mp mem with early | late
      · rcases List.mem_append.mp early with front | mid
        · exact List.mem_append_left _ front
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mid))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ late)))
    have side := apart s mem
    obtain ⟨left, right⟩ := endsEven s sm
    cases dir : a.forward <;> simp [cut, dir] <;> omega
  have lineIn : lo < line ∧ line < hi := by
    have aRight := bounded a aMem
    cases dir : a.forward <;> simp [lo, hi, cut, dir] <;> omega
  have conditions : RunConditions out := by
    apply (RunConditions.of_check checked).slice_of_unit_clips
    intro s sm c d segment nonempty shortened
    have ending := (s.point_between_edges (List.all_eq_true.mp (ordered_of_check checked) s sm)
      (s.segment_endpoints_mem segment).2).2.trans (bounded s sm)
    have sep : ¬ (c < line ∧ line < d) := separator s sm c d segment
    cases dir : a.forward <;> dsimp [lo, hi, cut, dir] at nonempty shortened ⊢ <;>
      simp only [dir, Bool.false_eq_true, ite_false, ite_true] at nonempty shortened ⊢ <;> omega
  obtain ⟨valid, shape⟩ := check_slice_outside_excursion_of_conditions checked bounded
    (crossing aMem aCross) (crossing bMem bCross) outside fresh conditions
  change out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post at shape
  have nonemptyOut : out ≠ [] := by rw [shape]; simp
  have sizeOut := word_length_from_run_sizes nonemptyOut
  have sizeFull := word_length_from_run_sizes (runs := full) (by simp [full])
  have sizeA : (a.clipped lo hi).marks.length ≤ a.marks.length := by
    rw [Run.clipped_marks]
    exact List.length_filter_le _ _
  have sizeB : (b.clipped lo hi).marks.length ≤ b.marks.length := by
    rw [Run.clipped_marks]
    exact List.length_filter_le _ _
  have midSize : 0 < (middle.map (fun s => s.marks.length + 1)).sum := by
    cases middle <;> simp_all
  have shorter : (word out).length < (word full).length := by
    rw [shape] at sizeOut ⊢
    dsimp only [full] at sizeFull ⊢
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at sizeOut sizeFull
    omega
  have keeps (s : Run) (c : Ray) (mark : (line,c) ∈ s.marks) : (line,c) ∈ (s.clipped lo hi).marks := by
    simp [mark, lineIn.1, lineIn.2]
  exact ⟨valid, shorter, shape, keeps a, keeps b⟩

private def lettersOfMarks (markers : List Mark) : List Junction :=
  markers.map fun (_, c) => if c = .north then .north else .south

private theorem word_in_same_prefix (pre : List Run) {r s : Run} {tail rest : List Run}
    (level : r.height = s.height) :
    ∃ prefixWord : List Junction, word (pre ++ r :: tail) = prefixWord ++ word (r :: tail) ∧
      word (pre ++ s :: rest) = prefixWord ++ word (s :: rest) := by
  induction pre with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons top more ih =>
    obtain ⟨p, old, new⟩ := ih
    cases more with
    | nil =>
      exact ⟨lettersOfMarks top.marks ++ [if top.height > r.height then .east else .west],
        by simp [word, lettersOfMarks, List.append_assoc],
        by simp [word, lettersOfMarks, List.append_assoc, level]⟩
    | cons next more =>
      let start := lettersOfMarks top.marks ++ [if top.height > next.height then Junction.east else Junction.west]
      refine ⟨start ++ p, ?_, ?_⟩
      · change start ++ word ((next :: more) ++ r :: tail) = (start ++ p) ++ word (r :: tail)
        rw [old]
        exact (List.append_assoc _ _ _).symm
      · change start ++ word ((next :: more) ++ s :: rest) = (start ++ p) ++ word (s :: rest)
        rw [new]
        exact (List.append_assoc _ _ _).symm

private theorem equal_mark_labels {r : Run} (ordered : r.wellOrdered = true)
    {x : Nat} {a b : Ray} (am : (x,a) ∈ r.marks) (bm : (x,b) ∈ r.marks) : a = b := by
  have distinct : (r.marksLeftToRight.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((r.marks_increasing ordered).imp (fun h => h.ne))
  have retained {m : Mark} (mem : m ∈ r.marks) : m ∈ r.marksLeftToRight := by
    cases dir : r.forward <;> simp [Run.marksLeftToRight, dir, mem]
  exact congrArg Prod.snd (List.inj_on_of_nodup_map distinct (retained am) (retained bm) rfl)

private theorem ordered_marks_at_crossing {r : Run} (order : r.wellOrdered = true)
    {line : Nat} {label : Ray} {before after : List Mark}
    (divides : r.marks = before ++ (line, label) :: after) :
    (∀ m ∈ before, if r.forward then m.1 < line else line < m.1) ∧
    (∀ m ∈ after, if r.forward then line < m.1 else m.1 < line) := by
  have marks := r.marks_increasing order
  cases direction : r.forward
  · have sorted : r.marks.Pairwise (fun a b => b.1 < a.1) := by
      simpa [Run.marksLeftToRight, direction, List.pairwise_reverse] using marks
    rw [divides, List.pairwise_append, List.pairwise_cons] at sorted
    exact ⟨fun m mem => sorted.2.2 _ mem _ List.mem_cons_self, sorted.2.1.1⟩
  · have sorted : r.marks.Pairwise (fun a b => a.1 < b.1) := by
      simpa [Run.marksLeftToRight, direction] using marks
    rw [divides, List.pairwise_append, List.pairwise_cons] at sorted
    exact ⟨fun m mem => sorted.2.2 _ mem _ List.mem_cons_self, sorted.2.1.1⟩

/-- At an aligned ray, the start-side clip keeps exactly the earlier
marks and the finish-side clip keeps exactly the later marks. -/
private theorem clipped_marks_at_crossing {r : Run} (order : r.wellOrdered = true)
    {line bound : Nat} (bounded : r.right ≤ bound)
    {label : Ray} {before after : List Mark} (divides : r.marks = before ++ (line, label) :: after) :
    let lo := if r.forward then 0 else line
    let hi := if r.forward then line else bound
    let postLo := if r.forward then line else 0
    let postHi := if r.forward then bound else line
    (r.clipped lo hi).marks = before ∧ (r.clipped postLo postHi).marks = after := by
  obtain ⟨earlier, later⟩ := ordered_marks_at_crossing order divides
  have interior (m : Mark) (mem : m ∈ r.marks) : 0 < m.1 ∧ m.1 < bound := by
    obtain ⟨l, h⟩ := r.mark_inside order mem
    exact ⟨l.pos, h.trans_le bounded⟩
  constructor
  · rw [Run.clipped_marks, divides, List.filter_append, List.filter_cons]
    have kept : before.filter (fun m => (if r.forward then 0 else line) < m.1 &&
        m.1 < (if r.forward then line else bound)) = before := by
      apply List.filter_eq_self.mpr
      intro m mem
      have edge := earlier m mem
      have inner := interior m (divides.symm ▸ List.mem_append_left _ mem)
      cases dir : r.forward <;> simp [dir] at edge ⊢ <;> omega
    have removed : after.filter (fun m => (if r.forward then 0 else line) < m.1 &&
        m.1 < (if r.forward then line else bound)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m mem h
      have edge := later m mem
      cases dir : r.forward <;> simp [dir] at edge h <;> omega
    rw [kept, removed]
    cases r.forward <;> simp
  · rw [Run.clipped_marks, divides, List.filter_append, List.filter_cons]
    have kept : after.filter (fun m => (if r.forward then line else 0) < m.1 &&
        m.1 < (if r.forward then bound else line)) = after := by
      apply List.filter_eq_self.mpr
      intro m mem
      have edge := later m mem
      have inner := interior m (divides.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))
      cases dir : r.forward <;> simp [dir] at edge ⊢ <;> omega
    have removed : before.filter (fun m => (if r.forward then line else 0) < m.1 &&
        m.1 < (if r.forward then bound else line)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m mem h
      have edge := earlier m mem
      cases dir : r.forward <;> simp [dir] at edge h <;> omega
    rw [kept, removed]
    cases r.forward <;> simp


/-- Reading across a separator marker splits both the compass word
and the sequence of column coordinates at the boundary. -/
theorem read_of_crossing_marker {pre post : List Run} {r : Run} {line bound : Nat} {color : Ray}
    (ordered : r.wellOrdered = true)
    (within : r.right ≤ bound)
    (crosses : r.left < line ∧ line < r.right)
    (marked : (line,color) ∈ r.marks) :
    let before := r.clipped (if r.forward then 0 else line) (if r.forward then line else bound)
    let after := r.clipped (if r.forward then line else 0) (if r.forward then bound else line)
    let letter := if color = .north then Junction.north else .south
    let data (rs : List Run) : List (Nat × Nat × Nat) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    word (pre ++ r :: post) = word (pre ++ [before]) ++ letter :: word (after :: post) ∧
      data (pre ++ r :: post) = data (pre ++ [before]) ++ data (after :: post) := by
  let before := r.clipped (if r.forward then 0 else line) (if r.forward then line else bound)
  let after := r.clipped (if r.forward then line else 0) (if r.forward then bound else line)
  let letter := if color = .north then Junction.north else .south
  let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
  obtain ⟨early, late, split⟩ := List.append_of_mem marked
  obtain ⟨readBefore, readAfter⟩ := clipped_marks_at_crossing ordered within split
  change before.marks = early at readBefore
  change after.marks = late at readAfter
  have beforeHeight : before.height = r.height := by cases dir : r.forward <;> simp [before, dir]
  have afterHeight : after.height = r.height := by cases dir : r.forward <;> simp [after, dir]
  have beforeStart : before.start = r.start := by
    cases dir : r.forward
    · have lt : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have limit : r.start ≤ bound := (le_max_left _ _).trans within
      simp [before, dir, Run.clipped, Run.right, max_eq_left lt, limit]
    · have lt := of_decide_eq_true dir
      simp [before, dir, Run.clipped, Run.left, min_eq_left lt.le]
  have beforeFinish : before.finish = line := by
    cases dir : r.forward <;> simp [before, dir, Run.clipped, min_eq_left crosses.2.le, max_eq_left crosses.1.le]
  have afterStart : after.start = line := by
    cases dir : r.forward <;> simp [after, dir, Run.clipped, min_eq_left crosses.2.le, max_eq_left crosses.1.le]
  have afterFinish : after.finish = r.finish := by
    cases dir : r.forward
    · have lt : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simp [after, dir, Run.clipped, Run.left, min_eq_right lt]
    · have lt := of_decide_eq_true dir
      have limit : r.finish ≤ bound := (le_max_right _ _).trans within
      simp [after, dir, Run.clipped, Run.right, max_eq_right lt.le, limit]
  constructor
  · have read : word (r :: post) = word [before] ++ letter :: word (after :: post) := by
      cases post <;> simp [word, split, readBefore, readAfter, afterHeight, letter, List.append_assoc]
    obtain ⟨prior, whole, beforeRead⟩ := word_in_same_prefix pre (tail := post) (rest := []) beforeHeight.symm
    rw [whole, beforeRead, read, List.append_assoc]
  · let prior := r.start :: early.map Prod.fst
    let suffix := late.map Prod.fst ++ [r.finish]
    have all : r.points = prior ++ line :: suffix := by simp [Run.points, prior, suffix, split, List.append_assoc]
    have left : before.points = prior ++ [line] := by simp [Run.points, prior, beforeStart, beforeFinish, readBefore]
    have right : after.points = line :: suffix := by simp [Run.points, suffix, afterStart, afterFinish, readAfter]
    let data (s : Run) := (s.points.zip s.points.tail).map (s.height, ·)
    have splitData : data r = data before ++ data after := by
      unfold data
      rw [all, left, right, beforeHeight, afterHeight, zip_tail_at_crossing, List.map_append]
    have eq : columns (pre ++ r :: post) = columns (pre ++ [before]) ++ columns (after :: post) := by
      change ((Segment.all (pre ++ r :: post)).map (fun s => (s.run.height, s.traversalEndpoints))) =
        ((Segment.all (pre ++ [before])).map (fun s => (s.run.height, s.traversalEndpoints))) ++
          ((Segment.all (after :: post)).map (fun s => (s.run.height, s.traversalEndpoints)))
      simp only [Segment.all_traversalData, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      change pre.flatMap data ++ (data r ++ post.flatMap data) =
        pre.flatMap data ++ (data before ++ (data after ++ post.flatMap data))
      rw [splitData, List.append_assoc]
    exact eq

/-- The compass word of the shortcut replaces the intermediate
factor and its two matching boundary rays by the new turn. -/
theorem word_of_separator_shortcut {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (separator : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post))) :
    let full := pre ++ a :: (middle ++ b :: post)
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    ∃ before excursion after ray, ray.switchWalls = true ∧
      word full = before ++ ray :: (excursion ++ ray :: after) ∧
      word (slice full lo hi) = before ++ (if a.height > b.height then .east else .west) :: after := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let a' := a.clipped lo hi
  let b' := b.clipped lo hi
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bIn : b ∈ middle ++ b :: post := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := List.mem_append_right _ (List.mem_cons_of_mem _ bIn)
  have ord := ordered_of_check checked
  have ⟨opposite, _, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have loSep : IsSeparator full lo := by
    intro s sm l r piece split
    cases dir : a.forward
    · exact separator s sm l r piece (by simpa [lo, dir] using split)
    · have : l < 0 := by simpa [lo, dir] using split.1
      omega
  have hiSep : IsSeparator full hi := by
    intro s sm l r piece split
    cases dir : a.forward
    · have farther : bound < r := by simpa [hi, dir] using split.2
      have last := (s.point_between_edges (List.all_eq_true.mp ord s sm) (s.segment_endpoints_mem piece).2).2
      exact farther.not_ge (last.trans (bounded s sm))
    · exact separator s sm l r piece (by simpa [hi, dir] using split)
  obtain ⟨_, shape⟩ := check_slice_outside_excursion_of_conditions checked bounded
    aCross bCross apart fresh ((RunConditions.of_check checked).slice loSep hiSep)
  change slice full lo hi = pre ++ a' :: b' :: post at shape
  obtain ⟨ac, am⟩ := markAt_of_separator_crossing separator aMem aCross
  obtain ⟨bc, bm⟩ := markAt_of_separator_crossing separator bMem bCross
  have different : a.height ≠ b.height := by
    have nd := heights_nodup_of_check checked
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at nd
    exact fun eq => nd.2.1.1 (List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq)))
  have sameLabel : ac = bc := by
    have matched := (RunConditions.of_check checked).matched
    have aHere : a.covers line = true := by simp [Run.covers, aCross.1.le, aCross.2.le]
    have bHere : b.covers line = true := by simp [Run.covers, bCross.1.le, bCross.2.le]
    rcases lt_or_gt_of_ne different with low | high
    · have matchA := match_of_matchingRays matched bMem aMem bm low aHere
      have insideA := List.all_eq_true.mp ord a aMem
      exact equal_mark_labels insideA am matchA
    · have matchB := match_of_matchingRays matched aMem bMem am high bHere
      have insideB := List.all_eq_true.mp ord b bMem
      exact equal_mark_labels insideB matchB bm
  subst bc
  obtain ⟨aBefore, aAfter, readA⟩ := List.append_of_mem am
  obtain ⟨bBefore, bAfter, readB⟩ := List.append_of_mem bm
  have aKeep : a'.marks = aBefore :=
    (clipped_marks_at_crossing (List.all_eq_true.mp ord a aMem) (bounded a aMem) readA).1
  have bKeep : b'.marks = bAfter := by
    have keep := (clipped_marks_at_crossing (List.all_eq_true.mp ord b bMem) (bounded b bMem) readB).2
    cases dir : a.forward <;> cases back : b.forward <;> simp_all [b', lo, hi]
  let boundary : Junction := if ac = .north then .north else .south
  have isRay : boundary.switchWalls = true := by cases ac <;> rfl
  obtain ⟨pref, fullPre, outPre⟩ := word_in_same_prefix pre
    (r := a) (s := a') (tail := middle ++ b :: post) (rest := b' :: post) (Run.clipped_height a lo hi).symm
  obtain ⟨mid, midRead, _⟩ := word_in_same_prefix middle (r := b) (s := b) (tail := post) (rest := post) rfl
  have aLevel : a'.height = a.height := Run.clipped_height a lo hi
  have bLevel : b'.height = b.height := Run.clipped_height b lo hi
  have bRead : word (b :: post) = lettersOfMarks bBefore ++ [boundary] ++ word (b' :: post) := by
    cases post <;>
      simp only [word, readB, bKeep, bLevel, boundary, lettersOfMarks, List.map_append, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  let nextTurn := if a.height > ((middle ++ b :: post).head?.map Run.height).getD 0 then Junction.east else .west
  have firstRead : word (a :: (middle ++ b :: post)) =
      lettersOfMarks aBefore ++ [boundary] ++ lettersOfMarks aAfter ++ [nextTurn] ++
        word (middle ++ b :: post) := by
    cases middle <;> simp [word, lettersOfMarks, boundary, readA, nextTurn, List.append_assoc]
  let before := pref ++ lettersOfMarks aBefore
  let inside := lettersOfMarks aAfter ++ [nextTurn] ++ mid ++ lettersOfMarks bBefore
  let after := word (b' :: post)
  refine ⟨before, inside, after, boundary, isRay, ?_, ?_⟩
  · rw [fullPre, firstRead, midRead, bRead]
    simp [before, inside, after, List.append_assoc]
  · change word (slice full lo hi) = before ++ _ :: after
    rw [shape, outPre]
    simp only [before, after, word, lettersOfMarks, aKeep, aLevel, bLevel, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Clipping to the side of a two-crossing excursion keeps its full
intermediate runs and clips the two crossing runs at the cut. -/
theorem slice_inside_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    slice (pre ++ a :: (middle ++ b :: post)) lo hi =
      a.clipped lo hi :: (middle ++ [b.clipped lo hi]) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then line else 0
  let hi := if a.forward then bound else line
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := by simp [full]
  have midMem (r : Run) (mem : r ∈ middle) : r ∈ full := by simp [full, mem]
  obtain ⟨_, outside, inside⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have keep (r : Run) (member : r ∈ full) (crossing : r.left < line ∧ line < r.right) :
      max lo r.left < min hi r.right := by
    have bound := bounded r member
    cases dir : a.forward <;> simp [dir, lo, hi] <;> omega
  have excluded (r : Run) (mem : r ∈ pre ++ post) : r.right ≤ lo ∨ hi ≤ r.left := by
    have side := outside r mem
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega
  have preGone : slice pre lo hi = [] :=
    slice_eq_nil_of_outside (fun r mem => excluded r (List.mem_append_left _ mem))
  have postGone : slice post lo hi = [] :=
    slice_eq_nil_of_outside (fun r mem => excluded r (List.mem_append_right _ mem))
  have ordered : middle.all Run.wellOrdered = true := List.all_eq_true.mpr (fun r mem =>
    List.all_eq_true.mp (ordered_of_check checked) r (midMem r mem))
  have midKept : slice middle lo hi = middle := slice_eq_of_contained ordered (fun r mem => by
    have side := inside r mem
    have bound := bounded r (midMem r mem)
    cases dir : a.forward <;> simp [dir, lo, hi] at side ⊢ <;> omega)
  change slice (pre ++ a :: (middle ++ b :: post)) lo hi = _
  rw [slice_append_runs, preGone, List.nil_append]
  have take (r : Run) (rest : List Run) (positive : max lo r.left < min hi r.right) :
      slice (r :: rest) lo hi = r.clipped lo hi :: slice rest lo hi := by
    simp only [slice, List.filter_cons, decide_eq_true positive, ↓reduceIte, List.map_cons]
  rw [take a _ (keep a aMem aCross), slice_append_runs, midKept,
    take b _ (keep b bMem bCross), postGone]

/-- The right side of a two-crossing separator consists of the two
clipped crossing runs and the complete runs traversed between them. -/
theorem slice_inside_right_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (goRight : a.forward = true) :
    slice (pre ++ a :: (middle ++ b :: post)) line bound =
      a.clipped line bound :: (middle ++ [b.clipped line bound]) := by
  simpa only [goRight, ite_true] using slice_inside_excursion checked bounded aCross bCross apart

/-- The inside slice reads exactly the letters between the two
boundary rays of the excursion and retains their intervening segments. -/
theorem word_of_slice_inside_right_excursion {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (goRight : a.forward = true) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    ∃ (before after : List Junction) (entering leaving : Junction),
      entering.switchWalls = true ∧ leaving.switchWalls = true ∧
      word full = before ++ entering :: (word inside ++ leaving :: after) ∧
      (pre ≠ [] ∨ post ≠ [] → before ≠ [] ∨ after ≠ []) ∧
      ∃ front back, columns full = front ++ columns inside ++ back ∧ front.length = before.length + 1 ∧
        (∀ c ∈ front ++ back, c.2.1 ≤ line ∧ c.2.2 ≤ line) ∧
        (let aOut := a.clipped 0 line
         let bOut := b.clipped 0 line
         word (pre ++ [aOut]) = before ∧ word (bOut :: post) = after ∧
           columns (pre ++ [aOut]) = front ∧ columns (bOut :: post) = back) ∧
        ∀ cut : Nat,
          (∀ m ∈ a.marks, line < m.1 → cut ≤ m.1) →
          (∀ m ∈ b.marks, line < m.1 → cut ≤ m.1) →
          line < cut → cut ≤ a.right → cut ≤ b.right →
          let shortened := pre ++ a.clipped 0 cut :: b.clipped 0 cut :: post
          word shortened = before ++ entering :: (if a.height > b.height then .east else .west) :: leaving :: after ∧
          columns shortened = front ++ [(a.height, line, cut), (b.height, cut, line)] ++ back := by
  let full := pre ++ a :: (middle ++ b :: post)
  let head := a.clipped line bound
  let last := b.clipped line bound
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have ord := ordered_of_check checked
  have aOrder := List.all_eq_true.mp ord a am
  have bOrder := List.all_eq_true.mp ord b bm
  obtain ⟨ac, amark⟩ := markAt_of_separator_crossing separate am aCross
  obtain ⟨bc, bmark⟩ := markAt_of_separator_crossing separate bm bCross
  obtain ⟨aBefore, aAfter, readA⟩ := List.append_of_mem amark
  obtain ⟨bBefore, bAfter, readB⟩ := List.append_of_mem bmark
  obtain ⟨opp, _, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
  have returnLeft : b.forward = false := by
    cases dir : b.forward
    · rfl
    · exact (opp (goRight.trans dir.symm)).elim
  have aKeep : head.marks = aAfter := by
    simpa only [head, goRight, ↓reduceIte] using (clipped_marks_at_crossing aOrder (bounded a am) readA).2
  have bKeep : last.marks = bBefore := by
    simpa only [last, returnLeft, Bool.false_eq_true, ↓reduceIte] using
      (clipped_marks_at_crossing bOrder (bounded b bm) readB).1
  let turn := if a.height > ((middle ++ b :: post).head?.map Run.height).getD 0 then Junction.east else .west
  let enter := if ac = .north then Junction.north else .south
  let leave := if bc = .north then Junction.north else .south
  let after := lettersOfMarks bAfter ++ (match post with
    | [] => []
    | next :: _ => [if b.height > next.height then Junction.east else .west]) ++ word post
  obtain ⟨prefixWord, readPre, _⟩ := word_in_same_prefix pre
    (r := a) (s := a) (tail := middle ++ b :: post) (rest := middle ++ b :: post) rfl
  obtain ⟨midWord, readMid, readMidClip⟩ := word_in_same_prefix middle
    (r := b) (s := last) (tail := post) (rest := []) (Run.clipped_height b line bound).symm
  have fromA : word (a :: (middle ++ b :: post)) = lettersOfMarks aBefore ++ [enter] ++
      lettersOfMarks aAfter ++ [turn] ++ word (middle ++ b :: post) := by
    cases middle <;> simp [word, lettersOfMarks, enter, readA, turn, List.append_assoc]
  have fromB : word (b :: post) = lettersOfMarks bBefore ++ [leave] ++ after := by
    cases post <;> simp [word, lettersOfMarks, leave, readB, after, List.append_assoc]
  have fromHead : word (head :: (middle ++ [last])) =
      lettersOfMarks aAfter ++ [turn] ++ word (middle ++ [last]) := by
    have headHeight : head.height = a.height := Run.clipped_height a line bound
    have lastHeight : last.height = b.height := Run.clipped_height b line bound
    cases middle <;> simp [word, lettersOfMarks, aKeep, headHeight, lastHeight, turn]
  have fromLast : word [last] = lettersOfMarks bBefore := by simp [word, lettersOfMarks, bKeep]
  have clip := slice_inside_right_excursion checked bounded aCross bCross apart goRight
  change slice full line bound = head :: (middle ++ [last]) at clip
  have prefixLength : prefixWord.length = (pre.map (fun r => r.marks.length + 1)).sum := by
    have long := word_length_from_run_sizes (runs := full) (by simp [full])
    have short := word_length_from_run_sizes (runs := a :: (middle ++ b :: post)) (by simp)
    have readLen := congrArg List.length readPre
    simp only [List.length_append] at readLen
    have split : (full.map (fun r => r.marks.length + 1)).sum =
        (pre.map (fun r => r.marks.length + 1)).sum +
          ((a :: (middle ++ b :: post)).map (fun r => r.marks.length + 1)).sum := by
      simp only [full, List.map_append, List.sum_append]
    rw [split, ← short] at long
    change (word full).length = _ at readLen
    omega
  refine ⟨prefixWord ++ lettersOfMarks aBefore, after, enter, leave,
    by cases ac <;> rfl, by cases bc <;> rfl, ?_, ?_, ?_⟩
  · change word full = _
    rw [readPre, fromA, readMid, fromB, clip, fromHead, readMidClip, fromLast]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · intro exterior
    rcases exterior with preMore | postMore
    · left
      have prefixMore : prefixWord ≠ [] := by
        have positive : 0 < (pre.map (fun r => r.marks.length + 1)).sum := by
          cases pre <;> simp_all
        exact List.length_pos_iff.mp (prefixLength.symm ▸ positive)
      simp [prefixMore]
    · right
      cases post <;> simp_all [after]
  · let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
    have dataEq (rs : List Run) : columns rs = rs.flatMap data := Segment.all_traversalData rs
    let firstPoints := a.start :: aBefore.map Prod.fst
    let afterPoints := aAfter.map Prod.fst ++ [a.finish]
    let lastPoints := b.start :: bBefore.map Prod.fst
    let restPoints := bAfter.map Prod.fst ++ [b.finish]
    let approach := ((firstPoints ++ [line]).zip (firstPoints ++ [line]).tail).map (a.height, ·)
    let departure := ((line :: restPoints).zip restPoints).map (b.height, ·)
    have aPoints : a.points = firstPoints ++ line :: afterPoints := by
      simp [Run.points, readA, firstPoints, afterPoints, List.append_assoc]
    have bPoints : b.points = lastPoints ++ line :: restPoints := by
      simp [Run.points, readB, lastPoints, restPoints, List.append_assoc]
    have headPoints : head.points = line :: afterPoints := by
      have heading : a.start < a.finish := of_decide_eq_true goRight
      have start : head.start = line := by simp [head, Run.clipped, goRight, max_eq_left aCross.1.le]
      have finish : head.finish = a.finish := by
        have endBound : a.finish ≤ bound := (le_max_right _ _).trans (bounded a am)
        simp only [head, Run.clipped, goRight, ↓reduceIte, Run.right, max_eq_right heading.le,
          min_eq_right endBound]
      simp only [Run.points, start, aKeep, finish, afterPoints, List.cons_append]
    have lastShape : last.points = lastPoints ++ [line] := by
      have heading : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
      have start : last.start = b.start := by
        have startBound : b.start ≤ bound := (le_max_left _ _).trans (bounded b bm)
        simp only [last, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, Run.right,
          max_eq_left heading, min_eq_right startBound]
      have finish : last.finish = line := by simp [last, Run.clipped, returnLeft, max_eq_left bCross.1.le]
      simp only [Run.points, start, bKeep, finish, lastPoints, List.cons_append]
    have splitA : data a = approach ++ data head := by
      rw [show data a = ((a.points.zip a.points.tail).map (a.height, ·)) from rfl, aPoints, zip_tail_at_crossing]
      simp only [data, List.map_append, approach, headPoints,
        head, Run.clipped_height, List.tail_cons]
    have splitB : data b = data last ++ departure := by
      rw [show data b = ((b.points.zip b.points.tail).map (b.height, ·)) from rfl, bPoints, zip_tail_at_crossing]
      simp only [data, List.map_append, lastShape, departure,
        last, Run.clipped_height, List.tail_cons]
    refine ⟨pre.flatMap data ++ approach, departure ++ post.flatMap data, ?_, ?_, ?_, ?_, ?_⟩
    · change columns full = pre.flatMap data ++ approach ++ columns (slice full line bound) ++
        (departure ++ post.flatMap data)
      rw [clip, dataEq, dataEq]
      simp only [full, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, splitA, splitB,
        List.append_assoc, List.append_nil]
    · have size (rs : List Run) : (rs.flatMap data).length = (rs.map (fun r => r.marks.length + 1)).sum := by
        simp only [List.length_flatMap, List.length_map, data, Run.points, List.length_zip,
          List.length_tail, List.length_cons, List.length_append, List.length_nil, List.length_map, Nat.zero_add,
          Nat.add_sub_cancel, min_eq_right (Nat.le_succ _)]
      simp only [List.length_append, List.length_map, size, prefixLength, lettersOfMarks,
        approach, List.length_zip, List.length_tail, List.length_append, List.length_nil, firstPoints, List.length_cons,
        Nat.zero_add, min_eq_right (Nat.sub_le _ _)]
      omega
    · intro col mem
      obtain ⟨_, outside, _⟩ := runs_on_sides_of_two_crossings checked aCross bCross apart
      have near (rs : List Run) (within : ∀ r ∈ rs, r ∈ pre ++ post)
          {c : Nat × Nat × Nat} (inRs : c ∈ rs.flatMap data) : c.2.1 ≤ line ∧ c.2.2 ≤ line := by
        obtain ⟨r, rm, found⟩ := List.mem_flatMap.mp inRs
        obtain ⟨p, pair, rfl⟩ := List.mem_map.mp found
        have rMem : r ∈ full := by
          rcases List.mem_append.mp (within r rm) with hm | hm <;> simp [full, hm]
        have rOrder := List.all_eq_true.mp ord r rMem
        have maxR : r.right < line := by simpa only [goRight, ↓reduceIte] using outside r (within r rm)
        have ⟨l, h⟩ := List.of_mem_zip pair
        exact ⟨((r.point_between_edges rOrder l).2.trans maxR.le),
          ((r.point_between_edges rOrder (List.mem_of_mem_tail h)).2.trans maxR.le)⟩
      have beforeLine (p : Nat) (h : p ∈ firstPoints ++ [line]) : p ≤ line := by
        have ⟨earlier, _⟩ := ordered_marks_at_crossing aOrder readA
        rcases List.mem_append.mp h with hm | hm
        · rcases List.mem_cons.mp hm with rfl | atMark
          · have dir : a.start < a.finish := of_decide_eq_true goRight
            exact (show a.left = a.start from min_eq_left dir.le) ▸ aCross.1.le
          · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp atMark
            have less : m.1 < line := by simpa only [goRight, ↓reduceIte] using earlier m mm
            exact less.le
        · obtain rfl := List.mem_singleton.mp hm
          rfl
      have afterLine (p : Nat) (h : p ∈ line :: restPoints) : p ≤ line := by
        have ⟨_, later⟩ := ordered_marks_at_crossing bOrder readB
        rcases List.mem_cons.mp h with rfl | hm
        · rfl
        · rcases List.mem_append.mp hm with atMark | atFinish
          · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp atMark
            have less : m.1 < line := by simpa only [returnLeft, Bool.false_eq_true, ↓reduceIte] using later m mm
            exact less.le
          · obtain rfl := List.mem_singleton.mp atFinish
            have dir : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
            exact (show b.left = b.finish from min_eq_right dir) ▸ bCross.1.le
      rcases List.mem_append.mp mem with leading | trailing
      · rcases List.mem_append.mp leading with starts | approaching
        · exact near pre (fun r rm => List.mem_append_left _ rm) starts
        · obtain ⟨p, pm, rfl⟩ := List.mem_map.mp approaching
          exact ⟨beforeLine _ (List.of_mem_zip pm).1, beforeLine _ (List.mem_of_mem_tail (List.of_mem_zip pm).2)⟩
      · rcases List.mem_append.mp trailing with departing | ends
        · obtain ⟨p, pm, rfl⟩ := List.mem_map.mp departing
          exact ⟨afterLine _ (List.of_mem_zip pm).1, afterLine _ (List.mem_cons_of_mem _ (List.of_mem_zip pm).2)⟩
        · exact near post (fun r rm => List.mem_append_right _ rm) ends
    · let aOut := a.clipped 0 line
      let bOut := b.clipped 0 line
      have leftA : aOut.marks = aBefore := by
        simpa only [aOut, goRight, ↓reduceIte] using (clipped_marks_at_crossing aOrder (bounded a am) readA).1
      have leftB : bOut.marks = bAfter := by
        simpa only [bOut, returnLeft, Bool.false_eq_true, ↓reduceIte] using
          (clipped_marks_at_crossing bOrder (bounded b bm) readB).2
      have pointsA : aOut.points = firstPoints ++ [line] := by
        have forward := of_decide_eq_true goRight
        have aStart : aOut.start = a.start := by
          simp only [aOut, Run.clipped, goRight, ↓reduceIte, Nat.zero_max, Run.left, min_eq_left forward.le]
        have aFinish : aOut.finish = line := by
          simp only [aOut, Run.clipped, goRight, ↓reduceIte, min_eq_left aCross.2.le]
        simp only [Run.points, aStart, aFinish, leftA, firstPoints, List.cons_append]
      have pointsB : bOut.points = line :: restPoints := by
        have backward := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
        have bStart : bOut.start = line := by
          simp only [bOut, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, min_eq_left bCross.2.le]
        have bFinish : bOut.finish = b.finish := by
          simp only [bOut, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, Nat.zero_max, Run.left,
            min_eq_right backward]
        simp only [Run.points, bStart, bFinish, leftB, restPoints, List.cons_append]
      have aLevel : aOut.height = a.height := Run.clipped_height a 0 line
      have bLevel : bOut.height = b.height := Run.clipped_height b 0 line
      obtain ⟨pref, sameRead, oldPrefix⟩ := word_in_same_prefix pre
        (r := a) (s := aOut) (tail := middle ++ b :: post) (rest := []) aLevel.symm
      have same := List.append_cancel_right (sameRead.symm.trans readPre)
      refine ⟨?_, ?_, ?_, ?_⟩
      · change word (pre ++ aOut :: []) = _
        rw [oldPrefix, same]
        simp [word, leftA, lettersOfMarks]
      · change word (bOut :: post) = _
        cases post <;> simp [word, leftB, bLevel, after, lettersOfMarks]
      · change columns (pre ++ [aOut]) = _
        rw [dataEq]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          data, pointsA, aLevel, approach]
      · change columns (bOut :: post) = _
        rw [dataEq]
        simp only [List.flatMap_cons, data, pointsB, bLevel, List.tail_cons, departure]
    · intro cut pastA pastB beyond aReaches bReaches
      have keptMark (r : Run) (valid : r.wellOrdered = true) (m : Mark)
          (mem : m ∈ r.marks) (before : m.1 ≤ line) :
          (decide (0 < m.1) && decide (m.1 < cut)) = true := by
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (r.mark_inside valid mem).1.pos,
          decide_eq_true (before.trans_lt beyond)⟩
      obtain ⟨oldA, newA⟩ := ordered_marks_at_crossing aOrder readA
      obtain ⟨oldB, newB⟩ := ordered_marks_at_crossing bOrder readB
      let clippedA := a.clipped 0 cut
      let clippedB := b.clipped 0 cut
      let kept (m : Mark) := decide (0 < m.1) && decide (m.1 < cut)
      have takeA : clippedA.marks = aBefore ++ [(line, ac)] := by
        have keepBefore : aBefore.filter kept = aBefore := by
          apply List.filter_eq_self.mpr
          intro m mem
          have below : m.1 < line := by simpa only [goRight, ↓reduceIte] using oldA m mem
          exact keptMark a aOrder m (readA.symm ▸ List.mem_append_left _ mem) below.le
        have discardAfter : aAfter.filter kept = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro m mem keep
          have tooFar := pastA m (readA.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))
            (by simpa only [goRight, ↓reduceIte] using newA m mem)
          exact tooFar.not_gt (of_decide_eq_true (Bool.and_eq_true_iff.mp keep).2)
        rw [show clippedA.marks = a.marks.filter kept from Run.clipped_marks a 0 cut]
        have keepMiddle : kept (line, ac) = true := keptMark a aOrder (line, ac) amark le_rfl
        simp only [readA, List.filter_append, List.filter_cons, keepBefore, keepMiddle, ↓reduceIte,
          discardAfter]
      have takeB : clippedB.marks = (line, bc) :: bAfter := by
        have discardBefore : bBefore.filter kept = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro m mem keep
          have tooFar := pastB m (readB.symm ▸ List.mem_append_left _ mem)
            (by simpa only [returnLeft, Bool.false_eq_true, ↓reduceIte] using oldB m mem)
          exact tooFar.not_gt (of_decide_eq_true (Bool.and_eq_true_iff.mp keep).2)
        have keepAfter : bAfter.filter kept = bAfter := by
          apply List.filter_eq_self.mpr
          intro m mem
          have below : m.1 < line := by simpa only [returnLeft, Bool.false_eq_true, ↓reduceIte] using newB m mem
          exact keptMark b bOrder m (readB.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)) below.le
        rw [show clippedB.marks = b.marks.filter kept from Run.clipped_marks b 0 cut]
        have keepMiddle : kept (line, bc) = true := keptMark b bOrder (line, bc) bmark le_rfl
        simp only [readB, List.filter_append, List.filter_cons, discardBefore, keepMiddle, ↓reduceIte,
          keepAfter, List.nil_append]
      obtain ⟨pref, sameRead, stubRead⟩ := word_in_same_prefix pre
        (r := a) (s := clippedA) (tail := middle ++ b :: post) (rest := clippedB :: post)
        (Run.clipped_height a 0 cut).symm
      have eq := List.append_cancel_right (sameRead.symm.trans readPre)
      have aLevel : clippedA.height = a.height := Run.clipped_height a 0 cut
      have bLevel : clippedB.height = b.height := Run.clipped_height b 0 cut
      constructor
      · change word (pre ++ clippedA :: clippedB :: post) = _
        rw [stubRead, eq]
        cases post <;> simp [word, takeA, takeB, aLevel, bLevel, after, enter, leave, lettersOfMarks, List.append_assoc]
      · have aEnds : clippedA.start = a.start ∧ clippedA.finish = cut := by
          have dir : a.start < a.finish := of_decide_eq_true goRight
          simp only [clippedA, Run.clipped, goRight, ↓reduceIte, Nat.zero_max, Run.left,
            min_eq_left dir.le, min_eq_left aReaches, and_self]
        have bEnds : clippedB.start = cut ∧ clippedB.finish = b.finish := by
          have dir : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false returnLeft)
          simp only [clippedB, Run.clipped, returnLeft, Bool.false_eq_true, ↓reduceIte, Nat.zero_max,
            min_eq_left bReaches, Run.left, min_eq_right dir, and_self]
        have pointsA : clippedA.points = firstPoints ++ line :: [cut] := by
          simp only [Run.points, aEnds.1, aEnds.2, takeA, List.map_append, List.map_cons, List.map_nil,
            firstPoints, List.cons_append, List.append_assoc, List.nil_append]
        have pointsB : clippedB.points = [cut] ++ line :: restPoints := by
          simp only [Run.points, bEnds.1, bEnds.2, takeB, List.map_cons, restPoints, List.cons_append, List.nil_append]
        have dataA : data clippedA = approach ++ [(a.height, line, cut)] := by
          rw [show data clippedA = (clippedA.points.zip clippedA.points.tail).map (clippedA.height, ·) from rfl,
            pointsA, zip_tail_at_crossing]
          simp only [aLevel, approach, List.map_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil]
        have dataB : data clippedB = (b.height, cut, line) :: departure := by
          simp only [data, pointsB, bLevel, departure, List.cons_append, List.nil_append, List.tail_cons,
            List.zip_cons_cons, List.map_cons]
        change columns (pre ++ clippedA :: clippedB :: post) = _
        rw [dataEq]
        simp only [List.flatMap_append, List.flatMap_cons, dataA, dataB, List.append_assoc, List.cons_append,
          List.nil_append]

/-- If the original drawing has a complete run outside the excursion,
the inside word with two added caps is strictly shorter. -/
theorem capped_word_of_slice_inside_right_excursion_shorter
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (goRight : a.forward = true) (exterior : pre ≠ [] ∨ post ≠ []) :
    let full := pre ++ a :: (middle ++ b :: post)
    (Junction.east :: word (slice full line bound) ++ [Junction.west]).length < (word full).length := by
  obtain ⟨before, after, enter, leave, _, _, read, outer, _⟩ :=
    word_of_slice_inside_right_excursion checked bounded aCross bCross apart separate goRight
  dsimp only at read ⊢
  have more : 0 < before.length + after.length := by
    rcases outer exterior with preMore | postMore
    · exact Nat.add_pos_left (List.length_pos_iff.mpr preMore) _
    · exact Nat.add_pos_right _ (List.length_pos_iff.mpr postMore)
  conv_rhs => rw [read]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- The checked shortcut one unit to the right of a separator keeps
both aligned rays. Its exterior segments have the same traversal
data as in the original drawing. -/
theorem checked_right_ray_shortcut
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (evenPoints : ∀ r ∈ pre ++ a :: (middle ++ b :: post), ∀ p ∈ r.points, p % 2 = 0)
    (evenLine : line % 2 = 0) (positive : 0 < line)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (goRight : a.forward = true) (nontrivial : middle ≠ []) :
    let full := pre ++ a :: (middle ++ b :: post)
    let inside := slice full line bound
    let short := slice full 0 (line + 1)
    let columns (rs : List Run) := (Segment.all rs).map (fun s => (s.height, s.traversalEndpoints))
    check short = true ∧ (word short).length < (word full).length ∧
    ∃ (before after : List Junction) (enter leave : Junction) (front back : List (Nat × Nat × Nat)),
      enter.switchWalls = true ∧ leave.switchWalls = true ∧
      word full = before ++ enter :: (word inside ++ leave :: after) ∧
      word short = before ++ enter :: (if a.height > b.height then .east else .west) :: leave :: after ∧
      columns full = front ++ columns inside ++ back ∧
      columns short = front ++ [(a.height, line, line + 1), (b.height, line + 1, line)] ++ back ∧
      front.length = before.length + 1 ∧
      (∀ c ∈ front ++ back, c.2.1 ≤ line ∧ c.2.2 ≤ line) := by
  obtain ⟨valid, shorter, shape, _, _⟩ := check_slice_replacing_excursion_by_turn checked bounded evenPoints evenLine
    positive aCross bCross apart separate nontrivial
  simp only [goRight, ↓reduceIte] at valid shorter shape
  obtain ⟨before, after, enter, leave, entering, leaving, read, _, front, back, columns, offset, bounds, _, shortcut⟩ :=
    word_of_slice_inside_right_excursion checked bounded aCross bCross apart separate goRight
  obtain ⟨shortRead, shortData⟩ := shortcut (line + 1) (fun _ _ h => Nat.succ_le_of_lt h)
    (fun _ _ h => Nat.succ_le_of_lt h)
    (by omega) (by omega) (by omega)
  rw [← shape] at shortRead shortData
  exact ⟨valid, shorter, before, after, enter, leave, front, back, entering, leaving,
    read, shortRead, columns, shortData, offset, bounds⟩

end MapFolding.RayDiagram

namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment RayMatching ComponentAssembly

private theorem list_split_two {α : Type} {xs : List α} {a b : α}
    (am : a ∈ xs) (bm : b ∈ xs) (different : a ≠ b) :
    ∃ pre middle post, xs = pre ++ a :: (middle ++ b :: post) ∨
      xs = pre ++ b :: (middle ++ a :: post) := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem am
  rcases List.mem_append.mp bm with earlier | later
  · obtain ⟨pre, middle, rfl⟩ := List.append_of_mem earlier
    exact ⟨pre, middle, after, Or.inr (by simp [List.append_assoc])⟩
  · obtain eq | later := List.mem_cons.mp later
    · exact (different eq.symm).elim
    · obtain ⟨middle, post, rfl⟩ := List.append_of_mem later
      exact ⟨before, middle, post, Or.inl rfl⟩

private theorem avoids_crossings_of_nodup {α : Type} [DecidableEq α]
    {pre middle post : List α} {a b : α}
    (nodup : (pre ++ a :: (middle ++ b :: post)).Nodup) {p : α}
    (mem : p ∈ pre ++ middle ++ post) : p ≠ a ∧ p ≠ b := by
  have ⟨_, tail, preDisjoint⟩ := List.nodup_append.mp nodup
  have ⟨notA, rest⟩ := List.nodup_cons.mp tail
  have ⟨_, tailB, midDisjoint⟩ := List.nodup_append.mp rest
  have ⟨notB, _⟩ := List.nodup_cons.mp tailB
  rcases List.mem_append.mp mem with early | late
  · rcases List.mem_append.mp early with first | interior
    · exact ⟨preDisjoint p first a List.mem_cons_self, preDisjoint p first b (by simp)⟩
    · refine ⟨fun eq => notA (eq ▸ List.mem_append_left _ interior), ?_⟩
      exact midDisjoint p interior b List.mem_cons_self
  · exact ⟨fun eq => notA (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ late)),
      fun eq => notB (eq ▸ late)⟩

/-- Factor a drawing at the two runs that cross a separator. -/
structure TwoRayExcursion (runs : List Run) (line : Nat) where
  pre : List Run
  middle : List Run
  post : List Run
  entering : Run
  leaving : Run
  drawing : runs = pre ++ entering :: (middle ++ leaving :: post)
  enters : entering.left < line ∧ line < entering.right
  leaves : leaving.left < line ∧ line < leaving.right
  apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left
  fresh : line ∉ stationAbscissas runs

/-- If exactly two rays lie at the separator, their two runs are the only
ones crossing it. The three remaining lists follow traversal order. -/
private theorem exists_twoRayExcursion_of_pair
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) {j k : Fin w.length} (before : j < k)
    (rays : raysAt x line = {j, k}) :
    Nonempty (TwoRayExcursion (drawWord x h) line) := by
  classical
  let runs := drawWord x h
  have jRay : j ∈ raysAt x line := by rw [rays]; simp
  have kRay : k ∈ raysAt x line := by rw [rays]; simp
  have consecutive (l : Fin w.length) (jl : j < l) (lk : l < k) : l ∉ raysAt x line := by
    rw [rays, Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim (fun eq => jl.ne eq.symm) lk.ne
  have opposite := (separator.return_between_consecutive_rays before jRay kRay consecutive).2
  have different : gapRun w j.castSucc ≠ gapRun w k.castSucc := by
    intro eq
    have dir : goingRight w j.val = goingRight w k.val :=
      congrArg (fun ri : RunIndex w => ri.val % 2 == 0) eq
    cases heading : goingRight w j.val <;> simp_all
  have crossingRun {i : Fin w.length} (iRay : i ∈ raysAt x line) :
      ∃ r ∈ runs, r.height = h (gapRun w i.castSucc) ∧ r.left < line ∧ line < r.right := by
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp iRay
    obtain ⟨c, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay i).symm.trans ray)
    obtain ⟨r, mem, level, mark⟩ := drawWord_mark_of_order order read
    have ordered := List.all_eq_true.mp (ordered_of_check checked) r mem
    exact ⟨r, mem, level, atLine ▸ r.mark_inside ordered mark⟩
  obtain ⟨a, am, aHeight, aCross⟩ := crossingRun jRay
  obtain ⟨b, bm, bHeight, bCross⟩ := crossingRun kRay
  have ab : a ≠ b := fun eq => different (injective (aHeight.symm.trans ((congrArg Run.height eq).trans bHeight)))
  have sep := separator.isSeparator order injective
  have only (s : Run) (mem : s ∈ runs) (cross : s.left < line ∧ line < s.right) : s = a ∨ s = b := by
    obtain ⟨c, mark⟩ := RayDiagram.markAt_of_separator_crossing sep mem cross
    obtain ⟨i, d, read, level, eq⟩ := drawWord_mark_origin_of_order order mem mark
    have label : (w.get i).switchWalls = true := by rw [switchWalls_eq_isRay i]; simp [read]
    have atLine : x (markerPoint i) = line := (congrArg Prod.fst eq).symm
    have iMem : i ∈ raysAt x line := mem_raysAt.mpr ⟨label, atLine⟩
    rw [rays, Finset.mem_insert, Finset.mem_singleton] at iMem
    rcases iMem with rfl | rfl
    · exact Or.inl (drawWord_run_eq_of_height injective mem am (level.trans aHeight.symm))
    · exact Or.inr (drawWord_run_eq_of_height injective mem bm (level.trans bHeight.symm))
  have notStation (p : WordPoint w) (station : IsStation w p) : x p ≠ line := by
    intro atLine
    obtain ⟨ray, close⟩ := mem_raysAt.mp jRay
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      (stations station (atLine.trans close.symm) ▸ station)
  have fresh : line ∉ stationAbscissas runs := by
    rw [show runs = drawWord x h from rfl, drawWord_stations]
    rintro point
    obtain ⟨p, pm, eq⟩ := List.mem_map.mp point
    exact notStation p (mem_stationIndices_iff.mp pm) eq
  have avoid (s : Run) (mem : s ∈ runs) (neA : s ≠ a) (neB : s ≠ b) :
      s.right < line ∨ line < s.left := by
    obtain ⟨g, _, left, right⟩ := drawWord_run_span_of_gaps order.gaps mem
    have l := fun eq => notStation (runLeftPoint g).val (runLeftPoint g).property (left.symm.trans eq)
    have r := fun eq => notStation (runRightPoint g).val (runRightPoint g).property (right.symm.trans eq)
    by_contra! between
    exact (only s mem ⟨lt_of_le_of_ne between.2 l, lt_of_le_of_ne between.1 (Ne.symm r)⟩).elim neA neB
  have nodup : runs.Nodup := (heights_nodup_of_check checked).of_map
  have factor {u v : Run} {pre middle post : List Run}
      (split : runs = pre ++ u :: (middle ++ v :: post))
      (uCross : u.left < line ∧ line < u.right) (vCross : v.left < line ∧ line < v.right)
      (choice : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
      Nonempty (TwoRayExcursion runs line) := by
    have apart (s : Run) (mem : s ∈ pre ++ middle ++ post) : s.right < line ∨ line < s.left := by
      have sm : s ∈ runs := by
        rw [split]
        rcases List.mem_append.mp mem with earlier | later
        · exact (List.mem_append.mp earlier).elim (List.mem_append_left _)
            (fun m => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
      obtain ⟨nu, nv⟩ := avoids_crossings_of_nodup (split ▸ nodup) mem
      rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact avoid s sm nu nv
      · exact avoid s sm nv nu
    exact ⟨⟨pre, middle, post, u, v, split, uCross, vCross, apart, fresh⟩⟩
  obtain ⟨pre, middle, post, split | split⟩ := list_split_two am bm ab
  · exact factor split aCross bCross (Or.inl ⟨rfl, rfl⟩)
  · exact factor split bCross aCross (Or.inr ⟨rfl, rfl⟩)

theorem exists_twoRayExcursion
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) (rays : (raysAt x line).card = 2) :
    Nonempty (TwoRayExcursion (drawWord x h) line) := by
  classical
  obtain ⟨j, k, different, eq⟩ := Finset.card_eq_two.mp rays
  rcases lt_or_gt_of_ne different with before | after
  · exact exists_twoRayExcursion_of_pair separator order injective (fun {_ _} => stations) checked before eq
  · exact exists_twoRayExcursion_of_pair separator order injective (fun {_ _} => stations) checked after
      (eq.trans (by rw [Finset.pair_comm]))

/-- At a separator with exactly two rays, replacing the excursion
by a turn gives a checked slice with at least two fewer junctions. -/
theorem exists_shorter_checked_slice_of_two_rays
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) {j k : Fin w.length} (before : j < k)
    (rays : raysAt x line = {j, k}) :
    ∃ lo hi, (lo = 0 ∧ hi = line ∨ lo = line ∧ line ≤ hi) ∧
      let shortened := slice (drawWord x h) lo hi
      check shortened = true ∧ (RayDiagram.word shortened).length + 2 ≤ w.length ∧
        ∃ before excursion after ray turn, ray.switchWalls = true ∧ turn.switchWalls = false ∧
          w = before ++ ray :: (excursion ++ ray :: after) ∧
          RayDiagram.word shortened = before ++ turn :: after := by
  classical
  let runs := drawWord x h
  obtain ⟨⟨pre, middle, post, u, v, split, uCross, vCross, apart, fresh⟩⟩ :=
    exists_twoRayExcursion_of_pair separator order injective (fun {_ _} => stations) checked before rays
  have split : runs = pre ++ u :: (middle ++ v :: post) := split
  let bound := Finset.univ.sup x
  have bounded (s : Run) (mem : s ∈ runs) : s.right ≤ bound := by
    obtain ⟨g, _, _, right⟩ := drawWord_run_span_of_gaps order.gaps mem
    exact right.trans_le (Finset.le_sup (Finset.mem_univ (runRightPoint g).val))
  have lineBound : line ≤ bound := vCross.2.le.trans (bounded v (split.symm ▸ by simp))
  have wordRead : RayDiagram.word runs = w := word_drawWord_of_order order
  have bounds (s : Run) (sm : s ∈ pre ++ u :: (middle ++ v :: post)) :=
    bounded s (split.symm ▸ sm)
  have sep := separator.isSeparator order injective
  have result := RayDiagram.check_slice_outside_excursion (split ▸ checked)
    bounds uCross vCross apart (split ▸ sep) (split ▸ fresh)
  obtain ⟨initial, excursion, final, ray, isRay, oldWord, newWord⟩ :=
    RayDiagram.word_of_separator_shortcut (split ▸ checked)
      bounds uCross vCross apart (split ▸ sep) (split ▸ fresh)
  let turn := if u.height > v.height then Junction.east else Junction.west
  have isTurn : turn.switchWalls = false := by dsimp [turn]; split <;> rfl
  rw [← split, wordRead] at result oldWord
  rw [← split] at newWord
  exact ⟨(if u.forward then 0 else line), (if u.forward then line else bound),
    by cases u.forward <;> simp [lineBound], result.1, result.2,
    initial, excursion, final, ray, turn, isRay, isTurn, oldWord, newWord⟩

end MapFolding.DiagramSeparator
