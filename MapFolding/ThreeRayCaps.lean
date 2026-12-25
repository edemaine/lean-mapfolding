import MapFolding.ThreeRayCapsCheck

/-! Cap the two left pieces of a three-ray separator. Independently
staggering the boundary ports preserves the horizontal run checks,
and the unmarked caps give a smaller checked word. -/

namespace MapFolding.RayDiagram

open RayMatching ThreeRayCapsInternal

private theorem first_mem_of_adjacent_snoc {α : Type} {xs : List α} {last u v : α}
    (edge : (u,v) ∈ (xs ++ [last]).zip (xs ++ [last]).tail) : u ∈ xs := by
  induction xs with
  | nil => simp at edge
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, Prod.mk.injEq] at edge
      exact List.mem_singleton.mpr edge.1
    | cons q rest =>
      have first : (u,v) = (p,q) ∨ (u,v) ∈ ((q :: rest) ++ [last]).zip ((q :: rest) ++ [last]).tail := by
        simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] using edge
      exact first.elim (fun eq => List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq)))
        (fun later => List.mem_cons_of_mem _ (ih later))


private theorem clipped_at_right_boundary {r : Run} {line : Nat}
    (crossing : r.left < line ∧ line < r.right) :
    let cut := r.clipped 0 line
    cut.left = r.left ∧ cut.right = line ∧ cut.forward = r.forward := by
  have positive : max 0 r.left < min line r.right := by simp [min_eq_left crossing.2.le, crossing.1]
  simpa only [Nat.zero_max, min_eq_left crossing.2.le] using r.clipped_bounds positive

private theorem slice_left_of_retained_runs {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true) (bounds : ∀ r ∈ runs, r.right ≤ line) :
    slice runs 0 line = runs := by
  have keep : runs.filter (fun r : Run => max 0 r.left < min line r.right) = runs := by
    apply List.filter_eq_self.mpr
    intro r mem
    have width : r.left < r.right := by
      have different := r.start_ne_finish (List.all_eq_true.mp ordered r mem)
      unfold Run.left Run.right
      omega
    simp [min_eq_right (bounds r mem), width]
  unfold slice
  rw [keep]
  conv_rhs => rw [← List.map_id runs]
  exact List.map_congr_left (fun r mem =>
    r.clipped_eq_self_of_bounds (List.all_eq_true.mp ordered r mem) ⟨Nat.zero_le _, bounds r mem⟩)

private theorem slice_left_of_outside_runs {runs : List Run} {line : Nat}
    (apart : ∀ r ∈ runs, line < r.left) :
    slice runs 0 line = [] := by
  have reject : runs.filter (fun r : Run => max 0 r.left < min line r.right) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r mem
    have lt := apart r mem
    simp only [Nat.zero_max, decide_eq_true_eq]
    exact fun overlap => lt.not_ge (overlap.le.trans (min_le_left _ _))
  rw [slice, reject, List.map_nil]

set_option maxHeartbeats 590000 in
/-- The left pieces at a three-crossing separator admit a checked capped
drawing when the original traversal enters on the left. The two ports
bounding the deleted right excursion are joined by two enclosing runs,
and the last port is followed by a third cap. -/
theorem check_leftThreePortCap_of_three_crossings
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line top : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (separator : IsSeparator (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) line)
    (positive : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), 1 < r.left)
    (bound : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.height ≤ top)
    (aCross : a.left < line ∧ line < a.right)
    (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line)
    (rightRuns : ∀ r ∈ firstMiddle ++ post, line < r.left) :
    check (leftThreePortCap pre secondMiddle (a.clipped 0 line) (b.clipped 0 line) (c.clipped 0 line) line top) = true := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let clip (r : Run) := r.clipped 0 line
  let core := pre ++ clip a :: clip b :: (secondMiddle ++ [clip c])
  have ord := ordered_of_check checked
  have path := RunConnections.of_check checked
  have conditions := RunConditions.of_check checked
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have cm : c ∈ full := by simp [full]
  have positiveLine := (Nat.zero_lt_one.trans (positive a am)).trans aCross.1
  have earlier (r : Run) (mem : r ∈ pre ++ secondMiddle) : r ∈ full := by
    simp only [full, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have preserved (r : Run) (mem : r ∈ pre ++ secondMiddle) : clip r = r :=
    r.clipped_eq_self_of_bounds (List.all_eq_true.mp ord r (earlier r mem)) ⟨Nat.zero_le _, (leftRuns r mem).le⟩
  have kept (r : Run) (mem : r ∈ pre ++ secondMiddle) : max 0 r.left < min line r.right := by
    have ordered := List.all_eq_true.mp ord r (earlier r mem)
    have ne := r.start_ne_finish ordered
    rw [Nat.zero_max, min_eq_right (leftRuns r mem).le]
    unfold Run.left Run.right
    omega
  have clipped (r : Run) (cross : r.left < line ∧ line < r.right) :
      max 0 r.left < min line r.right := by simp [min_eq_left cross.2.le, cross.1]
  have preKept : slice pre 0 line = pre :=
    slice_left_of_retained_runs (List.all_eq_true.mpr (fun r mem => List.all_eq_true.mp ord r
      (earlier r (List.mem_append_left _ mem)))) (fun r mem => (leftRuns r (List.mem_append_left _ mem)).le)
  have midKept : slice secondMiddle 0 line = secondMiddle :=
    slice_left_of_retained_runs (List.all_eq_true.mpr (fun r mem => List.all_eq_true.mp ord r
      (earlier r (List.mem_append_right _ mem)))) (fun r mem => (leftRuns r (List.mem_append_right _ mem)).le)
  have firstGone : slice firstMiddle 0 line = [] :=
    slice_left_of_outside_runs (fun r mem => rightRuns r (List.mem_append_left _ mem))
  have lastGone : slice post 0 line = [] :=
    slice_left_of_outside_runs (fun r mem => rightRuns r (List.mem_append_right _ mem))
  have sliceAppend (xs ys : List Run) : slice (xs ++ ys) 0 line = slice xs 0 line ++ slice ys 0 line := by
    simp [slice]
  have sliceCons (r : Run) (ys : List Run) (keep : max 0 r.left < min line r.right) :
      slice (r :: ys) 0 line = clip r :: slice ys 0 line := by
    simp only [slice, List.filter_cons, decide_eq_true keep, ite_true, List.map_cons, clip]
  have sliced : slice full 0 line = core := by
    unfold full
    rw [sliceAppend, preKept, sliceCons _ _ (clipped a aCross), sliceAppend, firstGone,
      List.nil_append, sliceCons _ _ (clipped b bCross), sliceAppend, midKept,
      sliceCons _ _ (clipped c cCross), lastGone]
  have slicedValid : RunConditions core := sliced ▸ conditions.slice
    (fun _ _ _ _ _ span => Nat.not_lt_zero _ span.1) separator
  have aData := clipped_at_right_boundary aCross
  have bData := clipped_at_right_boundary bCross
  have cData := clipped_at_right_boundary cCross
  have endA : (clip a).finish = line := by simp [clip, Run.clipped, heads.1, min_eq_left aCross.2.le]
  have startB : (clip b).start = line := by simp [clip, Run.clipped, heads.2.1, min_eq_left bCross.2.le]
  have endC : (clip c).finish = line := by simp [clip, Run.clipped, heads.2.2, min_eq_left cCross.2.le]
  have startA : (clip a).start = a.start := by
    have dir := of_decide_eq_true heads.1
    simp [clip, Run.clipped, heads.1, Run.left, min_eq_left dir.le]
  have endB : (clip b).finish = b.finish := by
    have dir := Nat.le_of_not_gt (of_decide_eq_false heads.2.1)
    simp [clip, Run.clipped, heads.2.1, Run.left, min_eq_right dir]
  have beforeRead : (pre ++ [a]).map clip = pre ++ [clip a] := by
    have old : pre.map clip = pre := by
      conv_rhs => rw [← List.map_id pre]
      exact List.map_congr_left (fun r mem => preserved r (List.mem_append_left _ mem))
    simp [List.map_append, old]
  have insideRead : (b :: (secondMiddle ++ [c])).map clip = clip b :: (secondMiddle ++ [clip c]) := by
    have old : secondMiddle.map clip = secondMiddle := by
      conv_rhs => rw [← List.map_id secondMiddle]
      exact List.map_congr_left (fun r mem => preserved r (List.mem_append_right _ mem))
    simp [List.map_append, old]
  have connected (rs : List Run)
      (oldEdge : ∀ u v, (u,v) ∈ rs.zip rs.tail → (u,v) ∈ full.zip full.tail)
      (leftEdge : ∀ u v, (u,v) ∈ rs.zip rs.tail → u.finish < line)
      (retained : ∀ r ∈ rs, max 0 r.left < min line r.right)
      (u v : Run) (edge : (u,v) ∈ (rs.map clip).zip (rs.map clip).tail) :
      u.finish < line ∧ v.start < line ∧ joins core u v = true := by
    rw [← List.map_tail, List.zip_map] at edge
    obtain ⟨⟨s,t⟩, st, eq⟩ := List.mem_map.mp edge
    obtain ⟨su, tv⟩ := Prod.mk.inj eq
    subst u
    subst v
    have member := oldEdge s t st
    have left := leftEdge s t st
    have new := joins_slice_of_positive checked member (Nat.zero_le _) left.le
      (retained s (List.of_mem_zip st).1) (retained t (List.mem_of_mem_tail (List.of_mem_zip st).2))
    have visible := new
    simp only [joins, Bool.and_eq_true, beq_iff_eq] at visible
    have endSame : (clip s).finish = s.finish := by
      unfold clip Run.clipped
      cases direction : s.forward
      · simp [Run.left, min_eq_right (Nat.le_of_not_gt (of_decide_eq_false direction))]
      · simp [Run.right, max_eq_right (Nat.le_of_lt (of_decide_eq_true direction)), min_eq_right left.le]
    refine ⟨endSame ▸ left, visible.1.1 ▸ (endSame ▸ left), sliced ▸ new⟩
  have beforeEdges u v (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) :
      (u,v) ∈ full.zip full.tail := by
    rw [show full = pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)) from rfl,
      zip_tail_at_crossing]
    exact List.mem_append_left _ edge
  have insideEdges u v (edge : (u,v) ∈ (b :: (secondMiddle ++ [c])).zip (secondMiddle ++ [c])) :
      (u,v) ∈ full.zip full.tail := by
    have split :
        full = (pre ++ a :: firstMiddle) ++ b :: (secondMiddle ++ c :: post) := by simp [full, List.append_assoc]
    have tailEdges : (u,v) ∈ (b :: (secondMiddle ++ c :: post)).zip (secondMiddle ++ c :: post) := by
      have splitTail := zip_tail_at_crossing (b :: secondMiddle) post c
      simp only [List.cons_append, List.tail_cons] at splitTail
      rw [splitTail]
      exact List.mem_append_left _ edge
    rw [split, zip_tail_at_crossing]
    exact List.mem_append_right _ tailEdges
  have aIsLeft (u v : Run) (edge : (u,v) ∈ (pre ++ [a]).zip (pre ++ [a]).tail) : u.finish < line :=
    (le_max_right _ _).trans_lt (leftRuns u (List.mem_append_left _ (first_mem_of_adjacent_snoc edge)))
  have bIsLeft (u v : Run) (edge : (u,v) ∈ (b :: (secondMiddle ++ [c])).zip (secondMiddle ++ [c])) :
      u.finish < line := by
    have edge : (u,v) ∈ ((b :: secondMiddle) ++ [c]).zip ((b :: secondMiddle) ++ [c]).tail := edge
    rcases List.mem_cons.mp (first_mem_of_adjacent_snoc edge) with rfl | stay
    · have dir := Nat.le_of_not_gt (of_decide_eq_false heads.2.1)
      simpa [Run.left, min_eq_right dir] using bCross.1
    · exact (le_max_right _ _).trans_lt (leftRuns u (List.mem_append_right _ stay))
  have beforeRetained (r : Run) (mem : r ∈ pre ++ [a]) : max 0 r.left < min line r.right := by
    rcases List.mem_append.mp mem with old | only
    · exact kept r (List.mem_append_left _ old)
    · have same := List.mem_singleton.mp only
      subst r
      exact clipped a aCross
  have insideRetained (r : Run) (mem : r ∈ b :: (secondMiddle ++ [c])) : max 0 r.left < min line r.right := by
    rcases List.mem_cons.mp mem with same | later
    · subst r
      exact clipped b bCross
    · rcases List.mem_append.mp later with old | only
      · exact kept r (List.mem_append_right _ old)
      · have same := List.mem_singleton.mp only
        subst r
        exact clipped c cCross
  have oldCore :
      ((stationAbscissas core).filter (· != line)).Sublist (stationAbscissas full) := by
    let init := (pre.head?.map Run.start).getD a.start
    have coreStations : stationAbscissas core =
        init :: (pre.map Run.finish ++ [line, b.finish] ++ secondMiddle.map Run.finish ++ [line]) := by
      cases pre <;> simp [stationAbscissas, core, init, endA, endB, endC, startA, List.append_assoc]
    have fullStations : stationAbscissas full =
        init :: (pre.map Run.finish ++ a.finish :: (firstMiddle.map Run.finish ++
          b.finish :: (secondMiddle.map Run.finish ++ c.finish :: post.map Run.finish))) := by
      cases pre <;> simp [stationAbscissas, full, init]
    let selected := init :: (pre.map Run.finish ++ b.finish :: secondMiddle.map Run.finish)
    have chosen : (stationAbscissas core).filter (· != line) = selected.filter (· != line) := by
      rw [coreStations]
      simp [selected, List.filter_cons, List.filter_append]
    rw [chosen, fullStations]
    apply List.filter_sublist.trans
    apply List.Sublist.cons_cons
    apply List.Sublist.append (List.Sublist.refl _)
    apply List.Sublist.cons
    apply (List.Sublist.cons_cons b.finish (List.sublist_append_left _ _)).trans
    exact List.sublist_append_right _ _
  have oldStations := oldCore.nodup path.stations
  have noMarks (r : Run) (rm : r ∈ core) (m : Mark) (mm : m ∈ r.marks) :
      m.1 ∉ (stationAbscissas core).filter (· != line) := by
    rw [← sliced] at rm
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    rw [Run.clipped_marks, List.mem_filter] at mm
    have mark : m ∈ s.marks := mm.1
    exact fun station => path.marks s sm m mark (oldCore.subset station)
  have starts : (((pre ++ [clip a]).head?.map Run.forward).getD false) = true := by
    cases pre with
    | nil => simpa using (aData.2.2.trans heads.1)
    | cons p rest =>
      have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
      simp only [simpleCenterline, Bool.and_eq_true] at simple
      exact simple.1.1.1.1.1.2
  have bounds (r : Run) (rm : r ∈ core) : r.right ≤ line := by
    rw [← sliced] at rm
    obtain ⟨s, _, pos, rfl⟩ := mem_slice.mp rm
    rw [(s.clipped_bounds pos).2.1]
    exact min_le_left _ _
  have below (r : Run) (rm : r ∈ core) : r.height ≤ top := by
    rw [← sliced] at rm
    obtain ⟨s, sm, _, rfl⟩ := mem_slice.mp rm
    simpa only [Run.clipped_height] using bound s sm
  have pos (r : Run) (rm : r ∈ core) : 1 < r.left := by
    rw [← sliced] at rm
    obtain ⟨s, sm, kept, rfl⟩ := mem_slice.mp rm
    simpa [(s.clipped_bounds kept).1] using positive s sm
  exact check_leftThreePortCap slicedValid bounds below pos leftRuns positiveLine endA startB endC
    ⟨aData.2.2.trans heads.1, bData.2.2.trans heads.2.1, cData.2.2.trans heads.2.2⟩ starts
    (fun u v edge => connected _ beforeEdges aIsLeft beforeRetained u v (beforeRead.symm ▸ edge))
    (fun u v edge => connected _ insideEdges bIsLeft insideRetained u v (insideRead.symm ▸ edge))
    oldStations noMarks

/-- The word records exactly one ray letter for each run mark. -/
theorem word_ray_count (runs : List Run) :
    (word runs).countP Junction.switchWalls = (runs.map (fun r => r.marks.length)).sum := by
  have marks (ms : List Mark) :
      (ms.map (fun m => if m.2 = Ray.north then Junction.north else .south)).countP Junction.switchWalls =
        ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨x, ray⟩ := m
      have label : (if ray = Ray.north then Junction.north else .south).switchWalls = true := by
        cases ray <;> rfl
      simp only [List.map_cons, List.countP_cons, label, ite_true, ih, List.length_cons]
  induction runs with
  | nil => rfl
  | cons r tail ih =>
    cases tail with
    | nil =>
      simpa only [word, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        using marks r.marks
    | cons q qs =>
      have turn : (if q.height < r.height then Junction.east else .west).switchWalls = false := by
        split <;> rfl
      change ((r.marks.map (fun m : Mark => if m.2 = Ray.north then Junction.north else .south)) ++
        [if q.height < r.height then Junction.east else Junction.west] ++ word (q :: qs)).countP Junction.switchWalls = _
      simp only [List.countP_append, marks, List.countP_cons, turn, Bool.false_eq_true, ite_false,
        List.countP_nil, Nat.add_zero, ih, List.map_cons, List.sum_cons]

/-- Clipping at a separator removes the ray of a crossing run. -/
theorem clipped_mark_count_decreases {runs : List Run} {line : Nat} {r : Run}
    (separator : IsSeparator runs line) (mem : r ∈ runs) (cross : r.left < line ∧ line < r.right) :
    (r.clipped 0 line).marks.length + 1 ≤ r.marks.length := by
  obtain ⟨ray, atLine⟩ := markAt_of_separator_crossing separator mem cross
  obtain ⟨pre, post, split⟩ := List.append_of_mem atLine
  rw [Run.clipped_marks, split, List.filter_append, List.length_append, List.length_append, List.filter_cons,
    show ((0 < (line, ray).1) && ((line, ray).1 < line)) = false by simp]
  simp only [Bool.false_eq_true, ite_false, List.length_cons]
  let keep (m : Mark) := decide (0 < m.1) && decide (m.1 < line)
  change (pre.filter keep).length + (post.filter keep).length + 1 ≤ pre.length + (post.length + 1)
  have left := List.length_filter_le keep pre
  have right := List.length_filter_le keep post
  omega

/-- Three-ray caps add at most three runs while removing all three
boundary rays, so the capped word is shorter in the size induction. -/
theorem leftThreePortCap_size_of_three_crossings
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line top : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (separator : IsSeparator (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) line)
    (aCross : a.left < line ∧ line < a.right)
    (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line) :
    let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
    let capped := leftThreePortCap pre secondMiddle (a.clipped 0 line) (b.clipped 0 line) (c.clipped 0 line) line top
    (word capped).length ≤ (word full).length ∧
      (word capped).countP Junction.switchWalls + 3 ≤ (word full).countP Junction.switchWalls := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let clip (r : Run) := r.clipped 0 line
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 (clip a)
  let B := capTowardRight line top 0 (clip b)
  let C := capTowardLeft line top 1 (clip c)
  let capped := leftThreePortCap pre secondMiddle (clip a) (clip b) (clip c) line top
  have shape : capped = pre.map move ++ move (clip a) :: A :: B :: move (clip b) ::
      (secondMiddle.map move ++ [move (clip c), C]) := rfl
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have cm : c ∈ full := by simp [full]
  have aCount := clipped_mark_count_decreases separator am aCross
  have bCount := clipped_mark_count_decreases separator bm bCross
  have cCount := clipped_mark_count_decreases separator cm cCross
  have earlier (r : Run) (mem : r ∈ pre ++ secondMiddle) : r ∈ full := by
    simp only [full, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have keeps (rs : List Run) (mem : ∀ r ∈ rs, r ∈ pre ++ secondMiddle) (f : List Mark → Nat) :
      (rs.map move).map (fun r => f r.marks) = rs.map (fun r => f r.marks) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r rm
    have markerBound (m : Mark) (mark : m ∈ r.marks) : m.1 < line :=
      (r.mark_inside (List.all_eq_true.mp (ordered_of_check checked) r (earlier r (mem r rm))) mark).2.trans
        (leftRuns r (mem r rm))
    change f (move r).marks = f r.marks
    rw [moveRightBoundary_marks_of_below markerBound]
  have clipKeeps (r : Run) : (move (clip r)).marks = (clip r).marks := by
    apply moveRightBoundary_marks_of_below
    intro m mem
    change m ∈ (r.clipped 0 line).marks at mem
    rw [Run.clipped_marks, List.mem_filter] at mem
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp mem.2).2
  have preKeeps (f : List Mark → Nat) := keeps pre (fun r mem => List.mem_append_left _ mem) f
  have midKeeps (f : List Mark → Nat) := keeps secondMiddle (fun r mem => List.mem_append_right _ mem) f
  have fullMarks : (word full).countP Junction.switchWalls =
      (pre.map (fun r => r.marks.length)).sum + a.marks.length +
        (firstMiddle.map (fun r => r.marks.length)).sum + b.marks.length +
        (secondMiddle.map (fun r => r.marks.length)).sum + c.marks.length +
        (post.map (fun r => r.marks.length)).sum := by
    rw [word_ray_count]
    simp only [full, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have cappedMarks : (word capped).countP Junction.switchWalls =
      (pre.map (fun r => r.marks.length)).sum + (clip a).marks.length + (clip b).marks.length +
        (secondMiddle.map (fun r => r.marks.length)).sum + (clip c).marks.length := by
    rw [word_ray_count, shape]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil, List.sum_nil,
      preKeeps List.length, midKeeps List.length, clipKeeps]
    change _ + (_ + (0 + (0 + (_ + (_ + (_ + (0 + 0))))))) = _
    omega
  have fullSize := word_length_from_run_sizes (runs := full) (by simp [full])
  have cappedSize := word_length_from_run_sizes (runs := capped) (by rw [shape]; simp)
  rw [shape] at cappedSize
  simp only [full, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at fullSize
  change (word full).length + 1 = _ at fullSize
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil, List.sum_nil,
    preKeeps (fun ms => ms.length + 1), midKeeps (fun ms => ms.length + 1), clipKeeps] at cappedSize
  have many : (word capped).length ≤ (word full).length := by
    change (word (pre.map move ++ move (clip a) :: A :: B :: move (clip b) ::
      (secondMiddle.map move ++ [move (clip c), C]))).length + 1 = _ at cappedSize
    rw [← shape] at cappedSize
    dsimp only [A, B, C, capTowardLeft, capTowardRight] at cappedSize
    simp only [List.length_nil, Nat.zero_add, clip] at cappedSize
    omega
  exact ⟨many, by rw [cappedMarks, fullMarks]; dsimp only [clip]; omega⟩

private theorem word_map_preserving_marks_and_height
    (runs : List Run) (changeRun : Run → Run)
    (marks : ∀ r ∈ runs, (changeRun r).marks = r.marks)
    (levels : ∀ r ∈ runs, (changeRun r).height = r.height) :
    word (runs.map changeRun) = word runs := by
  induction runs with
  | nil => rfl
  | cons r rest ih =>
    have tail := ih (fun t tm => marks t (List.mem_cons_of_mem _ tm))
      (fun t tm => levels t (List.mem_cons_of_mem _ tm))
    cases rest with
    | nil => simp [word, marks r List.mem_cons_self]
    | cons t rest =>
      change (word (changeRun r :: (t :: rest).map changeRun)) = word (r :: t :: rest)
      let letters (r : Run) := r.marks.map (fun (m : Mark) => if m.2 = Ray.north then Junction.north else .south)
      change letters (changeRun r) ++
          [if (changeRun t).height < (changeRun r).height then Junction.east else .west] ++
          word ((t :: rest).map changeRun) =
        letters r ++ [if t.height < r.height then Junction.east else .west] ++ word (t :: rest)
      rw [tail, levels r List.mem_cons_self, levels t (List.mem_cons_of_mem _ List.mem_cons_self)]
      simp only [letters, marks r List.mem_cons_self]

private theorem word_cons_of_join (pre : List Run) (a b : Run) (post : List Run) :
    word (pre ++ a :: b :: post) =
      word (pre ++ [a]) ++ (if b.height < a.height then Junction.east else .west) :: word (b :: post) := by
  induction pre with
  | nil => simp [word, List.append_assoc]
  | cons r rest ih =>
    cases rest with
    | nil => simp [word, List.append_assoc]
    | cons t rest =>
      let start := r.marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) ++
        [if t.height < r.height then Junction.east else .west]
      change start ++ word ((t :: rest) ++ a :: b :: post) =
        (start ++ word ((t :: rest) ++ [a])) ++
          (if b.height < a.height then Junction.east else .west) :: word (b :: post)
      rw [ih]
      simp only [List.append_assoc]

/-- The capped word retains the two left fragments with three turns
between them and one final turn. -/
theorem word_leftThreePortCap_of_marks_before {pre middle : List Run} {a b c : Run} {line top : Nat}
    (before : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), ∀ m ∈ r.marks, m.1 < line) :
    ∃ enter hinge leave finish,
      enter.switchWalls = false ∧ hinge.switchWalls = false ∧
      leave.switchWalls = false ∧ finish.switchWalls = false ∧
      word (leftThreePortCap pre middle a b c line top) =
        word (pre ++ [a]) ++ [enter, hinge, leave] ++ word (b :: (middle ++ [c])) ++ [finish] := by
  let core := pre ++ a :: b :: (middle ++ [c])
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  let turn (u v : Run) := if v.height < u.height then Junction.east else Junction.west
  have isTurn (u v : Run) : (turn u v).switchWalls = false := by unfold turn; split <;> rfl
  refine ⟨turn (move a) A, turn A B, turn B (move b), turn (move c) C,
    isTurn .., isTurn .., isTurn .., isTurn .., ?_⟩
  have keeps (rs : List Run) (sub : ∀ r ∈ rs, r ∈ core) : word (rs.map move) = word rs :=
    word_map_preserving_marks_and_height rs move
      (fun r mem => moveRightBoundary_marks_of_below (before r (sub r mem))) (fun _ _ => rfl)
  have left : word (pre.map move ++ [move a]) = word (pre ++ [a]) := by
    rw [← List.map_singleton, ← List.map_append]
    exact keeps _ (fun r mem => by simp only [core, List.mem_append, List.mem_cons] at mem ⊢; tauto)
  have right : word (move b :: (middle.map move ++ [move c])) = word (b :: (middle ++ [c])) := by
    have stays := keeps (b :: (middle ++ [c]))
      (fun r mem => List.mem_append_right _ (List.mem_cons_of_mem _ mem))
    simpa only [List.map_cons, List.map_append, List.map_nil] using stays
  have baseRead : word ((move b :: (middle.map move ++ [move c])) ++ [C]) =
      word (b :: (middle ++ [c])) ++ [turn (move c) C] := by
    have append := word_snoc_unmarked (move b :: middle.map move) (move c) C rfl
    simp only [List.cons_append, turn] at append ⊢
    rw [← right]
    exact append
  change word (pre.map move ++ move a :: A :: B :: move b :: (middle.map move ++ [move c, C])) = _
  rw [word_cons_of_join, left]
  have capRead : word (A :: B :: move b :: (middle.map move ++ [move c, C])) =
      [turn A B, turn B (move b)] ++ word ((move b :: (middle.map move ++ [move c])) ++ [C]) := by
    simp only [word, A, B, capTowardLeft, capTowardRight, turn, List.map_nil, List.nil_append, List.cons_append,
      List.append_assoc]
  rw [capRead, baseRead]
  simp only [turn, List.append_assoc, List.cons_append]

/-- Staggering a boundary keeps a column's level, left endpoint, and
heading, while allowing its right endpoint to move farther out. -/
def StaggeredColumnData (old new : Nat × Nat × Nat) : Prop :=
  new.1 = old.1 ∧ min new.2.1 new.2.2 = min old.2.1 old.2.2 ∧
    max old.2.1 old.2.2 ≤ max new.2.1 new.2.2 ∧
    (new.2.1 < new.2.2 ↔ old.2.1 < old.2.2)

/-- Moving boundary endpoints preserves the order of column data. -/
theorem staggeredColumnData_of_move {runs : List Run} {line : Nat}
    (ordered : runs.all Run.wellOrdered = true) (right : ∀ r ∈ runs, r.right ≤ line)
    (new : Run → Nat) (outward : ∀ r ∈ runs, line ≤ new r) :
    List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData runs)
      (DiagramSeparator.columnData (runs.map fun r => r.moveRightBoundary line (new r))) := by
  let move (r : Run) := r.moveRightBoundary line (new r)
  let f (r : Run) (p : Nat) := if p = line then new r else p
  let data (r : Run) := (r.points.zip r.points.tail).map (r.height, ·)
  have one (r : Run) (mem : r ∈ runs) : List.Forall₂ StaggeredColumnData (data r) (data (move r)) := by
    have points : (move r).points = r.points.map (f r) := by
      simp [move, f, Run.moveRightBoundary, Run.reindex, Run.points, List.map_map, Function.comp_def]
      intro x ray member
      rfl
    unfold data
    rw [points, ← List.map_tail, List.zip_map, List.map_map]
    apply List.forall₂_of_length_eq_of_get (by simp only [List.length_map])
    intro i od nd
    have bound : i < (r.points.zip r.points.tail).length := by simpa only [List.length_map] using od
    let pair := (r.points.zip r.points.tail)[i]'bound
    have member : pair ∈ r.points.zip r.points.tail := List.getElem_mem bound
    have ord := List.all_eq_true.mp ordered r mem
    obtain ⟨atLeft, atRight⟩ := List.of_mem_zip member
    have pBound : pair.1 ≤ line := (r.point_between_edges ord atLeft).2.trans (right r mem)
    have qBound : pair.2 ≤ line := (r.point_between_edges ord (List.mem_of_mem_tail atRight)).2.trans (right r mem)
    have distinct : pair.1 ≠ pair.2 := by
      unfold Run.wellOrdered at ord
      have orderedPair := List.all_eq_true.mp ord pair member
      cases dir : r.forward <;> simp [dir] at orderedPair <;> omega
    simp only [List.get_eq_getElem, List.getElem_map]
    change StaggeredColumnData (r.height, pair.1, pair.2) (r.height, f r pair.1, f r pair.2)
    have out := outward r mem
    by_cases pLine : pair.1 = line <;> by_cases qLine : pair.2 = line <;>
      simp [StaggeredColumnData, f, pLine, qLine] <;> omega
  change List.Forall₂ StaggeredColumnData
    ((Segment.all runs).map fun s => (s.run.height, s.traversalEndpoints))
    ((Segment.all (runs.map move)).map fun s => (s.run.height, s.traversalEndpoints))
  simp only [Segment.all_traversalData, List.flatMap_map]
  change List.Forall₂ StaggeredColumnData (runs.flatMap data) (runs.flatMap (data ∘ move))
  have lifted (source : List Run) (row : ∀ r ∈ source,
      List.Forall₂ StaggeredColumnData (data r) (data (move r))) :
      List.Forall₂ StaggeredColumnData (source.flatMap data) (source.flatMap (data ∘ move)) := by
    induction source with
    | nil => exact List.Forall₂.nil
    | cons r rest ih =>
      exact List.rel_append (row r List.mem_cons_self)
        (ih (fun s mem => row s (List.mem_cons_of_mem _ mem)))
  exact lifted runs one

/-- The left cap construction preserves the old columns in two separately
indexed intervals. Three unmarked columns lie between or after them. -/
theorem columnData_leftThreePortCap
    {pre middle : List Run} {a b c : Run} {line top : Nat}
    (ordered : (pre ++ a :: b :: (middle ++ [c])).all Run.wellOrdered = true)
    (right : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line) :
    ∃ early later : List (Nat × Nat × Nat),
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (pre ++ [a])) early ∧
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (b :: (middle ++ [c]))) later ∧
      DiagramSeparator.columnData (leftThreePortCap pre middle a b c line top) =
        early ++ [(boundaryCapHeight top a, boundaryPortX line top a, 0),
          (boundaryCapHeight top b, 0, boundaryPortX line top b)] ++ later ++
        [(boundaryCapHeight top c, boundaryPortX line top c, 1)] := by
  let move (r : Run) := r.moveRightBoundary line (boundaryPortX line top r)
  let initial := pre ++ [a]
  let second := b :: (middle ++ [c])
  let data (rs : List Run) := DiagramSeparator.columnData rs
  have out (r : Run) (_ : r ∈ pre ++ a :: b :: (middle ++ [c])) : line ≤ boundaryPortX line top r := by
    unfold boundaryPortX
    omega
  have earlySub (r : Run) (mem : r ∈ initial) : r ∈ pre ++ a :: b :: (middle ++ [c]) := by
    simp only [initial, List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have laterSub (r : Run) (mem : r ∈ second) : r ∈ pre ++ a :: b :: (middle ++ [c]) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  refine ⟨data (initial.map move), data (second.map move),
    staggeredColumnData_of_move (List.all_eq_true.mpr fun r mem => List.all_eq_true.mp ordered r (earlySub r mem))
      (fun r mem => right r (earlySub r mem)) (boundaryPortX line top) (fun r mem => out r (earlySub r mem)),
    staggeredColumnData_of_move (List.all_eq_true.mpr fun r mem => List.all_eq_true.mp ordered r (laterSub r mem))
      (fun r mem => right r (laterSub r mem)) (boundaryPortX line top) (fun r mem => out r (laterSub r mem)), ?_⟩
  change data (leftThreePortCap pre middle a b c line top) =
    data (initial.map move) ++ _ ++ data (second.map move) ++ _
  have append (rs ts : List Run) : data (rs ++ ts) = data rs ++ data ts := by
    change ((Segment.all (rs ++ ts)).map (fun s => (s.run.height, s.traversalEndpoints))) =
      (Segment.all rs).map (fun s => (s.run.height, s.traversalEndpoints)) ++
      (Segment.all ts).map (fun s => (s.run.height, s.traversalEndpoints))
    simp only [Segment.all_traversalData, List.flatMap_append]
  let A := capTowardLeft line top 0 a
  let B := capTowardRight line top 0 b
  let C := capTowardLeft line top 1 c
  have parts : leftThreePortCap pre middle a b c line top = initial.map move ++ [A, B] ++ second.map move ++ [C] := by
    simp [leftThreePortCap, initial, second, move, A, B, C, List.map_append, List.append_assoc]
  rw [parts, append, append, append]
  change _ ++ data [A, B] ++ _ ++ data [C] = _
  have a : data [A, B] = [(boundaryCapHeight top a, boundaryPortX line top a, 0),
      (boundaryCapHeight top b, 0, boundaryPortX line top b)] := by
    unfold data DiagramSeparator.columnData
    change ((Segment.all [A, B]).map (fun s => (s.run.height, s.traversalEndpoints))) = _
    rw [Segment.all_traversalData]
    rfl
  have c : data [C] = [(boundaryCapHeight top c, boundaryPortX line top c, 1)] := by
    unfold data DiagramSeparator.columnData
    change ((Segment.all [C]).map (fun s => (s.run.height, s.traversalEndpoints))) = _
    rw [Segment.all_traversalData]
    rfl
  rw [a, c]

/-- The three artificial columns extend from at or below abscissa one
past the separator, and their levels exceed the chosen upper bound. -/
theorem columnData_leftThreePortCap_with_extent
    {pre middle : List Run} {a b c : Run} {line top : Nat}
    (ordered : (pre ++ a :: b :: (middle ++ [c])).all Run.wellOrdered = true)
    (right : ∀ r ∈ pre ++ a :: b :: (middle ++ [c]), r.right ≤ line) :
    ∃ (early later : List (Nat × Nat × Nat)) (capA capB capC : Nat × Nat × Nat),
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (pre ++ [a])) early ∧
      List.Forall₂ StaggeredColumnData (DiagramSeparator.columnData (b :: (middle ++ [c]))) later ∧
      DiagramSeparator.columnData (leftThreePortCap pre middle a b c line top) =
        early ++ [capA, capB] ++ later ++ [capC] ∧
      ∀ d ∈ [capA, capB, capC], min d.2.1 d.2.2 ≤ 1 ∧ line < max d.2.1 d.2.2 ∧ top < d.1 := by
  obtain ⟨early, later, eData, lData, read⟩ := columnData_leftThreePortCap ordered right
  let capA := (boundaryCapHeight top a, boundaryPortX line top a, 0)
  let capB := (boundaryCapHeight top b, 0, boundaryPortX line top b)
  let capC := (boundaryCapHeight top c, boundaryPortX line top c, 1)
  have wide (r : Run) : line < boundaryPortX line top r := by unfold boundaryPortX; omega
  have high (r : Run) : top < boundaryCapHeight top r := by unfold boundaryCapHeight; omega
  refine ⟨early, later, capA, capB, capC, eData, lData, read, ?_⟩
  intro d mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨(min_le_right _ _).trans (Nat.zero_le _), (wide a).trans_le (le_max_left _ _), high a⟩
  · exact ⟨(min_le_left _ _).trans (Nat.zero_le _), (wide b).trans_le (le_max_right _ _), high b⟩
  · exact ⟨min_le_right _ _, (wide c).trans_le (le_max_left _ _), high c⟩

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ThreeRayCapsInternal

/-- At a staggered port the added cap always joins the incident run,
in the order specified by the run's traversal direction. -/
theorem joins_incident_boundaryCap {core ports : List Run} {line top : Nat}
    (valid : RunConditions core) (portRuns : ports.Sublist core)
    (within : ∀ r ∈ core, r.right ≤ line) (heights : ∀ r ∈ core, r.height ≤ top)
    (far : Run → Nat) (farSide : ∀ r ∈ ports, far r < line)
    {r : Run} (mem : r ∈ ports) (touches : r.right = line) :
    let move (s : Run) := s.moveRightBoundary line (boundaryPortX line top s)
    let cap (s : Run) := boundaryCap line top (far s) s
    let all := core.map move ++ ports.map cap
    if r.forward then joins all (move r) (cap r) = true else joins all (cap r) (move r) = true := by
  let move (s : Run) := s.moveRightBoundary line (boundaryPortX line top s)
  let cap (s : Run) := boundaryCap line top (far s) s
  let all := core.map move ++ ports.map cap
  change if r.forward then joins all (move r) (cap r) = true else joins all (cap r) (move r) = true
  have rMem := portRuns.subset mem
  have high : r.height < boundaryCapHeight top r := by
    have topR := heights r rMem
    unfold boundaryCapHeight
    omega
  have pos : line ≤ boundaryPortX line top r := by unfold boundaryPortX; omega
  have rData := moveRightBoundary_data (List.all_eq_true.mp valid.ordered r rMem) (within r rMem) pos
  have capData (s : Run) (sm : s ∈ ports) := boundaryCap_bounds (top := top) s (farSide s sm)
  have geometry (s : Run) (sm : s ∈ ports.map cap) :
      ∃ u ∈ core, s.height = boundaryCapHeight top u ∧ s.right = boundaryPortX line top u := by
    obtain ⟨u, um, rfl⟩ := List.mem_map.mp sm
    exact ⟨u, portRuns.subset um, (capData u um).2.2.1, (capData u um).2.1⟩
  have clear (s : Run) (sm : s ∈ all) (lower : r.height < s.height) (upper : s.height < boundaryCapHeight top r) :
      s.covers (boundaryPortX line top r) = false :=
    clear_between_port_and_cap valid within heights geometry rMem s sm lower upper
  have rDir : (move r).forward = r.forward := rData.2.2.2
  have capDir : (cap r).forward = !r.forward := (capData r mem).2.2.2.1
  have capHeight : (cap r).height = boundaryCapHeight top r := (capData r mem).2.2.1
  cases heading : r.forward
  · have d : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false heading)
    have hit : r.start = line := (max_eq_left d).symm.trans touches
    have atMove : (move r).start = boundaryPortX line top r := by
      simp [move, Run.moveRightBoundary, Run.reindex, hit]
    have atCap : (cap r).finish = boundaryPortX line top r := by
      simp [cap, boundaryCap, heading, capTowardRight]
    simp only [Bool.false_eq_true, ite_false]
    apply joins_of_clear (atCap.trans atMove.symm) (by simp [rDir, capDir, heading])
    intro s sm lower upper
    change min (cap r).height r.height < s.height at lower
    change s.height < max (cap r).height r.height at upper
    rw [capHeight, min_eq_right high.le] at lower
    rw [capHeight, max_eq_left high.le] at upper
    exact atCap ▸ clear s sm lower upper
  · have d : r.start < r.finish := of_decide_eq_true heading
    have hit : r.finish = line := (max_eq_right d.le).symm.trans touches
    have atMove : (move r).finish = boundaryPortX line top r := by
      simp [move, Run.moveRightBoundary, Run.reindex, hit]
    have atCap : (cap r).start = boundaryPortX line top r := by
      simp [cap, boundaryCap, heading, capTowardLeft]
    simp only [ite_true]
    apply joins_of_clear (atMove.trans atCap.symm) (by simp [rDir, capDir, heading])
    intro s sm lower upper
    change min r.height (cap r).height < s.height at lower
    change s.height < max r.height (cap r).height at upper
    rw [capHeight, min_eq_left high.le] at lower
    rw [capHeight, max_eq_right high.le] at upper
    exact atMove ▸ clear s sm lower upper

end MapFolding.RayDiagram
