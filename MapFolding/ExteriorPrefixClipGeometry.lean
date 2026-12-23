import MapFolding.ClippedExteriorPrefix
import MapFolding.RunTraversalIndex

/-! Recover the clipping data from the positions of the gaps before and
after a separating ray. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private theorem index_eq_of_getElem? {levels : List Nat} (distinct : levels.Nodup)
    {i j level : Nat} (atI : levels[i]? = some level) (atJ : levels[j]? = some level) : i = j := by
  obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp atI
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp atJ
  exact distinct.getElem_inj_iff.mp (hi.trans hj.symm)

private theorem last_abscissa_of_last_run {pre : List Run} {r : Run} {z : Nat}
    (last : (r.marks.map Prod.fst).getLast? = some z) :
    (junctionAbscissas (pre ++ [r])).getLast? = some z := by
  induction pre with
  | nil => simpa [junctionAbscissas] using last
  | cons s pre ih =>
    have nonempty : junctionAbscissas (pre ++ [r]) ≠ [] := by
      intro empty
      simp [empty] at ih
    have step : junctionAbscissas ((s :: pre) ++ [r]) =
        (s.marks.map Prod.fst ++ [s.finish]) ++ junctionAbscissas (pre ++ [r]) := by
      cases pre <;> rfl
    rw [step, List.getLast?_append_of_ne_nil _ nonempty]
    exact ih

private theorem last_of_extreme_mark {marks : List Nat} {z : Nat} {rel : Nat → Nat → Prop}
    (ordered : marks.Pairwise rel) (mem : z ∈ marks) (extreme : ∀ m ∈ marks, ¬ rel z m) :
    marks.getLast? = some z := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  cases after with
  | nil => simp
  | cons m rest =>
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 m (by simp)
    exact (extreme m (by simp) later).elim

/-- If the private gaps before the ray stay in the window and the
later private gaps stay outside it, only the ray's run crosses the
cut below the ceiling. -/
theorem HasLowPrefixClip.of_separated_ray
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    {j : Fin w.length} (beforeQ : j.val + 1 < q.val) (beforeG : j.val + 1 < g.val)
    (ray : (w.get j).switchWalls = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {guard : Nat} (guardLine : if goingRight w j.val then guard < 2 * x (markerPoint j) + 1
      else 2 * x (markerPoint j) - 1 < guard) (guardFresh : guard = 0 ∨ guard % 2 = 1)
    (guardSide : ∀ p : Gap w, p ≠ g → p ≠ q → 2 * x (gapRight w p) ≤ guard ∨ guard ≤ 2 * x (gapLeft w p))
    (far : ∀ p : Gap w, p ≤ j.castSucc → if goingRight w j.val then
      guard ≤ 2 * x (gapLeft w p) ∧ x (gapRight w p) ≤ x (markerPoint j)
      else x (markerPoint j) ≤ x (gapLeft w p) ∧ 2 * x (gapRight w p) ≤ guard)
    (near : ∀ p : Gap w, j.succ < p → p ≠ g → p ≠ q →
      if goingRight w j.val then 2 * x (gapRight w p) ≤ guard ∨ x (markerPoint j) < x (gapLeft w p)
      else x (gapRight w p) < x (markerPoint j) ∨ guard ≤ 2 * x (gapLeft w p))
    (alone : ∀ k : Fin w.length, x (markerPoint k) = x (markerPoint j) → k = j) :
    HasLowPrefixClip x h q j := by
  classical
  let t := 2 * x (markerPoint j)
  let line := if goingRight w j.val then t + 1 else t - 1
  let y (p : WordPoint w) := 2 * x p
  let bound := 2 * Finset.univ.sup x + 1
  let lo := if goingRight w j.val then guard else 0
  let hi := if goingRight w j.val then bound else guard
  let runs := drawWord y h
  let levels := runs.map Run.height
  let seg := gapSegment (doubled_drawing_order order) injective j.succ
  let r := seg.run
  have ord : WordDrawingOrder y h := doubled_drawing_order order
  have valid : check runs = true := doubled_drawing_checked checked
  have distinct := heights_nodup_of_check valid
  have ordered {s : Run} (mem : s ∈ runs) : s.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check valid) s mem
  have width {s : Run} (mem : s ∈ runs) : s.left < s.right := by
    have ne := s.start_ne_finish (ordered mem)
    unfold Run.left Run.right
    omega
  have rMem : r ∈ runs := seg.runMem
  have rHeight : r.height = h (gapRun w j.succ) := gapSegment_height ord injective j.succ
  have rLow : r.height < h (gapRun w q) := rHeight.trans_lt
    (below _ (fun eq => beforeG.ne (congrArg Fin.val eq)) (fun eq => beforeQ.ne (congrArg Fin.val eq)))
  have sameDir : goingRight w j.succ.val = goingRight w j.val :=
    congrArg (fun n : RunIndex w => n.val % 2 == 0) (ray_same_run j ray).symm
  have shared : j.succ.castSucc = markerPoint j := Fin.ext rfl
  have edges : seg.left = (if goingRight w j.val then t else y j.succ.succ) ∧
      seg.right = (if goingRight w j.val then y j.succ.succ else t) := by
    change y (gapLeft w j.succ) = _ ∧ y (gapRight w j.succ) = _
    simp only [gapLeft, gapRight, sameDir, shared]
    cases goingRight w j.val <;> exact ⟨rfl, rfl⟩
  have span := seg.nonempty valid
  have inside : seg.left < line ∧ line < seg.right := by
    rw [edges.1, edges.2] at span ⊢
    cases dir : goingRight w j.val <;> simp only [line, dir, Bool.false_eq_true, ↓reduceIte, t, y] at span ⊢ <;> omega
  have lineOdd : line % 2 = 1 := by
    have left := inside.1
    rw [edges.1] at left
    cases dir : goingRight w j.val <;> simp only [line, dir, Bool.false_eq_true, ↓reduceIte, t, y] at left ⊢ <;> omega
  have lineSide : line < t ↔ goingRight w j.val = false := by
    cases dir : goingRight w j.val
    · exact iff_of_true (by simpa only [edges.2, dir, Bool.false_eq_true, ↓reduceIte] using inside.2) rfl
    · exact iff_of_false (by simp [line, dir]) Bool.noConfusion
  have direction : r.forward = goingRight w j.val := by
    have walk := gapSegment_traversalEndpoints ord injective valid j.succ
    change (if r.forward then (seg.left, seg.right) else (seg.right, seg.left)) = (y j.succ.castSucc, y j.succ.succ) at walk
    rw [shared, edges.1, edges.2] at walk
    change (if r.forward then _ else _) = (t, y j.succ.succ) at walk
    rw [edges.1, edges.2] at span
    cases dir : goingRight w j.val <;> cases moves : r.forward <;>
      simp only [dir, moves, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at walk span ⊢ <;> omega
  have cross : r.left < line ∧ line < r.right :=
    ⟨((r.point_between_edges (ordered rMem) (r.segment_endpoints_mem seg.segmentMem).1).1).trans_lt inside.1,
      inside.2.trans_le ((r.point_between_edges (ordered rMem) (r.segment_endpoints_mem seg.segmentMem).2).2)⟩
  have startSide : r.start < line ↔ goingRight w j.val = true := by
    have desc := cross
    unfold Run.left Run.right at desc
    change decide (r.start < r.finish) = _ at direction
    cases dir : goingRight w j.val
    · have opposite := of_decide_eq_false (direction.trans dir)
      have beyond : line < r.start := by simpa only [max_eq_left (Nat.le_of_not_gt opposite)] using desc.2
      exact iff_of_false beyond.not_gt Bool.noConfusion
    · have ahead := of_decide_eq_true (direction.trans dir)
      exact iff_of_true (by simpa only [min_eq_left ahead.le] using desc.1) rfl
  obtain ⟨pre, post, read⟩ := List.append_of_mem rMem
  have preMem (s : Run) (mem : s ∈ pre) : s ∈ runs := read.symm ▸ List.mem_append_left _ mem
  have postMem (s : Run) (mem : s ∈ post) : s ∈ runs := read.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
  have atGap (p : Gap w) : levels[(gapRun w p).val]? = some (h (gapRun w p)) :=
    drawWord_height_at_runNumber ord p
  have atR : levels[pre.length]? = some r.height := by
    simp [levels, read, List.map_append]
  have jIndex : (gapRun w j.succ).val = pre.length :=
    index_eq_of_getElem? distinct (rHeight.symm ▸ atGap j.succ) atR
  have onPre {s : Run} (mem : s ∈ pre) {p : Gap w} (height : s.height = h (gapRun w p)) : p ≤ j.castSucc := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have atS : levels[i]? = some s.height := by
      simp [levels, read, List.map_append, List.getElem?_append_left (show i < (pre.map Run.height).length by simpa),
        List.getElem?_eq_getElem hi, eq]
    have pIndex := index_eq_of_getElem? distinct (atS.trans (congrArg some height)) (atGap p)
    change p.val ≤ j.val
    by_contra! after
    have mono := runNumber_mono w (show j.succ.val ≤ p.val from after)
    change (gapRun w j.succ).val ≤ (gapRun w p).val at mono
    omega
  have onPost {s : Run} (mem : s ∈ post) {p : Gap w} (height : s.height = h (gapRun w p)) : j.succ < p := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have atS : levels[pre.length + 1 + i]? = some s.height := by
      have diff : pre.length + 1 + i - pre.length = i + 1 := by omega
      simp only [levels, read, List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by simp; omega), List.length_map, diff,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hi, eq]
      rfl
    have pIndex := index_eq_of_getElem? distinct (atS.trans (congrArg some height)) (atGap p)
    by_contra! before
    have mono := runNumber_mono w (show p.val ≤ j.succ.val from before)
    change (gapRun w p).val ≤ (gapRun w j.succ).val at mono
    omega
  have gapAt {s : Run} (mem : s ∈ runs) {a : Nat} (inside : s.left ≤ a) (before : a < s.right) :
      ∃ p : Gap w, s.height = h (gapRun w p) ∧ y (gapLeft w p) ≤ a ∧ a < y (gapRight w p) := by
    obtain ⟨l, u, seg, ll, uu⟩ := s.segment_covering_unit inside before
    let piece : Segment runs := ⟨s, l, u, mem, seg⟩
    obtain ⟨p, same⟩ := (gapSegment_bijective ord injective).2 piece
    have level : s.height = h (gapRun w p) := (congrArg Segment.height same.symm).trans (gapSegment_height ord injective p)
    exact ⟨p, level, (congrArg Segment.left same).trans_le ll, uu.trans_eq (congrArg Segment.right same).symm⟩
  have lowDistinct {s : Run} {p : Gap w} (lowS : s.height < h (gapRun w q))
      (level : s.height = h (gapRun w p)) : p ≠ g ∧ p ≠ q :=
    ⟨fun eq => (level.trans (congrArg (h ∘ gapRun w) eq)).not_lt (lowS.trans low),
      fun eq => lowS.ne (level.trans (congrArg (h ∘ gapRun w) eq))⟩
  have atGuard {s : Run} (mem : s ∈ runs) (lowS : s.height < h (gapRun w q)) :
      s.right ≤ guard ∨ guard ≤ s.left := by
    by_contra! through
    obtain ⟨p, level, ll, rr⟩ := gapAt mem through.2.le through.1
    obtain ⟨pg, pq⟩ := lowDistinct lowS level
    have leftEdge : 2 * x (gapLeft w p) ≤ guard := ll
    have before : guard < 2 * x (gapRight w p) := rr
    rcases guardFresh with zero | odd
    · omega
    · rcases guardSide p pg pq with left | right <;> omega
  have bounded {s : Run} (mem : s ∈ runs) : s.right ≤ bound := by
    obtain ⟨p, _, _, right⟩ := drawWord_run_span_of_gaps ord.gaps mem
    have maxPoint : x (runRightPoint p).val ≤ Finset.univ.sup x := Finset.le_sup (Finset.mem_univ _)
    change s.right = 2 * x (runRightPoint p).val at right
    unfold bound
    omega
  have rBounds : lo ≤ r.left ∧ r.right ≤ hi := by
    have cannot := atGuard rMem rLow
    cases dir : goingRight w j.val
    · have past : line < guard := by simpa only [line, dir, Bool.false_eq_true, ↓reduceIte, t] using guardLine
      refine ⟨by simp [lo, dir], ?_⟩
      simpa only [hi, dir, Bool.false_eq_true, ↓reduceIte] using
        cannot.resolve_right (fun side => cross.1.not_ge (past.le.trans side))
    · have past : guard < line := by simpa only [line, dir, ↓reduceIte, t] using guardLine
      refine ⟨?_, by simpa [hi, dir] using bounded rMem⟩
      simpa only [lo, dir, ↓reduceIte] using cannot.resolve_left (fun side => cross.2.not_ge (side.trans past.le))
  have separatorOf {z : Nat} (apart : ∀ s ∈ runs, s.height < h (gapRun w q) → s.right ≤ z ∨ z ≤ s.left) :
      IsSeparator (belowHeight runs (h (gapRun w q))) z := by
    intro s mem a b part through
    obtain ⟨whole, lower⟩ := mem_belowHeight.mp mem
    obtain ⟨aa, bb⟩ := s.segment_endpoints_mem part
    have sLeft := (s.point_between_edges (ordered whole) aa).1
    have sRight := (s.point_between_edges (ordered whole) bb).2
    rcases apart s whole lower with l | r <;> omega
  have lower : IsSeparator (belowHeight runs (h (gapRun w q))) lo := by
    cases dir : goingRight w j.val
    · simp only [lo, dir, Bool.false_eq_true, ↓reduceIte]
      exact separatorOf (fun _ _ _ => Or.inr (Nat.zero_le _))
    · simpa only [lo, dir, ↓reduceIte] using separatorOf (fun _ => atGuard)
  have upper : IsSeparator (belowHeight runs (h (gapRun w q))) hi := by
    cases dir : goingRight w j.val
    · simpa only [hi, dir, Bool.false_eq_true, ↓reduceIte] using separatorOf (fun _ => atGuard)
    · simp only [hi, dir, ↓reduceIte]
      exact separatorOf (fun _ mem _ => Or.inl (bounded mem))
  have before (s : Run) (mem : s ∈ pre) : s.height < h (gapRun w q) ∧ if r.start < line then
      lo ≤ s.left ∧ s.right < line else line < s.left ∧ s.right ≤ hi := by
    have whole := preMem s mem
    obtain ⟨p, level, atFirst, afterFirst⟩ := gapAt whole (le_refl s.left) (width whole)
    have atP := onPre mem level
    have pVal : p.val ≤ j.val := atP
    have pg : p ≠ g := fun eq => by have idx := congrArg Fin.val eq; omega
    have pq : p ≠ q := fun eq => by have idx := congrArg Fin.val eq; omega
    have small := level.trans_lt (below p pg pq)
    have side := far p atP
    refine ⟨small, ?_⟩
    cases dir : goingRight w j.val
    · have start : ¬ r.start < line := fun ahead => Bool.noConfusion (dir.symm.trans (startSide.mp ahead))
      simp only [start, dir, hi, Bool.false_eq_true, ↓reduceIte] at side ⊢
      have positive : line < t := lineSide.mpr dir
      have past : line < s.left := by
        change 2 * x (gapLeft w p) ≤ s.left at atFirst
        change line < 2 * x (markerPoint j) at positive
        omega
      refine ⟨past, (atGuard whole small).resolve_right (fun late => afterFirst.not_ge ?_)⟩
      exact side.2.trans late
    · have start := startSide.mpr dir
      simp only [start, dir, lo, ↓reduceIte] at side ⊢
      refine ⟨side.1.trans atFirst, ?_⟩
      by_contra! crossRight
      have tx : t < s.right := by simp [line, dir] at crossRight; omega
      obtain ⟨p', hP, _, endP⟩ := gapAt whole (Nat.le_max_right t s.left) (max_lt tx (width whole))
      have piece := far p' (onPre mem hP)
      simp only [dir, ↓reduceIte] at piece
      have le := Nat.mul_le_mul_left 2 piece.2
      change y (gapRight w p') ≤ t at le
      exact (endP.trans_le le).not_ge (le_max_left ..)
  have after (s : Run) (mem : s ∈ post) (lowS : s.height < h (gapRun w q)) :
      if r.start < line then s.right ≤ lo ∨ line < s.left else s.right < line ∨ hi ≤ s.left := by
    have whole := postMem s mem
    cases dir : goingRight w j.val
    · have start : ¬ r.start < line := fun ahead => Bool.noConfusion (dir.symm.trans (startSide.mp ahead))
      simp only [start, dir, hi, Bool.false_eq_true, ↓reduceIte]
      rcases atGuard whole lowS with left | right
      · have unitLeft : s.left ≤ s.right - 1 := by have := width whole; omega
        have unitRight : s.right - 1 < s.right := by have := width whole; omega
        obtain ⟨p, level, ll, rr⟩ := gapAt whole unitLeft unitRight
        obtain ⟨pg, pq⟩ := lowDistinct lowS level
        have side := near p (onPost mem level) pg pq
        simp only [dir, Bool.false_eq_true, ↓reduceIte] at side
        have last := side.resolve_right (fun le => unitRight.not_ge (left.trans (le.trans ll)))
        change s.right - 1 < 2 * x (gapRight w p) at rr
        exact Or.inl (by simp [line, dir, t]; omega)
      · exact Or.inr right
    · have start := startSide.mpr dir
      simp only [start, dir, lo, ↓reduceIte]
      rcases atGuard whole lowS with left | right
      · exact Or.inl left
      · obtain ⟨p, level, ll, rr⟩ := gapAt whole (le_refl s.left) (width whole)
        obtain ⟨pg, pq⟩ := lowDistinct lowS level
        have side := near p (onPost mem level) pg pq
        simp only [dir, ↓reduceIte] at side
        have first := side.resolve_left (fun le => rr.not_ge (le.trans right))
        change 2 * x (gapLeft w p) ≤ s.left at ll
        exact Or.inr (by simp [line, dir, t]; omega)
  have clear (m : RayMatching.Mark) (mem : m ∈ r.marks) : m.1 ≠ line := by
    obtain ⟨k, _, _, _, atK⟩ := drawWord_mark_origin_of_order ord rMem mem
    have eq : m.1 = 2 * x (markerPoint k) := congrArg Prod.fst atK
    omega
  obtain ⟨color, rayRead⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨run, mem, rh, marked⟩ := drawWord_mark_of_order ord rayRead
  have same : run = r := drawWord_run_eq_of_height injective mem rMem (rh.trans
    ((congrArg h (ray_same_run j ray)).trans rHeight.symm))
  have inR : (t, color) ∈ r.marks := same ▸ marked
  let trimmed := r.clipBefore lo line hi
  let marks := trimmed.marks.map Prod.fst
  have inTrimmed : (t, color) ∈ trimmed.marks := by
    have inside := r.mark_inside (ordered rMem) inR
    have mLo := rBounds.1.trans_lt inside.1
    have mHi := inside.2.trans_le rBounds.2
    cases dir : goingRight w j.val
    · have reverse : line < t := lineSide.mpr dir
      simp only [trimmed, Run.clipBefore, startSide, dir, Bool.false_eq_true, ↓reduceIte, Run.clipped_marks, List.mem_filter]
      exact ⟨inR, by simp [reverse, mHi]⟩
    · have forward : t < line := by simp [line, dir]
      simp only [trimmed, Run.clipBefore, startSide, dir, ↓reduceIte, Run.clipped_marks, List.mem_filter]
      exact ⟨inR, by simp [mLo, forward]⟩
  have last : marks.getLast? = some t := by
    have sorted := r.pointsLeftToRight_increasing (ordered rMem)
    rw [Run.pointsLeftToRight_eq, List.pairwise_cons] at sorted
    have ascent := (List.pairwise_append.mp sorted.2).1
    cases dir : goingRight w j.val
    · have descent : (r.marks.map Prod.fst).Pairwise (· > ·) := by
        simpa only [Run.marksLeftToRight, direction, dir, Bool.false_eq_true, ↓reduceIte, List.map_reverse,
          List.pairwise_reverse] using ascent
      have clipped : marks = ((r.clipped line hi).marks).map Prod.fst := by
        simp only [marks, trimmed, Run.clipBefore, startSide, dir, Bool.false_eq_true, ↓reduceIte]
      rw [clipped]
      apply last_of_extreme_mark (by rw [Run.clipped_marks]; exact descent.sublist (List.filter_sublist.map _))
        (clipped ▸ List.mem_map.mpr ⟨_, inTrimmed, rfl⟩)
      intro m mem
      obtain ⟨mark, mm, rfl⟩ := List.mem_map.mp mem
      rw [Run.clipped_marks] at mm
      have inRange := (List.mem_filter.mp mm).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at inRange
      have cutAt : line = t - 1 := by simp [line, dir]
      omega
    · have ascending : (r.marks.map Prod.fst).Pairwise (· < ·) := by
        simpa only [Run.marksLeftToRight, direction, dir, ↓reduceIte] using ascent
      have clipped : marks = ((r.clipped lo line).marks).map Prod.fst := by
        simp only [marks, trimmed, Run.clipBefore, startSide, dir, ↓reduceIte]
      rw [clipped]
      apply last_of_extreme_mark (by rw [Run.clipped_marks]; exact ascending.sublist (List.filter_sublist.map _))
        (clipped ▸ List.mem_map.mpr ⟨_, inTrimmed, rfl⟩)
      intro m mem
      obtain ⟨mark, mm, rfl⟩ := List.mem_map.mp mem
      rw [Run.clipped_marks] at mm
      have inRange := (List.mem_filter.mp mm).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at inRange
      have cutAt : line = t + 1 := by simp [line, dir]
      omega
  have allMarks := junction_abscissas_clip_at_crossing (pre := pre) (post := post) (ordered rMem)
    cross rBounds clear
  let n := (word (pre ++ [trimmed])).length
  have size : (junctionAbscissas (pre ++ [trimmed])).length = n := junctionAbscissas_length _
  have lastAbscissa := last_abscissa_of_last_run (pre := pre) (r := trimmed) last
  have atN : (junctionAbscissas (pre ++ [trimmed]))[n - 1]? = some t := by
    rwa [List.getLast?_eq_getElem?, size] at lastAbscissa
  have index := (List.getElem?_eq_some_iff.mp atN).1
  have atOld : (junctionAbscissas runs)[n - 1]? = some t := by
    change junctionAbscissas (pre ++ r :: post) = _ at allMarks
    rw [read, allMarks, List.getElem?_append_left index]
    exact atN
  change (junctionAbscissas (drawWord y h))[n - 1]? = some t at atOld
  rw [junctionAbscissas_drawWord, List.getElem?_map] at atOld
  have kBound := (List.getElem?_eq_some_iff.mp (show ((List.finRange w.length).map (y ∘ markerPoint))[n - 1]? =
    some t by rwa [List.getElem?_map])).1
  have kLt : n - 1 < w.length := by simpa using kBound
  let k : Fin w.length := ⟨n - 1, kLt⟩
  have finBound : n - 1 < (List.finRange w.length).length := by simpa using kLt
  rw [List.getElem?_eq_getElem finBound,
    show (List.finRange w.length)[n - 1] = k from Fin.ext (by simp [k])] at atOld
  have equal : 2 * x (markerPoint k) = 2 * x (markerPoint j) := Option.some.inj atOld
  have kJ := congrArg Fin.val (alone k (Nat.eq_of_mul_eq_mul_left (by decide) equal))
  change n - 1 = j.val at kJ
  have len : n = j.val + 1 := by rw [size] at index; omega
  exact ⟨pre, post, r, lo, line, hi, read, lineOdd, lineSide, rBounds.1, cross.1, cross.2, rBounds.2,
    before, rLow, after, read ▸ lower, read ▸ upper, len⟩

/-- A separating ray gives the clipped exterior order, even when
there are more rays earlier in the prefix. The other window boundary
excludes interior runs that lie on the same side of the ray. -/
theorem HasClippedExteriorPrefix.of_separating_ray
    (cut : TwoCeilingCut x q g) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (terminal : g.val = w.length) (qBefore : q < g)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {j : Fin w.length} (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true)
    (turns : ∀ k : Fin w.length, j < k → k.val < q.val → (w.get k).switchWalls = false)
    (distinct : ∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p) :
    HasClippedExteriorPrefix x h g q := by
  let bound := 2 * Finset.univ.sup x + 1
  let guard := if goingRight w j.val then (if goingRight w q.val then 0 else 2 * cut.left + 1)
    else (if goingRight w q.val then 2 * cut.left + 1 else bound)
  have within (p : WordPoint w) : x p ≤ Finset.univ.sup x := Finset.le_sup (Finset.mem_univ p)
  have prefixSide (s : WordPoint w) (bound : s.val ≤ w.length) :
      s.val ≤ q.val ↔ if goingRight w q.val then x s ≤ cut.left else cut.left < x s := by
    have side := cut.word_point_le_iff order qBefore s
    cases dir : goingRight w q.val <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, terminal] at side ⊢ <;> omega
  have atJ := (prefixSide (markerPoint j) j.isLt).mp before.le
  have guardLine : if goingRight w j.val then guard < 2 * x (markerPoint j) + 1
      else 2 * x (markerPoint j) - 1 < guard := by
    have point := within (markerPoint j)
    cases dr : goingRight w j.val <;> cases dq : goingRight w q.val <;>
      simp [guard, bound, dr, dq] at atJ ⊢ <;> omega
  have guardFresh : guard = 0 ∨ guard % 2 = 1 := by
    cases dr : goingRight w j.val <;> cases dq : goingRight w q.val <;> simp [guard, bound, dr, dq]
  have ceilingSide {p : Gap w} (pg : p ≠ g) (pq : p ≠ q) :
      2 * x (gapRight w p) ≤ 2 * cut.left + 1 ∨ 2 * cut.left + 1 ≤ 2 * x (gapLeft w p) := by
    by_contra! both
    have inside : DiagramCut.Straddles (fun p => 2 * x p) (2 * cut.left + 1) p := ⟨both.2, both.1⟩
    exact ((cut.doubled_straddles_iff p).mp inside).elim pq pg
  have guardSide {p : Gap w} (pg : p ≠ g) (pq : p ≠ q) :
      2 * x (gapRight w p) ≤ guard ∨ guard ≤ 2 * x (gapLeft w p) := by
    cases dr : goingRight w j.val <;> cases dq : goingRight w q.val
    · have endpoint := within (gapRight w p)
      exact Or.inl (by simp [guard, bound, dr, dq]; omega)
    · simpa [guard, dr, dq] using ceilingSide pg pq
    · simpa [guard, dr, dq] using ceilingSide pg pq
    · exact Or.inr (by simp [guard, dr, dq])
  have alone (k : Fin w.length) (eq : x (markerPoint k) = x (markerPoint j)) : k = j := by
    by_contra ne
    have known := (prefixSide (markerPoint k) k.isLt).mpr (by rwa [eq])
    exact distinct k (show k.val < q.val from known) ne eq
  have stations {s t} := drawWord_stations_separate_of_check order checked (s := s) (t := t)
  have pointOnly {s : WordPoint w} (eq : x s = x (markerPoint j)) : s = markerPoint j := by
    have nonstation : ¬ IsStation w s := fun station =>
      markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray) (stations station eq ▸ station)
    obtain ⟨k, point, _⟩ := RayParity.exists_ray_of_not_station nonstation
    exact point.symm.trans (congrArg markerPoint (alone k (point.symm ▸ eq)))
  have leftEnd (p : Gap w) : gapLeft w p = p.castSucc ∨ gapLeft w p = p.succ := by
    cases d : goingRight w p.val <;> simp [gapLeft, d]
  have rightEnd (p : Gap w) : gapRight w p = p.castSucc ∨ gapRight w p = p.succ := by
    cases d : goingRight w p.val <;> simp [gapRight, d]
  have far (p : Gap w) (hp : p ≤ j.castSucc) : if goingRight w j.val then
      guard ≤ 2 * x (gapLeft w p) ∧ x (gapRight w p) ≤ x (markerPoint j)
      else x (markerPoint j) ≤ x (gapLeft w p) ∧ 2 * x (gapRight w p) ≤ guard := by
    have side := (onRaySide_iff_of_interval order hp (!goingRight w j.val)
      (fun a _ hi => noThrough a (Nat.lt_of_le_of_lt hi (Nat.lt_of_succ_lt before)))
      (fun k _ hi => fun eq => (Nat.not_succ_le_self _) ((alone k eq) ▸ hi))).mpr
        (sides_at_exterior_ray (x := x) ray).1
    have pp : p.val ≤ j.val := hp
    have endBound {s : WordPoint w} (ends : s = p.castSucc ∨ s = p.succ) : s.val ≤ q.val :=
      ends.elim (fun eq => eq.symm ▸ (show p.val ≤ q.val by omega))
        (fun eq => eq.symm ▸ (show p.val + 1 ≤ q.val by omega))
    have beforeEnd {s : WordPoint w} (atMost : s.val ≤ q.val) : s.val ≤ w.length :=
      (atMost.trans (show q.val ≤ g.val from qBefore.le)).trans terminal.le
    have leftBound := endBound (leftEnd p)
    have rightBound := endBound (rightEnd p)
    have leftSide := (prefixSide _ (beforeEnd leftBound)).mp leftBound
    have rightSide := (prefixSide _ (beforeEnd rightBound)).mp rightBound
    have xBound := within (gapRight w p)
    cases dr : goingRight w j.val <;> cases dq : goingRight w q.val <;>
      simp [guard, bound, OnRaySide, dr, dq] at side leftSide rightSide ⊢ <;> omega
  have near (p : Gap w) (after : j.succ < p) (pg : p ≠ g) (pq : p ≠ q) :
      if goingRight w j.val then 2 * x (gapRight w p) ≤ guard ∨ x (markerPoint j) < x (gapLeft w p)
      else x (gapRight w p) < x (markerPoint j) ∨ guard ≤ 2 * x (gapLeft w p) := by
    by_cases outside : p.val < q.val
    · have side := (onRaySide_iff_of_interval order after.le (goingRight w j.val)
        (fun a _ hi => noThrough a (Nat.lt_of_le_of_lt hi outside))
        (fun k lo _ => fun eq => (Nat.not_succ_le_self _) ((alone k eq) ▸ lo))).mp (sides_at_exterior_ray (x := x) ray).2
      have avoids {s : WordPoint w} (ends : s = p.castSucc ∨ s = p.succ) : x s ≠ x (markerPoint j) := by
        intro eq
        have atRay := pointOnly eq
        have idx : s.val = j.val + 1 := congrArg Fin.val atRay
        have bound : j.val + 1 < p.val := after
        rcases ends with rfl | rfl <;> simp only [Fin.val_castSucc, Fin.val_succ] at idx <;> omega
      cases dr : goingRight w j.val
      · simp only [dr, OnRaySide, Bool.false_eq_true, ↓reduceIte] at side ⊢
        exact Or.inl (lt_of_le_of_ne side (avoids (rightEnd p)))
      · simp only [dr, OnRaySide, ↓reduceIte] at side ⊢
        exact Or.inr (lt_of_le_of_ne side (avoids (leftEnd p)).symm)
    · have later : q.val < p.val := lt_of_le_of_ne (Nat.le_of_not_gt outside) (Fin.val_injective.ne pq).symm
      have inMiddle : q.val < (gapLeft w p).val := (leftEnd p).elim
        (fun eq => eq.symm ▸ later) (fun eq => eq.symm ▸ later.trans (Nat.lt_succ_self _))
      have inMiddleR : q.val < (gapRight w p).val := (rightEnd p).elim
        (fun eq => eq.symm ▸ later) (fun eq => eq.symm ▸ later.trans (Nat.lt_succ_self _))
      have beforeEnd : p.val < w.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt)
        (fun eq => pg (Fin.ext (eq.trans terminal.symm)))
      have beforeEndPoint : (gapLeft w p).val ≤ w.length := (leftEnd p).elim
        (fun eq => eq.symm ▸ beforeEnd.le) (fun eq => eq.symm ▸ beforeEnd)
      have beforeEndR : (gapRight w p).val ≤ w.length := (rightEnd p).elim
        (fun eq => eq.symm ▸ beforeEnd.le) (fun eq => eq.symm ▸ beforeEnd)
      have insideL := fun side => inMiddle.not_ge ((prefixSide (gapLeft w p) beforeEndPoint).mpr side)
      have insideR := fun side => inMiddleR.not_ge ((prefixSide (gapRight w p) beforeEndR).mpr side)
      cases dq : goingRight w q.val
      · have rightBound : x (gapRight w p) ≤ cut.left := Nat.le_of_not_gt (by
          simpa only [dq, Bool.false_eq_true, ↓reduceIte] using insideR)
        have rayPos : cut.left < x (markerPoint j) := by
          simpa only [dq, Bool.false_eq_true, ↓reduceIte] using atJ
        cases dr : goingRight w j.val
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inl (rightBound.trans_lt rayPos)
        · simp only [guard, dr, dq, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl (by omega)
      · have leftBound : cut.left < x (gapLeft w p) := Nat.lt_of_not_ge (by
          simpa only [dq, ↓reduceIte] using insideL)
        have rayPos : x (markerPoint j) ≤ cut.left := by simpa only [dq, ↓reduceIte] using atJ
        cases dr : goingRight w j.val
        · simp only [guard, dr, dq, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [↓reduceIte]
          exact Or.inr (rayPos.trans_lt leftBound)
  exact ⟨terminal, j, before, ray, turns, distinct, noThrough,
    HasLowPrefixClip.of_separated_ray order injective checked before (Nat.lt_trans before qBefore)
      ray low below guardLine guardFresh (fun _ => guardSide) far near alone⟩

/-- Assemble the terminal cut from the geometry of a separating prefix
ray, without assuming an order or a checked drawing for the farther
block. -/
theorem exists_layout_of_final_ceiling_with_separating_prefix_ray
    (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h) (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (terminal : g.val = w.length)
    {j : Fin w.length} (before : j.val + 1 < q.val)
    (ray : (w.get j).switchWalls = true)
    (turns : ∀ k : Fin w.length, j < k → k.val < q.val → (w.get k).switchWalls = false)
    (distinct : ∀ k : Fin w.length, k.val < q.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j))
    (noThrough : ∀ p : Gap w, p.val < q.val → ¬ InGap x (markerPoint j) p)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have qBound : q ≤ g := Fin.le_def.mpr (terminal.symm ▸ Nat.le_of_lt_succ q.isLt)
  exact cut.exists_layout_of_final_ceiling_with_clipped_exterior order injective checked low below
    smaller clipped separated
    (HasClippedExteriorPrefix.of_separating_ray cut.swap order injective checked terminal
      (lt_of_le_of_ne qBound cut.different.symm) low below before ray turns distinct noThrough) first

end MapFolding.ComponentAssembly.TwoCeilingCut
