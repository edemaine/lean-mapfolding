import MapFolding.SeparatorShortcutWord

/-! A return across a two-ray separator can be replaced by a turn
on the side outside the excursion. -/

namespace MapFolding.RayDiagram

open RayMatching SeparatorShortcutInternal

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
