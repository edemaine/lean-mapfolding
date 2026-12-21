import MapFolding.ThreeRayCaps
import MapFolding.SeparatorInduction


namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram

/-- At a separator, each crossing run accounts for one ray and vice versa. -/
theorem crossing_count_eq_rays {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) :
    (((drawWord x h).filter (fun r => r.left < line && line < r.right)).length) =
      (raysAt x line).card := by
  classical
  let runs := drawWord x h
  let cross (r : Run) := r.left < line && line < r.right
  let crossings := (runs.filter cross).toFinset
  have memCross (r : Run) : r ∈ crossings ↔ r ∈ runs ∧ r.left < line ∧ line < r.right := by
    simp [crossings, cross]
  have cardinality : crossings.card = (runs.filter cross).length := by
    exact List.toFinset_card_of_nodup ((heights_nodup_of_check checked).of_map.filter _)
  have liftRay (j : Fin w.length) (mem : j ∈ raysAt x line) :
      ∃ r ∈ crossings, r.height = h (gapRun w j.castSucc) := by
    obtain ⟨ray, atLine⟩ := mem_raysAt.mp mem
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
    obtain ⟨r, member, level, mark⟩ := drawWord_mark_of_order order read
    have ordered := List.all_eq_true.mp (ordered_of_check checked) r member
    exact ⟨r, (memCross r).mpr ⟨member, atLine ▸ r.mark_inside ordered mark⟩, level⟩
  choose run member level using liftRay
  have strict (j k : Fin w.length) (jm : j ∈ raysAt x line) (km : k ∈ raysAt x line) (before : j < k)
      (same : gapRun w j.castSucc = gapRun w k.castSucc) : False := by
    have fromRay := ray_same_run j (mem_raysAt.mp jm).1
    have orderHere := Horizontal.run_coordinate_order_of_gaps order.gaps (first := j.succ) (last := k.castSucc)
      (show j.succ.val ≤ k.castSucc.val from before) (congrArg Fin.val (fromRay.symm.trans same))
    have first : x j.succ.castSucc = line := (mem_raysAt.mp jm).2
    have last : x k.castSucc.succ = line := (mem_raysAt.mp km).2
    rw [first, last] at orderHere
    split at orderHere <;> exact (Nat.lt_irrefl _ orderHere)
  have count : (raysAt x line).card = crossings.card := by
    apply Finset.card_bij run member
    · intro j jm k km eq
      have same := injective ((level j jm).symm.trans ((congrArg Run.height eq).trans (level k km)))
      rcases lt_trichotomy j k with earlier | equal | later
      · exact (strict j k jm km earlier same).elim
      · exact equal
      · exact (strict k j km jm later same.symm).elim
    · intro r rm
      obtain ⟨mem, lineBetween⟩ := (memCross r).mp rm
      obtain ⟨color, mark⟩ := markAt_of_separator_crossing (separator.isSeparator order injective) mem lineBetween
      obtain ⟨j, d, read, old, eq⟩ := drawWord_mark_origin_of_order order mem mark
      have ray : (w.get j).switchWalls = true := by rw [switchWalls_eq_isRay j]; simp [read]
      have atLine : x (markerPoint j) = line := (congrArg Prod.fst eq).symm
      let jm := mem_raysAt.mpr ⟨ray, atLine⟩
      have same := drawWord_run_eq_of_height injective ((memCross _).mp (member j jm)).1 mem
        ((level j jm).trans old.symm)
      exact ⟨j, jm, same⟩
  exact cardinality.symm.trans count.symm

private theorem split_at_first_filtered {α : Type} {xs rest : List α} {a : α} (p : α → Bool)
    (read : xs.filter p = a :: rest) :
    ∃ pre post, xs = pre ++ a :: post ∧ pre.filter p = [] ∧ p a = true ∧ post.filter p = rest := by
  induction xs with
  | nil => simp at read
  | cons r tail ih =>
    by_cases keep : p r = true
    · rw [List.filter_cons, ite_eq_left keep, List.cons.injEq] at read
      rcases read with ⟨rfl, filtered⟩
      exact ⟨[], tail, rfl, rfl, keep, filtered⟩
    · rw [List.filter_cons, ite_eq_right keep] at read
      obtain ⟨pre, post, rfl, rejected, kept, filtered⟩ := ih read
      refine ⟨r :: pre, post, rfl, ?_, kept, filtered⟩
      rw [List.filter_cons, ite_eq_right keep, rejected]

/-- The three runs crossing a separator, in traversal order. -/
structure ThreeRayTraversal (runs : List Run) (line : Nat) where
  pre : List Run
  firstMiddle : List Run
  secondMiddle : List Run
  post : List Run
  first : Run
  second : Run
  third : Run
  drawing : runs = pre ++ first :: (firstMiddle ++ second :: (secondMiddle ++ third :: post))
  firstCross : first.left < line ∧ line < first.right
  secondCross : second.left < line ∧ line < second.right
  thirdCross : third.left < line ∧ line < third.right
  apart : ∀ r ∈ pre ++ firstMiddle ++ secondMiddle ++ post, r.right < line ∨ line < r.left

theorem exists_threeRayTraversal {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (three : (raysAt x line).card = 3)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) :
    Nonempty (ThreeRayTraversal (drawWord x h) line) := by
  let runs := drawWord x h
  let cross (r : Run) := r.left < line && line < r.right
  have count := (separator.crossing_count_eq_rays order injective checked).trans three
  have exactList : ∃ a b c, runs.filter cross = [a,b,c] := by
    generalize filtered : runs.filter cross = active
    change (runs.filter cross).length = 3 at count
    rw [filtered] at count
    cases active with
    | nil => simp at count
    | cons a rest =>
      cases rest with
      | nil => simp at count
      | cons b rest =>
        cases rest with
        | nil => simp at count
        | cons c rest =>
          have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at count; omega)
          exact ⟨a, b, c, by rw [empty]⟩
  obtain ⟨a,b,c,only⟩ := exactList
  obtain ⟨pre, rest, split, absentPre, aCross, filtered⟩ := split_at_first_filtered cross only
  obtain ⟨mid₁, rest₂, split₂, absentMid₁, bCross, filtered₂⟩ := split_at_first_filtered cross filtered
  obtain ⟨mid₂, post, split₃, absentMid₂, cCross, absentPost⟩ := split_at_first_filtered cross filtered₂
  have noCrossings : (pre ++ mid₁ ++ mid₂ ++ post).filter cross = [] := by
    simp only [List.filter_append, absentPre, absentMid₁, absentMid₂, absentPost, List.nil_append]
  have stationsAvoid (p : WordPoint w) (station : IsStation w p) : x p ≠ line := by
    intro atLine
    obtain ⟨j, jm⟩ := Finset.card_pos.mp (by rw [three]; decide)
    obtain ⟨ray, eq⟩ := mem_raysAt.mp jm
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      (stations station (atLine.trans eq.symm) ▸ station)
  have drawing : runs = pre ++ a :: (mid₁ ++ b :: (mid₂ ++ c :: post)) := split.trans (by rw [split₂, split₃])
  refine ⟨⟨pre, mid₁, mid₂, post, a, b, c, drawing,
    by simpa [cross] using aCross, by simpa [cross] using bCross, by simpa [cross] using cCross, ?_⟩⟩
  intro r mem
  have orig : r ∈ runs := by
    rw [drawing]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  obtain ⟨g, _, left, right⟩ := drawWord_run_span_of_gaps order.gaps orig
  have l : r.left ≠ line := left.symm ▸ stationsAvoid (runLeftPoint g).val (runLeftPoint g).property
  have rgt : r.right ≠ line := right.symm ▸ stationsAvoid (runRightPoint g).val (runRightPoint g).property
  have no : cross r ≠ true := List.filter_eq_nil_iff.mp noCrossings r mem
  have notBoth : ¬ (r.left < line ∧ line < r.right) := by
    intro both
    exact no (Bool.and_eq_true_iff.mpr ⟨decide_eq_true both.1, decide_eq_true both.2⟩)
  omega

end MapFolding.DiagramSeparator


namespace MapFolding.RayDiagram

open RayMatching DiagramSeparator

/-- The three boundary markers split the traversal into four word
fragments, with the same decomposition of the column data. -/
theorem read_of_three_crossing_markers
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (separator : IsSeparator (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) line)
    (within : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true) :
    let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
    let initial := pre ++ [a.clipped 0 line]
    let first := a.clipped line bound :: (firstMiddle ++ [b.clipped line bound])
    let second := b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])
    let final := c.clipped line bound :: post
    ∃ enter center leave,
      enter.switchWalls = true ∧ center.switchWalls = true ∧ leave.switchWalls = true ∧
      word full = word initial ++ enter :: (word first ++ center :: (word second ++ leave :: word final)) ∧
      columnData full = columnData initial ++ columnData first ++ columnData second ++ columnData final := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  have ma : a ∈ full := by simp [full]
  have mb : b ∈ full := by simp [full]
  have mc : c ∈ full := by simp [full]
  have ord (r : Run) (mem : r ∈ full) := List.all_eq_true.mp (ordered_of_check checked) r mem
  obtain ⟨aRay, aMarked⟩ := markAt_of_separator_crossing separator ma aCross
  obtain ⟨bRay, bMarked⟩ := markAt_of_separator_crossing separator mb bCross
  obtain ⟨cRay, cMarked⟩ := markAt_of_separator_crossing separator mc cCross
  have ⟨aWord, aData⟩ := read_of_crossing_marker
    (pre := pre) (post := firstMiddle ++ b :: (secondMiddle ++ c :: post))
    (ord a ma) (within a ma) aCross aMarked
  have ⟨bWord, bData⟩ := read_of_crossing_marker
    (pre := a.clipped line bound :: firstMiddle) (post := secondMiddle ++ c :: post)
    (ord b mb) (within b mb) bCross bMarked
  have ⟨cWord, cData⟩ := read_of_crossing_marker
    (pre := b.clipped 0 line :: secondMiddle) (post := post) (ord c mc) (within c mc) cCross cMarked
  let letter (r : Ray) := if r = .north then Junction.north else .south
  have ray (r : Ray) : (letter r).switchWalls = true := by cases r <;> rfl
  refine ⟨letter aRay, letter bRay, letter cRay, ray aRay, ray bRay, ray cRay, ?_, ?_⟩
  · simp only [heads.1, heads.2.1, heads.2.2, Bool.false_eq_true, ite_false, ite_true, List.cons_append] at aWord bWord cWord
    exact aWord.trans (by rw [bWord, cWord])
  · change columnData full = _
    let near (r : Run) := r.clipped (if r.forward then 0 else line) (if r.forward then line else bound)
    let far (r : Run) := r.clipped (if r.forward then line else 0) (if r.forward then bound else line)
    change columnData full = columnData (pre ++ [near a]) ++
      columnData (far a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) at aData
    change columnData ((a.clipped line bound :: firstMiddle) ++ b :: (secondMiddle ++ c :: post)) =
      columnData ((a.clipped line bound :: firstMiddle) ++ [near b]) ++
        columnData (far b :: (secondMiddle ++ c :: post)) at bData
    change columnData ((b.clipped 0 line :: secondMiddle) ++ c :: post) =
      columnData ((b.clipped 0 line :: secondMiddle) ++ [near c]) ++ columnData (far c :: post) at cData
    simp only [near, far, heads.1, heads.2.1, heads.2.2, Bool.false_eq_true, ite_false, ite_true, List.cons_append]
      at aData bData cData
    rw [aData, bData, cData]
    simp only [List.append_assoc]

end MapFolding.RayDiagram


namespace MapFolding.RayDiagram

open GluingCandidate DiagramSeparator

private theorem columnData_of_run_bounds {runs : List Run} {lo hi : Nat}
    (ordered : runs.all Run.wellOrdered = true)
    (bounds : ∀ r ∈ runs, lo ≤ r.left ∧ r.right ≤ hi) :
    ∀ d ∈ columnData runs, lo ≤ min d.2.1 d.2.2 ∧ max d.2.1 d.2.2 ≤ hi := by
  intro d mem
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  have ord := List.all_eq_true.mp ordered s.run s.runMem
  obtain ⟨left, right⟩ := Segment.traversalEndpoints_extrema_of_ordered ordered s
  have run := bounds s.run s.runMem
  have ends := s.run.segment_endpoints_mem s.segmentMem
  have leftInside := (s.run.point_between_edges ord ends.1).1
  have rightInside := (s.run.point_between_edges ord ends.2).2
  change lo ≤ min s.traversalEndpoints.1 s.traversalEndpoints.2 ∧
    max s.traversalEndpoints.1 s.traversalEndpoints.2 ≤ hi
  rw [left, right]
  exact ⟨run.1.trans leftInside, rightInside.trans run.2⟩

private theorem columnData_length_of_nonempty {runs : List Run} (nonempty : runs ≠ []) :
    (columnData runs).length = (word runs).length + 1 := by
  simp only [columnData, List.length_map, Segment.all_length nonempty]

/-- All pieces of a three-ray separator retain their ordering and the
bounds of their original side. -/
theorem three_crossing_fragment_bounds
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))) = true)
    (within : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line)
    (rightRuns : ∀ r ∈ firstMiddle ++ post, line < r.left) :
    let initial := pre ++ [a.clipped 0 line]
    let first := a.clipped line bound :: (firstMiddle ++ [b.clipped line bound])
    let second := b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])
    let final := c.clipped line bound :: post
    (initial.all Run.wellOrdered = true ∧ second.all Run.wellOrdered = true) ∧
    (∀ d ∈ columnData initial ++ columnData second, max d.2.1 d.2.2 ≤ line) ∧
    (∀ d ∈ columnData first ++ columnData final, line ≤ min d.2.1 d.2.2) := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let initial := pre ++ [a.clipped 0 line]
  let first := a.clipped line bound :: (firstMiddle ++ [b.clipped line bound])
  let second := b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])
  let final := c.clipped line bound :: post
  have am : a ∈ full := by simp [full]
  have bm : b ∈ full := by simp [full]
  have cm : c ∈ full := by simp [full]
  have ordered (r : Run) (mem : r ∈ full) := List.all_eq_true.mp (ordered_of_check checked) r mem
  have clipLeft (r : Run) (mem : r ∈ full) (cross : r.left < line ∧ line < r.right) :
      (r.clipped 0 line).wellOrdered = true ∧ (r.clipped 0 line).right ≤ line := by
    have keep : max 0 r.left < min line r.right := by simp [min_eq_left cross.2.le, cross.1]
    exact ⟨Run.clipped_ordered (ordered r mem) keep, (r.clipped_bounds keep).2.1.trans_le (min_le_left _ _)⟩
  have clipRight (r : Run) (mem : r ∈ full) (cross : r.left < line ∧ line < r.right) :
      (r.clipped line bound).wellOrdered = true ∧ line ≤ (r.clipped line bound).left ∧
        (r.clipped line bound).right ≤ bound := by
    have keep : max line r.left < min bound r.right := by
      simp [max_eq_left cross.1.le, min_eq_right (within r mem), cross.2]
    have clip := r.clipped_bounds keep
    exact ⟨Run.clipped_ordered (ordered r mem) keep, clip.1 ▸ le_max_left _ _,
      clip.2.1 ▸ min_le_left _ _⟩
  have leftInitial (r : Run) (mem : r ∈ initial) : r.wellOrdered = true ∧ 0 ≤ r.left ∧ r.right ≤ line := by
    rcases List.mem_append.mp mem with old | atCap
    · exact ⟨ordered r (List.mem_append_left _ old), Nat.zero_le _, (leftRuns r (List.mem_append_left _ old)).le⟩
    · obtain rfl := List.mem_singleton.mp atCap
      exact ⟨(clipLeft a am aCross).1, Nat.zero_le _, (clipLeft a am aCross).2⟩
  have leftSecond (r : Run) (mem : r ∈ second) : r.wellOrdered = true ∧ 0 ≤ r.left ∧ r.right ≤ line := by
    rcases List.mem_cons.mp mem with eq | rest
    · rw [eq]
      exact ⟨(clipLeft b bm bCross).1, Nat.zero_le _, (clipLeft b bm bCross).2⟩
    · rcases List.mem_append.mp rest with old | atCap
      · have current : r ∈ full := by simp [full, old]
        exact ⟨ordered r current, Nat.zero_le _, (leftRuns r (List.mem_append_right _ old)).le⟩
      · obtain rfl := List.mem_singleton.mp atCap
        exact ⟨(clipLeft c cm cCross).1, Nat.zero_le _, (clipLeft c cm cCross).2⟩
  have rightFirst (r : Run) (mem : r ∈ first) : r.wellOrdered = true ∧ line ≤ r.left ∧ r.right ≤ bound := by
    rcases List.mem_cons.mp mem with eq | rest
    · rw [eq]
      exact clipRight a am aCross
    · rcases List.mem_append.mp rest with old | atCap
      · have current : r ∈ full := by simp [full, old]
        exact ⟨ordered r current, (rightRuns r (List.mem_append_left _ old)).le, within r current⟩
      · obtain rfl := List.mem_singleton.mp atCap
        exact clipRight b bm bCross
  have rightFinal (r : Run) (mem : r ∈ final) : r.wellOrdered = true ∧ line ≤ r.left ∧ r.right ≤ bound := by
    rcases List.mem_cons.mp mem with eq | old
    · rw [eq]
      exact clipRight c cm cCross
    · have current : r ∈ full := by simp [full, old]
      exact ⟨ordered r current, (rightRuns r (List.mem_append_right _ old)).le, within r current⟩
  have boundData {rs : List Run} {lo hi : Nat}
      (every : ∀ r ∈ rs, r.wellOrdered = true ∧ lo ≤ r.left ∧ r.right ≤ hi) :=
    columnData_of_run_bounds (List.all_eq_true.mpr (fun r mem => (every r mem).1))
      (fun r mem => (every r mem).2)
  refine ⟨⟨List.all_eq_true.mpr (fun r mem => (leftInitial r mem).1),
    List.all_eq_true.mpr (fun r mem => (leftSecond r mem).1)⟩, ?_, ?_⟩
  · intro d mem
    exact (List.mem_append.mp mem).elim (fun one => (boundData leftInitial d one).2)
      (fun two => (boundData leftSecond d two).2)
  · intro d mem
    exact (List.mem_append.mp mem).elim (fun one => (boundData rightFirst d one).1)
      (fun two => (boundData rightFinal d two).1)

end MapFolding.RayDiagram


namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly ComponentAssembly

/-- Read the side of every original gap from the four fragments of the
traversal at a three-ray separator. -/
theorem left_side_of_three_crossing_data {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (order : WordDrawingOrder x h)
    {before inside after : Nat}
    {left₀ right₁ left₂ right₃ : List (Nat × Nat × Nat)}
    (read : columnData (drawWord x h) = left₀ ++ right₁ ++ left₂ ++ right₃)
    (beforeSize : left₀.length = before + 1)
    (insideSize : right₁.length = inside + 1)
    (afterSize : left₂.length = after + 1)
    (leftBound : ∀ d ∈ left₀ ++ left₂, max d.2.1 d.2.2 ≤ line)
    (rightBound : ∀ d ∈ right₁ ++ right₃, line ≤ min d.2.1 d.2.2) :
    ∀ g : Gap w, rightBlock x line g = false ↔
      g.val ≤ before ∨ before + inside + 2 ≤ g.val ∧ g.val ≤ before + inside + 2 + after := by
  intro g
  let datum : Nat × Nat × Nat := (h (gapRun w g), x g.castSucc, x g.succ)
  have original : (columnData (drawWord x h))[g.val]? = some datum := columnDataAtGap order g
  let offset := before + inside + 2
  have firstTwo : (left₀ ++ right₁).length = offset := by simp [offset, beforeSize, insideSize]; omega
  have firstThree : (left₀ ++ right₁ ++ left₂).length = offset + after + 1 := by
    rw [List.length_append, firstTwo, afterSize]
    omega
  have left (mem : datum ∈ left₀ ++ left₂) : rightBlock x line g = false := by
    have atMost := leftBound datum mem
    change max (x g.castSucc) (x g.succ) ≤ line at atMost
    have width := order.gaps g
    cases dir : goingRight w g.val <;>
      simp only [rightBlock, gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true, decide_eq_false_iff_not]
        at width ⊢ <;> omega
  have right (mem : datum ∈ right₁ ++ right₃) : rightBlock x line g = true := by
    have atLeast := rightBound datum mem
    change line ≤ min (x g.castSucc) (x g.succ) at atLeast
    cases dir : goingRight w g.val <;>
      simp only [rightBlock, gapLeft, dir, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] <;> omega
  by_cases initial : g.val ≤ before
  · have fits : g.val < left₀.length := by omega
    rw [read, List.append_assoc, List.append_assoc, List.getElem?_append_left fits] at original
    simp only [left (List.mem_append_left _ (List.mem_iff_getElem?.mpr ⟨_, original⟩)), initial, true_or]
  by_cases middle : offset ≤ g.val ∧ g.val ≤ offset + after
  · have inMiddle : g.val - offset < left₂.length := by omega
    rw [read, List.append_assoc (left₀ ++ right₁), List.getElem?_append_right (firstTwo.symm ▸ middle.1), firstTwo,
      List.getElem?_append_left inMiddle] at original
    exact iff_of_true (left (List.mem_append_right _ (List.mem_iff_getElem?.mpr ⟨_, original⟩))) (Or.inr middle)
  suffices out : rightBlock x line g = true by
    simp [out, initial, show ¬(before + inside + 2 ≤ g.val ∧ g.val ≤ before + inside + 2 + after) from middle]
  apply right
  by_cases first : g.val < offset
  · have afterFirst : left₀.length ≤ g.val := by omega
    have inFirst : g.val - left₀.length < right₁.length := by dsimp [offset] at first; omega
    rw [read, List.append_assoc, List.append_assoc, List.getElem?_append_right afterFirst,
      List.getElem?_append_left inFirst] at original
    exact List.mem_append_left _ (List.mem_iff_getElem?.mpr ⟨_, original⟩)
  · have afterThird : (left₀ ++ right₁ ++ left₂).length ≤ g.val := by rw [firstThree]; omega
    rw [read, List.getElem?_append_right afterThird] at original
    exact List.mem_append_right _ (List.mem_iff_getElem?.mpr ⟨_, original⟩)

/-- The removed excursion has odd length because its two boundary
markers are aligned rays at cuts of the same parity. -/
theorem odd_excursion_of_three_crossing_side {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (separator : DiagramSeparator x line)
    {before inside after : Nat}
    (within : before + inside + after + 3 ≤ w.length)
    (side : ∀ g : Gap w, rightBlock x line g = false ↔
      g.val ≤ before ∨ before + inside + 2 ≤ g.val ∧ g.val ≤ before + inside + 2 + after) :
    inside % 2 = 1 := by
  let j : Fin w.length := ⟨before, by omega⟩
  let k : Fin w.length := ⟨before + inside + 1, by omega⟩
  have jLeft := (side j.castSucc).mpr (Or.inl le_rfl)
  have jRight : rightBlock x line j.succ ≠ false := by
    intro eq
    have span := (side j.succ).mp eq
    change before + 1 ≤ before ∨ _ at span
    change _ ∨ before + inside + 2 ≤ before + 1 ∧ before + 1 ≤ _ at span
    omega
  have kRight : rightBlock x line k.castSucc ≠ false := by
    intro eq
    have span := (side k.castSucc).mp eq
    change before + inside + 1 ≤ before ∨ before + inside + 2 ≤ before + inside + 1 ∧ _ at span
    omega
  have kLeft : rightBlock x line k.succ = false :=
    (side k.succ).mpr (Or.inr ⟨by change before + inside + 2 ≤ before + inside + 2; omega,
      by change before + inside + 2 ≤ before + inside + 2 + after; omega⟩)
  have ⟨jRay, atJ⟩ := separator.joinsBlocks_iff.mp (fun eq => jRight (eq.symm.trans jLeft))
  have ⟨kRay, atK⟩ := separator.joinsBlocks_iff.mp (fun eq => kRight (eq.trans kLeft))
  have parity := (RayStationStack.aligned_agree order injective (fun {_ _} => stations) checked
    jRay kRay (atJ.trans atK.symm)).2
  change before % 2 = (before + inside + 1) % 2 at parity
  omega

end MapFolding.DiagramSeparator


namespace MapFolding.DiagramSeparator

open GluingCandidate StackAssembly TunnelInsertion ComponentAssembly

section ThreePorts

variable (before excursion retained after : List Junction)
variable (enter center leave enterCap joinCap leaveCap endCap : Junction)

local notation "whole" => before ++ enter :: (excursion ++ center :: (retained ++ leave :: after))
local notation "capped" => before ++ enterCap :: joinCap :: leaveCap :: (retained ++ [endCap])

private def threePortImage (g : Gap whole) : Gap capped :=
  if early : g.val ≤ before.length then
    ⟨g.val, by simp only [List.length_append, List.length_cons]; omega⟩
  else ⟨min (g.val - (excursion.length - 1)) (capped).length, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def threePortRetained : Finset (Gap capped) :=
  Finset.univ.filter (fun g => g.val ≤ before.length ∨
    before.length + 3 ≤ g.val ∧ g.val ≤ before.length + 3 + retained.length)

variable {before excursion retained after enter center leave enterCap joinCap leaveCap endCap}

set_option maxHeartbeats 750000 in
/-- Transfer the two retained pieces of a capped three-ray slice back to
the original separator, using the three omitted caps to expose its ports. -/
theorem exists_side_wall_order_of_capped_three_ports
    {x : WordPoint whole → Nat} {height : RunIndex whole → Nat} {line : Nat} {first : Bool}
    {xs : WordPoint capped → Nat} {hs : RunIndex capped → Nat}
    (layout : TunnelWallOrder first (capped).get) (nesting : RespectsTunnelNesting layout xs hs)
    (odd : excursion.length % 2 = 1)
    (side : ∀ g : Gap whole, rightBlock x line g = false ↔
      g.val ≤ before.length ∨ before.length + excursion.length + 2 ≤ g.val ∧
        g.val ≤ before.length + excursion.length + 2 + retained.length)
    (heading : ∀ g ∈ sideColumns x line false,
      goingRight whole g.val = goingRight capped
        (threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap g).val)
    (overlaps : ∀ g k, g ∈ sideColumns x line false → k ∈ sideColumns x line false →
      GapOverlap x g k → height (gapRun whole g) < height (gapRun whole k) →
      let image := threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap
      GapOverlap xs (image g) (image k) ∧ hs (gapRun capped (image g)) < hs (gapRun capped (image k)))
    (covers : ∀ cap : Gap capped, cap.val = before.length + 1 ∨ cap.val = before.length + 2 ∨
        cap.val = before.length + 4 + retained.length →
      ∀ g ∈ threePortRetained before retained enterCap joinCap leaveCap endCap,
        GapOverlap xs g cap ∧ hs (gapRun capped g) < hs (gapRun capped cap)) :
    Nonempty (SideWallOrder x line height first false) := by
  classical
  let image := threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap
  let columns := threePortRetained before retained enterCap joinCap leaveCap endCap
  let n := before.length
  let m := n + excursion.length + 2
  let d := excursion.length - 1
  have capLen : (capped).length = n + 4 + retained.length := by simp [n]; omega
  have positive : 0 < excursion.length := by omega
  have boundaryBefore (g : Gap whole) (mem : g ∈ sideColumns x line false) :
      g.val ≤ n ∨ m ≤ g.val ∧ g.val ≤ m + retained.length :=
    (side g).mp (mem_sideColumns.mp mem)
  have keptIff (p : Gap capped) :
      p ∈ columns ↔ p.val ≤ n ∨ n + 3 ≤ p.val ∧ p.val ≤ n + 3 + retained.length := by
    simp [columns, threePortRetained, n]
  have indexLeft (g : Gap whole) (early : g.val ≤ n) : (image g).val = g.val := by
    simp [image, threePortImage, n, early]
  have indexMiddle (g : Gap whole) (middle : m ≤ g.val ∧ g.val ≤ m + retained.length) :
      (image g).val = g.val - d := by
    have late : ¬ g.val ≤ before.length := by dsimp [n, m] at middle; omega
    have bound : g.val - d ≤ (capped).length := by rw [capLen]; dsimp [d, m] at *; omega
    simp only [image, threePortImage, dite_eq_right late, d, min_eq_left bound]
  have inSide (g : Gap whole) (mem : g ∈ sideColumns x line false) : image g ∈ columns := by
    rw [keptIff]
    rcases boundaryBefore g mem with early | middle
    · exact Or.inl ((indexLeft g early).trans_le early)
    · rw [indexMiddle g middle]
      dsimp [m, d] at *
      omega
  have injective : Set.InjOn image (sideColumns x line false : Set (Gap whole)) := by
    intro g gm k km eq
    have both := congrArg Fin.val eq
    apply Fin.ext
    rcases boundaryBefore g gm with early | middle <;> rcases boundaryBefore k km with early' | middle'
    · rwa [indexLeft g early, indexLeft k early'] at both
    · rw [indexLeft g early, indexMiddle k middle'] at both
      dsimp [d, m] at *
      omega
    · rw [indexMiddle g middle, indexLeft k early'] at both
      dsimp [d, m] at *
      omega
    · rw [indexMiddle g middle, indexMiddle k middle'] at both
      dsimp [d, m] at *
      omega
  have parity (g : Gap whole) (mem : g ∈ sideColumns x line false) : g.val % 2 = (image g).val % 2 := by
    rcases boundaryBefore g mem with early | middle
    · rw [indexLeft g early]
    · rw [indexMiddle g middle]
      dsimp [d, m] at *
      omega
  let old := PartialWallOrder.restrict layout columns
  refine ⟨transferSideWallOrder old image inSide injective ?_ ?_ ?_⟩
  · intro g k gm km cross lower
    have ⟨together, low⟩ := overlaps g k gm km cross lower
    exact nesting (image g) (image k) low together
  · intro j kept
    have left := boundaryBefore _ kept.1
    have right := boundaryBefore _ kept.2
    have where' : j.val + 1 ≤ n ∨ (m ≤ j.val ∧ j.val + 1 ≤ m + retained.length) := by
      simp only [Fin.val_castSucc, Fin.val_succ] at left right
      dsimp [m] at *
      omega
    have assemble (k : Fin (capped).length) (lo : image j.castSucc = k.castSucc)
        (hi : image j.succ = k.succ) (letter : (whole).get j = (capped).get k) :
        ∃ k : Fin (capped).length, image j.castSucc = k.castSucc ∧ image j.succ = k.succ ∧
          (whole).get j = (capped).get k ∧ j.val % 2 = k.val % 2 ∧
          tunnelPhase first (whole).get j.castSucc = tunnelPhase first (capped).get k.castSucc := by
      have page := parity j.castSucc kept.1
      have direction := heading j.castSucc kept.1
      change goingRight whole j.castSucc.val = goingRight capped (image j.castSucc).val at direction
      rw [lo] at page direction
      refine ⟨k, lo, hi, letter, page, ?_⟩
      rw [tunnelPhase_eq_ray_direction, tunnelPhase_eq_ray_direction, direction, page]
    rcases where' with early | middle
    · let k : Fin (capped).length := ⟨j.val, by rw [capLen]; omega⟩
      apply assemble k (Fin.ext (indexLeft _ (by change j.val ≤ n; omega)))
        (Fin.ext (indexLeft _ early))
      change (whole)[j.val] = (capped)[j.val]
      rw [List.getElem_append_left (show j.val < before.length from early),
        List.getElem_append_left (show j.val < before.length from early)]
    · let k : Fin (capped).length := ⟨j.val - d, by
        rw [capLen]
        dsimp [m, d] at *
        omega⟩
      have lo : image j.castSucc = k.castSucc := Fin.ext (indexMiddle _
        ⟨middle.1, by change j.val ≤ m + retained.length; omega⟩)
      have hi : image j.succ = k.succ := by
        apply Fin.ext
        rw [indexMiddle _ ⟨by change m ≤ j.val + 1; omega, middle.2⟩]
        change j.val + 1 - d = j.val - d + 1
        dsimp [m, d] at *
        omega
      apply assemble k lo hi
      let longHead := before ++ enter :: (excursion ++ [center])
      let shortHead := before ++ [enterCap, joinCap, leaveCap]
      have longRead : whole = longHead ++ (retained ++ leave :: after) := by simp [longHead, List.append_assoc]
      have shortRead : capped = shortHead ++ (retained ++ [endCap]) := by simp [shortHead, List.append_assoc]
      have longLen : longHead.length = m := by simp [longHead, m, n]; omega
      have shortLen : shortHead.length = n + 3 := by simp [shortHead, n]
      have offsets : j.val - longHead.length = k.val - shortHead.length := by
        rw [longLen, shortLen]
        change j.val - m = j.val - d - (n + 3)
        dsimp [m, d] at *
        omega
      have longGet := congrArg (fun xs : List Junction => xs[j.val]?) longRead
      have shortGet := congrArg (fun xs : List Junction => xs[k.val]?) shortRead
      have afterLong : longHead.length ≤ j.val := longLen.symm ▸ middle.1
      have afterShort : shortHead.length ≤ k.val := by rw [shortLen]; change n + 3 ≤ j.val - d; dsimp [m, d] at *; omega
      have beforeEnd : j.val - longHead.length < retained.length := by rw [longLen]; omega
      rw [List.getElem?_append_right afterLong, List.getElem?_append_left beforeEnd] at longGet
      rw [List.getElem?_append_right afterShort, ← offsets, List.getElem?_append_left beforeEnd] at shortGet
      have result := longGet.trans shortGet.symm
      rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem k.isLt] at result
      exact Option.some.inj result
  · intro j crosses p mem neighbor a
    have different : ¬ ((j.castSucc ∈ sideColumns x line false) ↔ (j.succ ∈ sideColumns x line false)) := by
      simp only [mem_sideColumns]
      intro same
      cases l : rightBlock x line j.castSucc <;> cases r : rightBlock x line j.succ <;>
        simp [l, r, joinsBlocks] at same crosses
    have seam : j.val = n ∨ j.val + 1 = m ∨ j.val = m + retained.length := by
      simp only [mem_sideColumns, side, Fin.val_castSucc, Fin.val_succ] at different
      dsimp [m, n] at *
      omega
    have sealing (k : Fin (capped).length) (cap : Gap capped)
        (which : cap.val = n + 1 ∨ cap.val = n + 2 ∨ cap.val = n + 4 + retained.length)
        (hasCap : IncidentCut columns cap k) (port : portColumn cap k = image p)
        (page : j.val % 2 = k.val % 2) : old.Exposed (j.val % 2) (a, image p) := by
      have absent : cap ∉ columns := by rw [keptIff]; omega
      rw [page, ← port]
      exact PartialWallOrder.exposed_of_link_to_enclosing_tunnel layout absent hasCap
        (fun g gm => (covers cap which g gm).elim (fun overlap below => nesting g cap below overlap)) a
    rcases seam with initial | entry | final
    · let k : Fin (capped).length := ⟨n, by rw [capLen]; omega⟩
      have pEq : p = j.castSucc := neighbor.resolve_right (fun eq => by
        have membership := boundaryBefore p mem
        rw [eq] at membership
        change j.val + 1 ≤ n ∨ _ at membership
        dsimp [m] at membership
        omega)
      have atPort : image p = k.castSucc := by
        apply Fin.ext
        rw [pEq, indexLeft _ (by change j.val ≤ n; omega)]
        exact initial
      apply sealing k k.succ (Or.inl rfl) (Or.inr ⟨rfl, atPort ▸ inSide p mem⟩) _ (by simpa [k] using congrArg (· % 2) initial)
      rw [atPort]
      simp only [portColumn, ite_eq_right (Fin.ne_of_lt (show k.castSucc < k.succ from Fin.castSucc_lt_succ))]
    · let k : Fin (capped).length := ⟨n+2, by rw [capLen]; omega⟩
      have pEq : p = j.succ := neighbor.resolve_left (fun eq => by
        have membership := boundaryBefore p mem
        rw [eq] at membership
        simp only [Fin.val_castSucc] at membership
        dsimp [m] at *
        omega)
      have atPort : image p = k.succ := by
        apply Fin.ext
        rw [pEq, indexMiddle _ (by simp only [Fin.val_succ]; omega)]
        change j.val + 1 - d = n + 2 + 1
        dsimp [m, d] at *
        omega
      apply sealing k k.castSucc (Or.inr (Or.inl rfl)) (Or.inl ⟨rfl, atPort ▸ inSide p mem⟩) _ _
      · rw [atPort]
        simp [portColumn]
      · change j.val % 2 = (n+2)%2
        dsimp [m] at *
        omega
    · let k : Fin (capped).length := ⟨n+3+retained.length, by rw [capLen]; omega⟩
      have pEq : p = j.castSucc := neighbor.resolve_right (fun eq => by
        have membership := boundaryBefore p mem
        rw [eq] at membership
        simp only [Fin.val_succ] at membership
        dsimp [m] at *
        omega)
      have atPort : image p = k.castSucc := by
        apply Fin.ext
        rw [pEq, indexMiddle _ (by simp only [Fin.val_castSucc]; omega)]
        change j.val - d = n+3+retained.length
        dsimp [m,d] at *
        omega
      have cap : k.succ.val = n+4+retained.length := by change n+3+retained.length+1 = _; omega
      apply sealing k k.succ (Or.inr (Or.inr cap)) (Or.inr ⟨rfl, atPort ▸ inSide p mem⟩) _ _
      · rw [atPort]
        simp only [portColumn, ite_eq_right (Fin.ne_of_lt (show k.castSucc < k.succ from Fin.castSucc_lt_succ))]
      · change j.val % 2 = (n+3+retained.length)%2
        dsimp [m] at *
        omega

private theorem staggeredColumns_at_threePortImage
    {x : WordPoint whole → Nat} {height : RunIndex whole → Nat}
    {xs : WordPoint capped → Nat} {hs : RunIndex capped → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (ord : RayDiagram.WordDrawingOrder xs hs)
    {oldPrefix oldExcursion oldMiddle oldTail capPrefix capMiddle : List (Nat × Nat × Nat)}
    {capA capB capC : Nat × Nat × Nat}
    (source : columnData (RayDiagram.drawWord x height) = oldPrefix ++ oldExcursion ++ oldMiddle ++ oldTail)
    (target : columnData (RayDiagram.drawWord xs hs) = capPrefix ++ [capA, capB] ++ capMiddle ++ [capC])
    (prefixSize : oldPrefix.length = before.length + 1)
    (excursionSize : oldExcursion.length = excursion.length + 1)
    (middleSize : oldMiddle.length = retained.length + 1)
    (prefixData : List.Forall₂ RayDiagram.StaggeredColumnData oldPrefix capPrefix)
    (middleData : List.Forall₂ RayDiagram.StaggeredColumnData oldMiddle capMiddle)
    (positive : 0 < excursion.length)
    (g : Gap whole)
    (kept : g.val ≤ before.length ∨ before.length + excursion.length + 2 ≤ g.val ∧
      g.val ≤ before.length + excursion.length + 2 + retained.length) :
    let j := threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap g
    RayDiagram.StaggeredColumnData
      (height (gapRun whole g), x g.castSucc, x g.succ)
      (hs (gapRun capped j), xs j.castSucc, xs j.succ) := by
  let j := threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap g
  let old : Nat × Nat × Nat := (height (gapRun whole g), x g.castSucc, x g.succ)
  let new : Nat × Nat × Nat := (hs (gapRun capped j), xs j.castSucc, xs j.succ)
  have fromSource : (columnData (RayDiagram.drawWord x height))[g.val]? = some old := columnDataAtGap order g
  have fromTarget : (columnData (RayDiagram.drawWord xs hs))[j.val]? = some new := columnDataAtGap ord j
  have matching {previous current : List (Nat × Nat × Nat)}
      (related : List.Forall₂ RayDiagram.StaggeredColumnData previous current) (i : Nat)
      (oldIdx : i < previous.length)
      (prev : previous[i]? = some old) (next : current[i]? = some new) :
      RayDiagram.StaggeredColumnData old new := by
    have newIdx := related.length_eq ▸ oldIdx
    have both := related.get oldIdx newIdx
    rw [List.getElem?_eq_getElem oldIdx] at prev
    rw [List.getElem?_eq_getElem newIdx] at next
    exact Option.some.inj next ▸ (Option.some.inj prev ▸ both)
  rcases kept with early | middle
  · have index : j.val = g.val := by simp [j, threePortImage, early]
    have bound : g.val < oldPrefix.length := by omega
    have capBound : j.val < capPrefix.length := by rw [← prefixData.length_eq, index]; exact bound
    rw [source, List.append_assoc, List.append_assoc, List.getElem?_append_left bound] at fromSource
    rw [target, List.append_assoc, List.append_assoc, List.getElem?_append_left capBound, index] at fromTarget
    exact matching prefixData g.val bound fromSource fromTarget
  · let offset := before.length + excursion.length + 2
    let shortened := before.length + 3
    have fullLen : (oldPrefix ++ oldExcursion).length = offset := by simp [offset, prefixSize, excursionSize]; omega
    have capLen : (capPrefix ++ [capA,capB]).length = shortened := by
      simp [shortened, ← prefixData.length_eq, prefixSize]
    have lower : offset ≤ g.val := middle.1
    have upper : g.val ≤ offset + retained.length := middle.2
    have late : ¬g.val ≤ before.length := by dsimp [offset] at lower; omega
    have limit : (capped).length = shortened + retained.length + 1 := by simp [shortened]; omega
    have bound : g.val - (excursion.length - 1) ≤ (capped).length := by
      rw [limit]
      dsimp [offset, shortened] at *
      omega
    have index : j.val = g.val - (excursion.length - 1) := by
      simp only [j, threePortImage, dite_eq_right late, min_eq_left bound]
    have same : j.val - shortened = g.val - offset := by
      rw [index]
      dsimp [offset, shortened]
      omega
    have len : g.val - offset < oldMiddle.length := by omega
    have capLower : shortened ≤ j.val := by rw [index]; dsimp [offset, shortened] at *; omega
    have capUpper : j.val - shortened < capMiddle.length := by rw [← middleData.length_eq, same]; exact len
    rw [source, List.append_assoc (oldPrefix ++ oldExcursion), List.getElem?_append_right (fullLen.symm ▸ lower),
      fullLen, List.getElem?_append_left len] at fromSource
    rw [target, List.append_assoc (capPrefix ++ [capA,capB]), List.getElem?_append_right (capLen.symm ▸ capLower),
      capLen, List.getElem?_append_left capUpper, same] at fromTarget
    exact matching middleData (g.val - offset) len fromSource fromTarget

private theorem column_endpoints_are_min_max {w : List Junction} {x : WordPoint w → Nat}
    {h : RunIndex w → Nat} (order : RayDiagram.WordDrawingOrder x h) (g : Gap w) :
    min (x g.castSucc) (x g.succ) = x (gapLeft w g) ∧
      max (x g.castSucc) (x g.succ) = x (gapRight w g) := by
  have width := order.gaps g
  cases direction : goingRight w g.val <;>
    simp only [gapLeft, gapRight, direction, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · exact ⟨min_eq_left width.le, max_eq_right width.le⟩

set_option maxHeartbeats 850000 in
/-- Transfer a compatible order on a capped word to the original left
side. Moving the retained boundary endpoints outward preserves the
required overlaps, and each cap extends across every retained gap. -/
theorem exists_side_wall_order_from_three_port_data
    {x : WordPoint whole → Nat} {height : RunIndex whole → Nat} {line : Nat} {first : Bool}
    {xs : WordPoint capped → Nat} {hs : RunIndex capped → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (ord : RayDiagram.WordDrawingOrder xs hs)
    (layout : TunnelWallOrder first (capped).get) (nesting : RespectsTunnelNesting layout xs hs)
    (odd : excursion.length % 2 = 1)
    (side : ∀ g : Gap whole, rightBlock x line g = false ↔
      g.val ≤ before.length ∨ before.length + excursion.length + 2 ≤ g.val ∧
        g.val ≤ before.length + excursion.length + 2 + retained.length)
    {oldPrefix oldExcursion oldMiddle oldTail capPrefix capMiddle : List (Nat × Nat × Nat)}
    {capA capB capC : Nat × Nat × Nat}
    (source : columnData (RayDiagram.drawWord x height) = oldPrefix ++ oldExcursion ++ oldMiddle ++ oldTail)
    (target : columnData (RayDiagram.drawWord xs hs) = capPrefix ++ [capA, capB] ++ capMiddle ++ [capC])
    (prefixSize : oldPrefix.length = before.length + 1)
    (excursionSize : oldExcursion.length = excursion.length + 1)
    (middleSize : oldMiddle.length = retained.length + 1)
    (prefixData : List.Forall₂ RayDiagram.StaggeredColumnData oldPrefix capPrefix)
    (middleData : List.Forall₂ RayDiagram.StaggeredColumnData oldMiddle capMiddle)
    (clearance : ∀ g : Gap whole, 1 < x (gapRight whole g))
    (capExtent : ∀ d ∈ [capA,capB,capC], min d.2.1 d.2.2 ≤ 1 ∧ line < max d.2.1 d.2.2 ∧
      ∀ g : Gap whole, height (gapRun whole g) < d.1) :
    Nonempty (SideWallOrder x line height first false) := by
  classical
  let image := threePortImage before excursion retained after enter center leave enterCap joinCap leaveCap endCap
  let columns := threePortRetained before retained enterCap joinCap leaveCap endCap
  have capPrefixLen : capPrefix.length = before.length + 1 := prefixData.length_eq.symm.trans prefixSize
  have capMiddleLen : capMiddle.length = retained.length + 1 := middleData.length_eq.symm.trans middleSize
  have positive : 0 < excursion.length := by omega
  have geom (g : Gap whole) (mem : g ∈ sideColumns x line false) :
      hs (gapRun capped (image g)) = height (gapRun whole g) ∧
      xs (gapLeft capped (image g)) = x (gapLeft whole g) ∧
      x (gapRight whole g) ≤ xs (gapRight capped (image g)) ∧
      goingRight whole g.val = goingRight capped (image g).val := by
    have data := staggeredColumns_at_threePortImage order ord source target prefixSize excursionSize middleSize
      prefixData middleData positive g ((side g).mp (mem_sideColumns.mp mem))
    change RayDiagram.StaggeredColumnData _ (hs (gapRun capped (image g)), xs (image g).castSucc, xs (image g).succ)
      at data
    obtain ⟨level, left, right, orientation⟩ := data
    obtain ⟨oldLeft, oldRight⟩ := column_endpoints_are_min_max order g
    obtain ⟨newLeft, newRight⟩ := column_endpoints_are_min_max ord (image g)
    have oldWidth := order.gaps g
    have newWidth := ord.gaps (image g)
    change (xs (image g).castSucc < xs (image g).succ ↔ x g.castSucc < x g.succ) at orientation
    refine ⟨level, newLeft.symm.trans (left.trans oldLeft), oldRight ▸ newRight ▸ right, ?_⟩
    cases d : goingRight whole g.val <;> cases e : goingRight capped (image g).val <;>
      simp only [gapLeft, gapRight, d, e, Bool.false_eq_true, ite_false, ite_true] at oldWidth newWidth ⊢ <;> omega
  have member (p : Gap capped) (pm : p ∈ columns) :
      ∃ g ∈ sideColumns x line false, image g = p := by
    have inRange : p.val ≤ before.length ∨
        before.length + 3 ≤ p.val ∧ p.val ≤ before.length + 3 + retained.length := by
      simpa [columns, threePortRetained] using pm
    rcases inRange with early | middle
    · let g : Gap whole := ⟨p.val, by simp only [List.length_append, List.length_cons]; omega⟩
      have gm : g ∈ sideColumns x line false := mem_sideColumns.mpr ((side g).mpr (Or.inl early))
      exact ⟨g, gm, Fin.ext (by
        have atLeft : g.val ≤ before.length := early
        simp [image, threePortImage, atLeft, g])⟩
    · let g : Gap whole := ⟨p.val + (excursion.length - 1), by
        simp only [List.length_append, List.length_cons]
        omega⟩
      have range : before.length + excursion.length + 2 ≤ g.val ∧
          g.val ≤ before.length + excursion.length + 2 + retained.length := by
        dsimp [g]
        omega
      have gm : g ∈ sideColumns x line false := mem_sideColumns.mpr ((side g).mpr (Or.inr range))
      have late : ¬g.val ≤ before.length := by omega
      exact ⟨g, gm, Fin.ext (by
        simp only [image, threePortImage, dite_eq_right late, g, Nat.add_sub_cancel]
        exact min_eq_left (Nat.le_of_lt_succ p.isLt))⟩
  apply exists_side_wall_order_of_capped_three_ports layout nesting odd side
    (fun g mem => (geom g mem).2.2.2)
  · intro g k gm km overlap lower
    obtain ⟨hg, lg, rg, _⟩ := geom g gm
    obtain ⟨hk, lk, rk, _⟩ := geom k km
    exact ⟨⟨lg ▸ overlap.1.trans_le rk, lk ▸ overlap.2.trans_le rg⟩, by rwa [hg,hk]⟩
  · intro cap choice p pm
    let d : Nat × Nat × Nat := (hs (gapRun capped cap), xs cap.castSucc, xs cap.succ)
    have read : (columnData (RayDiagram.drawWord xs hs))[cap.val]? = some d := columnDataAtGap ord cap
    have capMember : d ∈ [capA,capB,capC] := by
      rcases choice with atA | atB | atC
      · have present : cap.val - capPrefix.length = 0 := by omega
        rw [target, List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by omega), present] at read
        have eq : capA = d := Option.some.inj read
        simp [← eq]
      · have present : cap.val - capPrefix.length = 1 := by omega
        rw [target, List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by omega), present] at read
        have eq : capB = d := Option.some.inj read
        simp [← eq]
      · have size : ((capPrefix ++ [capA,capB]) ++ capMiddle).length =
            before.length + 4 + retained.length := by
          simp [capPrefixLen, capMiddleLen]
          omega
        have present : cap.val - ((capPrefix ++ [capA, capB]) ++ capMiddle).length = 0 := by omega
        rw [target, List.getElem?_append_right (by omega), present] at read
        have eq : capC = d := Option.some.inj read
        simp [← eq]
    obtain ⟨left, right, high⟩ := capExtent d capMember
    obtain ⟨capLeft, capRight⟩ := column_endpoints_are_min_max ord cap
    obtain ⟨g, gm, rfl⟩ := member p pm
    obtain ⟨hg, lg, rg, _⟩ := geom g gm
    have beforeLine : x (gapLeft whole g) < line := by
      have sides := mem_sideColumns.mp gm
      simpa [rightBlock] using sides
    have leftCap : xs (gapLeft capped cap) ≤ 1 := capLeft ▸ left
    have rightCap : line < xs (gapRight capped cap) := capRight ▸ right
    exact ⟨⟨lg ▸ beforeLine.trans rightCap, leftCap.trans_lt ((clearance g).trans_le rg)⟩,
      by rw [hg]; exact high g⟩

end ThreePorts

end MapFolding.DiagramSeparator


namespace MapFolding.DiagramSeparator

open GluingCandidate RayDiagram RayDiagram.Segment RayMatching RayFaceAccounting StackAssembly ComponentAssembly

set_option maxHeartbeats 950000 in
/-- A three-ray separator whose first crossing goes right has an exposed
left-side order from compatible orders on smaller checked drawings. -/
theorem exists_left_side_order_of_three_crossings {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line bound top : Nat}
    {pre firstMiddle secondMiddle post : List Run} {a b c : Run}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (drawn : drawWord x h = pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)))
    (separator : DiagramSeparator x line)
    (positive : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), 1 < r.left)
    (within : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.right ≤ bound)
    (levels : ∀ r ∈ pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post)), r.height ≤ top)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (cCross : c.left < line ∧ line < c.right)
    (heads : a.forward = true ∧ b.forward = false ∧ c.forward = true)
    (leftRuns : ∀ r ∈ pre ++ secondMiddle, r.right < line)
    (rightRuns : ∀ r ∈ firstMiddle ++ post, line < r.left)
    (smaller : ∀ u : List Junction, drawingSize u + 3 ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first false) := by
  let full := pre ++ a :: (firstMiddle ++ b :: (secondMiddle ++ c :: post))
  let initial := pre ++ [a.clipped 0 line]
  let midRight := a.clipped line bound :: (firstMiddle ++ [b.clipped line bound])
  let midLeft := b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])
  let final := c.clipped line bound :: post
  let capped := leftThreePortCap pre secondMiddle (a.clipped 0 line) (b.clipped 0 line) (c.clipped 0 line) line top
  have drawn : drawWord x h = full := drawn
  have valid : check full = true := drawn ▸ checked
  have cut : IsSeparator full line := drawn ▸ separator.isSeparator order injective
  have oldWord : word full = w := drawn ▸ word_drawWord_of_order order
  have capChecked : check capped = true :=
    check_leftThreePortCap_of_three_crossings valid cut positive levels aCross bCross cCross heads leftRuns rightRuns
  have capSmaller : drawingSize (word capped) + 3 ≤ drawingSize w := by
    obtain ⟨len, rays⟩ := leftThreePortCap_size_of_three_crossings valid cut aCross bCross cCross leftRuns
    change (word capped).length ≤ (word full).length at len
    change (word capped).countP Junction.switchWalls + 3 ≤ (word full).countP Junction.switchWalls at rays
    unfold drawingSize
    rw [← oldWord]
    omega
  obtain ⟨enter, center, leave, _, _, _, readOld, columnsOld⟩ :=
    read_of_three_crossing_markers valid cut within aCross bCross cCross heads
  have readOld : w = word initial ++ enter :: (word midRight ++ center :: (word midLeft ++ leave :: word final)) :=
    oldWord.symm.trans readOld
  have columnsOld : columnData (drawWord x h) =
      columnData initial ++ columnData midRight ++ columnData midLeft ++ columnData final := by
    rw [drawn]
    exact columnsOld
  obtain ⟨⟨initOrd, midOrd⟩, leftBound, rightBound⟩ :=
    three_crossing_fragment_bounds valid within aCross bCross cCross leftRuns rightRuns
  have coreOrd : (pre ++ a.clipped 0 line :: b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])).all
      Run.wellOrdered = true := by
    rw [show pre ++ a.clipped 0 line :: b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line]) =
        initial ++ midLeft by simp [initial, midLeft, List.append_assoc]]
    simp only [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨initOrd, midOrd⟩
  have coreRight (r : Run) (mem : r ∈ pre ++ a.clipped 0 line :: b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line])) :
      r.right ≤ line := by
    have leftClip (s : Run) (cross : s.left < line ∧ line < s.right) : (s.clipped 0 line).right ≤ line := by
      have keep : max 0 s.left < min line s.right := by simp [min_eq_left cross.2.le, cross.1]
      exact (s.clipped_bounds keep).2.1.trans_le (min_le_left _ _)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with prior | eq | eq | later | eq
    · exact (leftRuns r (List.mem_append_left _ prior)).le
    · exact eq.symm ▸ leftClip a aCross
    · exact eq.symm ▸ leftClip b bCross
    · exact (leftRuns r (List.mem_append_right _ later)).le
    · exact eq.symm ▸ leftClip c cCross
  have coreMarks (r : Run) (mem : r ∈ pre ++ a.clipped 0 line :: b.clipped 0 line :: (secondMiddle ++ [c.clipped 0 line]))
      (m : Mark) (marked : m ∈ r.marks) : m.1 < line :=
    (r.mark_inside (List.all_eq_true.mp coreOrd r mem) marked).2.trans_le (coreRight r mem)
  obtain ⟨enterCap, joinCap, leaveCap, endCap, _, _, _, _, readCap⟩ := word_leftThreePortCap_of_marks_before coreMarks
  have readCap : word capped = word initial ++ [enterCap, joinCap, leaveCap] ++ word midLeft ++ [endCap] := readCap
  obtain ⟨early, later, capA, capB, capC, earlyData, laterData, columnCap, extent⟩ :=
    columnData_leftThreePortCap_with_extent coreOrd coreRight
  have columnCap : columnData capped = early ++ [capA, capB] ++ later ++ [capC] := columnCap
  have firstLen := columnData_length_of_nonempty (runs := initial) (by simp [initial])
  have rightLen := columnData_length_of_nonempty (runs := midRight) (by simp [midRight])
  have leftLen := columnData_length_of_nonempty (runs := midLeft) (by simp [midLeft])
  have sides := left_side_of_three_crossing_data order columnsOld firstLen rightLen leftLen leftBound rightBound
  have suffixFits : (word initial).length + (word midRight).length + (word midLeft).length + 3 ≤ w.length := by
    rw [readOld]
    simp only [List.length_append, List.length_cons]
    omega
  have odd := odd_excursion_of_three_crossing_side order injective (fun {_ _} => stations) checked separator suffixFits sides
  have room (g : Gap w) : 1 < x (gapRight w g) := by
    let s := gapSegment order injective g
    have lower := (s.bounds checked).1
    have width := s.nonempty checked
    have mem : s.run ∈ full := drawn ▸ s.runMem
    exact ((positive s.run mem).trans_le lower).trans width
  have high (g : Gap w) : h (gapRun w g) ≤ top := by
    obtain ⟨r, rm, eq, _, _⟩ := drawWord_run_of_gap_of_order order.gaps injective g
    have mem : r ∈ full := drawn ▸ rm
    rw [← eq]
    exact levels r mem
  obtain ⟨xs, hs, ord, inj, capStations, capDrawn⟩ := exists_indexed_drawing_of_check capChecked
  obtain ⟨layout, nesting⟩ := smaller (word capped) capSmaller xs hs ord inj
    (fun {_ _} => capStations) (capDrawn.symm ▸ capChecked) first
  have lift {v : List Junction}
      (read : v = word initial ++ enterCap :: joinCap :: leaveCap :: (word midLeft ++ [endCap]))
      (xs' : WordPoint v → Nat) (hs' : RunIndex v → Nat)
      (ord' : WordDrawingOrder xs' hs') (draw : drawWord xs' hs' = capped)
      (layout' : TunnelWallOrder first v.get) (nesting' : RespectsTunnelNesting layout' xs' hs') :
      Nonempty (SideWallOrder x line h first false) := by
    subst v
    clear oldWord
    subst w
    have columnsNew : columnData (drawWord xs' hs') = early ++ [capA, capB] ++ later ++ [capC] :=
      (congrArg columnData draw).trans columnCap
    have extent' (d : Nat × Nat × Nat) (cap : d ∈ [capA, capB, capC]) :
        min d.2.1 d.2.2 ≤ 1 ∧ line < max d.2.1 d.2.2 ∧ ∀ g, h (gapRun _ g) < d.1 := by
      obtain ⟨lo, hi, greater⟩ := extent d cap
      exact ⟨lo, hi, fun g => (high g).trans_lt greater⟩
    exact exists_side_wall_order_from_three_port_data
      (before := word initial) (excursion := word midRight) (retained := word midLeft) (after := word final)
      (enter := enter) (center := center) (leave := leave) (enterCap := enterCap) (joinCap := joinCap)
      (leaveCap := leaveCap) (endCap := endCap)
      order ord' layout' nesting' odd sides columnsOld columnsNew firstLen rightLen leftLen earlyData laterData room extent'
  apply lift _ xs hs ord capDrawn layout nesting
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using readCap

end MapFolding.DiagramSeparator
