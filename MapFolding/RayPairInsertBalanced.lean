import MapFolding.RayPairInsertIsolated

/-! Inserting and deleting balanced ray pairs on exposed and unconstrained gaps. -/

namespace MapFolding.RayDiagram

open RayMatching

/-- Markers on a checked run are strictly ordered in its traversal direction. -/
theorem Run.marks_in_traversal_order {r : Run} (ordered : r.wellOrdered = true) :
    r.marks.Pairwise (fun a b => if r.forward then a.1 < b.1 else b.1 < a.1) := by
  have sorted := r.marks_increasing ordered
  cases heading : r.forward <;>
    simpa [Run.marksLeftToRight, heading, List.pairwise_reverse] using sorted

private theorem constant_or_opposite_marks (a : Mark) (tail : List Mark) :
    (∀ b ∈ tail, b.2 = a.2) ∨
      ∃ pre m n post, a :: tail = pre ++ m :: n :: post ∧ n.2 = m.2.reflectRows := by
  induction tail generalizing a with
  | nil => exact Or.inl (by simp)
  | cons b rest ih =>
    by_cases same : b.2 = a.2
    · rcases ih b with constant | ⟨pre, m, n, post, read, opposite⟩
      · exact Or.inl fun c hc => ((List.mem_cons.mp hc).elim (fun eq => congrArg Prod.snd eq)
          (constant c)).trans same
      · exact Or.inr ⟨a :: pre, m, n, post, congrArg (List.cons a) read, opposite⟩
    · exact Or.inr ⟨[], a, b, rest, rfl, by
        cases ha : a.2 <;> cases hb : b.2 <;> simp_all [Ray.reflectRows]⟩

private theorem balanced_marks_have_opposite_pair (a : Mark) (tail : List Mark)
    (balanced : balance ((a :: tail).map Prod.snd) = 0) :
    ∃ pre m n post, a :: tail = pre ++ m :: n :: post ∧ n.2 = m.2.reflectRows := by
  rcases constant_or_opposite_marks a tail with constant | pair
  · have count (xs : List Mark) (same : ∀ b ∈ xs, b.2 = a.2) :
        balance (xs.map Prod.snd) = (xs.length : Int) * a.2.turn := by
      induction xs with
      | nil => simp [balance]
      | cons b bs ih =>
        simp [balance, same b (by simp), ih (fun c hc => same c (by simp [hc])),
          add_mul, Int.add_comm]
    have total := count (a :: tail) (fun b mem => (List.mem_cons.mp mem).elim
      (fun eq => congrArg Prod.snd eq) (constant b))
    rw [balanced, List.length_cons] at total
    cases h : a.2 <;> simp [h, Ray.turn] at total <;> omega
  · exact pair

private theorem Run.travel_order {r : Run} (ordered : r.wellOrdered = true) :
    r.points.Pairwise (fun p q => if r.forward then p < q else q < p) := by
  have sorted := r.pointsLeftToRight_increasing ordered
  cases heading : r.forward <;> simpa [Run.pointsLeftToRight, heading, List.pairwise_reverse] using sorted

/-- In an exposed window, adding a balanced block of rays preserves the
diagram checks. The surrounding markers and all run endpoints stay fixed. -/
theorem check_insert_balanced_marks {before after : List Run} {r : Run}
    (checked : check (before ++ r :: after) = true)
    (pre post : List Mark) (read : r.marks = pre ++ post) (added : List Mark)
    (balanced : balance (added.map Prod.snd) = 0)
    (ordered : ({r with marks := pre ++ added ++ post} : Run).wellOrdered = true)
    {left right : Nat} (inside : ∀ m ∈ added, left ≤ m.1 ∧ m.1 ≤ right)
    (clear : ∀ s ∈ before ++ r :: after, ∀ p ∈ s.points, p < left ∨ right < p)
    (exposed : ∀ s ∈ before ++ r :: after, s.height < r.height → s.covers left = false) :
    check (before ++ {r with marks := pre ++ added ++ post} :: after) = true := by
  classical
  induction added using (measure List.length).wf.induction with
  | h added ih =>
    cases added with
    | nil =>
      simp only [List.append_nil]
      cases r
      cases read
      exact checked
    | cons first tail =>
      obtain ⟨front, a, b, back, spell, opposite⟩ := balanced_marks_have_opposite_pair first tail balanced
      rw [spell] at balanced ordered inside ⊢
      let kept := front ++ back
      let shorter := {r with marks := pre ++ kept ++ post}
      let full := {r with marks := pre ++ (front ++ a :: b :: back) ++ post}
      let lower := min a.1 b.1
      let upper := max a.1 b.1
      have shorterLength : kept.length < (first :: tail).length := by rw [spell]; simp [kept]
      have shorterBalance : balance (kept.map Prod.snd) = 0 := by
        have neutral : a.2.turn + b.2.turn = 0 := by cases h : a.2 <;> simp [opposite, h, Ray.reflectRows, Ray.turn]
        simp only [kept, List.map_append, List.map_cons, balance_append, balance] at balanced ⊢
        omega
      have keepSub : kept.Sublist (front ++ a :: b :: back) := by
        exact (List.Sublist.refl front).append (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl back)))
      have marksSub : shorter.marks.Sublist full.marks :=
        ((List.Sublist.refl pre).append keepSub).append (List.Sublist.refl post)
      have pointsSub : shorter.points.Sublist full.points :=
        ((marksSub.map Prod.fst).append (List.Sublist.refl [r.finish])).cons_cons r.start
      have shorterOrder : shorter.wellOrdered = true := by
        have sorted := (Run.travel_order ordered).sublist pointsSub
        unfold Run.wellOrdered
        rw [List.all_eq_true]
        intro p hp
        have bound := rel_of_adjacent sorted hp
        obtain ⟨u, v⟩ := p
        change (if r.forward then decide (u < v) else decide (v < u)) = true
        change (if r.forward then u < v else v < u) at bound
        cases heading : r.forward <;> simp_all
      have valid := ih kept shorterLength shorterBalance shorterOrder
        (fun m hm => inside m (keepSub.subset hm))
      let current := before ++ shorter :: after
      let leftMarks := pre ++ front
      let rightMarks := back ++ post
      let leftPoints := r.start :: leftMarks.map Prod.fst
      let rightPoints := rightMarks.map Prod.fst ++ [r.finish]
      have travels : (leftPoints ++ a.1 :: b.1 :: rightPoints).Pairwise
          (fun x y => if r.forward then x < y else y < x) := by
        have expanded : full.points = leftPoints ++ a.1 :: b.1 :: rightPoints := by
          simp [full, Run.points, leftPoints, rightPoints, leftMarks, rightMarks, List.append_assoc]
        rw [← expanded]
        exact Run.travel_order ordered
      obtain ⟨_, middle, leading⟩ := List.pairwise_append.mp travels
      have ab := (List.pairwise_cons.mp middle).1 b.1 (by simp)
      have apart : lower < upper := by cases h : r.forward <;> simp [h] at ab <;> simp [lower, upper] <;> omega
      let pair : IsolatedRayPair current :=
        ⟨shorter, List.mem_append_right _ List.mem_cons_self, leftMarks, rightMarks,
          by simp [shorter, kept, leftMarks, rightMarks, List.append_assoc], lower, upper, apart,
          if r.forward then a.2 else b.2⟩
      have pairMarks : pair.marks = [a, b] := by
        cases heading : r.forward
        · have lt : b.1 < a.1 := by simpa [heading] using ab
          have swap : b.2.reflectRows = a.2 := by rw [opposite, Ray.reflectRows_reflectRows]
          change decide (r.start < r.finish) = _ at heading
          simp [IsolatedRayPair.marks, pair, lower, upper, shorter, Run.forward, heading,
            Nat.min_eq_right lt.le, Nat.max_eq_left lt.le, swap]
        · have lt : a.1 < b.1 := by simpa [heading] using ab
          change decide (r.start < r.finish) = _ at heading
          simp [IsolatedRayPair.marks, pair, lower, upper, shorter, Run.forward, heading,
            Nat.min_eq_left lt.le, Nat.max_eq_right lt.le, ← opposite]
      have update : pair.update shorter = full := by
        change pair.update pair.run = full
        unfold IsolatedRayPair.update
        rw [ite_eq_left rfl, pairMarks]
        change {shorter with marks := leftMarks ++ [a, b] ++ rightMarks} = full
        simp [shorter, full, leftMarks, rightMarks, List.append_assoc]
      have fixed (s : Run) (hs : s ∈ before ++ after) : pair.update s = s := by
        apply pair.update_of_ne
        intro eq
        have height := congrArg Run.height eq
        change s.height = r.height at height
        have levels := heights_nodup_of_check checked
        rw [List.map_append, List.map_cons, List.nodup_append] at levels
        rcases List.mem_append.mp hs with early | late
        · exact levels.2.2 _ (List.mem_map_of_mem early) _ List.mem_cons_self height
        · exact (List.nodup_cons.mp levels.2.1).1 (height ▸ List.mem_map_of_mem late)
      have diagram : pair.diagram = before ++ full :: after := by
        simp only [IsolatedRayPair.diagram, current, List.map_append, List.map_cons, update]
        rw [List.map_congr_left (g := id) (fun s hs => fixed s (List.mem_append_left _ hs)),
          List.map_congr_left (g := id) (fun s hs => fixed s (List.mem_append_right _ hs))]
        simp
      have aInside := inside a (List.mem_append_right _ List.mem_cons_self)
      have bInside := inside b (List.mem_append_right _ (by simp))
      have lo : left ≤ lower := le_min aInside.1 bInside.1
      have hi : upper ≤ right := max_le aInside.2 bInside.2
      have clearShort (p : Nat) (hp : p ∈ shorter.points) : p < lower ∨ upper < p := by
        have points : shorter.points = leftPoints ++ rightPoints := by
          simp [shorter, kept, Run.points, leftPoints, rightPoints, leftMarks, rightMarks, List.append_assoc]
        rw [points] at hp
        rcases List.mem_append.mp hp with early | late
        · have pa := leading p early a.1 (by simp)
          have pb := leading p early b.1 (by simp)
          cases h : r.forward <;> simp [h] at pa pb <;> simp [lower, upper] <;> omega
        · have pa := (List.pairwise_cons.mp middle).1 p (by simp [late])
          have pb := (List.pairwise_cons.mp (List.pairwise_cons.mp middle).2).1 p late
          cases h : r.forward <;> simp [h] at pa pb <;> simp [lower, upper] <;> omega
      have oldMem (s : Run) (hs : s ∈ current) (ne : s ≠ shorter) : s ∈ before ++ r :: after := by
        simp only [current, List.mem_append, List.mem_cons, ne, false_or] at hs
        exact hs.elim (List.mem_append_left _) (fun mem => List.mem_append_right _ (List.mem_cons_of_mem _ mem))
      have clearPair (s : Run) (hs : s ∈ current) (p : Nat) (hp : p ∈ s.points) :
          p < pair.left ∨ pair.right < p := by
        by_cases eq : s = shorter
        · exact clearShort p (eq ▸ hp)
        · exact (clear s (oldMem s hs eq) p hp).imp (fun far => far.trans_le lo) (fun far => hi.trans_lt far)
      have exposedPair (s : Run) (hs : s ∈ current) (below : s.height < pair.run.height) :
          s.covers pair.left = false := by
        have old := oldMem s hs (fun eq => (lt_irrefl _) (eq ▸ below))
        have start := clear s old s.start (by simp [Run.points])
        have finish := clear s old s.finish (by simp [Run.points])
        have clearAtLeft := exposed s old below
        apply Bool.eq_false_iff.mpr
        intro covers
        have hit : s.left ≤ lower ∧ lower ≤ s.right := by simpa [pair, Run.covers] using covers
        have hitOld : s.covers left = true := by
          simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq]
          simp only [Run.left, Run.right, Nat.min_def, Nat.max_def] at hit ⊢
          have bound := apart.le.trans hi
          split_ifs at hit ⊢ <;> omega
        exact Bool.false_ne_true (clearAtLeft.symm.trans hitOld)
      exact diagram ▸ pair.check_insert valid (update.symm ▸ ordered) clearPair exposedPair

/-- A balanced ray block fits in a unit window between two successive
points of a run, provided no lower run crosses that window. -/
theorem exists_check_insert_balanced_rays_in_window {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (readMarks : r.marks = pre ++ post) (anchor : Nat)
    (starts : ∀ p ∈ r.start :: pre.map Prod.fst, if r.forward then p ≤ anchor else anchor < p)
    (finishes : ∀ p ∈ post.map Prod.fst ++ [r.finish], if r.forward then anchor < p else p ≤ anchor)
    (uncovered : ∀ s ∈ past ++ r :: future, s.height < r.height → s.left ≤ anchor → s.right ≤ anchor)
    (rays : List Ray) (balanced : balance rays = 0) :
    let left := word (past ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord pre
    let right := IsolatedRayPair.markWord post ++ IsolatedRayPair.nextTurn r future ++ word future
    word (past ++ r :: future) = left ++ right ∧
      ∃ runs, check runs = true ∧
        word runs = left ++ rays.map (fun j => if j = .north then .north else .south) ++ right := by
  intro left right
  have wordSplit : word (past ++ r :: future) = left ++ right := by
    rw [IsolatedRayPair.word_through_run, readMarks]
    simp [left, right, IsolatedRayPair.markWord, List.append_assoc]
  refine ⟨wordSplit, ?_⟩
  by_cases empty : rays = []
  · subst rays
    exact ⟨past ++ r :: future, checked, by simpa using wordSplit⟩
  let scale := rays.length + 1
  have wide : 1 < scale := Nat.succ_lt_succ (List.length_pos_iff.mpr empty)
  let place (p : Nat) := scale * p
  let reindex := Run.reindex place id
  let host := reindex r
  let before := past.map reindex
  let after := future.map reindex
  let shift (m : Mark) := (place m.1, m.2)
  let preMarks := pre.map shift
  let postMarks := post.map shift
  let base := place anchor
  let marks := List.ofFn fun (i : Fin rays.length) =>
    (base + (if r.forward then i.val + 1 else rays.length - i.val), rays.get i)
  let extended := {host with marks := preMarks ++ marks ++ postMarks}
  have positive : 0 < scale := by simp [scale]
  have mono : StrictMono place := fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt positive
  have geom : CoordinateOrder (past ++ r :: future) place id := ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩
  have scaled : before ++ host :: after = (past ++ r :: future).map reindex := by simp [before, host, after]
  have valid : check (before ++ host :: after) = true := scaled ▸ geom.check_reindex.trans checked
  have direction : host.forward = r.forward := by
    change decide (place r.start < place r.finish) = decide (r.start < r.finish)
    simp [mono.lt_iff_lt]
  have next : place (anchor + 1) = base + scale := Nat.mul_succ _ _
  have bound (m : Mark) (mem : m ∈ marks) : base + 1 ≤ m.1 ∧ m.1 ≤ base + rays.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    have index := i.isLt
    change base + 1 ≤ base + (if r.forward then i.val + 1 else rays.length - i.val) ∧ _
    cases r.forward
    · simp only [Bool.false_eq_true, ite_false]
      omega
    · simp only [ite_true]
      omega
  have labels : marks.map Prod.snd = rays := by
    simp [marks, List.map_ofFn, Function.comp_def]
  have markPoints (s : Run) : (reindex s).marks.map Prod.fst = (s.marks.map Prod.fst).map place := by
    change (s.marks.map fun m => (place m.1, m.2)).map Prod.fst = _
    rw [List.map_map, List.map_map]
    rfl
  have oldOrder := List.all_eq_true.mp (ordered_of_check valid) host (by simp)
  let travel (p q : Nat) : Prop := if r.forward then p < q else q < p
  let leading := host.start :: preMarks.map Prod.fst
  let trailing := postMarks.map Prod.fst ++ [host.finish]
  have prefixScaled : leading = (r.start :: pre.map Prod.fst).map place := by
    simp [leading, preMarks, shift, host, reindex, Run.reindex, List.map_map, Function.comp_def]
  have suffixScaled : trailing = (post.map Prod.fst ++ [r.finish]).map place := by
    simp [trailing, postMarks, shift, host, reindex, Run.reindex, List.map_map, Function.comp_def]
  have oldMarks : host.marks = preMarks ++ postMarks := by
    change r.marks.map shift = _
    rw [readMarks, List.map_append]
  have oldPoints : host.points = leading ++ trailing := by
    simp [leading, trailing, Run.points, oldMarks, List.append_assoc]
  have sorted : (leading ++ trailing).Pairwise travel := by
    rw [← oldPoints]
    simpa only [travel, direction] using Run.travel_order oldOrder
  obtain ⟨prefixOrder, suffixOrder, oldAcross⟩ := List.pairwise_append.mp sorted
  have prefixEdge (p : Nat) (mem : p ∈ leading) (m : Mark) (atMark : m ∈ marks) :
      travel p m.1 := by
    obtain ⟨old, kept, rfl⟩ := List.mem_map.mp (prefixScaled ▸ mem)
    have pos := starts old kept
    have bounds := bound m atMark
    cases dir : r.forward
    · have above := mono.monotone (Nat.succ_le_of_lt (by simpa [dir] using pos))
      rw [next] at above
      simp [travel, dir, scale] at above ⊢
      omega
    · have below := mono.monotone (show old ≤ anchor by simpa [dir] using pos)
      simpa [travel, dir] using (Nat.lt_succ_of_le below).trans_le bounds.1
  have suffixEdge (m : Mark) (atMark : m ∈ marks) (p : Nat) (mem : p ∈ trailing) :
      travel m.1 p := by
    obtain ⟨old, kept, rfl⟩ := List.mem_map.mp (suffixScaled ▸ mem)
    have pos := finishes old kept
    have bounds := bound m atMark
    cases dir : r.forward
    · have below := mono.monotone (show old ≤ anchor by simpa [dir] using pos)
      simpa [travel, dir] using (Nat.lt_succ_of_le below).trans_le bounds.1
    · have above := mono.monotone (Nat.succ_le_of_lt (by simpa [dir] using pos))
      rw [next] at above
      simp [travel, dir, scale] at above ⊢
      omega
  have markOrder : (marks.map Prod.fst).Pairwise travel := by
    rw [List.pairwise_iff_getElem, List.map_ofFn]
    intro i j ilt jlt ij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have ib : i < rays.length := by simpa [marks] using ilt
    have jb : j < rays.length := by simpa [marks] using jlt
    change travel (base + (if r.forward then i + 1 else rays.length - i))
      (base + (if r.forward then j + 1 else rays.length - j))
    cases heading : r.forward <;> simp [travel, heading] <;> omega
  have newPoints : extended.points = leading ++ marks.map Prod.fst ++ trailing := by
    simp [extended, leading, trailing, Run.points, List.map_append, List.append_assoc]
  have ordered : extended.wellOrdered = true := by
    have all : extended.points.Pairwise travel := by
      rw [newPoints, List.pairwise_append]
      refine ⟨List.pairwise_append.mpr ⟨prefixOrder, markOrder, ?_⟩, suffixOrder, ?_⟩
      · intro p hp q hq
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
        exact prefixEdge p hp m hm
      · intro p hp q hq
        rcases List.mem_append.mp hp with old | new
        · exact oldAcross p old q hq
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp new
          exact suffixEdge m hm q hq
    unfold Run.wellOrdered
    rw [List.all_eq_true]
    rintro ⟨p, q⟩ adjacent
    have lt := rel_of_adjacent all adjacent
    change (if host.forward then decide (p < q) else decide (q < p)) = true
    change (if r.forward then p < q else q < p) at lt
    rw [direction]
    cases heading : r.forward <;> simp_all
  have clear (s : Run) (mem : s ∈ before ++ host :: after) (p : Nat) (point : p ∈ s.points) :
      p < base + 1 ∨ base + rays.length < p := by
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp (scaled ▸ mem)
    have pointsMap : (reindex old).points = old.points.map place := by
      change place old.start :: ((reindex old).marks.map Prod.fst ++ [place old.finish]) = _
      simp only [markPoints, Run.points, List.map_cons, List.map_append, List.map_nil, List.cons_append]
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (pointsMap ▸ point)
    by_cases low : q ≤ anchor
    · exact Or.inl (Nat.lt_succ_of_le (mono.monotone low))
    · have above := mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge low))
      rw [next] at above
      exact Or.inr (by have : rays.length < scale := Nat.lt_succ_self _; omega)
  have coverFree (s : Run) (mem : s ∈ before ++ host :: after) (low : s.height < host.height) :
      s.covers (base + 1) = false := by
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp (scaled ▸ mem)
    have lower : old.height < r.height := low
    have leftScale : (reindex old).left = place old.left := by
      change min (place old.start) (place old.finish) = place (min old.start old.finish)
      exact (mono.monotone.map_min).symm
    have rightScale : (reindex old).right = place old.right := by
      change max (place old.start) (place old.finish) = place (max old.start old.finish)
      exact (mono.monotone.map_max).symm
    apply Bool.eq_false_iff.mpr
    intro hits
    simp only [Run.covers, leftScale, rightScale, Bool.and_eq_true, decide_eq_true_eq] at hits
    have oldLo : old.left ≤ anchor := by
      by_contra! greater
      have limit := mono.monotone (Nat.succ_le_of_lt greater)
      rw [next] at limit
      omega
    have oldHi : anchor + 1 ≤ old.right := by
      by_contra! smaller
      have limit := mono.monotone (Nat.le_of_lt_succ smaller)
      change place old.right ≤ base at limit
      omega
    exact (Nat.not_succ_le_self _) (oldHi.trans (uncovered old oldMem lower oldLo))
  have newChecked := check_insert_balanced_marks valid preMarks postMarks oldMarks
    marks (labels.symm ▸ balanced) ordered bound clear coverFree
  refine ⟨before ++ extended :: after, newChecked, ?_⟩
  have emptyHost : {extended with marks := []} = reindex {r with marks := []} := rfl
  have leftRead : word (before ++ [{extended with marks := []}]) = word (past ++ [{r with marks := []}]) := by
    rw [emptyHost, show before ++ [reindex {r with marks := []}] =
      (past ++ [{r with marks := []}]).map reindex by simp [before]]
    exact (show CoordinateOrder (past ++ [{r with marks := []}]) place id from
      ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩).word_reindex
  have rightRead : word after = word future :=
    (show CoordinateOrder future place id from ⟨fun _ _ => mono.lt_iff_lt, fun _ _ => Iff.rfl⟩).word_reindex
  have nextRead : IsolatedRayPair.nextTurn extended after = IsolatedRayPair.nextTurn r future := by
    cases future <;> rfl
  rw [IsolatedRayPair.word_through_run, leftRead, rightRead, nextRead]
  simp [left, right, extended, preMarks, postMarks, IsolatedRayPair.markWord, List.map_append, List.append_assoc,
    ← labels, List.map_map, Function.comp_def, shift]

/-- The ordered abscissas between the two halves of a run's marker list. -/
def Run.gapBetweenMarks (r : Run) (pre post : List Mark) : Nat × Nat :=
  let a := (r.start :: pre.map Prod.fst).getLast (by simp)
  let b := (post.map Prod.fst ++ [r.finish]).head (by simp)
  (min a b, max a b)

/-- Every unconstrained segment can be subdivided by a balanced ray block.
The split of the marker list specifies the gap and the insertion index. -/
theorem exists_check_insert_balanced_rays_in_unconstrained_gap {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (readMarks : r.marks = pre ++ post)
    (unconstrained : constrained (past ++ r :: future) r
      (r.gapBetweenMarks pre post).1 (r.gapBetweenMarks pre post).2 = false)
    (rays : List Ray) (balanced : balance rays = 0) :
    let left := word (past ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord pre
    let right := IsolatedRayPair.markWord post ++ IsolatedRayPair.nextTurn r future ++ word future
    word (past ++ r :: future) = left ++ right ∧
      ∃ runs, check runs = true ∧
        word runs = left ++ rays.map (fun j => if j = .north then .north else .south) ++ right := by
  classical
  let leading := r.start :: pre.map Prod.fst
  let trailing := post.map Prod.fst ++ [r.finish]
  let a := leading.getLast (by simp [leading])
  let b := trailing.head (by simp [trailing])
  change constrained (past ++ r :: future) r (min a b) (max a b) = false at unconstrained
  obtain ⟨anchor, lo, hi, uncovered⟩ :
      ∃ t, min a b ≤ t ∧ t < max a b ∧
        ∀ s ∈ past ++ r :: future, s.height < r.height → s.left ≤ t → s.right ≤ t := by
    by_contra! absent
    exact Bool.false_ne_true (unconstrained.symm.trans
      ((constrained_iff _ _ _ _).mpr fun t tl tr => absent t tl tr))
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r (List.mem_append_right _ List.mem_cons_self)
  have points : r.points = leading ++ trailing := by
    simp [Run.points, leading, trailing, readMarks, List.append_assoc]
  obtain ⟨leadOrder, trailOrder, across⟩ := List.pairwise_append.mp (points ▸ Run.travel_order ordered)
  have lastPoint : leading = leading.dropLast ++ [a] := (List.dropLast_append_getLast (by simp [leading])).symm
  have firstPoint : trailing = b :: trailing.tail := (List.cons_head_tail (by simp [trailing])).symm
  have ab := across a (by rw [lastPoint]; simp) b (by rw [firstPoint]; simp)
  have firstBound (p : Nat) (mem : p ∈ leading) : if r.forward then p ≤ a else a ≤ p := by
    rw [lastPoint] at mem leadOrder
    rcases List.mem_append.mp mem with before | final
    · have rel := (List.pairwise_append.mp leadOrder).2.2 _ before a (by simp)
      cases dir : r.forward <;> simp [dir] at rel ⊢ <;> exact rel.le
    · rw [List.mem_singleton.mp final]
      split <;> exact le_rfl
  have lastBound (p : Nat) (mem : p ∈ trailing) : if r.forward then b ≤ p else p ≤ b := by
    rw [firstPoint] at mem trailOrder
    rcases List.mem_cons.mp mem with initial | after
    · rw [initial]
      split <;> exact le_rfl
    · have rel := (List.pairwise_cons.mp trailOrder).1 _ after
      cases dir : r.forward <;> simp [dir] at rel ⊢ <;> exact rel.le
  refine exists_check_insert_balanced_rays_in_window checked pre post readMarks anchor ?_ ?_ uncovered rays balanced
  · intro p mem
    have bound := firstBound p mem
    cases dir : r.forward
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at ab bound ⊢
      exact (by simpa only [max_eq_left ab.le] using hi : anchor < a).trans_le bound
    · simp only [dir, ↓reduceIte] at ab bound ⊢
      exact bound.trans (by simpa only [min_eq_left ab.le] using lo)
  · intro p mem
    have bound := lastBound p mem
    cases dir : r.forward
    · simp only [dir, Bool.false_eq_true, ↓reduceIte] at ab bound ⊢
      exact bound.trans (by simpa only [min_eq_right ab.le] using lo)
    · simp only [dir, ↓reduceIte] at ab bound ⊢
      exact (by simpa only [max_eq_right ab.le] using hi : anchor < b).trans_le bound

/-- If no lower run reaches the terminal endpoint, its last gap is
unconstrained. This can hold with higher runs over the endpoint. -/
theorem final_gap_unconstrained_of_exposed_finish {past : List Run} {last : Run}
    (checked : check (past ++ [last]) = true)
    (exposed : ∀ s ∈ past, s.height < last.height → s.covers last.finish = false) :
    constrained (past ++ [last]) last
      (last.gapBetweenMarks last.marks []).1 (last.gapBetweenMarks last.marks []).2 = false := by
  let points := last.start :: last.marks.map Prod.fst
  let penultimate := points.getLast (by simp [points])
  have ordered := List.all_eq_true.mp (ordered_of_check checked) last (by simp)
  have travel := Run.travel_order ordered
  change (points ++ [last.finish]).Pairwise _ at travel
  have lt := (List.pairwise_append.mp travel).2.2 penultimate (List.getLast_mem _) last.finish (by simp)
  change constrained (past ++ [last]) last (min penultimate last.finish) (max penultimate last.finish) = false
  apply IsolatedRayPair.not_constrained_of_exposed_end (p := last.finish)
  · cases dir : last.forward
    · have ahead : last.finish < penultimate := by simpa [dir] using lt
      simpa only [min_eq_right ahead.le, max_eq_left ahead.le] using ahead
    · have ahead : penultimate < last.finish := by simpa [dir] using lt
      simpa only [min_eq_left ahead.le, max_eq_right ahead.le] using ahead
  · rcases le_total penultimate last.finish with left | right
    · exact Or.inr (max_eq_right left).symm
    · exact Or.inl (min_eq_right right).symm
  · intro s mem low
    rcases List.mem_append.mp mem with earlier | eq
    · exact exposed s earlier low
    · exact (lt_irrefl _ (List.mem_singleton.mp eq ▸ low)).elim

/-- At the final gap it suffices that no lower run reaches the endpoint. -/
theorem exists_check_append_balanced_rays {past : List Run} {last : Run}
    (checked : check (past ++ [last]) = true)
    (exposed : ∀ s ∈ past, s.height < last.height → s.covers last.finish = false)
    (rays : List Ray) (balanced : balance rays = 0) :
    ∃ runs, check runs = true ∧
      word runs = word (past ++ [last]) ++ rays.map (fun j => if j = .north then .north else .south) := by
  obtain ⟨read, runs, valid, insertion⟩ := exists_check_insert_balanced_rays_in_unconstrained_gap
    (future := []) checked last.marks [] (by simp)
    (final_gap_unconstrained_of_exposed_finish checked exposed) rays balanced
  simp only [IsolatedRayPair.nextTurn, IsolatedRayPair.markWord, List.map_nil,
    show word [] = [] from rfl, List.append_nil] at read insertion
  exact ⟨runs, valid, read.symm ▸ insertion⟩

/-- Remove two consecutive opposite markers from a checked diagram if
the closed interval between them contains no point of another run. -/
theorem check_delete_isolated_pair {runs before after : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = before ++ r :: after)
    {marksBefore marksAfter : List Mark} {a b : Mark}
    (read : r.marks = marksBefore ++ a :: b :: marksAfter) (opposite : b.2 = a.2.reflectRows)
    (clearOthers : ∀ s ∈ before ++ after, ∀ p ∈ s.points,
      p < min a.1 b.1 ∨ max a.1 b.1 < p) :
    check (before ++ {r with marks := marksBefore ++ marksAfter} :: after) = true := by
  let shorter := {r with marks := marksBefore ++ marksAfter}
  let remaining := before ++ shorter :: after
  have rmem : r ∈ runs := atRun ▸ List.mem_append_right before List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rmem
  have sorted := r.pointsLeftToRight_increasing ordered
  have travel : r.points.Pairwise (fun x y => if r.forward then x < y else y < x) := by
    cases heading : r.forward <;>
      simpa [Run.pointsLeftToRight, heading, List.pairwise_reverse] using sorted
  let lhs := r.start :: marksBefore.map Prod.fst
  let rhs := marksAfter.map Prod.fst ++ [r.finish]
  have points : r.points = lhs ++ a.1 :: b.1 :: rhs := by
    simp [Run.points, read, lhs, rhs, List.map_append]
  obtain ⟨_, tail, cross⟩ := List.pairwise_append.mp (points ▸ travel)
  have ⟨_, betweenB⟩ := List.pairwise_cons.mp tail
  have ab := (List.pairwise_cons.mp tail).1 b.1 (by simp)
  have apart : min a.1 b.1 < max a.1 b.1 := by
    cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at ab <;> omega
  let pair : IsolatedRayPair remaining :=
    { run := shorter
      member := List.mem_append_right before List.mem_cons_self
      prefixMarks := marksBefore
      suffixMarks := marksAfter
      oldMarks := rfl
      left := min a.1 b.1
      right := max a.1 b.1
      apart := apart
      label := if r.forward then a.2 else b.2 }
  have clearShort : ∀ p ∈ shorter.points, p < pair.left ∨ pair.right < p := by
    have reduced : shorter.points = lhs ++ rhs := by
      simp [shorter, Run.points, lhs, rhs, List.map_append, List.append_assoc]
    intro p hp
    rw [reduced] at hp
    change p < min a.1 b.1 ∨ max a.1 b.1 < p
    rcases List.mem_append.mp hp with left | right
    · have pa := cross p left a.1 List.mem_cons_self
      have pb := cross p left b.1 (by simp)
      cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at pa pb <;> omega
    · have pa := (List.pairwise_cons.mp tail).1 p (List.mem_cons_of_mem _ right)
      have pb := (List.pairwise_cons.mp betweenB).1 p right
      cases heading : r.forward <;> simp only [heading, Bool.false_eq_true, ↓reduceIte] at pa pb <;> omega
  have clear : ∀ s ∈ remaining, ∀ p ∈ s.points, p < pair.left ∨ pair.right < p := by
    intro s smem
    rcases List.mem_append.mp smem with left | rest
    · exact clearOthers s (List.mem_append_left _ left)
    · rcases List.mem_cons.mp rest with rfl | right
      · exact clearShort
      · exact clearOthers s (List.mem_append_right _ right)
  have newMarks : pair.marks = [a, b] := by
    cases heading : r.forward
    · have lt : b.1 < a.1 := by simpa [heading] using ab
      have opposite' : b.2.reflectRows = a.2 := by rw [opposite, Ray.reflectRows_reflectRows]
      simp only [IsolatedRayPair.marks, pair, shorter, show shorter.forward = r.forward from rfl,
        heading, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right lt.le, Nat.max_eq_left lt.le, opposite']
    · have lt : a.1 < b.1 := by simpa [heading] using ab
      simp only [IsolatedRayPair.marks, pair, shorter, show shorter.forward = r.forward from rfl,
        heading, ↓reduceIte, Nat.min_eq_left lt.le, Nat.max_eq_right lt.le, ← opposite]
  have updated : pair.update shorter = r := by
    simp only [IsolatedRayPair.update, show pair.run = shorter from rfl, ite_true, newMarks]
    cases r
    simp only [shorter, pair, List.append_assoc, List.cons_append, List.nil_append] at read ⊢
    rw [← read]
  have heights := heights_nodup_of_check checked
  rw [atRun, List.map_append, List.map_cons, List.nodup_append] at heights
  have beforeNe (s : Run) (mem : s ∈ before) : s ≠ shorter := by
    intro eq
    have hs := List.mem_map_of_mem (f := Run.height) mem
    have same := congrArg Run.height eq
    change s.height = r.height at same
    exact heights.2.2 _ hs _ List.mem_cons_self same
  have afterNe (s : Run) (mem : s ∈ after) : s ≠ shorter := by
    intro eq
    have hs := List.mem_map_of_mem (f := Run.height) mem
    exact (List.nodup_cons.mp heights.2.1).1 ((congrArg Run.height eq) ▸ hs)
  have unchanged (rs : List Run) (noMatch : ∀ s ∈ rs, s ≠ shorter) : rs.map pair.update = rs := by
    calc
      rs.map pair.update = rs.map id := List.map_congr_left fun s hs => pair.update_of_ne (noMatch s hs)
      _ = rs := List.map_id rs
  have reads : pair.diagram = runs := by
    simp only [IsolatedRayPair.diagram, remaining, List.map_append, List.map_cons,
      unchanged before beforeNe, unchanged after afterNe, updated, atRun]
  exact pair.check_delete (reads.symm ▸ checked) clear

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. The new diagram preserves heights and triples both endpoints of each run. -/
theorem exists_checked_insert_at_exposed_position_with_bounds {runs beforeRuns afterRuns : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = beforeRuns ++ r :: afterRuns)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (beforeRuns ++ [{r with marks := []}]) ++
        IsolatedRayPair.markWord (prefixMarks ++ [(0, label), (0, label.reflectRows)] ++ suffixMarks) ++
        IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns ∧
      result.map (fun s => (s.start,s.finish,s.height)) =
        runs.map (fun s => (3 * s.start,3 * s.finish,s.height)) := by
  have member : r ∈ runs := atRun ▸ List.mem_append_right beforeRuns List.mem_cons_self
  let scale := Run.reindex (fun p => 3 * p) id
  let shift (m : Mark) : Mark := (3 * m.1, m.2)
  have reindex (rs : List Run) : CoordinateOrder rs (fun p => 3 * p) id :=
    ⟨fun {_ _} _ _ => by omega, fun {_ _} _ _ => Iff.rfl⟩
  let pair : IsolatedRayPair (runs.map scale) := {
    run := scale r
    member := List.mem_map_of_mem member
    prefixMarks := prefixMarks.map shift
    suffixMarks := suffixMarks.map shift
    oldMarks := by
      change r.marks.map shift = _
      rw [read, List.map_append]
    left := 3 * atX + 1
    right := 3 * atX + 2
    apart := by omega
    label := if r.forward then label else label.reflectRows
  }
  have heads : (scale r).forward = r.forward := by
    change decide (3 * r.start < 3 * r.finish) = decide (r.start < r.finish)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have mapMarks (ms : List Mark) : (ms.map shift).map Prod.fst = (ms.map Prod.fst).map (3 * ·) := by
    simp only [List.map_map]
    rfl
  have newBefore : ∀ p ∈ pair.run.start :: pair.prefixMarks.map Prod.fst,
      if pair.run.forward then p < pair.left else pair.right < p := by
    change ∀ p ∈ 3 * r.start :: (prefixMarks.map shift).map Prod.fst,
      if (scale r).forward then p < 3 * atX + 1 else 3 * atX + 2 < p
    rw [heads, mapMarks, ← List.map_cons]
    intro p mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    have bound := before q hq
    cases heading : r.forward <;> simp [heading] at bound ⊢ <;> omega
  have newAfter : ∀ p ∈ pair.suffixMarks.map Prod.fst ++ [pair.run.finish],
      if pair.run.forward then pair.right < p else p < pair.left := by
    change ∀ p ∈ (suffixMarks.map shift).map Prod.fst ++ [3 * r.finish],
      if (scale r).forward then 3 * atX + 2 < p else p < 3 * atX + 1
    rw [heads, mapMarks, ← List.map_singleton, ← List.map_append]
    intro p mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    have bound := after q hq
    cases heading : r.forward <;> simp [heading] at bound ⊢ <;> omega
  have clear : ∀ s ∈ runs.map scale, ∀ p ∈ s.points, p < pair.left ∨ pair.right < p := by
    intro s hs p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    have points : (scale q).points = q.points.map (3 * ·) := by
      change 3 * q.start :: ((q.marks.map shift).map Prod.fst ++ [3 * q.finish]) = _
      simp [Run.points, mapMarks, List.map_append]
    rw [points] at hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    change 3 * u < 3 * atX + 1 ∨ 3 * atX + 2 < 3 * u
    omega
  have newExposed : ∀ s ∈ runs.map scale, s.height < pair.run.height → s.covers pair.left = false := by
    intro s hs low
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    apply Bool.eq_false_iff.mpr
    intro cover
    have within : min (3 * q.start) (3 * q.finish) ≤ 3 * atX + 1 ∧
        3 * atX + 1 ≤ max (3 * q.start) (3 * q.finish) := by
      simpa [Run.covers, Run.left, Run.right, scale, Run.reindex, pair] using cover
    have span : q.left ≤ atX ∧ atX ≤ q.right := by
      simp only [Nat.min_def, Nat.max_def, Run.left, Run.right] at within ⊢
      split_ifs at within ⊢ <;> omega
    have oldCover : q.covers atX = true := by simp [Run.covers, span.1, span.2]
    exact Bool.false_ne_true ((exposed q hq low).symm.trans oldCover)
  have oldValid : check (runs.map scale) = true := (reindex runs).check_reindex.trans checked
  have scaledAt : runs.map scale = beforeRuns.map scale ++ pair.run :: afterRuns.map scale := by
    simp [atRun, pair]
  have inserted := (pair.word_insert_at oldValid scaledAt).2
  have emptyScaled : ({pair.run with marks := []} : Run) = scale {r with marks := []} := rfl
  have markLabels (ms : List Mark) : IsolatedRayPair.markWord (ms.map shift) = IsolatedRayPair.markWord ms := by
    simp only [IsolatedRayPair.markWord, List.map_map]
    rfl
  have nextScaled : IsolatedRayPair.nextTurn pair.run (afterRuns.map scale) =
      IsolatedRayPair.nextTurn r afterRuns := by
    cases afterRuns <;> rfl
  have pairLabels : IsolatedRayPair.markWord pair.marks =
      IsolatedRayPair.markWord [(0, label), (0, label.reflectRows)] := by
    have heading : pair.run.forward = r.forward := heads
    cases forward : r.forward <;> cases label <;>
      simp [IsolatedRayPair.marks, IsolatedRayPair.markWord, heading, forward, pair, Ray.reflectRows]
  refine ⟨pair.diagram, pair.check_insert_between oldValid newBefore newAfter clear newExposed, ?_, ?_⟩
  · rw [inserted, emptyScaled, ← List.map_singleton, ← List.map_append,
      (reindex _).word_reindex, nextScaled, (reindex afterRuns).word_reindex, pairLabels]
    change _ ++ IsolatedRayPair.markWord (prefixMarks.map shift) ++ _ ++
      (IsolatedRayPair.markWord (suffixMarks.map shift) ++ _ ++ _) = _
    rw [markLabels, markLabels]
    simp only [IsolatedRayPair.markWord, List.map_append, List.append_assoc]
  · unfold IsolatedRayPair.diagram
    simp only [List.map_map,Function.comp_def]
    rfl

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. The label is the first in traversal order. -/
theorem exists_checked_insert_at_exposed_position {runs beforeRuns afterRuns : List Run} {r : Run}
    (checked : check runs = true) (atRun : runs = beforeRuns ++ r :: afterRuns)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧
      word result = word (beforeRuns ++ [{r with marks := []}]) ++
        IsolatedRayPair.markWord (prefixMarks ++ [(0, label), (0, label.reflectRows)] ++ suffixMarks) ++
        IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns := by
  obtain ⟨result,valid,reads,_⟩ := exists_checked_insert_at_exposed_position_with_bounds
    checked atRun prefixMarks suffixMarks read atX label before after exposed
  exact ⟨result,valid,reads⟩

/-- Space the abscissas and insert an NS or SN pair immediately to the
right of an exposed position. The two bounds specify the location in
the selected run's marker list. -/
theorem exists_checked_insert_of_exposed_position {runs : List Run} {r : Run}
    (checked : check runs = true) (member : r ∈ runs)
    (prefixMarks suffixMarks : List Mark) (read : r.marks = prefixMarks ++ suffixMarks)
    (atX : Nat) (label : Ray)
    (before : ∀ p ∈ r.start :: prefixMarks.map Prod.fst,
      if r.forward then p ≤ atX else atX < p)
    (after : ∀ p ∈ suffixMarks.map Prod.fst ++ [r.finish],
      if r.forward then atX < p else p ≤ atX)
    (exposed : ∀ s ∈ runs, s.height < r.height → s.covers atX = false) :
    ∃ result : List Run, check result = true ∧ ∃ lead tail,
      word runs = lead ++ tail ∧
      (word result = lead ++ [.north, .south] ++ tail ∨
        word result = lead ++ [.south, .north] ++ tail) := by
  obtain ⟨beforeRuns, afterRuns, atRun⟩ := List.append_of_mem member
  obtain ⟨result, valid, reads⟩ := exists_checked_insert_at_exposed_position checked atRun
    prefixMarks suffixMarks read atX (if r.forward then label else label.reflectRows) before after exposed
  let lead := word (beforeRuns ++ [{r with marks := []}]) ++ IsolatedRayPair.markWord prefixMarks
  let tail := IsolatedRayPair.markWord suffixMarks ++ IsolatedRayPair.nextTurn r afterRuns ++ word afterRuns
  refine ⟨result, valid, lead, tail, ?_, ?_⟩
  · rw [atRun, IsolatedRayPair.word_through_run, read]
    simp [lead, tail, IsolatedRayPair.markWord, List.map_append, List.append_assoc]
  · rw [reads]
    cases r.forward <;> cases label <;>
      simp [lead, tail, IsolatedRayPair.markWord, Ray.reflectRows, List.map_append, List.append_assoc]

end MapFolding.RayDiagram
