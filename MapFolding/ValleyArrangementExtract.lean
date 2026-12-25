import MapFolding.ValleyArrangementBuild

/-! Extract arranged two-turn and three-turn valley runs from checked
diagrams and prove solver equivalence for two-turn valleys. -/

namespace MapFolding.GluingCandidate

open List

open RayDiagram RayMatching in
private theorem fullRun_arrangable {runs : List Run} {a b : Run}
    (checked : check runs = true) (face : Facing runs a b a.left a.right)
    (nonempty : a.marksLeftToRight ≠ []) :
    let top := a.marksLeftToRight
    let bottom := b.marksLeftToRight
    Arrangable (leading top bottom) (trailing top bottom) (top.map Prod.snd) (bottom.map Prod.snd) ∧
    (a.left = b.left → leading top bottom = 0) ∧
    (a.right = b.right → trailing top bottom = 0) := by
  let top := a.marksLeftToRight
  let bottom := b.marksLeftToRight
  change Arrangable (leading top bottom) (trailing top bottom) (top.map Prod.snd) (bottom.map Prod.snd) ∧
    (a.left = b.left → leading top bottom = 0) ∧ (a.right = b.right → trailing top bottom = 0)
  have aOrdered := List.all_eq_true.mp (ordered_of_check checked) a face.top_mem
  have bOrdered := List.all_eq_true.mp (ordered_of_check checked) b face.bottom_mem
  have inside (r : Run) (ordered : r.wellOrdered = true) {m : Mark} (mem : m ∈ r.marksLeftToRight) :
      r.left < m.1 ∧ m.1 < r.right := by
    apply r.mark_inside ordered
    cases head : r.forward <;> simpa [Run.marksLeftToRight, head] using mem
  have boundsA := @inside a aOrdered
  have boundsB := @inside b bOrdered
  let window (m : Mark) := b.left < m.1 && m.1 < b.right
  have allA : top.filter window = top := by
    apply List.filter_eq_self.mpr
    intro m mem
    have lower := face.bottom_left.trans_lt (boundsA mem).1
    have upper := (boundsA mem).2.trans_le face.bottom_right
    simp [window, lower, upper]
  have allB : bottom.filter window = bottom := by
    apply List.filter_eq_self.mpr
    intro m mem
    simp [window, (boundsB mem).1, (boundsB mem).2]
  have matching : top.Sublist bottom := by
    have sub := strip_sublist checked face.top_mem face.bottom_mem face.below b.left b.right
      (fun _ lo hi => by simp [Run.covers, lo.le, hi.le])
    change (top.filter window).Sublist (bottom.filter window) at sub
    rwa [allA, allB] at sub
  have balanced {lo hi : Nat} (seg : (lo,hi) ∈ a.segments) (loB : a.left ≤ lo) (hiB : hi ≤ a.right) :
      gapBalance lo hi bottom = 0 := by
    have cover : constrained runs a lo hi = true := (constrained_iff _ _ _ _).mpr
      (fun x lower upper => ⟨b, face.bottom_mem, face.below, face.bottom_left.trans (loB.trans lower),
        upper.trans_le (hiB.trans face.bottom_right)⟩)
    have net := balance_of_check checked face.top_mem seg cover
    rw [face.visibleBalance_eq checked loB hiB] at net
    cases head : b.forward <;>
      simpa [bottom, Run.marksLeftToRight, head, gapBalance, balanceWhere,
        List.filter_reverse, List.map_reverse, balance_reverse] using net
  have segments : a.segments = a.pointsLeftToRight.zip a.pointsLeftToRight.tail := rfl
  have internal {p q : Mark} (pair : (p,q) ∈ top.zip top.tail) :
      (p.1,q.1) ∈ a.segments := by
    obtain ⟨before, after, xs⟩ := (adjacent_iff top p q).mp pair
    rw [segments]
    apply (adjacent_iff _ _ _).mpr
    refine ⟨a.left :: before.map Prod.fst, after.map Prod.fst ++ [a.right], ?_⟩
    rw [Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl, xs]
    simp [List.append_assoc]
  refine ⟨positioned_arrangable (a.marks_increasing aOrdered) (b.marks_increasing bOrdered) matching
    (fun (p,q) mem => balanced (internal mem) (boundsA (List.of_mem_zip mem).1).1.le
      (boundsA (List.mem_of_mem_tail (List.of_mem_zip mem).2)).2.le), ?_, ?_⟩
  · intro shared
    cases casesTop : top with
    | nil => exact (nonempty casesTop).elim
    | cons p rest =>
      have endpoint : (a.left,p.1) ∈ a.segments := by
        rw [segments, Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl, casesTop]
        simp
      have hasP : p ∈ top := casesTop.symm ▸ List.mem_cons_self
      have value := balanced endpoint le_rfl (boundsA hasP).2.le
      have same : bottom.filter (fun m => a.left < m.1 && m.1 < p.1) =
          bottom.filter (fun m => m.1 < p.1) := by
        apply List.filter_congr
        intro m mem
        simp [shared, (boundsB mem).1]
      simpa only [leading, gapBalance, balanceWhere, same] using value
  · intro shared
    let p := top.getLast nonempty
    have found : top.getLast? = some p := List.getLast?_eq_some_getLast nonempty
    have hasP : p ∈ top := List.getLast_mem _
    have endpoint : (p.1,a.right) ∈ a.segments := by
      have notEmpty : top.map Prod.fst ≠ [] := by simpa using nonempty
      have endPoint : (p.1,a.right) ∈ (top.map Prod.fst ++ [a.right]).zip (top.map Prod.fst ++ [a.right]).tail := by
        rw [zip_adjacent_snoc _ _ notEmpty]
        simp [p]
      rw [segments, Run.pointsLeftToRight_eq, ← show top = a.marksLeftToRight from rfl]
      obtain ⟨u, us, read⟩ := List.exists_cons_of_ne_nil notEmpty
      rw [read] at endPoint ⊢
      exact List.mem_cons_of_mem _ endPoint

    have value := balanced endpoint (boundsA hasP).1.le le_rfl
    have same : bottom.filter (fun m => p.1 < m.1 && m.1 < a.right) =
        bottom.filter (fun m => p.1 < m.1) := by
      apply List.filter_congr
      intro m mem
      simp [shared, (boundsB mem).2]
    simpa only [trailing, found, gapBalance, balanceWhere, same] using value

open RayDiagram RayMatching in
private theorem three_runs_arranged {a b c : Run}
    (checked : check [a,b,c] = true)
    (east : b.height < a.height) (west : b.height < c.height)
    (left : a.marks ≠ []) :
    (∃ v, Arrangable 0 v (a.marks.map Prod.snd).reverse (b.marks.map Prod.snd)) ∨
      (c.height < a.height ∧ a.covers c.finish = true ∧
        (c.marks ≠ [] → ∃ v, Arrangable 0 v (c.marks.map Prod.snd) (b.marks.map Prod.snd).reverse)) := by
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have aDir : a.forward = true := by
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have ab := joins_of_check checked (show (a,b) ∈ [a,b,c].zip [a,b,c].tail from List.mem_cons_self)
  have bc := joins_of_check checked (show (b,c) ∈ [a,b,c].zip [a,b,c].tail from
    List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [joins, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at ab bc
  have bDir : b.forward = false := Bool.eq_false_iff.mpr (aDir ▸ ab.1.2).symm
  have cDir : c.forward = true := by
    cases d : c.forward
    · exact (bc.1.2 (bDir.trans d.symm)).elim
    · rfl
  have ha : a.start < a.finish := of_decide_eq_true aDir
  have hb : b.finish ≤ b.start := Nat.le_of_not_gt (of_decide_eq_false bDir)
  have hc : c.start < c.finish := of_decide_eq_true cDir
  have aLeft : a.left = a.start := Nat.min_eq_left ha.le
  have aRight : a.right = a.finish := Nat.max_eq_right ha.le
  have bLeft : b.left = b.finish := Nat.min_eq_right hb
  have bRight : b.right = b.start := Nat.max_eq_left hb
  have cLeft : c.left = c.start := Nat.min_eq_left hc.le
  have cRight : c.right = c.finish := Nat.max_eq_right hc.le
  have sharedRight : a.right = b.right := aRight.trans (ab.1.1.trans bRight.symm)
  have sharedLeft : c.left = b.left := cLeft.trans (bc.1.1.symm.trans bLeft.symm)
  have heights := heights_nodup_of_check checked
  have distinct : a.height ≠ c.height := by
    have clear := (List.nodup_cons.mp heights).1
    exact fun eq => clear (by simp [eq])
  have leftFit (startsInside : b.left ≤ a.left)
      (noIntervening : b.height < c.height → c.height < a.height →
        ∀ x, a.left < x → x < a.right → c.covers x = false) :
      ∃ v, Arrangable 0 v (a.marks.map Prod.snd).reverse (b.marks.map Prod.snd) := by
    have face : Facing [a,b,c] a b a.left a.right :=
      ⟨by simp, by simp, east, le_rfl, le_rfl, startsInside, sharedRight.le, by
        intro u mem lo hi x start finish
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · omega
        · omega
        · exact noIntervening lo hi x start finish⟩
    obtain ⟨arranged, _, trailingZero⟩ := fullRun_arrangable checked face
      (by simpa [Run.marksLeftToRight, aDir] using left)
    have zero := trailingZero sharedRight
    have flipped := arranged.reverse
    rw [zero] at flipped
    exact ⟨_, by simpa [Run.marksLeftToRight, aDir, bDir, List.map_reverse] using flipped⟩
  rcases lt_or_gt_of_ne distinct with aLow | cLow
  · have noCover : a.covers b.finish = false := by
      simpa [Nat.min_eq_left west.le, Nat.max_eq_right west.le, east, aLow] using bc.2 a (by simp)
    have staysInside : b.left ≤ a.left := by
      rw [bLeft, aLeft]
      by_contra! h
      have endAfter : b.finish ≤ a.finish := hb.trans ab.1.1.ge
      have cover : a.covers b.finish = true := by simp [Run.covers, aLeft, aRight, h.le, endAfter]
      exact (Bool.false_ne_true (noCover.symm.trans cover)).elim
    exact Or.inl (leftFit staysInside (fun _ hi _ _ _ => (aLow.not_gt hi).elim))
  · have noCover : c.covers a.finish = false := by
      simpa [Nat.min_eq_right east.le, Nat.max_eq_left east.le, west, cLow] using ab.2 c (by simp)
    have staysInside : c.right ≤ b.right := by
      rw [cRight, bRight]
      by_contra! h
      have startBefore : c.start ≤ a.finish := bc.1.1.symm.le.trans (hb.trans ab.1.1.ge)
      have endCovered : a.finish ≤ c.finish := ab.1.1.trans_le h.le
      have cover : c.covers a.finish = true := by simp [Run.covers, cLeft, cRight, startBefore, endCovered]
      exact (Bool.false_ne_true (noCover.symm.trans cover)).elim
    by_cases covered : a.covers c.finish = true
    swap
    · have leftOf : c.right < a.left := by
        have ending : c.finish ≤ a.right := cRight.symm.trans_le (staysInside.trans_eq sharedRight.symm)
        by_contra! start
        exact covered (by simp [Run.covers, cRight ▸ start, ending])
      have cWidth : c.left < c.right := by simpa only [cLeft, cRight] using hc
      have startsInside : b.left ≤ a.left := sharedLeft.symm.le.trans (cWidth.le.trans leftOf.le)
      exact Or.inl (leftFit startsInside (fun _ _ x start _ => by
        have outside : ¬ x ≤ c.right := (leftOf.trans start).not_ge
        simp [Run.covers, outside]))
    refine Or.inr ⟨cLow, covered, fun right => ?_⟩
    have face : Facing [a,b,c] c b c.left c.right := by
      refine ⟨by simp, by simp, west, le_rfl, le_rfl, sharedLeft.ge, staysInside, ?_⟩
      intro u mem lo hi x _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> omega
    obtain ⟨arranged, leadingZero, _⟩ := fullRun_arrangable checked face
      (by simpa [Run.marksLeftToRight, cDir] using right)
    have zero := leadingZero sharedLeft
    rw [zero] at arranged
    exact ⟨_, by simpa [Run.marksLeftToRight, cDir, bDir, List.map_reverse] using arranged⟩


namespace ValleyArrangementInternal

open RayDiagram RayMatching in
theorem valleyLabels_isRay {rays : List Ray} {j : Junction} (mem : j ∈ valleyLabels rays) :
    j.switchWalls = true := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
  cases r <;> rfl

open RayMatching in
theorem valleyLabels_injective : Function.Injective valleyLabels := by
  intro xs ys same
  apply (List.map_inj_right _).mp same
  intro a b
  cases a <;> cases b <;> simp

theorem ray_prefix_eq {x y xs ys : List Junction} {a b : Junction}
    (tx : a.switchWalls = false) (ty : b.switchWalls = false)
    (rx : ∀ j ∈ x, j.switchWalls = true) (ry : ∀ j ∈ y, j.switchWalls = true)
    (same : x ++ a :: xs = y ++ b :: ys) : x = y ∧ a = b ∧ xs = ys := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      obtain ⟨head, later⟩ := List.cons.inj same
      exact ⟨rfl, head, later⟩
    | cons t y =>
      have head := (List.cons.inj same).1
      have mismatch := ry t List.mem_cons_self
      rw [← head, tx] at mismatch
      contradiction
  | cons t x ih =>
    cases y with
    | nil =>
      have head := (List.cons.inj same).1
      have isRay := rx t List.mem_cons_self
      rw [head, ty] at isRay
      contradiction
    | cons u y =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      obtain ⟨eq, mark, later⟩ := ih (fun j h => rx j (List.mem_cons_of_mem _ h))
        (fun j h => ry j (List.mem_cons_of_mem _ h)) tail
      exact ⟨congrArg₂ List.cons head eq, mark, later⟩

open RayDiagram RayMatching in
theorem word_eq_markLabels (a : Run) (rs : List Run) :
    word (a :: rs) = valleyLabels (a.marks.map Prod.snd) ++
      (match rs with | [] => [] | b :: _ => [if b.height < a.height then .east else .west]) ++ word rs := by
  cases rs <;> simp [word, valleyLabels, List.map_map, Function.comp_def]

open RayDiagram RayMatching in
theorem word_turn_count (runs : List Run) :
    (word runs).countP (fun j => !j.switchWalls) = runs.length - 1 := by
  induction runs with
  | nil => rfl
  | cons a rs ih =>
    have noTurn : (valleyLabels (a.marks.map Prod.snd)).countP (fun j => !j.switchWalls) = 0 :=
      List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
    rw [word_eq_markLabels, List.countP_append, List.countP_append, noTurn, ih]
    cases rs with
    | nil => rfl
    | cons b rs =>
      have turn : (!(if b.height < a.height then Junction.east else .west).switchWalls) = true := by split <;> rfl
      simp only [List.countP_cons, turn, ↓reduceIte, List.countP_nil, Nat.zero_add, List.length_cons]
      omega


end ValleyArrangementInternal

open ValleyArrangementInternal

open RayDiagram RayMatching in
private theorem read_two_turn_valley {runs : List Run} {left middle right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right) :
    ∃ a b c : Run, runs = [a,b,c] ∧ b.height < a.height ∧ b.height < c.height ∧
      a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧ c.marks.map Prod.snd = right := by
  have count (rays : List Ray) : (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 :=
    List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
  have turns := word_turn_count runs
  rw [read, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons,
    count, count, count] at turns
  have length : runs.length = 3 := by simp [Junction.switchWalls] at turns; omega
  rcases runs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, excess⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at length
  all_goals try omega
  simp only [word_eq_markLabels a (b :: c :: []), List.append_assoc, List.singleton_append] at read
  have first := ray_prefix_eq (a := if b.height < a.height then .east else .west) (b := .east)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
  have more := first.2.2
  simp only [word_eq_markLabels b [c], List.append_assoc, List.singleton_append] at more
  have second := ray_prefix_eq (a := if c.height < b.height then .east else .west) (b := .west)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) more
  refine ⟨a,b,c,rfl,?_,?_,?_,?_,?_⟩
  · have isEast := first.2.1
    split at isEast <;> simp_all
  · have isWest := second.2.1
    have distinct := (List.nodup_cons.mp (List.nodup_cons.mp (heights_nodup_of_check checked)).2).1
    have noEq : b.height ≠ c.height := fun eq => distinct (by simp [eq])
    split at isWest
    · contradiction
    · omega
  · exact valleyLabels_injective first.1
  · exact valleyLabels_injective second.1
  · apply valleyLabels_injective
    simpa [word, valleyLabels, List.map_map, Function.comp_def] using second.2.2

open RayDiagram RayMatching in
/-- Read the four runs of a descent, ascent, and descent. -/
theorem read_three_turn_rays {runs : List Run} {left middle ascent right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels ascent ++ .east :: valleyLabels right) :
    ∃ a b c d : Run, runs = [a,b,c,d] ∧ b.height < a.height ∧ b.height < c.height ∧
      d.height < c.height ∧ a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧
      c.marks.map Prod.snd = ascent ∧ d.marks.map Prod.snd = right := by
  have count (rays : List Ray) : (valleyLabels rays).countP (fun j => !j.switchWalls) = 0 :=
    List.countP_eq_zero.mpr (fun _ mem => by simp [valleyLabels_isRay mem])
  have turns := word_turn_count runs
  rw [read, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons, List.countP_append, List.countP_cons,
    count, count, count, count] at turns
  have length : runs.length = 4 := by simp [Junction.switchWalls] at turns; omega
  rcases runs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals simp only [List.length_nil, List.length_cons] at length
  all_goals try omega
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  simp only [word_eq_markLabels a (b :: c :: d :: []), List.append_assoc, List.singleton_append] at read
  have first := ray_prefix_eq (a := if b.height < a.height then .east else .west) (b := .east)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) read
  have afterFirst := first.2.2
  simp only [word_eq_markLabels b [c,d], List.append_assoc, List.singleton_append] at afterFirst
  have second := ray_prefix_eq (a := if c.height < b.height then .east else .west) (b := .west)
    (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) afterFirst
  have afterSecond := second.2.2
  simp only [word_eq_markLabels c [d], List.append_assoc, List.singleton_append] at afterSecond
  have third := ray_prefix_eq (a := if d.height < c.height then .east else .west)
    (b := .east) (by split <;> rfl) rfl (fun _ => valleyLabels_isRay) (fun _ => valleyLabels_isRay) afterSecond
  refine ⟨a,b,c,d,rfl,?_,?_,?_,valleyLabels_injective first.1,valleyLabels_injective second.1,?_,?_⟩
  · have kind := first.2.1
    split at kind <;> simp_all
  · have kind := second.2.1
    have distinct := (List.nodup_cons.mp (List.nodup_cons.mp (heights_nodup_of_check checked)).2).1
    have noEq : b.height ≠ c.height := fun eq => distinct (by simp [eq])
    split at kind
    · contradiction
    · omega
  · have kind := third.2.1
    split at kind <;> simp_all
  · exact valleyLabels_injective third.1
  · apply valleyLabels_injective
    simpa [word, valleyLabels, List.map_map, Function.comp_def] using third.2.2

open RayDiagram RayMatching in
/-- Read the four runs of a descent, ascent, and descent with no
rays between the ascent and the second descent. -/
theorem read_three_turn_valley {runs : List Run} {left middle right : List Ray}
    (checked : check runs = true)
    (read : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: .east :: valleyLabels right) :
    ∃ a b c d : Run, runs = [a,b,c,d] ∧ b.height < a.height ∧ b.height < c.height ∧
      d.height < c.height ∧ a.marks.map Prod.snd = left ∧ b.marks.map Prod.snd = middle ∧
      c.marks = [] ∧ d.marks.map Prod.snd = right := by
  obtain ⟨a,b,c,d,runList,east,west,lastEast,leftRead,middleRead,empty,rightRead⟩ :=
    read_three_turn_rays (ascent := []) checked (by simpa [valleyLabels] using read)
  exact ⟨a,b,c,d,runList,east,west,lastEast,leftRead,middleRead,List.map_eq_nil_iff.mp empty,rightRead⟩

open RayMatching in
private theorem reverseWord_valleyLabels (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro ray _
  cases ray <;> rfl

open RayDiagram RayMatching in
/-- A two-turn valley with rays on both outer runs admits a checked
drawing exactly when one outer run matches in full to the middle,
with balance zero in the gaps towards its shared turn. -/
theorem solveWordCached_iff_arrangable_valley (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    solveWordCached
      (left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
        right.map (fun ray => if ray = .north then Junction.north else .south)) = true ↔
      (∃ v, Arrangable 0 v left.reverse middle) ∨
        (∃ v, Arrangable 0 v right middle.reverse) := by
  let original := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
  change solveWordCached original = true ↔ _
  constructor
  · intro accepted
    obtain ⟨runs, reads, checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
    have reads' : word runs = valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right := by
      simpa only [original, List.append_assoc, List.singleton_append] using reads
    obtain ⟨a,b,c,rfl,east,west,ra,rb,rc⟩ := read_two_turn_valley checked reads'
    have neA : a.marks ≠ [] := fun eq => nonemptyLeft (ra.symm.trans (eq ▸ rfl))
    have neC : c.marks ≠ [] := fun eq => nonemptyRight (rc.symm.trans (eq ▸ rfl))
    rcases three_runs_arranged checked east west neA with leftFits | ⟨_, _, rightFits⟩
    · exact Or.inl (by simpa only [ra, rb] using leftFits)
    · exact Or.inr (by simpa only [rb, rc] using rightFits neC)
  · rintro (⟨v, leftFits⟩ | ⟨v, rightFits⟩)
    · exact solveWordCached_of_valley_arrangable right nonemptyLeft leftFits
    · have rightReversed : right.reverse ≠ [] := by simpa using nonemptyRight
      have alignment : Arrangable 0 v right.reverse.reverse middle.reverse := by
        simpa only [List.reverse_reverse] using rightFits
      have accepted := solveWordCached_of_valley_arrangable left.reverse rightReversed alignment
      have reflected : reverseWord original = valleyLabels right.reverse ++ [.east] ++
          valleyLabels middle.reverse ++ [.west] ++ valleyLabels left.reverse := by
        simp only [original, reverseWord_append, reverseWord_valleyLabels, List.append_assoc]
        rfl
      rw [← solveWordCached_reverseWord, reflected]
      exact accepted

open RayDiagram RayMatching in
/-- A checked two-turn valley whose final endpoint is clear from above
has an anchored match of its first run against the valley floor. -/
theorem left_match_of_clear_valley_finish {pre : List Run} {last : Run} {left middle right : List Ray}
    (checked : check (pre ++ [last]) = true)
    (reads : word (pre ++ [last]) = valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right)
    (nonempty : left ≠ []) (clear : ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false) :
    ∃ v, Arrangable 0 v left.reverse middle := by
  have reads' : word (pre ++ [last]) =
      valleyLabels left ++ .east :: valleyLabels middle ++ .west :: valleyLabels right := by
    simpa only [List.append_assoc, List.singleton_append] using reads
  obtain ⟨a,b,c,runs,east,west,ra,rb,_⟩ := read_two_turn_valley checked reads'
  have ending : last = c := by
    simpa using congrArg List.getLast? runs
  have before : pre = [a,b] := by
    subst last
    exact List.append_cancel_right (show pre ++ [c] = [a,b] ++ [c] from runs)
  subst pre
  subst last
  have neA : a.marks ≠ [] := fun eq => nonempty (ra.symm.trans (eq ▸ rfl))
  rcases three_runs_arranged checked east west neA with leftFits | ⟨lower, covered, _⟩
  · simpa only [ra, rb] using leftFits
  · exact (Bool.false_ne_true ((clear a (by simp) lower).symm.trans covered)).elim

open RayMatching in
/-- The cached solver is sound for two-turn valleys with rays on both
outer runs. The chosen match can lie on either side of the middle run. -/
theorem solveWordCached_sound_of_valley (first : Bool) (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
    solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get) := by
  let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
  change solveWordCached w = true → FlatFoldable (Assignment.fromJunctions first w.get)
  intro accepted
  rcases (solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight).mp accepted with
    ⟨v, leftFits⟩ | ⟨v, rightFits⟩
  · exact flatFoldable_of_valley_arrangable right nonemptyLeft leftFits first
  · have nonempty : right.reverse ≠ [] := by simpa using nonemptyRight
    have alignment : Arrangable 0 v right.reverse.reverse middle.reverse := by
      simpa only [List.reverse_reverse] using rightFits
    have reflected : reverseWord w = valleyLabels right.reverse ++ [.east] ++
        valleyLabels middle.reverse ++ [.west] ++ valleyLabels left.reverse := by
      simp only [w, reverseWord_append, reverseWord_valleyLabels, List.append_assoc]
      rfl
    apply (flatFoldable_iff_reverseWord first w).mpr
    rw [reflected]
    exact flatFoldable_of_valley_arrangable left.reverse nonempty alignment _

open RayMatching in
/-- The unknown trailing balance in an anchored arrangement is
determined by the two ray words. -/
private theorem check_anchored_iff (top bottom : List Ray) :
    RayMatching.check 0 (balance bottom - balance top) top bottom = true ↔
      ∃ tailBalance, Arrangable 0 tailBalance top bottom := by
  rw [RayMatching.check_iff]
  constructor
  · exact fun alignment => ⟨_, alignment⟩
  · rintro ⟨tailBalance, alignment⟩
    have total := alignment.total_balance
    have determined : tailBalance = balance bottom - balance top := by omega
    exact determined ▸ alignment

open RayMatching in
/-- On two-turn valleys with both outer runs nonempty, the cached
search agrees with two anchored greedy matching tests. -/
theorem solveWordCached_eq_greedy_valley (left middle right : List Ray)
    (nonemptyLeft : left ≠ []) (nonemptyRight : right ≠ []) :
    solveWordCached
      (left.map (fun ray => if ray = .north then Junction.north else .south) ++ [.east] ++
        middle.map (fun ray => if ray = .north then Junction.north else .south) ++ [.west] ++
        right.map (fun ray => if ray = .north then Junction.north else .south)) =
      (RayMatching.check 0 (balance middle - balance left) left.reverse middle ||
        RayMatching.check 0 (balance middle - balance right) right middle.reverse) := by
  apply Bool.eq_iff_iff.mpr
  rw [solveWordCached_iff_arrangable_valley left middle right nonemptyLeft nonemptyRight,
    Bool.or_eq_true, ← balance_reverse left, check_anchored_iff]
  rw [← balance_reverse middle, check_anchored_iff]

end MapFolding.GluingCandidate
