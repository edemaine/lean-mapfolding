import MapFolding.HeightCut

/-! Composition of run checks for two horizontally separated parts of
a ray diagram, including a highest run that continues across the gap. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem covers_false_of_left {r : Run} {x : Nat} (h : x < r.left) : r.covers x = false := by
  simp [Run.covers, h.not_ge]

private theorem covers_false_of_right {r : Run} {x : Nat} (h : r.right < x) : r.covers x = false := by
  simp [Run.covers, h.not_ge]

private theorem covers_of_mark {r : Run} (ordered : r.wellOrdered = true)
    {m : Mark} (mem : m ∈ r.marks) : r.covers m.1 = true := by
  have inside := r.mark_inside ordered mem
  simp [Run.covers, inside.1.le, inside.2.le]

private theorem constrained_append_of_no_cover {runs extra : List Run} {r : Run} {a b : Nat}
    (away : ∀ s ∈ extra, ∀ x, a ≤ x → x < b → s.covers x = false) :
    constrained (runs ++ extra) r a b = constrained runs r a b := by
  apply Bool.eq_iff_iff.mpr
  rw [constrained_iff, constrained_iff]
  constructor
  · intro covered x lo hi
    obtain ⟨s, hs, h, left, right⟩ := covered x lo hi
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨s, hs, h, left, right⟩
    · have covers : s.covers x = true := by simp [Run.covers, left, right.le]
      exact (Bool.false_ne_true ((away s hs x lo hi).symm.trans covers)).elim
  · intro covered x lo hi
    obtain ⟨s, hs, h, left, right⟩ := covered x lo hi
    exact ⟨s, List.mem_append_left _ hs, h, left, right⟩

private theorem visibleBalance_append_of_no_cover {runs extra : List Run} {r : Run} {a b : Nat}
    (ordered : ∀ s ∈ extra, s.wellOrdered = true)
    (away : ∀ s ∈ extra, ∀ x, a < x → x < b → s.covers x = false) :
    visibleBalance (runs ++ extra) r a b = visibleBalance runs r a b := by
  have vis (s : Run) {x : Nat} (lo : a < x) (hi : x < b) :
      visible (runs ++ extra) s r x = visible runs s r x := by
    have no : extra.any (fun t => s.height < t.height && t.height < r.height && t.covers x) = false := by
      apply Bool.eq_false_iff.mpr
      intro someCover
      obtain ⟨t, ht, yes⟩ := List.any_eq_true.mp someCover
      simp [away t ht x lo hi] at yes
    simp [visible, List.any_append, no]
  unfold visibleBalance
  rw [List.map_append, List.sum_append]
  have agree : runs.map (fun s =>
      balanceWhere (fun m => a < m.1 && m.1 < b && visible (runs ++ extra) s r m.1) s.marks) =
      runs.map (fun s => balanceWhere (fun m => a < m.1 && m.1 < b && visible runs s r m.1) s.marks) := by
    apply List.map_congr_left
    intro s _
    unfold balanceWhere
    congr 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m _
    by_cases lo : a < m.1 <;> by_cases hi : m.1 < b <;> simp [lo, hi, vis s]
  have zero : extra.map (fun s =>
      balanceWhere (fun m => a < m.1 && m.1 < b && visible (runs ++ extra) s r m.1) s.marks) =
      extra.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro s hs
    have empty : (s.marks.filter fun m => a < m.1 && m.1 < b && visible (runs ++ extra) s r m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm atM
      have window := (Bool.and_eq_true_iff.mp atM).1
      have lo := (Bool.and_eq_true_iff.mp window).1
      have hi := (Bool.and_eq_true_iff.mp window).2
      exact Bool.false_ne_true ((away s hs m.1 (of_decide_eq_true lo) (of_decide_eq_true hi)).symm.trans
        (covers_of_mark (ordered s hs) hm))
    simp [balanceWhere, empty, balance]
  rw [agree, zero]
  simp

private theorem visibleBalance_congr_upper {runs : List Run} {r s : Run} {a b : Nat}
    (height : r.height = s.height)
    (covers : ∀ x, a < x → x < b → r.covers x = s.covers x) :
    visibleBalance runs r a b = visibleBalance runs s a b := by
  unfold visibleBalance
  congr 1
  apply List.map_congr_left
  intro t _
  unfold balanceWhere
  congr 1
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  rintro ⟨x, ray⟩ _
  by_cases lo : a < x <;> by_cases hi : x < b <;> simp [visible, height, lo, hi, covers]

private theorem constrained_congr_upper (runs : List Run) {r s : Run} {a b : Nat}
    (height : r.height = s.height) :
    constrained runs r a b = constrained runs s a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, height]

private theorem constrained_append_swap (left right : List Run) (r : Run) (a b : Nat) :
    constrained (left ++ right) r a b = constrained (right ++ left) r a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [constrained_iff, List.mem_append, or_comm]

private theorem visibleBalance_append_swap (left right : List Run) (r : Run) (a b : Nat) :
    visibleBalance (left ++ right) r a b = visibleBalance (right ++ left) r a b := by
  unfold visibleBalance
  simp only [visible, List.any_append, List.map_append, List.sum_append]
  rw [Int.add_comm]
  simp only [Bool.or_comm]

/-- Runs outside the span of a checked upper run do not interfere with
its ray matching or segment balance. -/
theorem ChecksAgainst.append_of_no_cover {r : Run} {lower extra : List Run}
    (checks : ChecksAgainst r lower) (ordered : ∀ s ∈ extra, s.wellOrdered = true)
    (away : ∀ s ∈ extra, ∀ x, r.left ≤ x → x ≤ r.right → s.covers x = false) :
    ChecksAgainst r (lower ++ extra) := by
  refine ⟨checks.ordered, ?_, ?_⟩
  · intro m hm s hs covers
    rcases List.mem_append.mp hs with hs | hs
    · exact checks.matched m hm s hs covers
    · have within := r.mark_inside checks.ordered hm
      exact (Bool.false_ne_true ((away s hs m.1 within.1.le within.2.le).symm.trans covers)).elim
  · intro a b segment covered
    obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem segment
    have lo := (r.point_between_edges checks.ordered pa).1
    have hi := (r.point_between_edges checks.ordered pb).2
    have exclude (s : Run) (hs : s ∈ extra) (x : Nat) (atLeft : a ≤ x) (atRight : x < b) :
        s.covers x = false := away s hs x (lo.trans atLeft) (atRight.le.trans hi)
    rw [constrained_append_of_no_cover exclude] at covered
    rw [visibleBalance_append_of_no_cover ordered (fun s hs x lx hx => exclude s hs x lx.le hx)]
    exact checks.balanced a b segment covered


/-- A change to lower runs preserves the checks of an upper run when
heights, coverage, and markers agree across the upper run's span. -/
theorem ChecksAgainst.map_of_agreement {r : Run} {lower : List Run} {f : Run → Run}
    (checks : ChecksAgainst r lower)
    (height : ∀ s ∈ lower, (f s).height = s.height)
    (cover : ∀ s ∈ lower, ∀ x, r.left ≤ x → x ≤ r.right → (f s).covers x = s.covers x)
    (units : ∀ s ∈ lower, ∀ x, r.left ≤ x → x < r.right →
      (((f s).left ≤ x ∧ x < (f s).right) ↔ (s.left ≤ x ∧ x < s.right)))
    (marks : ∀ s ∈ lower, ((f s).marks.filter fun m => r.left < m.1 && m.1 < r.right) =
      (s.marks.filter fun m => r.left < m.1 && m.1 < r.right)) :
    ChecksAgainst r (lower.map f) := by
  refine ⟨checks.ordered, ?_, ?_⟩
  · intro m hm u um hit
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp um
    have bounds := r.mark_inside checks.ordered hm
    rw [cover s sm m.1 bounds.1.le bounds.2.le] at hit
    have matched := checks.matched m hm s sm hit
    have present : m ∈ (s.marks.filter fun p => r.left < p.1 && p.1 < r.right) := by
      simp [matched, bounds.1, bounds.2]
    rw [← marks s sm] at present
    exact List.mem_of_mem_filter present
  · intro a b segment covered
    obtain ⟨start, finish⟩ := Run.segment_endpoints_mem segment
    have left := (r.point_between_edges checks.ordered start).1
    have right := (r.point_between_edges checks.ordered finish).2
    have oldCovered : constrained lower r a b = true := by
      apply (constrained_iff _ _ _ _).mpr
      intro x lo hi
      obtain ⟨u, um, low, loU, hiU⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
      obtain ⟨s, sm, rfl⟩ := List.mem_map.mp um
      rw [height s sm] at low
      exact ⟨s, sm, low, (units s sm x (left.trans lo) (hi.trans_le right)).mp ⟨loU,hiU⟩⟩
    have sees (s : Run) (sm : s ∈ lower) (x : Nat) (lo : r.left < x) (hi : x < r.right) :
        visible (lower.map f) (f s) r x = visible lower s r x := by
      have between : ((lower.map f).any fun u => (f s).height < u.height && u.height < r.height && u.covers x) =
          (lower.any fun u => s.height < u.height && u.height < r.height && u.covers x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_map, exists_exists_and_eq_and]
        constructor
        · rintro ⟨u, um, hit⟩
          exact ⟨u, um, by simpa only [height s sm, height u um, cover u um x lo.le hi.le] using hit⟩
        · rintro ⟨u, um, hit⟩
          exact ⟨u, um, by simpa only [height s sm, height u um, cover u um x lo.le hi.le] using hit⟩
      unfold visible
      rw [between, height s sm]
    have same (s : Run) (sm : s ∈ lower) :
        balanceWhere (fun m => a < m.1 && m.1 < b && visible (lower.map f) (f s) r m.1) (f s).marks =
        balanceWhere (fun m => a < m.1 && m.1 < b && visible lower s r m.1) s.marks := by
      let window (m : Mark) := r.left < m.1 && m.1 < r.right
      have filterWindow (ms : List Mark) (v : Nat → Bool) :
          (ms.filter (fun m => a < m.1 && m.1 < b && v m.1)) =
          (ms.filter window).filter (fun m => a < m.1 && m.1 < b && v m.1) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro m _
        by_cases lo : a < m.1 <;> by_cases hi : m.1 < b
        · simp [window, lo, hi, left.trans_lt lo, hi.trans_le right]
        · simp [lo, hi]
        · simp [lo]
        · simp [lo]
      unfold balanceWhere
      rw [filterWindow (f s).marks (visible (lower.map f) (f s) r),
        filterWindow s.marks (visible lower s r), marks s sm]
      congr 2
      apply List.filter_congr
      intro m hm
      have inside : r.left < m.1 ∧ m.1 < r.right := by
        simpa only [window, Bool.and_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hm).2
      rw [sees s sm m.1 inside.1 inside.2]
    have balance := checks.balanced a b segment oldCovered
    unfold visibleBalance at balance ⊢
    rw [List.map_map]
    convert balance using 2
    apply List.map_congr_left
    intro s sm
    exact same s sm

/-- Removing horizontally irrelevant lower runs preserves the checks
of the upper run. -/
theorem ChecksAgainst.of_append_no_overlap {r : Run} {lower extra : List Run}
    (checks : ChecksAgainst r (lower ++ extra)) (ordered : ∀ s ∈ extra, s.wellOrdered = true)
    (away : ∀ s ∈ extra, s.right ≤ r.left ∨ r.right ≤ s.left) :
    ChecksAgainst r lower := by
  have noCover (s : Run) (hs : s ∈ extra) {x : Nat} (lo : r.left < x) (hi : x < r.right) :
      s.covers x = false := (away s hs).elim
    (fun sep => covers_false_of_right (sep.trans_lt lo))
    (fun sep => covers_false_of_left (hi.trans_le sep))
  refine ⟨checks.ordered, ?_, ?_⟩
  · intro m hm s hs covers
    exact checks.matched m hm s (List.mem_append_left _ hs) covers
  · intro a b segment covered
    obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem segment
    have lo := (r.point_between_edges checks.ordered pa).1
    have hi := (r.point_between_edges checks.ordered pb).2
    have full := (constrained_iff (lower ++ extra) r a b).mpr (fun x hx hi =>
      let ⟨s, sm, hl, sl, sr⟩ := (constrained_iff _ _ _ _).mp covered x hx hi
      ⟨s, List.mem_append_left _ sm, hl, sl, sr⟩)
    have balance := checks.balanced a b segment full
    rwa [visibleBalance_append_of_no_cover ordered
      (fun s hs _ hx hx' => noCover s hs (lo.trans_lt hx) (hx'.trans_le hi))] at balance

/-- Keep a prefix when omitted lower runs miss every retained run
that they lie below. -/
theorem RunConditions.prefix_of_no_lower_overlap {pre post : List Run}
    (conditions : RunConditions (pre ++ post))
    (away : ∀ r ∈ pre, ∀ s ∈ post, s.height < r.height →
      s.right ≤ r.left ∨ r.right ≤ s.left) :
    RunConditions pre := by
  obtain ⟨distinct, against⟩ := (RunConditions.iff_checks_against_lower _).mp conditions
  refine (RunConditions.iff_checks_against_lower _).mpr ⟨?_, ?_⟩
  · exact (List.nodup_append.mp (by simpa only [List.map_append] using distinct)).1
  · intro r rm
    have full := against r (List.mem_append_left _ rm)
    rw [RayDiagram.belowHeight, List.filter_append] at full
    exact full.of_append_no_overlap
      (fun s sm => List.all_eq_true.mp conditions.ordered s
        (List.mem_append_right _ (mem_belowHeight.mp sm).1))
      (fun s sm => away r rm s (mem_belowHeight.mp sm).1 (mem_belowHeight.mp sm).2)

private theorem ChecksAgainst.swap_append {r : Run} {left right : List Run}
    (checks : ChecksAgainst r (left ++ right)) : ChecksAgainst r (right ++ left) where
  ordered := checks.ordered
  matched := fun m hm s hs cover => checks.matched m hm s (by simpa [List.mem_append, or_comm] using hs) cover
  balanced := by
    intro a b segment covered
    rw [constrained_append_swap] at covered
    rw [visibleBalance_append_swap]
    exact checks.balanced a b segment covered

/-- Horizontally separated collections of runs with distinct heights
retain their run conditions when combined. -/
theorem RunConditions.append_of_separated {left right : List Run}
    (l : RunConditions left) (r : RunConditions right)
    (separated : ∀ a ∈ left, ∀ b ∈ right, a.right < b.left)
    (height : ∀ a ∈ left, ∀ b ∈ right, a.height ≠ b.height) :
    RunConditions (left ++ right) := by
  obtain ⟨ld, lc⟩ := (RunConditions.iff_checks_against_lower left).mp l
  obtain ⟨rd, rc⟩ := (RunConditions.iff_checks_against_lower right).mp r
  apply (RunConditions.iff_checks_against_lower (left ++ right)).mpr
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨ld, rd, ?_⟩
    intro a ha b hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact height s hs t ht
  · intro a ha
    rw [RayDiagram.belowHeight, List.filter_append]
    change ChecksAgainst a (RayDiagram.belowHeight left a.height ++ RayDiagram.belowHeight right a.height)
    rcases List.mem_append.mp ha with ha | ha
    · apply (lc a ha).append_of_no_cover
      · exact fun s hs => List.all_eq_true.mp r.ordered s (mem_belowHeight.mp hs).1
      · intro s hs x _ high
        exact covers_false_of_left (high.trans_lt (separated a ha s (mem_belowHeight.mp hs).1))
    · apply ChecksAgainst.swap_append
      apply (rc a ha).append_of_no_cover
      · exact fun s hs => List.all_eq_true.mp l.ordered s (mem_belowHeight.mp hs).1
      · intro s hs x low _
        exact covers_false_of_right ((separated s (mem_belowHeight.mp hs).1 a ha).trans_le low)

/-- Continue a run with the marks and final endpoint of the next half. -/
def Run.splice (a b : Run) : Run :=
  ⟨a.start, b.finish, a.height, a.marks ++ b.marks⟩

/-- When two equally high runs continue as one, no turn is introduced
at the join, and their compass words concatenate. -/
theorem word_splice (before after : List Run) {a b : Run} (height : a.height = b.height) :
    word (before ++ a.splice b :: after) = word (before ++ [a]) ++ word (b :: after) := by
  induction before with
  | nil =>
    cases after <;> simp [word, Run.splice, height, List.map_append, List.append_assoc]
  | cons r before ih =>
    cases before with
    | nil =>
      simp only [List.cons_append, List.nil_append, word, Run.splice, List.map_append, height,
        List.append_assoc]
    | cons s before =>
      change word (r :: s :: (before ++ a.splice b :: after)) =
        word (r :: s :: (before ++ [a])) ++ word (b :: after)
      simpa [word, List.append_assoc] using congrArg
        (fun suffix => r.marks.map (fun m => if m.2 = .north then Junction.north else .south) ++
          [if r.height > s.height then Junction.east else .west] ++ suffix) ih

/-- The two parts of a highest run, given in geometric order. -/
def Run.spliceAcross (l r : Run) : Run :=
  if l.forward then l.splice r else r.splice l

private theorem spliceAcross_left_right {l r : Run} (dir : l.forward = r.forward)
    (separated : l.right < r.left) :
    (Run.spliceAcross l r).left = l.left ∧ (Run.spliceAcross l r).right = r.right ∧
      (Run.spliceAcross l r).forward = l.forward := by
  have ends : l.start < r.finish ∧ l.finish < r.start := by
    exact ⟨(Nat.le_max_left ..).trans_lt (separated.trans_le (Nat.min_le_right ..)),
      (Nat.le_max_right ..).trans_lt (separated.trans_le (Nat.min_le_left ..))⟩
  cases h : l.forward
  · have ls : l.finish ≤ l.start := by simpa [Run.forward] using h
    have hr : r.forward = false := dir.symm.trans h
    have rs : r.finish ≤ r.start := by simpa [Run.forward] using hr
    simp only [Run.spliceAcross, h, Bool.false_eq_true, ↓reduceIte]
    simp [Run.splice, Run.left, Run.right, Run.forward, ls, rs, ends.2.le, ends.2.not_gt]
  · have ls : l.start ≤ l.finish := (show l.start < l.finish by simpa [Run.forward] using h).le
    have hr : r.forward = true := dir.symm.trans h
    have rs : r.start ≤ r.finish := (show r.start < r.finish by simpa [Run.forward] using hr).le
    simp only [Run.spliceAcross, h, ↓reduceIte]
    simp [Run.splice, Run.left, Run.right, Run.forward, ls, rs, ends.1.le, ends.1]

private theorem spliceAcross_points {l r : Run} (dir : l.forward = r.forward)
    (separated : l.right < r.left) :
    (Run.spliceAcross l r).pointsLeftToRight =
      (l.left :: l.marksLeftToRight.map Prod.fst) ++ (r.marksLeftToRight.map Prod.fst ++ [r.right]) := by
  obtain ⟨left, right, forward⟩ := spliceAcross_left_right dir separated
  rw [Run.pointsLeftToRight_eq, left, right]
  have marks : (Run.spliceAcross l r).marksLeftToRight = l.marksLeftToRight ++ r.marksLeftToRight := by
    simp only [Run.marksLeftToRight, forward, ← dir]
    cases h : l.forward <;> simp [h, Run.spliceAcross, Run.splice, List.reverse_append]
  simp [marks, List.map_append, List.append_assoc]

private theorem points_without_right_subset (r : Run) :
    ∀ {p}, p ∈ r.left :: r.marksLeftToRight.map Prod.fst → p ∈ r.points := by
  intro p hp
  apply Run.mem_pointsLeftToRight.mp
  rw [Run.pointsLeftToRight_eq]
  exact List.mem_append_left [r.right] hp

private theorem points_without_left_subset (r : Run) :
    ∀ {p}, p ∈ r.marksLeftToRight.map Prod.fst ++ [r.right] → p ∈ r.points := by
  intro p hp
  apply Run.mem_pointsLeftToRight.mp
  rw [Run.pointsLeftToRight_eq]
  exact List.mem_cons_of_mem _ hp

private theorem spliceAcross_wellOrdered {l r : Run} (dir : l.forward = r.forward)
    (apart : l.right < r.left) (lo : l.wellOrdered = true) (ro : r.wellOrdered = true) :
    (Run.spliceAcross l r).wellOrdered = true := by
  let m := Run.spliceAcross l r
  have lp := l.pointsLeftToRight_increasing lo
  have rp := r.pointsLeftToRight_increasing ro
  rw [Run.pointsLeftToRight_eq] at lp rp
  have lpart := lp.sublist (List.sublist_append_left (l.left :: l.marksLeftToRight.map Prod.fst) [l.right])
  have rpart := (List.pairwise_cons.mp rp).2
  have sorted : m.pointsLeftToRight.Pairwise (· < ·) := by
    rw [spliceAcross_points dir apart, List.pairwise_append]
    exact ⟨lpart, rpart, fun p hp q hq =>
      ((l.point_between_edges lo (points_without_right_subset l hp)).2.trans_lt apart).trans_le
        (r.point_between_edges ro (points_without_left_subset r hq)).1⟩
  apply List.all_eq_true.mpr
  intro pair mem
  cases direction : m.forward
  · have ordered : m.points.Pairwise (fun p q => q < p) := List.pairwise_reverse.mp
      (by simpa [Run.pointsLeftToRight, direction] using sorted)
    simpa [direction] using rel_of_adjacent ordered mem
  · have ordered : m.points.Pairwise (· < ·) := by simpa [Run.pointsLeftToRight, direction] using sorted
    simpa [direction] using rel_of_adjacent ordered mem

private theorem balanced_splice_side {r m : Run} {lower extra : List Run} {a b : Nat}
    (checks : ChecksAgainst r lower) (segment : (a, b) ∈ r.segments)
    (ordered : ∀ s ∈ extra, s.wellOrdered = true)
    (away : ∀ s ∈ extra, ∀ x, a ≤ x → x < b → s.covers x = false)
    (height : m.height = r.height) (left : m.left ≤ r.left) (right : r.right ≤ m.right)
    (covered : constrained (lower ++ extra) m a b = true) :
    visibleBalance (lower ++ extra) m a b = 0 := by
  rw [constrained_congr_upper _ height, constrained_append_of_no_cover away] at covered
  rw [visibleBalance_append_of_no_cover ordered (fun s hs x lx hx => away s hs x lx.le hx)]
  have endpoints := Run.segment_endpoints_mem segment
  have lo := (r.point_between_edges checks.ordered endpoints.1).1
  have hi := (r.point_between_edges checks.ordered endpoints.2).2
  have covers (x : Nat) (lx : a < x) (hx : x < b) : m.covers x = r.covers x := by
    have lo' := lo.trans lx.le
    have hi' := hx.le.trans hi
    simp [Run.covers, lo', hi', left.trans lo', hi'.trans right]
  rw [visibleBalance_congr_upper height covers]
  exact checks.balanced a b segment covered

private theorem spliceAcross_segments {l r : Run} {cut : Nat}
    (direction : l.forward = r.forward) (leftBound : l.right ≤ cut) (rightBound : cut < r.left)
    (lo : l.wellOrdered = true) (ro : r.wellOrdered = true)
    {a b : Nat} (segment : (a, b) ∈ (Run.spliceAcross l r).segments) :
    (a, b) ∈ l.segments ∨ (a, b) ∈ r.segments ∨ a ≤ cut ∧ cut < b := by
  let m := Run.spliceAcross l r
  have separated := leftBound.trans_lt rightBound
  have wordParts := spliceAcross_points direction separated
  have ordered : m.wellOrdered = true := spliceAcross_wellOrdered direction separated lo ro
  have ⟨pa, pb⟩ := Run.segment_endpoints_mem segment
  have sorted := m.segment_lt ordered segment
  let ls := l.left :: l.marksLeftToRight.map Prod.fst
  let rs := r.marksLeftToRight.map Prod.fst ++ [r.right]
  have splitPoints {p} (mem : p ∈ m.points) : p ∈ ls ∨ p ∈ rs := by
    have h := Run.mem_pointsLeftToRight.mpr mem
    rw [wordParts] at h
    exact List.mem_append.mp h
  have includeL {p} (mem : p ∈ ls) : p ∈ m.points := by
    apply Run.mem_pointsLeftToRight.mp
    rw [wordParts]
    exact List.mem_append_left _ mem
  have includeR {p} (mem : p ∈ rs) : p ∈ m.points := by
    apply Run.mem_pointsLeftToRight.mp
    rw [wordParts]
    exact List.mem_append_right _ mem
  rcases splitPoints pa with ha | ha <;> rcases splitPoints pb with hb | hb
  · have hpa := points_without_right_subset l ha
    have hpb := points_without_right_subset l hb
    refine Or.inl (Run.segment_of_points lo hpa hpb sorted ?_)
    intro p hp through
    have h := Run.mem_pointsLeftToRight.mpr hp
    rw [Run.pointsLeftToRight_eq, ← List.cons_append] at h
    rcases List.mem_append.mp h with hl | hl
    · exact m.no_point_inside_segment ordered segment (includeL hl) through
    · exact through.2.not_ge ((l.point_between_edges lo hpb).2.trans (List.mem_singleton.mp hl).ge)
  · exact Or.inr (Or.inr ⟨((l.point_between_edges lo (points_without_right_subset l ha)).2.trans leftBound),
      rightBound.trans_le (r.point_between_edges ro (points_without_left_subset r hb)).1⟩)
  · exact (sorted.not_ge ((l.point_between_edges lo (points_without_right_subset l hb)).2.trans
      (separated.le.trans (r.point_between_edges ro (points_without_left_subset r ha)).1))).elim
  · have hpa := points_without_left_subset r ha
    have hpb := points_without_left_subset r hb
    refine Or.inr (Or.inl (Run.segment_of_points ro hpa hpb sorted ?_))
    intro p hp through
    have h := Run.mem_pointsLeftToRight.mpr hp
    rw [Run.pointsLeftToRight_eq] at h
    rcases List.mem_cons.mp h with rfl | ht
    · exact through.1.not_ge (r.point_between_edges ro hpa).1
    · exact m.no_point_inside_segment ordered segment (includeR ht) through

/-- Two runs at the same height, facing the same way on opposite
sides of a cut, can continue as one run. The new segment over the
cut has an uncovered unit of span, and the other segments inherit
their old checks. Lower runs lie on their own sides of the cut. -/
private theorem spliceAcross_checks {l r : Run} {left right : List Run} {cut : Nat}
    (direction : l.forward = r.forward) (height : l.height = r.height)
    (leftTop : l.right ≤ cut) (rightTop : cut < r.left)
    (leftSide : ∀ s ∈ left, s.right ≤ cut) (rightSide : ∀ s ∈ right, cut < s.left)
    (leftOrd : ∀ s ∈ left, s.wellOrdered = true) (rightOrd : ∀ s ∈ right, s.wellOrdered = true)
    (lc : ChecksAgainst l left) (rc : ChecksAgainst r right) :
    ChecksAgainst (Run.spliceAcross l r) (left ++ right) := by
  let m := Run.spliceAcross l r
  have apart := leftTop.trans_lt rightTop
  obtain ⟨ml, mr, _⟩ := spliceAcross_left_right direction apart
  have hl : m.height = l.height := by cases f : l.forward <;> simp [m, Run.spliceAcross, f, Run.splice, height]
  have hr : m.height = r.height := hl.trans height
  have marks {p : Mark} (mem : p ∈ m.marks) : p ∈ l.marks ∨ p ∈ r.marks := by
    cases f : l.forward <;> simpa [m, Run.spliceAcross, f, Run.splice, List.mem_append, or_comm] using mem
  refine ⟨spliceAcross_wellOrdered direction apart lc.ordered rc.ordered, ?_, ?_⟩
  · intro p hp s hs cover
    rcases marks hp with lp | rp <;> rcases List.mem_append.mp hs with ls | rs
    · exact lc.matched p lp s ls cover
    · have upper := (l.mark_inside lc.ordered lp).2.trans_le leftTop
      exact (Bool.false_ne_true ((covers_false_of_left (upper.trans (rightSide s rs))).symm.trans cover)).elim
    · have lower := rightTop.trans (r.mark_inside rc.ordered rp).1
      exact (Bool.false_ne_true ((covers_false_of_right ((leftSide s ls).trans_lt lower)).symm.trans cover)).elim
    · exact rc.matched p rp s rs cover
  · intro a b segment covered
    rcases spliceAcross_segments direction leftTop rightTop lc.ordered rc.ordered segment with ls | rs | cross
    · obtain ⟨pa, pb⟩ := Run.segment_endpoints_mem ls
      have hi := (l.point_between_edges lc.ordered pb).2.trans leftTop
      exact balanced_splice_side lc ls rightOrd
        (fun s hs _ _ xb => covers_false_of_left (xb.trans (hi.trans_lt (rightSide s hs))))
        hl ml.le (apart.le.trans ((min_le_left _ _).trans ((le_max_left _ _).trans mr.symm.le))) covered
    · obtain ⟨pa, _⟩ := Run.segment_endpoints_mem rs
      have lo := rightTop.trans_le (r.point_between_edges rc.ordered pa).1
      rw [visibleBalance_append_swap]
      exact balanced_splice_side rc rs leftOrd
        (fun s hs _ ax _ => covers_false_of_right ((leftSide s hs).trans_lt (lo.trans_le ax)))
        hr (ml.trans_le ((min_le_left _ _).trans ((le_max_left _ _).trans apart.le))) mr.ge
        ((constrained_append_swap left right m a b).symm.trans covered)
    · obtain ⟨s, hs, _, before, after⟩ := (constrained_iff _ _ _ _).mp covered cut cross.1 cross.2
      exact ((List.mem_append.mp hs).elim
        (fun hs => after.not_ge (leftSide s hs)) (fun hs => before.not_gt (rightSide s hs))).elim

private def replaceRun (old new : Run) (s : Run) : Run := if s = old then new else s

private theorem replaceRun_height {old new : Run} (height : new.height = old.height) (s : Run) :
    (replaceRun old new s).height = s.height := by
  by_cases eq : s = old <;> simp [replaceRun, eq, height]

private theorem ChecksAgainst.replaceRun_of_agreement {r old new : Run} {lower : List Run}
    (checks : ChecksAgainst r lower) (height : new.height = old.height)
    (cover : old ∈ lower → ∀ x, r.left ≤ x → x ≤ r.right → new.covers x = old.covers x)
    (units : old ∈ lower → ∀ x, r.left ≤ x → x < r.right →
      ((new.left ≤ x ∧ x < new.right) ↔ (old.left ≤ x ∧ x < old.right)))
    (marks : old ∈ lower → (new.marks.filter fun m => r.left < m.1 && m.1 < r.right) =
      (old.marks.filter fun m => r.left < m.1 && m.1 < r.right)) :
    ChecksAgainst r (lower.map (replaceRun old new)) := by
  apply checks.map_of_agreement (fun s _ => replaceRun_height height s)
  · intro s sm x lo hi
    by_cases eq : s = old
    · subst s
      simpa only [replaceRun, ↓reduceIte] using cover sm x lo hi
    · simp [replaceRun, eq]
  · intro s sm x lo hi
    by_cases eq : s = old
    · subst s
      simpa only [replaceRun, ↓reduceIte] using units sm x lo hi
    · simp [replaceRun, eq]
  · intro s sm
    by_cases eq : s = old
    · subst s
      simpa only [replaceRun, ↓reduceIte] using marks sm
    · simp [replaceRun, eq]

/-- Across a separating cut, extending the merged run only needs to
preserve its coverage of runs above it. The checks for lower runs depend only on what is below them. -/
theorem RunConditions.splice_at_clear_ends {left right : List Run} {l r : Run} {cut : Nat}
    (lc : RunConditions (left ++ [l])) (rc : RunConditions (r :: right))
    (direction : l.forward = r.forward) (height : l.height = r.height)
    (leftTop : l.right ≤ cut) (rightTop : cut < r.left)
    (leftSide : ∀ s ∈ left, s.right ≤ cut) (rightSide : ∀ s ∈ right, cut < s.left)
    (leftClear : ∀ s ∈ left, l.height < s.height → s.right ≤ l.right)
    (rightClear : ∀ s ∈ right, r.height < s.height → r.left ≤ s.left)
    (distinct : ∀ a ∈ left, ∀ b ∈ right, a.height ≠ b.height) :
    RunConditions (left ++ Run.spliceAcross l r :: right) := by
  let merged := Run.spliceAcross l r
  have separated := leftTop.trans_lt rightTop
  obtain ⟨mergedL,mergedR,_⟩ := spliceAcross_left_right direction separated
  have mergedHeight : merged.height = l.height := by
    cases dir : l.forward <;> simp [merged, Run.spliceAcross, Run.splice, dir, height]
  have mergedHeightR := mergedHeight.trans height
  change merged.left = l.left at mergedL
  change merged.right = r.right at mergedR
  have mergedMarks : merged.marks = l.marks ++ r.marks ∨ merged.marks = r.marks ++ l.marks := by
    cases dir : l.forward <;> simp [merged, Run.spliceAcross, Run.splice, dir]
  obtain ⟨ln, lCheck⟩ := (RunConditions.iff_checks_against_lower _).mp lc
  obtain ⟨rn, rCheck⟩ := (RunConditions.iff_checks_against_lower _).mp rc
  have ln' := List.nodup_append.mp (by simpa only [List.map_append,List.map_singleton] using ln)
  have rn' := List.nodup_cons.mp (by simpa only [List.map_cons] using rn)
  have neLeft (s : Run) (sm : s ∈ left) : s.height ≠ l.height :=
    fun eq => ln'.2.2 _ (List.mem_map_of_mem sm) _ (by simp) eq
  have neRight (s : Run) (sm : s ∈ right) : s.height ≠ r.height :=
    fun eq => rn'.1 (eq ▸ List.mem_map_of_mem sm)
  have replaceLeft : (left ++ [l]).map (replaceRun l merged) = left ++ [merged] := by
    rw [List.map_append]
    congr 1
    · conv_rhs => rw [← List.map_id left]
      exact List.map_congr_left (fun s sm => ite_eq_right (fun eq => neLeft s sm (congrArg Run.height eq)))
    · simp [replaceRun]
  have replaceRight : (r :: right).map (replaceRun r merged) = merged :: right := by
    rw [List.map_cons]
    congr 1
    · simp [replaceRun]
    · conv_rhs => rw [← List.map_id right]
      exact List.map_congr_left (fun s sm => ite_eq_right (fun eq => neRight s sm (congrArg Run.height eq)))
  have preserveFilter (runs : List Run) (a b : Run) (same : b.height = a.height) (h : Nat) :
      RayDiagram.belowHeight (runs.map (replaceRun a b)) h = (RayDiagram.belowHeight runs h).map (replaceRun a b) := by
    simp [RayDiagram.belowHeight, List.filter_map, Function.comp_def, replaceRun_height same]
  have leftChecks (s : Run) (sm : s ∈ left) : ChecksAgainst s (RayDiagram.belowHeight (left ++ [merged]) s.height) := by
    rw [← replaceLeft, preserveFilter _ _ _ mergedHeight]
    apply (lCheck s (List.mem_append_left _ sm)).replaceRun_of_agreement mergedHeight
    · intro below x lo hi
      have bound := leftClear s sm (mem_belowHeight.mp below).2
      have within := hi.trans bound
      have further : x ≤ r.right := within.trans (separated.le.trans
        (by unfold Run.left Run.right; omega : r.left ≤ r.right))
      simp [Run.covers, mergedL, mergedR, within, further]
    · intro below x lo hi
      have bound := leftClear s sm (mem_belowHeight.mp below).2
      have within := hi.trans_le bound
      have within' := within.trans_le (separated.le.trans (by unfold Run.left Run.right; omega : r.left ≤ r.right))
      simp [mergedL, mergedR, within, within']
    · intro below
      have bound := leftClear s sm (mem_belowHeight.mp below).2
      have miss : (r.marks.filter fun p => s.left < p.1 && p.1 < s.right) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p pm
        have out := bound.trans_lt (separated.trans (r.mark_inside (rCheck r (by simp)).ordered pm).1)
        simp [out.not_gt]
      rcases mergedMarks with marks | marks <;> rw [marks, List.filter_append, miss] <;> simp
  have rightChecks (s : Run) (sm : s ∈ right) : ChecksAgainst s (RayDiagram.belowHeight (merged :: right) s.height) := by
    rw [← replaceRight, preserveFilter _ _ _ mergedHeightR]
    apply (rCheck s (List.mem_cons_of_mem _ sm)).replaceRun_of_agreement mergedHeightR
    · intro below x lo hi
      have bound := rightClear s sm (mem_belowHeight.mp below).2
      have within := bound.trans lo
      have within' := (by unfold Run.left Run.right; omega : l.left ≤ l.right).trans (separated.le.trans within)
      simp [mergedL, mergedR, Run.covers, within, within']
    · intro below x lo hi
      have bound := rightClear s sm (mem_belowHeight.mp below).2
      have within := bound.trans lo
      have within' := (by unfold Run.left Run.right; omega : l.left ≤ l.right).trans (separated.le.trans within)
      simp [mergedL, mergedR, within, within']
    · intro below
      have bound := rightClear s sm (mem_belowHeight.mp below).2
      have miss : (l.marks.filter fun p => s.left < p.1 && p.1 < s.right) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p pm
        have out := (l.mark_inside (lCheck l (by simp)).ordered pm).2.trans
          (separated.trans_le bound)
        simp [out.not_gt]
      rcases mergedMarks with marks | marks <;> rw [marks, List.filter_append, miss] <;> simp
  refine (RunConditions.iff_checks_against_lower _).mpr ⟨?_, ?_⟩
  · rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
    refine ⟨ln'.1, ⟨?_,rn'.2⟩, ?_⟩
    · exact fun hm => rn'.1 (mergedHeightR ▸ hm)
    · intro a am b bm eq
      obtain ⟨s, sm, rfl⟩ := List.mem_map.mp am
      rcases List.mem_cons.mp bm with eqM | old
      · exact neLeft s sm (eq.trans (eqM.trans mergedHeight))
      · obtain ⟨t, tm, same⟩ := List.mem_map.mp old
        exact distinct s sm t tm (eq.trans same.symm)
  · intro s sm
    rcases List.mem_append.mp sm with onLeft | onRight
    · have old := leftChecks s onLeft
      have filtered : RayDiagram.belowHeight (left ++ merged :: right) s.height =
          RayDiagram.belowHeight (left ++ [merged]) s.height ++ RayDiagram.belowHeight right s.height := by
        rw [show left ++ merged :: right = (left ++ [merged]) ++ right from by simp]
        exact List.filter_append _ _
      rw [filtered]
      apply old.append_of_no_cover (fun u um => List.all_eq_true.mp rc.ordered u
        (List.mem_cons_of_mem _ (mem_belowHeight.mp um).1))
      intro u um x _ hi
      exact covers_false_of_left (hi.trans_lt ((leftSide s onLeft).trans_lt
        (rightSide u (mem_belowHeight.mp um).1)))
    · rcases List.mem_cons.mp onRight with rfl | onRight
      · have cutL : RayDiagram.belowHeight (left ++ [l]) l.height = RayDiagram.belowHeight left l.height := by
          simp [RayDiagram.belowHeight, List.filter_append]
        have cutR : RayDiagram.belowHeight (r :: right) r.height = RayDiagram.belowHeight right r.height := by
          simp [RayDiagram.belowHeight]
        have whole : RayDiagram.belowHeight (left ++ merged :: right) merged.height =
            RayDiagram.belowHeight left l.height ++ RayDiagram.belowHeight right r.height := by
          simp [RayDiagram.belowHeight, List.filter_append, mergedHeight, height]
        rw [whole]
        exact spliceAcross_checks direction height leftTop rightTop
          (fun s sm => leftSide s (mem_belowHeight.mp sm).1)
          (fun s sm => rightSide s (mem_belowHeight.mp sm).1)
          (fun s sm => List.all_eq_true.mp lc.ordered s (List.mem_append_left _ (mem_belowHeight.mp sm).1))
          (fun s sm => List.all_eq_true.mp rc.ordered s (List.mem_cons_of_mem _ (mem_belowHeight.mp sm).1))
          (cutL ▸ lCheck l (by simp)) (cutR ▸ rCheck r (by simp))
      · have old := rightChecks s onRight
        rw [RayDiagram.belowHeight, List.filter_append]
        apply ChecksAgainst.swap_append
        apply old.append_of_no_cover (fun u um => List.all_eq_true.mp lc.ordered u
          (List.mem_append_left _ (mem_belowHeight.mp um).1))
        intro u um x lo _
        exact covers_false_of_right (((leftSide u (mem_belowHeight.mp um).1).trans_lt
          (rightSide s onRight)).trans_le lo)

/-- A horizontal extreme also satisfies the clear-end condition. -/
theorem RunConditions.splice_at_extremes {left right : List Run} {l r : Run}
    (lc : RunConditions (left ++ [l])) (rc : RunConditions (r :: right))
    (direction : l.forward = r.forward) (height : l.height = r.height)
    (separated : l.right < r.left)
    (leftSide : ∀ s ∈ left, s.right ≤ l.right)
    (rightSide : ∀ s ∈ right, r.left ≤ s.left)
    (distinct : ∀ a ∈ left, ∀ b ∈ right, a.height ≠ b.height) :
    RunConditions (left ++ Run.spliceAcross l r :: right) :=
  lc.splice_at_clear_ends rc direction height le_rfl separated leftSide
    (fun s sm => separated.trans_le (rightSide s sm))
    (fun s sm _ => leftSide s sm) (fun s sm _ => rightSide s sm) distinct

/-- Joining the highest runs across a horizontal gap preserves all the
run checks. This includes coverage and visible balance on both halves. -/
theorem RunConditions.splice_highest {left right : List Run} {l r : Run} {cut : Nat}
    (lc : RunConditions (left ++ [l])) (rc : RunConditions (r :: right))
    (direction : l.forward = r.forward) (height : l.height = r.height)
    (leftTop : l.right ≤ cut) (rightTop : cut < r.left)
    (leftSide : ∀ s ∈ left, s.right ≤ cut) (rightSide : ∀ s ∈ right, cut < s.left)
    (leftHigh : ∀ s ∈ left, s.height < l.height) (rightHigh : ∀ s ∈ right, s.height < r.height)
    (distinct : ∀ a ∈ left, ∀ b ∈ right, a.height ≠ b.height) :
    RunConditions (left ++ Run.spliceAcross l r :: right) :=
  lc.splice_at_clear_ends rc direction height leftTop rightTop leftSide rightSide
    (fun s sm greater => ((leftHigh s sm).not_gt greater).elim)
    (fun s sm greater => ((rightHigh s sm).not_gt greater).elim) distinct

/-- Relisting the runs preserves the conditions that do not depend
on traversal order. -/
theorem RunConditions.perm {runs other : List Run} (valid : RunConditions runs)
    (equiv : runs.Perm other) : RunConditions other := by
  have source {r : Run} (hr : r ∈ other) := equiv.mem_iff.mpr hr
  refine ⟨List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp valid.ordered r (source hr)),
    (equiv.map Run.height).nodup valid.heights, ?_, ?_⟩
  · have matched := valid.matched
    simp only [matchingRays, List.all_eq_true] at matched ⊢
    exact fun r hr m hm s hs => matched r (source hr) m hm s (source hs)
  · apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    rintro ⟨a, b⟩ gap
    cases covered : constrained other r a b
    · simp [covered]
    · have oldCovered := (constrained_iff _ _ _ _).mpr fun x lo hi => by
        obtain ⟨s, hs, h⟩ := (constrained_iff _ _ _ _).mp covered x lo hi
        exact ⟨s, source hs, h⟩
      have oldBalance := balance_of_balancedSegments valid.balanced (source hr) gap oldCovered
      have same : visibleBalance runs r a b = visibleBalance other r a b := by
        unfold visibleBalance
        rw [← (equiv.map (fun s => balanceWhere
          (fun (x, _) => a < x && x < b && visible other s r x) s.marks)).sum_eq]
        congr 1
        apply List.map_congr_left
        intro s _
        simp [visible, equiv.any_eq]
      simp [covered, ← same, oldBalance]

/-- The centerline geometry independent of its initial direction. -/
structure RunConnections (runs : List Run) : Prop where
  stations : (stationAbscissas runs).Nodup
  connectors : ∀ a b, (a, b) ∈ runs.zip runs.tail → joins runs a b = true
  marks : ∀ r ∈ runs, ∀ m ∈ r.marks, m.1 ∉ stationAbscissas runs

theorem RunConnections.of_check {runs : List Run} (checked : check runs = true) :
    RunConnections runs := by
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at simple
  exact ⟨simple.1.1.2, fun a b mem => simple.1.2 (a, b) mem, fun r hr m hm => by simpa using simple.2 r hr m hm⟩

theorem RunConnections.check {runs : List Run} (path : RunConnections runs) (conditions : RunConditions runs)
    (heading : (runs.head?.map Run.forward).getD false = true) : RayDiagram.check runs = true := by
  have nonempty : runs.isEmpty = false := by cases runs <;> simp_all
  have joined : (runs.zip runs.tail).all (fun (a,b) => joins runs a b) = true :=
    List.all_eq_true.mpr (fun p mem => path.connectors p.1 p.2 mem)
  have marks : (runs.all fun r => r.marks.all fun m => !(stationAbscissas runs).contains m.1) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro m hm
    simp [path.marks r hr m hm]
  simp [RayDiagram.check, simpleCenterline, nonempty, heading, conditions.ordered, conditions.heights,
    path.stations, joined, conditions.matched, conditions.balanced]
  exact fun r hr a b hm => path.marks r hr (a, b) hm

/-- Restricting the centerline to a prefix keeps its stations and
connectors valid. -/
theorem RunConnections.prefix {pre post : List Run} (path : RunConnections (pre ++ post)) :
    RunConnections pre := by
  have stations : (stationAbscissas pre).Sublist (stationAbscissas (pre ++ post)) := by
    cases pre with
    | nil => simp [stationAbscissas]
    | cons r rest =>
      change (r.start :: (r :: rest).map Run.finish).Sublist
        (r.start :: ((r :: rest) ++ post).map Run.finish)
      exact (List.sublist_append_left _ _ |>.map Run.finish).cons_cons _
  refine ⟨path.stations.sublist stations, ?_, ?_⟩
  · intro a b mem
    have edge : (a, b) ∈ (pre ++ post).zip (pre ++ post).tail := by
      clear path stations
      induction pre with
      | nil => simp at mem
      | cons r rest ih =>
        cases rest with
        | nil => simp at mem
        | cons q tail =>
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at mem ⊢
          exact mem.imp id ih
    have full := path.connectors a b edge
    simp only [joins, List.all_append, Bool.and_eq_true] at full ⊢
    exact ⟨full.1, full.2.1⟩
  · intro r hr m hm
    exact fun station => path.marks r (List.mem_append_left _ hr) m hm (stations.subset station)

/-- A nonempty prefix of a checked drawing remains checked if omitted
lower runs do not meet the intervals of retained runs. -/
theorem check_prefix_of_no_lower_overlap {pre post : List Run} (checked : check (pre ++ post) = true)
    (nonempty : pre ≠ [])
    (away : ∀ r ∈ pre, ∀ s ∈ post, s.height < r.height →
      s.right ≤ r.left ∨ r.right ≤ s.left) :
    check pre = true := by
  apply (RunConnections.of_check checked).prefix.check
    ((RunConditions.of_check checked).prefix_of_no_lower_overlap away)
  have old := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline, Bool.and_eq_true] at old
  have heading := old.1.1.1.1.1.2
  cases pre <;> simp_all

/-- A final run whose segments are all maximal can be
removed without changing the checks on the earlier runs. -/
theorem check_prefix_of_maximal_final_run {pre : List Run} {r : Run}
    (checked : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) : check pre = true := by
  apply check_prefix_of_no_lower_overlap checked nonempty
  intro q qm s sm lower
  have same : s = r := List.mem_singleton.mp sm
  subst s
  by_contra overlap
  have intersects : r.left < q.right ∧ q.left < r.right := by
    simpa only [not_or, Nat.not_le, and_comm] using overlap
  let x := max q.left r.left
  have qr : x < q.right := max_lt
    (q.start_ne_finish (List.all_eq_true.mp (ordered_of_check checked) q (List.mem_append_left _ qm))
      |> fun ne => by simp [Run.left, Run.right, Nat.min_def, Nat.max_def]; split <;> omega)
    intersects.1
  obtain ⟨a, b, piece, left, right⟩ :=
    q.segment_covering_unit (x := x) (le_max_left ..) qr
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r (List.mem_append_right _ (by simp))
  have nontrivial : r.left < r.right := by
    have ne := r.start_ne_finish ordered
    simp only [Run.left, Run.right, Nat.min_def, Nat.max_def]
    split <;> omega
  obtain ⟨u, v, reaches, first, last⟩ :=
    r.segment_covering_unit (x := x) (le_max_right ..) (max_lt intersects.2 nontrivial)
  let low : Segment (pre ++ [r]) := ⟨r, u, v, List.mem_append_right _ (by simp), reaches⟩
  let high : Segment (pre ++ [r]) := ⟨q, a, b, List.mem_append_left _ qm, piece⟩
  have meets : low.Overlaps high := ⟨first.trans_lt right, left.trans_lt last⟩
  have own := Segment.Within.of_overlap (show low.height ≤ high.height from lower.le) meets
  have eq := maximal low rfl high own
  exact lower.ne (congrArg Segment.height eq)

/-- A terminal unmarked run whose sole segment is maximal can be
removed without changing the checks on the earlier runs. -/
theorem check_prefix_of_top_terminal_run {pre : List Run} {r : Run}
    (checked : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (_unmarked : r.marks = [])
    (maximal : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop) : check pre = true :=
  check_prefix_of_maximal_final_run checked nonempty maximal

namespace Segment

variable {pre post : List Run}

/-- Regard a segment of a prefix as a segment of the whole drawing. -/
def ofPrefix (s : Segment pre) : Segment (pre ++ post) :=
  ⟨s.run, s.left, s.right, List.mem_append_left _ s.runMem, s.segmentMem⟩

/-- Restrict a segment whose run survives in the prefix. -/
def toPrefix (s : Segment (pre ++ post)) (kept : s.run ∈ pre) : Segment pre :=
  ⟨s.run, s.left, s.right, kept, s.segmentMem⟩

@[simp] theorem ofPrefix_toPrefix (s : Segment (pre ++ post)) (kept : s.run ∈ pre) :
    (s.toPrefix kept).ofPrefix = s := by cases s; rfl

@[simp] theorem toPrefix_ofPrefix (s : Segment pre) :
    (s.ofPrefix (post := post)).toPrefix s.runMem = s := by cases s; rfl

/-- Removing maximal segments preserves all containment relations
between the surviving segments. -/
theorem within_ofPrefix_iff
    (maximal : ∀ s : Segment (pre ++ post), s.run ∈ post → s.IsTop)
    (a b : Segment pre) :
    (a.ofPrefix (post := post)).Within b.ofPrefix ↔ a.Within b := by
  constructor
  · intro whole
    have reverse := whole.symm
    have kept {s : Segment (pre ++ post)} (hb : s.height ≤ b.height)
        (path : Relation.ReflTransGen (OverlapsBelow b.height) b.ofPrefix s) : s.run ∈ pre := by
      rcases List.mem_append.mp s.runMem with inPrefix | omitted
      · exact inPrefix
      · have toB : s.Within b.ofPrefix := (show ConnectedBelow b.height b.ofPrefix s from
          ⟨le_rfl, hb, path⟩).symm
        exact (maximal s omitted _ toB).symm ▸ b.runMem
    have shorten {s : Segment (pre ++ post)}
        (path : Relation.ReflTransGen (OverlapsBelow b.height) b.ofPrefix s) (hs : s.height ≤ b.height) :
        Relation.ReflTransGen (OverlapsBelow b.height) b (s.toPrefix (kept hs path)) := by
      induction path with
      | refl => exact .refl
      | tail p edge ih => exact (ih edge.1).tail edge
    exact (show ConnectedBelow b.height b a from
      ⟨le_rfl, reverse.2.1, shorten reverse.2.2 reverse.2.1⟩).symm
  · intro short
    exact ⟨short.1, short.2.1,
      Relation.ReflTransGen.lift (ofPrefix (post := post)) (fun _ _ edge => edge) a b short.2.2⟩

/-- If the removed segments are maximal and at the same height,
their lower components become maximal components of the prefix. -/
theorem topComponent_prefix_eq_iff_connected_below_root_of_maximal_suffix
    {root : Segment (pre ++ post)} (maximal : root.IsTop) (removed : root.run ∉ pre)
    (maximalSuffix : ∀ s : Segment (pre ++ post), s.run ∈ post → s.IsTop)
    (sameHeight : ∀ s : Segment (pre ++ post), s.run ∈ post → s.height = root.height)
    (whole : check (pre ++ post) = true) (checked : check pre = true)
    {a b : Segment pre} (under : (a.ofPrefix (post := post)).Within root) :
    topComponent checked a = topComponent checked b ↔
      ConnectedBelow (root.height - 1) (a.ofPrefix (post := post)) b.ofPrefix := by
  constructor
  · intro same
    obtain ⟨c, ac, bc⟩ := (topComponent_eq_iff_common_container checked).mp same
    have global (p : Segment pre) (here : p.Within c) :
        (p.ofPrefix (post := post)).Within c.ofPrefix :=
      (within_ofPrefix_iff maximalSuffix p c).mpr here
    have toward : (c.ofPrefix (post := post)).Within root :=
      ((global a ac).containers_chain under).resolve_right (fun outside =>
        removed ((maximal _ outside).symm ▸ c.runMem))
    have lower := lt_of_le_of_ne toward.height_le (fun eq =>
      removed ((toward.eq_of_height_eq whole eq) ▸ c.runMem))
    have path := ConnectedBelow.trans (global a ac) (global b bc).symm
    change c.height < root.height at lower
    exact path.mono (show c.height ≤ root.height - 1 by omega)
  · intro connected
    have kept {s : Segment (pre ++ post)} (low : s.height ≤ root.height - 1) : s.run ∈ pre := by
      have rootPositive : 0 < root.height := by
        have ne : (a.ofPrefix (post := post)) ≠ root := fun eq => removed (eq ▸ a.runMem)
        exact Nat.zero_lt_of_lt (lt_of_le_of_ne under.height_le
          (fun eq => ne (under.eq_of_height_eq whole eq)))
      exact (List.mem_append.mp s.runMem).resolve_right (fun hm => by
        have eq := sameHeight s hm
        omega)
    have surviving {s : Segment (pre ++ post)}
        (path : Relation.ReflTransGen (OverlapsBelow (root.height - 1)) a.ofPrefix s)
        (low : s.height ≤ root.height - 1) :
        topComponent checked a = topComponent checked (s.toPrefix (kept low)) := by
      induction path with
      | refl => rfl
      | @tail u v _ edge ih =>
        let source := u.toPrefix (kept edge.1)
        let into := v.toPrefix (kept edge.2.1)
        have overlap : source.Overlaps into := edge.2.2
        have next : topComponent checked source = topComponent checked into := by
          apply (topComponent_eq_iff_common_container checked).mpr
          rcases le_total u.height v.height with le | ge
          · exact ⟨into, Within.of_overlap le overlap, Within.refl _⟩
          · exact ⟨source, Within.refl _, Within.of_overlap ge overlap.symm⟩
        exact (ih edge.1).trans next
    exact surviving connected.2.2 connected.2.1

/-- If the only removed segment is a maximal root, its lower
components become the maximal components of the surviving prefix. -/
theorem topComponent_prefix_eq_iff_connected_below_root
    {root : Segment (pre ++ post)} (maximal : root.IsTop) (removed : root.run ∉ pre)
    (onlyRoot : ∀ s : Segment (pre ++ post), s.run ∈ post → s = root)
    (whole : check (pre ++ post) = true) (checked : check pre = true)
    {a b : Segment pre} (under : (a.ofPrefix (post := post)).Within root) :
    topComponent checked a = topComponent checked b ↔
      ConnectedBelow (root.height - 1) (a.ofPrefix (post := post)) b.ofPrefix :=
  topComponent_prefix_eq_iff_connected_below_root_of_maximal_suffix maximal removed
    (fun s mem => onlyRoot s mem ▸ maximal) (fun s mem => congrArg Segment.height (onlyRoot s mem))
    whole checked under

end Segment

private theorem zip_tail_at_shared {α : Type*} (left right : List α) (m : α) :
    (left ++ m :: right).zip (left ++ m :: right).tail =
      (left ++ [m]).zip (left ++ [m]).tail ++ (m :: right).zip (m :: right).tail := by
  induction left with
  | nil => simp
  | cons a left ih =>
    cases left <;> simp_all

private theorem fst_mem_of_zip_tail_snoc {α : Type*} {before : List α} {m a b : α}
    (mem : (a, b) ∈ (before ++ [m]).zip (before ++ [m]).tail) : a ∈ before := by
  induction before with
  | nil => simp at mem
  | cons p before ih =>
    cases before with
    | nil => simp_all
    | cons q rest =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      exact mem.elim (fun h => List.mem_cons.mpr (Or.inl h.1)) (fun h => List.mem_cons_of_mem _ (ih h))

private theorem station_bounds {runs : List Run} {x : Nat} (mem : x ∈ stationAbscissas runs) :
    ∃ s ∈ runs, s.left ≤ x ∧ x ≤ s.right := by
  cases runs with
  | nil => simp [stationAbscissas] at mem
  | cons r later =>
    simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.singleton_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨r, List.mem_cons_self, min_le_left .., le_max_left ..⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp mem
      exact ⟨s, hs, min_le_right .., le_max_right ..⟩

private theorem joins_of_splice_replacement {old combined : List Run} {u v U V : Run}
    (joined : joins old u v = true)
    (finish : U.finish = u.finish) (start : V.start = v.start)
    (forwardU : U.forward = u.forward) (forwardV : V.forward = v.forward)
    (heightU : U.height = u.height) (heightV : V.height = v.height)
    (clear : ∀ s ∈ combined, (∃ t ∈ old, s.height = t.height ∧ s.covers u.finish = t.covers u.finish) ∨
      max u.height v.height ≤ s.height ∨ s.covers u.finish = false) :
    joins combined U V = true := by
  simp only [joins, Bool.and_eq_true] at joined ⊢
  refine ⟨⟨by rw [finish, start]; exact joined.1.1, by rw [forwardU, forwardV]; exact joined.1.2⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  rw [heightU, heightV, finish]
  rcases clear s hs with ⟨t, mem, sameHeight, sameCover⟩ | highest | away
  · simpa only [sameHeight, sameCover] using List.all_eq_true.mp joined.2 t mem
  · simp [highest.not_gt]
  · simp [away]

private theorem RunConnections.splice_of_local_agreement {before after : List Run} {a b : Run}
    (leftPath : RunConnections (before ++ [a])) (rightPath : RunConnections (b :: after))
    (leftOrdered : (before ++ [a]).all Run.wellOrdered = true)
    (rightOrdered : (b :: after).all Run.wellOrdered = true)
    (height : a.height = b.height)
    (directions : a.forward = b.forward) (mergedDirection : (a.splice b).forward = a.forward)
    (leftNe : ∀ s ∈ before, s ≠ a) (rightNe : ∀ s ∈ after, s ≠ b)
    (leftClear : ∀ u v, (u,v) ∈ (before ++ [a]).zip (before ++ [a]).tail →
      max u.height v.height ≤ (a.splice b).height ∨ (a.splice b).covers u.finish = a.covers u.finish)
    (rightClear : ∀ u v, (u,v) ∈ (b :: after).zip (b :: after).tail →
      max u.height v.height ≤ (a.splice b).height ∨ (a.splice b).covers u.finish = b.covers u.finish)
    (apart : ∀ u ∈ before ++ [a], ∀ v ∈ b :: after, ∀ x,
      u.left ≤ x → x ≤ u.right → v.left ≤ x → x ≤ v.right → False) :
    RunConnections (before ++ a.splice b :: after) := by
  let m := a.splice b
  let left := before ++ [a]
  let right := b :: after
  let combined := before ++ m :: after
  have counts : stationAbscissas combined =
      (stationAbscissas left).dropLast ++ (stationAbscissas right).tail := by
    cases before with
    | nil => simp [stationAbscissas, combined, left, right, m, Run.splice]
    | cons s rest =>
      simp [stationAbscissas, combined, left, right, m, Run.splice, List.map_append]
      have eq : (s.finish :: (rest.map Run.finish ++ [a.finish])).dropLast =
          s.finish :: rest.map Run.finish := by
        rw [← List.cons_append, List.dropLast_append_cons]
        simp
      rw [eq, List.cons_append]
  have stationsApart {x} (xl : x ∈ stationAbscissas left) (xr : x ∈ stationAbscissas right) : False := by
    obtain ⟨u, hu, uL, uR⟩ := station_bounds xl
    obtain ⟨v, hv, vL, vR⟩ := station_bounds xr
    exact apart u hu v hv x uL uR vL vR
  refine ⟨?_, ?_, ?_⟩
  · change (stationAbscissas combined).Nodup
    rw [counts, List.nodup_append]
    exact ⟨leftPath.stations.sublist (List.dropLast_sublist _), rightPath.stations.sublist (List.tail_sublist _),
      fun _ hx _ hy eq => stationsApart ((List.dropLast_sublist _).subset hx)
        ((List.tail_sublist _).subset (by simpa only [eq] using hy))⟩
  · intro u v mem
    change (u, v) ∈ combined.zip combined.tail at mem
    rw [show combined = before ++ m :: after from rfl, zip_tail_at_shared] at mem
    rcases List.mem_append.mp mem with onLeft | onRight
    · let replace (s : Run) := if s = a then m else s
      have mapBefore : before.map replace = before := by
        conv_rhs => rw [← List.map_id before]
        apply List.map_congr_left
        exact fun s hs => ite_eq_right (leftNe s hs)
      have mapped : left.map replace = before ++ [m] := by simp [left, mapBefore, replace]
      rw [← mapped, ← List.map_tail, List.zip_map] at onLeft
      obtain ⟨⟨p, q⟩, old, eq⟩ := List.mem_map.mp onLeft
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have pBefore := fst_mem_of_zip_tail_snoc old
      have pe := leftNe p pBefore
      apply joins_of_splice_replacement (leftPath.connectors p q old)
        (by simp [replace, pe]) (by by_cases e : q = a <;> simp [replace, m, e, Run.splice])
        (by simp [replace, pe]) (by by_cases e : q = a <;> simp [replace, e, m, mergedDirection])
        (by simp [replace, pe]) (by by_cases e : q = a <;> simp [replace, m, e, Run.splice])
      intro s mem
      change s ∈ before ++ m :: after at mem
      rcases List.mem_append.mp mem with h | h
      · exact Or.inl ⟨s, List.mem_append_left _ h, rfl, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact (leftClear p q old).elim (fun h => Or.inr (Or.inl h))
            (fun h => Or.inl ⟨a, by simp, rfl, h⟩)
        · apply Or.inr ∘ Or.inr
          apply Bool.eq_false_iff.mpr
          intro cover
          have ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp cover
          exact apart p (List.of_mem_zip old).1 s (List.mem_cons_of_mem _ h) p.finish
            (min_le_right ..) (le_max_right ..) (of_decide_eq_true lo) (of_decide_eq_true hi)
    · let replace (s : Run) := if s = b then m else s
      have mapAfter : after.map replace = after := by
        conv_rhs => rw [← List.map_id after]
        apply List.map_congr_left
        exact fun s hs => ite_eq_right (rightNe s hs)
      have mapped : right.map replace = m :: after := by simp [right, mapAfter, replace]
      rw [← mapped, ← List.map_tail, List.zip_map] at onRight
      obtain ⟨⟨p, q⟩, old, eq⟩ := List.mem_map.mp onRight
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have qAfter : q ∈ after := (List.of_mem_zip old).2
      have qe := rightNe q qAfter
      apply joins_of_splice_replacement (rightPath.connectors p q old)
        (by by_cases e : p = b <;> simp [replace, m, e, Run.splice]) (by simp [replace, qe])
        (by by_cases e : p = b <;> simp [replace, m, e, mergedDirection, directions]) (by simp [replace, qe])
        (by by_cases e : p = b <;> simp [replace, m, e, Run.splice, height]) (by simp [replace, qe])
      intro s mem
      change s ∈ before ++ m :: after at mem
      rcases List.mem_append.mp mem with h | h
      · apply Or.inr ∘ Or.inr
        apply Bool.eq_false_iff.mpr
        intro cover
        have ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp cover
        exact apart s (List.mem_append_left _ h) p (List.of_mem_zip old).1 p.finish
          (of_decide_eq_true lo) (of_decide_eq_true hi) (min_le_right ..) (le_max_right ..)
      · rcases List.mem_cons.mp h with rfl | h
        · exact (rightClear p q old).elim (fun h => Or.inr (Or.inl h))
            (fun h => Or.inl ⟨b, by simp, height, h⟩)
        · exact Or.inl ⟨s, List.mem_cons_of_mem _ h, rfl, rfl⟩
  · intro s hs mark hm hstation
    change mark.1 ∈ stationAbscissas combined at hstation
    rw [counts] at hstation
    have stations : mark.1 ∈ stationAbscissas left ∨ mark.1 ∈ stationAbscissas right :=
      (List.mem_append.mp hstation).imp (fun h => (List.dropLast_sublist _).subset h) (fun h => (List.tail_sublist _).subset h)
    have markOrigin : (∃ t ∈ left, mark ∈ t.marks) ∨ ∃ t ∈ right, mark ∈ t.marks := by
      rcases List.mem_append.mp hs with hl | hr
      · exact Or.inl ⟨s, List.mem_append_left _ hl, hm⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (List.mem_append.mp hm).imp (fun h => ⟨a, by simp [left], h⟩) (fun h => ⟨b, by simp [right], h⟩)
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hr, hm⟩
    rcases markOrigin with ⟨t, ht, hmark⟩ | ⟨t, ht, hmark⟩ <;> rcases stations with hl | hr
    · exact leftPath.marks t ht mark hmark hl
    · obtain ⟨s, hs, lo, hi⟩ := station_bounds hr
      have inside := t.mark_inside (List.all_eq_true.mp leftOrdered t ht) hmark
      exact apart t ht s hs mark.1 inside.1.le inside.2.le lo hi
    · obtain ⟨s, hs, lo, hi⟩ := station_bounds hl
      have inside := t.mark_inside (List.all_eq_true.mp rightOrdered t ht) hmark
      exact apart s hs t ht mark.1 lo hi inside.1.le inside.2.le
    · exact rightPath.marks t ht mark hmark hr

/-- Continuing the highest run from one part to another preserves the
centerline conditions when the two original parts have disjoint spans. -/
theorem RunConnections.splice {before after : List Run} {a b : Run}
    (leftPath : RunConnections (before ++ [a])) (rightPath : RunConnections (b :: after))
    (leftOrdered : (before ++ [a]).all Run.wellOrdered = true)
    (rightOrdered : (b :: after).all Run.wellOrdered = true)
    (height : a.height = b.height)
    (directions : a.forward = b.forward) (mergedDirection : (a.splice b).forward = a.forward)
    (leftHigh : ∀ s ∈ before, s.height < a.height) (rightHigh : ∀ s ∈ after, s.height < b.height)
    (apart : ∀ u ∈ before ++ [a], ∀ v ∈ b :: after, ∀ x,
      u.left ≤ x → x ≤ u.right → v.left ≤ x → x ≤ v.right → False) :
    RunConnections (before ++ a.splice b :: after) := by
  have leftLe (u) (hu : u ∈ before ++ [a]) : u.height ≤ a.height := by
    rcases List.mem_append.mp hu with hu | eq
    · exact (leftHigh u hu).le
    · rw [List.mem_singleton.mp eq]
  have rightLe (u) (hu : u ∈ b :: after) : u.height ≤ b.height := by
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · exact (rightHigh u hu).le
  exact leftPath.splice_of_local_agreement rightPath leftOrdered rightOrdered height directions mergedDirection
    (fun s sm eq => (leftHigh s sm).ne (congrArg Run.height eq))
    (fun s sm eq => (rightHigh s sm).ne (congrArg Run.height eq))
    (fun _ _ mem => Or.inl (max_le (leftLe _ (List.of_mem_zip mem).1)
      (leftLe _ (List.mem_of_mem_tail (List.of_mem_zip mem).2))))
    (fun _ _ mem => Or.inl (height.symm ▸ max_le (rightLe _ (List.of_mem_zip mem).1)
      (rightLe _ (List.mem_of_mem_tail (List.of_mem_zip mem).2)))) apart

private theorem splice_join_coverage {runs : List Run} {old merged : Run}
    (path : RunConnections runs) (height : merged.height = old.height)
    (agree : ∀ s ∈ runs, old.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
      merged.covers x = old.covers x)
    {u v : Run} (adjacent : (u,v) ∈ runs.zip runs.tail) :
    max u.height v.height ≤ merged.height ∨ merged.covers u.finish = old.covers u.finish := by
  by_cases lower : max u.height v.height ≤ merged.height
  · exact Or.inl lower
  apply Or.inr
  have higher : old.height < u.height ∨ old.height < v.height := by omega
  obtain ⟨um,vm⟩ := List.of_mem_zip adjacent
  rcases higher with high | high
  · exact agree u um high _ (min_le_right _ _) (le_max_right _ _)
  · have same := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (path.connectors u v adjacent)).1).1
    have eq : u.finish = v.start := of_decide_eq_true same
    rw [eq]
    exact agree v (List.mem_of_mem_tail vm) high _ (min_le_left _ _) (le_max_left _ _)

/-- Two diagrams can join across a horizontal gap when their joining
runs can extend to it without entering any higher run on their side. -/
theorem check_splice_at_clear_ends {before after : List Run} {a b : Run} {cut : Nat}
    (checked : check (before ++ [a]) = true)
    (rightRuns : RunConditions (b :: after)) (rightPath : RunConnections (b :: after))
    (direction : a.forward = b.forward) (height : a.height = b.height)
    (firstSide : ∀ s ∈ before ++ [a], if a.forward then s.right ≤ cut else cut < s.left)
    (secondSide : ∀ s ∈ b :: after, if a.forward then cut < s.left else s.right ≤ cut)
    (firstClear : ∀ s ∈ before, a.height < s.height →
      if a.forward then s.right ≤ a.right else a.left ≤ s.left)
    (secondClear : ∀ s ∈ after, b.height < s.height →
      if a.forward then b.left ≤ s.left else s.right ≤ b.right)
    (distinct : ∀ s ∈ before, ∀ t ∈ after, s.height ≠ t.height) :
    check (before ++ a.splice b :: after) = true := by
  let merged := a.splice b
  have oldHeading : ((before ++ [a]).head?.map Run.forward).getD false = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have leftRuns := RunConditions.of_check checked
  have leftPath := RunConnections.of_check checked
  have beforeNe (s : Run) (sm : s ∈ before) : s ≠ a := by
    intro eq
    subst s
    have nd := List.nodup_append.mp (by simpa only [List.map_append,List.map_singleton] using leftRuns.heights)
    exact nd.2.2 _ (List.mem_map_of_mem sm) _ List.mem_cons_self rfl
  have afterNe (s : Run) (sm : s ∈ after) : s ≠ b := by
    intro eq
    subst s
    have nd := List.nodup_cons.mp (by simpa only [List.map_cons] using rightRuns.heights)
    exact nd.1 (List.mem_map_of_mem sm)
  have finish (heading : merged.forward = a.forward)
      (apart : ∀ u ∈ before ++ [a], ∀ v ∈ b :: after, ∀ x,
        u.left ≤ x → x ≤ u.right → v.left ≤ x → x ≤ v.right → False)
      (sameA : ∀ s ∈ before, a.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
        merged.covers x = a.covers x)
      (sameB : ∀ s ∈ after, b.height < s.height → ∀ x, s.left ≤ x → x ≤ s.right →
        merged.covers x = b.covers x)
      (conditions : RunConditions (before ++ merged :: after)) :
      check (before ++ merged :: after) = true := by
    have clearLeft (s : Run) (sm : s ∈ before ++ [a]) (high : a.height < s.height) :=
      (List.mem_append.mp sm).elim (fun h => sameA s h high)
        (fun h => ((lt_irrefl _) (List.mem_singleton.mp h ▸ high)).elim)
    have clearRight (s : Run) (sm : s ∈ b :: after) (high : b.height < s.height) :=
      (List.mem_cons.mp sm).elim (fun h => ((lt_irrefl _) (h ▸ high)).elim) (fun h => sameB s h high)
    apply (leftPath.splice_of_local_agreement rightPath leftRuns.ordered rightRuns.ordered height direction heading
      beforeNe afterNe
      (fun _ _ pair => splice_join_coverage (old := a) (merged := merged) leftPath rfl clearLeft pair)
      (fun _ _ pair => splice_join_coverage (old := b) (merged := merged) rightPath height clearRight pair) apart).check conditions
    change (a.splice b).forward = a.forward at heading
    cases before <;> simpa [merged, heading] using oldHeading
  cases forward : a.forward
  · have bw : b.forward = false := direction.symm.trans forward
    simp only [forward, Bool.false_eq_true, ↓reduceIte] at firstSide secondSide firstClear secondClear
    have boundA := firstSide a (by simp)
    have boundB := secondSide b (by simp)
    have apart := boundB.trans_lt boundA
    have mEq : b.spliceAcross a = merged := by simp [merged, Run.spliceAcross, bw]
    obtain ⟨left,right,heading⟩ := spliceAcross_left_right direction.symm apart
    rw [mEq] at left right heading
    rw [← direction] at heading
    have lc : RunConditions (after ++ [b]) :=
      rightRuns.perm (by simpa only [List.append_nil] using
        (List.perm_middle (a := b) (l₁ := after) (l₂ := [])).symm)
    have rc : RunConditions (a :: before) :=
      leftRuns.perm (by simpa only [List.append_nil] using (List.perm_middle (a := a) (l₁ := before) (l₂ := [])))
    have conditions := lc.splice_at_clear_ends rc direction.symm height.symm boundB boundA
      (fun s sm => secondSide s (List.mem_cons_of_mem _ sm))
      (fun s sm => firstSide s (List.mem_append_left _ sm))
      secondClear firstClear (fun s hs t ht => (distinct t ht s hs).symm)
    rw [mEq] at conditions
    have swap : List.Perm (after ++ merged :: before) (before ++ merged :: after) :=
      List.perm_middle.trans ((List.Perm.cons _ List.perm_append_comm).trans List.perm_middle.symm)
    apply finish heading (fun s sm t tm x sx _ _ xt =>
      (firstSide s sm).not_ge (sx.trans (xt.trans (secondSide t tm)))) _ _ (conditions.perm swap)
    · intro s sm high x lo hi
      have bound := (firstClear s sm high).trans lo
      have lower := (show b.left ≤ b.right from min_le_max).trans (apart.le.trans bound)
      simp [Run.covers, left, right, bound, lower]
    · intro s sm high x lo hi
      have bound := hi.trans (secondClear s sm high)
      have upper := bound.trans (apart.le.trans (show a.left ≤ a.right from min_le_max))
      simp [Run.covers, left, right, bound, upper]
  · simp only [forward, ↓reduceIte] at firstSide secondSide firstClear secondClear
    have boundA := firstSide a (by simp)
    have boundB := secondSide b (by simp)
    have apart := boundA.trans_lt boundB
    have mEq : a.spliceAcross b = merged := by simp [merged, Run.spliceAcross, forward]
    obtain ⟨left,right,heading⟩ := spliceAcross_left_right direction apart
    rw [mEq] at left right heading
    have conditions := leftRuns.splice_at_clear_ends rightRuns direction height boundA boundB
      (fun s sm => firstSide s (List.mem_append_left _ sm))
      (fun s sm => secondSide s (List.mem_cons_of_mem _ sm)) firstClear secondClear distinct
    rw [mEq] at conditions
    apply finish heading (fun s sm t tm x _ xs tx _ =>
      (secondSide t tm).not_ge (tx.trans (xs.trans (firstSide s sm)))) _ _ conditions
    · intro s sm high x lo hi
      have bound := hi.trans (firstClear s sm high)
      have upper := bound.trans (apart.le.trans (show b.left ≤ b.right from min_le_max))
      simp [Run.covers, left, right, bound, upper]
    · intro s sm high x lo hi
      have bound := (secondClear s sm high).trans lo
      have lower := (show a.left ≤ a.right from min_le_max).trans (apart.le.trans bound)
      simp [Run.covers, left, right, bound, lower]

/-- The highest runs satisfy the clearance condition on both sides. -/
theorem check_splice_highest {before after : List Run} {a b : Run} {cut : Nat}
    (checked : check (before ++ [a]) = true)
    (rightRuns : RunConditions (b :: after)) (rightPath : RunConnections (b :: after))
    (direction : a.forward = b.forward) (height : a.height = b.height)
    (firstSide : ∀ s ∈ before ++ [a], if a.forward then s.right ≤ cut else cut < s.left)
    (secondSide : ∀ s ∈ b :: after, if a.forward then cut < s.left else s.right ≤ cut)
    (leftHigh : ∀ s ∈ before, s.height < a.height) (rightHigh : ∀ s ∈ after, s.height < b.height)
    (distinct : ∀ s ∈ before, ∀ t ∈ after, s.height ≠ t.height) :
    check (before ++ a.splice b :: after) = true :=
  check_splice_at_clear_ends checked rightRuns rightPath direction height firstSide secondSide
    (fun s sm high => ((leftHigh s sm).not_gt high).elim)
    (fun s sm high => ((rightHigh s sm).not_gt high).elim) distinct

/-- Separated drawings can join along the runs at their facing horizontal extremes. -/
theorem check_splice_at_extremes {before after : List Run} {a b : Run}
    (checked : check (before ++ [a]) = true)
    (rightRuns : RunConditions (b :: after)) (rightPath : RunConnections (b :: after))
    (direction : a.forward = b.forward) (height : a.height = b.height)
    (apart : if a.forward then a.right < b.left else b.right < a.left)
    (firstSide : ∀ s ∈ before, if a.forward then s.right ≤ a.right else a.left ≤ s.left)
    (secondSide : ∀ s ∈ after, if a.forward then b.left ≤ s.left else s.right ≤ b.right)
    (distinct : ∀ s ∈ before, ∀ t ∈ after, s.height ≠ t.height) :
    check (before ++ a.splice b :: after) = true := by
  let cut := if a.forward then a.right else b.right
  have leftBound (s : Run) (sm : s ∈ before ++ [a]) :
      if a.forward then s.right ≤ cut else cut < s.left := by
    rcases List.mem_append.mp sm with earlier | equal
    · have bound := firstSide s earlier
      cases dir : a.forward <;> simp [cut, dir] at apart bound ⊢ <;> omega
    · rw [List.mem_singleton.mp equal]
      cases dir : a.forward
      · simpa [cut, dir] using apart
      · simp [cut, dir]
  have rightBound (s : Run) (sm : s ∈ b :: after) :
      if a.forward then cut < s.left else s.right ≤ cut := by
    rcases List.mem_cons.mp sm with rfl | later
    · cases dir : a.forward
      · simp [cut, dir]
      · simpa [cut, dir] using apart
    · have bound := secondSide s later
      cases dir : a.forward <;> simp [cut, dir] at apart bound ⊢ <;> omega
  exact check_splice_at_clear_ends checked rightRuns rightPath direction height leftBound rightBound
    (fun s sm _ => firstSide s sm) (fun s sm _ => secondSide s sm) distinct

end MapFolding.RayDiagram
