import MapFolding.ValleyContinuation

/-! The matching conditions for a valley followed by one east turn.
In the nested drawing, the central ascent sees the final descent and the exposed floor. -/

namespace MapFolding.RayMatching

private theorem annotate_after_balance (offset : Int) (gap tail : List Ray) :
    (annotate (offset + balance gap) tail).Sublist (annotate offset (gap ++ tail)) := by
  induction gap generalizing offset with
  | nil => simp [balance]
  | cons ray gap ih =>
    simpa only [List.cons_append,annotate,balance,← Int.add_assoc] using
      (ih (offset + ray.turn)).cons (offset,ray)

private theorem annotate_balanced_insertion (offset : Int) (pre gap tail : List Ray)
    (zero : balance gap = 0) :
    (annotate offset (pre ++ tail)).Sublist (annotate offset (pre ++ gap ++ tail)) := by
  induction pre generalizing offset with
  | nil => simpa [zero] using annotate_after_balance offset gap tail
  | cons r pre ih =>
    simp only [List.cons_append,annotate]
    exact (ih (offset + r.turn)).cons_cons (offset,r)

/-- Inserting a ray sequence of net balance zero anywhere in the lower
word preserves an existing match and both boundary balances. -/
theorem Arrangable.insert_balanced_bottom {left right : Int} {upper pre gap tail : List Ray}
    (fit : Arrangable left right upper (pre ++ tail)) (zero : balance gap = 0) :
    Arrangable left right upper (pre ++ gap ++ tail) := by
  have h := (check_iff left right upper (pre ++ tail)).mpr fit
  simp only [check,Bool.and_eq_true,List.isSublist_iff_sublist,decide_eq_true_eq] at h
  apply (check_iff _ _ _ _).mp
  simp only [check,Bool.and_eq_true,List.isSublist_iff_sublist,decide_eq_true_eq]
  exact ⟨h.1.trans (annotate_balanced_insertion 0 pre gap tail zero),
    by simpa only [balance_append,zero,Int.add_zero] using h.2⟩

/-- The matched window can start and end at its first and last matched rays.
The removed prefix has balance zero, and the removed suffix has the original right balance. -/
theorem Arrangable.trim_end_gaps {top lower : List Ray} {v : Int}
    (fit : Arrangable 0 v top lower) (marked : top ≠ []) :
    ∃ pre core post : List Ray, lower = pre ++ core ++ post ∧
      balance pre = 0 ∧ balance post = v ∧
      ((∃ r, top = [r] ∧ core = [r]) ∨
        ∃ first middle last between, top = first :: middle ++ [last] ∧
          core = first :: between ++ [last] ∧ Arrangable 0 0 middle between) := by
  cases fit with
  | done _ => exact (marked rfl).elim
  | @matchRay _ _ first tail pre rest preZero inner =>
    cases tail with
    | nil =>
      cases inner with
      | done tailZero =>
        exact ⟨pre,[first],rest,by simp [List.append_assoc],preZero,by simpa using tailZero,
          Or.inl ⟨first,rfl,rfl⟩⟩
    | cons next tail =>
      cases read : (next :: tail).reverse with
      | nil => simp at read
      | cons last middleReverse =>
        have reversed := inner.reverse
        rw [read] at reversed
        generalize rev : rest.reverse = lower at reversed
        cases reversed with
        | @matchRay _ _ _ _ post betweenReverse postZero between =>
          have topEq : next :: tail = middleReverse.reverse ++ [last] := by
            simpa [List.reverse_cons] using congrArg List.reverse read
          have lowerEq : rest = betweenReverse.reverse ++ last :: post.reverse := by
            simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse rev
          refine ⟨pre, first :: betweenReverse.reverse ++ [last],post.reverse,?_,preZero,
            by simpa [balance_reverse] using postZero,Or.inr ⟨first,middleReverse.reverse,last,
              betweenReverse.reverse,congrArg (List.cons first) topEq,rfl,between.reverse⟩⟩
          simp [lowerEq,List.append_assoc]

/-- End a nonempty match at its last paired lower ray. Every gap in the
retained prefix keeps its balance, and the final gap is empty. -/
theorem Arrangable.prefix_ending_at_match {left right : Int} {upper lower : List Ray}
    (fits : Arrangable left right upper lower) (nonempty : upper ≠ []) :
    ∃ (before : List Ray) (ray : Ray) (after : List Ray), lower = (before ++ [ray]) ++ after ∧
      Arrangable left 0 upper (before ++ [ray]) := by
  induction fits with
  | done _ => exact (nonempty rfl).elim
  | @matchRay left right ray upper gap tail lead fits ih =>
    cases upper with
    | nil => exact ⟨gap,ray,tail,by simp [List.append_assoc],
        .matchRay lead (.done (by simp [balance]))⟩
    | cons r rest =>
      obtain ⟨before,last,after,split,prefixFit⟩ := ih (by simp)
      refine ⟨gap ++ ray :: before,last,after,?_,?_⟩
      · simp only [split,List.append_assoc,List.cons_append]
      · simpa only [List.append_assoc,List.cons_append] using
          (Arrangable.matchRay (r := ray) lead prefixFit)

/-- Retain the lower prefix through the last match, in reverse order. -/
theorem Arrangable.reverse_matches_suffix {net : Int} {upper lower : List Ray}
    (fits : Arrangable 0 net upper lower) :
    ∃ suffix, suffix <:+ lower.reverse ∧ Arrangable 0 0 upper.reverse suffix := by
  by_cases empty : upper = []
  · exact ⟨[], ⟨lower.reverse, by simp⟩, empty.symm ▸ Arrangable.done rfl⟩
  · obtain ⟨before, ray, after, split, bounded⟩ := fits.prefix_ending_at_match empty
    refine ⟨(before ++ [ray]).reverse, ⟨after.reverse, ?_⟩, bounded.reverse⟩
    simp only [split, List.reverse_append, List.append_assoc]

end MapFolding.RayMatching

namespace MapFolding.RayDiagram

open RayMatching

private theorem balance_leftToRight (r : Run) :
    balance (r.marksLeftToRight.map Prod.snd) = balance (r.marks.map Prod.snd) := by
  cases h : r.forward <;> simp [Run.marksLeftToRight,h,List.map_reverse,balance_reverse]

private theorem gapBalance_leftToRight (r : Run) (lo hi : Nat) :
    gapBalance lo hi r.marksLeftToRight = gapBalance lo hi r.marks := by
  cases h : r.forward <;> simp [gapBalance,balanceWhere,Run.marksLeftToRight,h,
    List.filter_reverse,List.map_reverse,balance_reverse]

/-- A positioned lower marker list supplies a full match if every
gap of the top run has zero balance on that list. -/
theorem Run.arrangable_of_positioned_gaps {top : Run} {b : List Mark}
    (ordered : top.wellOrdered = true)
    (matching : top.marksLeftToRight.Sublist b)
    (sortedBottom : b.Pairwise (fun p q => p.1 < q.1))
    (inSpan : ∀ m ∈ b, top.left < m.1 ∧ m.1 < top.right)
    (zero : ∀ {lo hi : Nat}, (lo,hi) ∈ top.segments → gapBalance lo hi b = 0) :
    Arrangable 0 0 (top.marksLeftToRight.map Prod.snd) (b.map Prod.snd) := by
  let t := top.marksLeftToRight
  have span : top.pointsLeftToRight = top.left :: t.map Prod.fst ++ [top.right] :=
    top.pointsLeftToRight_eq
  have segments : top.segments = top.pointsLeftToRight.zip top.pointsLeftToRight.tail := rfl
  have internal (pair : Mark × Mark) (mem : pair ∈ t.zip t.tail) :
      gapBalance pair.1.1 pair.2.1 b = 0 := by
    obtain ⟨pre,post,reads⟩ := (adjacent_iff _ _ _).mp mem
    apply zero
    rw [segments,span,reads,adjacent_iff]
    exact ⟨top.left :: pre.map Prod.fst,post.map Prod.fst ++ [top.right],by simp [List.append_assoc]⟩
  have full : gapBalance top.left top.right b = balance (b.map Prod.snd) := by
    unfold gapBalance balanceWhere
    rw [List.filter_eq_self.mpr fun m hm => by simp [(inSpan m hm).1,(inSpan m hm).2]]
  have sortedTop : t.Pairwise (fun p q => p.1 < q.1) := top.marks_increasing ordered
  change Arrangable 0 0 (t.map Prod.snd) (b.map Prod.snd)
  cases reads : t with
  | nil =>
    apply Arrangable.done
    have sole : (top.left,top.right) ∈ top.segments := by rw [segments,span,reads]; simp
    exact full.symm.trans (zero sole)
  | cons p more =>
    let q := (p :: more).getLast (by simp)
    have firstGap : (top.left,p.1) ∈ top.segments := by rw [segments,span,reads]; simp
    have lastGap : (q.1,top.right) ∈ top.segments := by
      obtain ⟨pre,listRead⟩ : ∃ pre, p :: more = pre ++ [q] :=
        ⟨(p :: more).dropLast,(List.dropLast_append_getLast (by simp : p :: more ≠ [])).symm⟩
      rw [segments,span,reads,listRead,adjacent_iff]
      exact ⟨top.left :: pre.map Prod.fst,[],by simp [List.append_assoc]⟩
    have lead : leading t b = 0 := by
      rw [reads,leading]
      have same : b.filter (fun m => m.1 < p.1) =
          b.filter (fun m => top.left < m.1 && m.1 < p.1) := by
        apply List.filter_congr
        intro m hm
        simp [(inSpan m hm).1]
      unfold balanceWhere
      rw [same]
      exact zero firstGap
    have trail : trailing t b = 0 := by
      rw [reads,trailing,List.getLast?_eq_some_getLast (by simp)]
      have same : b.filter (fun m => q.1 < m.1) =
          b.filter (fun m => q.1 < m.1 && m.1 < top.right) := by
        apply List.filter_congr
        intro m hm
        simp [(inSpan m hm).2]
      change balance ((b.filter (fun m => q.1 < m.1)).map Prod.snd) = 0
      rw [same]
      exact zero lastGap
    have arranged := positioned_arrangable sortedTop sortedBottom matching internal
    rw [lead,trail,reads] at arranged
    exact arranged

/-- If a checked top run matches a spanning floor and each top gap
has zero floor balance, its positioned match has zero boundary balances. -/
theorem Run.arrangable_over_balanced_floor {runs : List Run} {top bottom : Run}
    (checked : check runs = true) (topMem : top ∈ runs) (bottomMem : bottom ∈ runs)
    (below : bottom.height < top.height)
    (floorLeft : bottom.left ≤ top.left) (floorRight : top.right ≤ bottom.right)
    (zero : ∀ {lo hi : Nat}, (lo,hi) ∈ top.segments →
      top.left ≤ lo → hi ≤ top.right → gapBalance lo hi bottom.marks = 0) :
    Arrangable 0 0 (top.marksLeftToRight.map Prod.snd)
      ((bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < top.right)).map Prod.snd) := by
  let t := top.marksLeftToRight
  let b := bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < top.right)
  have ordered := List.all_eq_true.mp (ordered_of_check checked) top topMem
  have matching : t.Sublist b := by
    have aligned := strip_sublist checked topMem bottomMem below top.left top.right
      (fun _ left right => by simp [Run.covers,floorLeft.trans left.le,right.le.trans floorRight])
    change (t.filter (fun m => top.left < m.1 && m.1 < top.right)).Sublist b at aligned
    rw [List.filter_eq_self.mpr (fun m hm => ?_)] at aligned
    · exact aligned
    · have mTop : m ∈ top.marks := by
        cases d : top.forward <;> simpa [t,Run.marksLeftToRight,d] using hm
      have inside := top.mark_inside ordered mTop
      simp [inside.1,inside.2]
  have sorted : b.Pairwise (fun p q => p.1 < q.1) :=
    (bottom.marks_increasing (List.all_eq_true.mp (ordered_of_check checked) bottom bottomMem)).sublist
      List.filter_sublist
  have inside (m : Mark) (hm : m ∈ b) : top.left < m.1 ∧ m.1 < top.right := by
    simpa [b] using (List.mem_filter.mp hm).2
  refine Run.arrangable_of_positioned_gaps ordered matching sorted inside (fun {lo hi} seg => ?_)
  have endpoints := top.segment_endpoints_mem seg
  have low := (top.point_between_edges ordered endpoints.1).1
  have high := (top.point_between_edges ordered endpoints.2).2
  have cropped : b.filter (fun m => lo < m.1 && m.1 < hi) =
      bottom.marksLeftToRight.filter (fun m => lo < m.1 && m.1 < hi) := by
    unfold b
    rw [List.filter_filter]
    apply List.filter_congr
    intro m _
    by_cases left : lo < m.1 <;> by_cases right : m.1 < hi <;>
      simp [left,right,low.trans_lt]
    exact right.trans_le high
  unfold gapBalance balanceWhere
  rw [cropped]
  exact (gapBalance_leftToRight bottom lo hi).trans (zero seg low high)

/-- Across the entire width of a facing run, every boundary gap is
covered, so both boundary balances in the local match are zero. -/
theorem Facing.arrangable_full_span {runs : List Run} {top bottom : Run}
    (face : Facing runs top bottom top.left top.right) (checked : check runs = true) :
    Arrangable 0 0 (top.marksLeftToRight.map Prod.snd)
      ((bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < top.right)).map Prod.snd) :=
  Run.arrangable_over_balanced_floor checked face.top_mem face.bottom_mem face.below
    face.bottom_left face.bottom_right fun seg lo hi => by
      have covered := (constrained_iff runs top _ _).mpr fun x lx hx =>
        ⟨bottom,face.bottom_mem,face.below,face.bottom_left.trans (lo.trans lx),
          hx.trans_le (hi.trans face.bottom_right)⟩
      rw [← face.visibleBalance_eq checked lo hi]
      exact balance_of_check checked face.top_mem seg covered

/-- The lower rays in a fully covered span have the same total
balance as the rays on the facing run. -/
theorem Facing.balance_full_span {runs : List Run} {top bottom : Run}
    (face : Facing runs top bottom top.left top.right) (checked : check runs = true) :
    gapBalance top.left top.right bottom.marks = balance (top.marks.map Prod.snd) := by
  simpa only [gapBalance,balanceWhere,balance_leftToRight,Int.zero_add,Int.add_zero] using
    (gapBalance_leftToRight bottom top.left top.right).symm.trans (face.arrangable_full_span checked).total_balance

private theorem split_descending_at_column (xs : List Mark) (x : Nat)
    (ordered : xs.Pairwise (fun a b => b.1 < a.1))
    (off : ∀ m ∈ xs, m.1 ≠ x) :
    xs = xs.filter (fun m => x < m.1) ++ xs.filter (fun m => m.1 < x) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp ordered
    rcases lt_or_gt_of_ne (off p List.mem_cons_self) with low | high
    · have allLow (m : Mark) (hm : m ∈ xs) := (later m hm).trans low
      have none : xs.filter (fun m => x < m.1) = [] :=
        List.filter_eq_nil_iff.mpr fun m hm => by simp [(allLow m hm).not_gt]
      have all : xs.filter (fun m => m.1 < x) = xs :=
        List.filter_eq_self.mpr fun m hm => decide_eq_true (allLow m hm)
      simp [low,low.not_gt,none,all]
    · simp only [List.filter_cons,decide_eq_true high,decide_eq_false high.not_gt,
        Bool.false_eq_true,↓reduceIte,List.cons_append]
      exact congrArg (List.cons p) (ih rest fun m hm => off m (List.mem_cons_of_mem _ hm))

/-- In the four-run valley whose first run is above its third, the
last run lies between the third run and the floor. The two later runs
are horizontally nested within the floor. -/
structure NestedThreeTurnSpans (b c d : Run) : Prop where
  floorBackward : b.forward = false
  ascentForward : c.forward = true
  armBackward : d.forward = false
  ascentStart : c.left = b.left
  armStart : d.right = c.right
  ascentInFloor : b.left ≤ c.left ∧ c.right ≤ b.right
  armInAscent : c.left ≤ d.left ∧ d.right ≤ c.right
  armAboveFloor : b.height < d.height

/-- The connector clearances force both nesting inequalities and the
order of the three lower runs. -/
theorem nested_three_turn_spans {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (east : b.height < a.height) (west : b.height < c.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) :
    NestedThreeTurnSpans b c d := by
  let runs : List Run := [a,b,c,d]
  have ab := joins_of_check checked (by simp [runs] : (a,b) ∈ runs.zip runs.tail)
  have bc := joins_of_check checked (by simp [runs] : (b,c) ∈ runs.zip runs.tail)
  have cd := joins_of_check checked (by simp [runs] : (c,d) ∈ runs.zip runs.tail)
  have aForward : a.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have opposite {r s : Run} (joined : joins runs r s = true) : r.forward ≠ s.forward :=
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).2
  have bBackward : b.forward = false := by
    cases dir : b.forward
    · rfl
    · exact (opposite ab (aForward.trans dir.symm)).elim
  have cForward : c.forward = true := by
    cases dir : c.forward
    · exact (opposite bc (bBackward.trans dir.symm)).elim
    · rfl
  have dBackward : d.forward = false := by
    cases dir : d.forward
    · rfl
    · exact (opposite cd (cForward.trans dir.symm)).elim
  have ends {r s : Run} (joined : joins runs r s = true) : r.finish = s.start :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
  have bcEnd := ends bc
  have cdEnd := ends cd
  have bLeft : b.left = b.finish := Nat.min_eq_right (Nat.le_of_not_gt (of_decide_eq_false bBackward))
  have cLeft : c.left = c.start := Nat.min_eq_left (of_decide_eq_true cForward).le
  have cRight : c.right = c.finish := Nat.max_eq_right (of_decide_eq_true cForward).le
  have dRight : d.right = d.start := Nat.max_eq_left (Nat.le_of_not_gt (of_decide_eq_false dBackward))
  have sharedL : c.left = b.left := cLeft.trans (bcEnd.symm.trans bLeft.symm)
  have sharedR : c.right = d.right := cRight.trans (cdEnd.trans dRight.symm)
  have insideC := (outer_span_inside_middle ab bc).2 (by simp [runs] : c ∈ runs)
    (by simpa [min_eq_right east.le,max_eq_left east.le] using ⟨west,firstHigh⟩)
  have bd : b.height < d.height := by
    have distinct : b.height ≠ d.height := by
      have no := heights_nodup_of_check checked
      simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at no
      exact fun eq => no.2.1 (Or.inr eq)
    rcases lt_or_gt_of_ne distinct with less | less
    · exact less
    · have clear := avoids_connector_of_between cd (by simp [runs] : b ∈ runs)
        (by simpa [min_eq_right lastEast.le,max_eq_left lastEast.le] using ⟨less,west⟩)
      rw [← cRight] at clear
      exact (clear ⟨insideC.1.trans min_le_max,insideC.2⟩).elim
  have insideD := (outer_span_inside_middle bc cd).2 (by simp [runs] : d ∈ runs)
    (by simpa [min_eq_left west.le,max_eq_right west.le] using ⟨bd,lastEast⟩)
  exact ⟨bBackward,cForward,dBackward,sharedL,sharedR.symm,insideC,insideD,bd⟩


private theorem visibleBalance_nested {a b c d : Run} {lo hi : Nat}
    (west : b.height < c.height) (armHeight : b.height < d.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) (shared : d.right = c.right)
    (low : c.left ≤ lo) (high : hi ≤ c.right) :
    visibleBalance [a,b,c,d] c lo hi =
      gapBalance lo hi ((b.marks.filter (fun m => m.1 < d.left)) ++ d.marks) := by
  let runs : List Run := [a,b,c,d]
  have visibleFloor (x : Nat) : visible runs b c x = (c.covers x && !d.covers x) := by
    simp [visible,runs,west,armHeight,lastEast,firstHigh.not_gt]
  have visibleArm (x : Nat) : visible runs d c x = c.covers x := by
    simp [visible,runs,lastEast,armHeight.not_gt,firstHigh.not_gt]
  have cCover (x : Nat) (left : lo < x) (right : x < hi) : c.covers x = true :=
    by simp [Run.covers,low.trans left.le,right.le.trans high]
  have hD (x : Nat) (right : x < hi) : (!d.covers x) = decide (x < d.left) := by
    have bound := right.le.trans (high.trans_eq shared.symm)
    by_cases less : x < d.left
    · simp [Run.covers,less,Nat.not_le_of_gt less]
    · simp [Run.covers,bound,less,Nat.le_of_not_gt less]
  have byFloor : balanceWhere (fun m => lo < m.1 && m.1 < hi && visible runs b c m.1) b.marks =
      gapBalance lo hi (b.marks.filter (fun m => m.1 < d.left)) := by
    have same :
        b.marks.filter (fun m => lo < m.1 && m.1 < hi && visible runs b c m.1) =
          (b.marks.filter (fun m => m.1 < d.left)).filter (fun m => lo < m.1 && m.1 < hi) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro m _
      by_cases l : lo < m.1 <;> by_cases h : m.1 < hi <;>
        simp [l,h,visibleFloor,cCover,hD]
    unfold gapBalance balanceWhere
    rw [← same]
  have byArm : balanceWhere (fun m => lo < m.1 && m.1 < hi && visible runs d c m.1) d.marks =
      gapBalance lo hi d.marks := by
    have same : d.marks.filter (fun m => lo < m.1 && m.1 < hi && visible runs d c m.1) =
        d.marks.filter (fun m => lo < m.1 && m.1 < hi) := by
      apply List.filter_congr
      intro m _
      by_cases l : lo < m.1 <;> by_cases h : m.1 < hi <;> simp [l,h,visibleArm,cCover]
    unfold balanceWhere
    rw [same]
    rfl
  have byTop : balanceWhere (fun m => lo < m.1 && m.1 < hi && visible runs a c m.1) a.marks = 0 := by
    simp [visible,firstHigh.not_gt,balanceWhere,balance]
  have bySelf : balanceWhere (fun m => lo < m.1 && m.1 < hi && visible runs c c m.1) c.marks = 0 := by
    simp [visible,balanceWhere,balance]
  unfold visibleBalance
  simp only [show [a,b,c,d] = runs by rfl,runs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,byTop,
    byFloor,bySelf,byArm,Int.add_zero,Int.zero_add]
  simp only [gapBalance,balanceWhere,List.filter_append,List.map_append,balance_append]

/-- The third run sees the last run together with the floor rays lying
beyond its terminal end. The ascent matches this combined list. -/
theorem nested_three_turn_visible_match {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (east : b.height < a.height) (west : b.height < c.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) :
    Arrangable 0 0 (c.marks.map Prod.snd).reverse
      ((d.marks ++ b.marks.filter (fun m => m.1 < d.left)).map Prod.snd) := by
  let runs : List Run := [a,b,c,d]
  have spans := nested_three_turn_spans checked east west lastEast firstHigh
  have ordering (r : Run) (mem : r ∈ runs) := List.all_eq_true.mp (ordered_of_check checked) r mem
  have bMem : b ∈ runs := by simp [runs]
  have cMem : c ∈ runs := by simp [runs]
  have dMem : d ∈ runs := by simp [runs]
  have bOrdered := ordering b bMem
  have cOrdered := ordering c cMem
  have dOrdered := ordering d dMem
  let floor := b.marksLeftToRight.filter (fun m => m.1 < d.left)
  let seen := floor ++ d.marksLeftToRight
  have mem_iff (r : Run) (m : Mark) : m ∈ r.marksLeftToRight ↔ m ∈ r.marks := by
    cases dir : r.forward <;> simp [Run.marksLeftToRight,dir]
  have inside (m : Mark) (mem : m ∈ seen) : c.left < m.1 ∧ m.1 < c.right := by
    rcases List.mem_append.mp mem with low | high
    · have data := List.mem_filter.mp low
      have mB := b.mark_inside bOrdered ((mem_iff _ _).mp data.1)
      have off : m.1 < d.left := of_decide_eq_true data.2
      have hi := d.start_ne_finish dOrdered
      have dWidth : d.left < d.right := by
        unfold Run.left Run.right
        omega
      exact ⟨spans.ascentStart.trans_lt mB.1,(off.trans dWidth).trans_eq spans.armStart⟩
    · have mD := d.mark_inside dOrdered ((mem_iff _ _).mp high)
      exact ⟨spans.armInAscent.1.trans_lt mD.1,mD.2.trans_eq spans.armStart⟩
  have sorted : seen.Pairwise (fun p q => p.1 < q.1) := by
    refine List.pairwise_append.mpr ⟨(b.marks_increasing bOrdered).sublist List.filter_sublist,
      d.marks_increasing dOrdered,?_⟩
    intro p hp q hq
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).trans
      (d.mark_inside dOrdered ((mem_iff _ _).mp hq)).1
  have matching : c.marksLeftToRight.Sublist seen := by
    let _ : Std.Irrefl (fun p q : Mark => p.1 < q.1) := ⟨fun p => Nat.lt_irrefl p.1⟩
    let _ : Std.Antisymm (fun p q : Mark => p.1 < q.1) := ⟨fun _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim⟩
    have topSorted := c.marks_increasing cOrdered
    apply List.sublist_of_subperm_of_pairwise (List.subperm_of_subset topSorted.nodup ?_) topSorted sorted
    intro mark mem
    have hc := (mem_iff _ _).mp mem
    have bounds := c.mark_inside cOrdered hc
    apply List.mem_append.mpr
    by_cases left : mark.1 < d.left
    · apply Or.inl
      refine List.mem_filter.mpr ⟨(mem_iff _ _).mpr (match_of_check checked cMem bMem hc west ?_),by simp [left]⟩
      simp [Run.covers,spans.ascentInFloor.1.trans bounds.1.le,bounds.2.le.trans spans.ascentInFloor.2]
    · apply Or.inr
      apply (mem_iff _ _).mpr
      refine match_of_check checked cMem dMem hc lastEast ?_
      simp [Run.covers,Nat.le_of_not_gt left,bounds.2.le.trans_eq spans.armStart.symm]
  have zero {lo hi : Nat} (seg : (lo,hi) ∈ c.segments) : gapBalance lo hi seen = 0 := by
    have endpoints := c.segment_endpoints_mem seg
    have low := (c.point_between_edges cOrdered endpoints.1).1
    have high := (c.point_between_edges cOrdered endpoints.2).2
    have cover : constrained runs c lo hi = true := (constrained_iff runs c lo hi).mpr fun _ l h =>
      ⟨b,bMem,west,spans.ascentInFloor.1.trans (low.trans l),h.trans_le (high.trans spans.ascentInFloor.2)⟩
    have checkedGap := balance_of_check checked cMem seg cover
    rw [visibleBalance_nested west spans.armAboveFloor lastEast firstHigh spans.armStart low high] at checkedGap
    have flip (r : Run) (p : Mark → Bool) :
        balanceWhere p r.marksLeftToRight = balanceWhere p r.marks := by
      cases dir : r.forward <;> simp [Run.marksLeftToRight,dir,balanceWhere,List.filter_reverse,List.map_reverse,balance_reverse]
    let inGap : Mark → Bool := fun m => lo < m.1 && m.1 < hi
    let filtered : Mark → Bool := fun m => inGap m && m.1 < d.left
    have split (low high : List Mark) :
        gapBalance lo hi ((low.filter (fun m => m.1 < d.left)) ++ high) =
          balanceWhere filtered low + balanceWhere inGap high := by
      simp only [gapBalance,balanceWhere,List.filter_append,List.map_append,balance_append,List.filter_filter]
      rfl
    change gapBalance lo hi ((b.marksLeftToRight.filter (fun m => m.1 < d.left)) ++ d.marksLeftToRight) = 0
    rw [split,flip b filtered,flip d inGap,← split]
    exact checkedGap
  have arranged := (Run.arrangable_of_positioned_gaps cOrdered matching sorted inside (fun {_ _} => zero)).reverse
  simp only [seen,floor,Run.marksLeftToRight,spans.ascentForward,spans.armBackward,spans.floorBackward,
    Bool.false_eq_true,ite_false,ite_true,List.map_reverse,List.map_append,List.reverse_append,List.reverse_reverse,
    List.filter_reverse] at arranged ⊢
  simpa only [List.map_append,List.map_reverse,List.reverse_append,List.reverse_reverse] using arranged

/-- When the first run is highest, both later arms match the same floor.
The ascent matches a suffix read towards the final descent. The last
arm matches the initial part of that suffix in the opposite direction. -/
theorem nested_three_turn_matches {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (east : b.height < a.height) (west : b.height < c.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) :
    ∃ (pre underLast beyondLast : List Ray),
      b.marks.map Prod.snd = pre ++ (underLast ++ beyondLast) ∧
      Arrangable 0 0 (c.marks.map Prod.snd) (underLast ++ beyondLast).reverse ∧
      Arrangable 0 0 (d.marks.map Prod.snd) underLast ∧
      Arrangable 0 0 (c.marks.map Prod.snd).reverse ((d.marks.map Prod.snd) ++ beyondLast) := by
  let runs : List Run := [a,b,c,d]
  have spans := nested_three_turn_spans checked east west lastEast firstHigh
  have ordered (r : Run) (mem : r ∈ runs) : r.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) r mem
  have bMem : b ∈ runs := by simp [runs]
  have cMem : c ∈ runs := by simp [runs]
  have dMem : d ∈ runs := by simp [runs]
  have clip {lo hi : Nat} (seg : (lo,hi) ∈ c.segments) (left : c.left ≤ lo) (right : hi ≤ c.right) :
      gapBalance lo hi b.marks = 0 := by
    have endpoint {x : Nat} (point : x ∈ c.points) {u v : Nat} (piece : (u,v) ∈ d.segments) :
        ¬ (u < x ∧ x < v) := by
      have bounds := d.segment_endpoints_mem piece
      have loD := (d.point_between_edges (ordered d dMem) bounds.1).1
      have hiD := (d.point_between_edges (ordered d dMem) bounds.2).2
      intro crossing
      have xLeft := spans.armInAscent.1.trans_lt (loD.trans_lt crossing.1)
      have xRight := crossing.2.trans_le (hiD.trans spans.armInAscent.2)
      obtain ⟨m,mem,rfl⟩ := c.marker_of_interior_point point xLeft xRight
      have cover : d.covers m.1 = true := by simp [Run.covers,loD.trans crossing.1.le,crossing.2.le.trans hiD]
      have onD := match_of_check checked cMem dMem mem lastEast cover
      have endpointD : m.1 ∈ d.points :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem onD))
      exact d.no_point_inside_segment (ordered d dMem) piece endpointD crossing
    refine gapBalance_eq_zero_of_contained_segments checked cMem bMem west seg
      (spans.ascentInFloor.1.trans left) (right.trans spans.ascentInFloor.2) ?_
    intro inter im taller low u v middle overlap
    have eq : inter = d := by
      have cases : inter = a ∨ inter = b ∨ inter = c ∨ inter = d := by simpa [runs] using im
      rcases cases with rfl | rfl | rfl | rfl <;> (first | exact rfl | omega)
    subst inter
    have ends := c.segment_endpoints_mem seg
    have safeLo := endpoint ends.1 middle
    have safeHi := endpoint ends.2 middle
    obtain ⟨x,lx,xh,ux,xv⟩ := overlap
    omega
  have alignedC := Run.arrangable_over_balanced_floor checked cMem bMem west
    spans.ascentInFloor.1 spans.ascentInFloor.2 (fun {_ _} => clip)
  have alignedD : Facing runs d b d.left d.right := by
    refine ⟨dMem,bMem,spans.armAboveFloor,le_rfl,le_rfl,
      spans.ascentInFloor.1.trans spans.armInAscent.1,
      spans.armInAscent.2.trans spans.ascentInFloor.2,?_⟩
    intro t mem tall lower _ _ _
    have cases : t = a ∨ t = b ∨ t = c ∨ t = d := by simpa [runs] using mem
    rcases cases with rfl | rfl | rfl | rfl <;> omega
  let pre := b.marks.filter (fun m => c.right < m.1)
  let floor := b.marks.filter (fun m => m.1 < c.right)
  let underLast := floor.filter (fun m => d.left < m.1)
  let beyondLast := floor.filter (fun m => m.1 < d.left)
  have bSorted : b.marks.Pairwise (fun p q => q.1 < p.1) := by
    simpa [Run.marksLeftToRight,spans.floorBackward,List.pairwise_reverse] using b.marks_increasing (ordered b bMem)
  have cEnd : c.right = c.finish := max_eq_right (of_decide_eq_true spans.ascentForward).le
  have dEnd : d.left = d.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false spans.armBackward))
  have off {x : Nat} (station : x ∈ stationAbscissas runs) (m : Mark) (marked : m ∈ b.marks) :
      m.1 ≠ x := fun eq => (RunConnections.of_check checked).marks b bMem m marked (eq.symm ▸ station)
  have parts : b.marks = pre ++ floor := split_descending_at_column b.marks c.right bSorted
    (off (by simp [runs,stationAbscissas,cEnd]))
  have subparts : floor = underLast ++ beyondLast :=
    split_descending_at_column floor d.left (bSorted.sublist List.filter_sublist)
      (fun m mem => off (by simp [runs,stationAbscissas,dEnd]) m (List.mem_filter.mp mem).1)
  have windowC : b.marks.filter (fun m => c.left < m.1 && m.1 < c.right) = floor := by
    apply List.filter_congr
    intro m marked
    simp [spans.ascentStart,(b.mark_inside (ordered b bMem) marked).1]
  have windowD : b.marks.filter (fun m => d.left < m.1 && m.1 < d.right) = underLast := by
    unfold underLast floor
    rw [List.filter_filter]
    simp only [spans.armStart]
  refine ⟨pre.map Prod.snd,underLast.map Prod.snd,beyondLast.map Prod.snd,?_,?_,?_,?_⟩
  · rw [← List.map_append,← List.map_append,← subparts,← parts]
  · rw [← List.map_append,← subparts,← List.map_reverse]
    simpa only [Run.marksLeftToRight,spans.ascentForward,spans.floorBackward,Bool.false_eq_true,ite_false,ite_true,
      List.filter_reverse,windowC] using alignedC
  · have reversed := (alignedD.arrangable_full_span checked).reverse
    simpa only [Run.marksLeftToRight,spans.armBackward,spans.floorBackward,Bool.false_eq_true,ite_false,
      List.filter_reverse,List.map_reverse,List.reverse_reverse,windowD] using reversed
  · have fullBeyond : beyondLast = b.marks.filter (fun m => m.1 < d.left) := by
      have dd := (d.point_between_edges (ordered d dMem) (by simp [Run.points] : d.finish ∈ d.points)).2
      rw [← dEnd,spans.armStart] at dd
      unfold beyondLast floor
      rw [List.filter_filter]
      apply List.filter_congr
      intro m _
      by_cases below : m.1 < d.left
      · simp [below,below.trans_le dd]
      · simp [below]
    simpa only [List.map_append,fullBeyond] using nested_three_turn_visible_match checked east west lastEast firstHigh

/-- When the first arm is higher than the unmarked second arm of a
three-turn valley, the final rays match a balanced suffix of the floor.
The match has zero balance at the turn shared by the last two runs. -/
theorem balanced_floor_suffix_of_nested_last_run {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (east : b.height < a.height) (west : b.height < c.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) (unmarked : c.marks = []) :
    ∃ suffix : List Ray, suffix <:+ (b.marks.map Prod.snd) ∧ balance suffix = 0 ∧
      ∃ v, Arrangable 0 v (d.marks.map Prod.snd) suffix := by
  obtain ⟨pre,underLast,beyondLast,reads,ascent,arm,_⟩ :=
    nested_three_turn_matches checked east west lastEast firstHigh
  have balanced : balance (underLast ++ beyondLast) = 0 := by
    simpa only [unmarked,List.map_nil,balance,balance_reverse,Int.zero_add,Int.add_zero] using ascent.total_balance
  have remaining : Arrangable 0 (balance beyondLast) [] beyondLast := .done (by simp)
  have full := arm.append (show Arrangable (- (0 : Int)) (balance beyondLast) [] beyondLast from remaining)
  exact ⟨underLast ++ beyondLast,⟨pre,reads.symm⟩,balanced,balance beyondLast,by simpa using full⟩

private theorem pairwiseWithEnds {rel : Nat → Nat → Prop} {xs : List Mark} {lo hi : Nat}
    (sorted : xs.Pairwise (fun a b => rel a.1 b.1)) (bounds : ∀ m ∈ xs, rel lo m.1 ∧ rel m.1 hi)
    (ordered : rel lo hi) : (lo :: xs.map Prod.fst ++ [hi]).Pairwise rel := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, List.pairwise_append.mpr ⟨List.pairwise_map.mpr sorted,by simp,?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with mapped | endpoint
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mapped
      exact (bounds m hm).1
    · exact List.mem_singleton.mp endpoint ▸ ordered
  · intro x hx y hy
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    exact List.mem_singleton.mp hy ▸ (bounds m hm).2

private theorem check_positioned_three_turn_rays {floor foot entry far : Nat}
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    (upper bottom ascent last : List Mark)
    (upperSorted : upper.Pairwise (fun a b => a.1 < b.1))
    (bottomSorted : bottom.Pairwise (fun a b => b.1 < a.1))
    (ascentSorted : ascent.Pairwise (fun a b => a.1 < b.1))
    (lastSorted : last.Pairwise (fun a b => b.1 < a.1))
    (upperBounds : ∀ m ∈ upper, 0 < m.1 ∧ m.1 < floor)
    (bottomBounds : ∀ m ∈ bottom, floor < m.1 ∧ m.1 < far ∧ m.1 ≠ foot ∧ m.1 ≠ entry)
    (ascentBounds : ∀ m ∈ ascent, floor < m.1 ∧ m.1 < entry)
    (lastBounds : ∀ m ∈ last, foot < m.1 ∧ m.1 < entry)
    (ascentMatched : ∀ m ∈ ascent, m ∈ (bottom.filter (fun m => m.1 < foot)) ++ last)
    (lastMatched : ∀ m ∈ last, m ∈ bottom)
    (gaps : ∀ u v, (u,v) ∈ (Run.mk entry foot 1 last).segments → gapBalance u v bottom = 0)
    (ascentGaps : ∀ u v, (u,v) ∈ (Run.mk floor entry 2 ascent).segments →
      gapBalance u v ((bottom.filter (fun m => m.1 < foot)) ++ last) = 0) :
    check [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,ascent⟩,⟨entry,foot,1,last⟩] = true := by
  let a : Run := ⟨0,far,3,upper⟩
  let b : Run := ⟨far,floor,0,bottom⟩
  let c : Run := ⟨floor,entry,2,ascent⟩
  let d : Run := ⟨entry,foot,1,last⟩
  let runs : List Run := [a,b,c,d]
  have strictFloor : floor < far := floorFoot.trans (footEntry.trans entryFar)
  have strictEntry : floor < entry := floorFoot.trans footEntry
  have strictFar : 0 < far := floorPos.trans strictFloor
  have aDir : a.forward = true := decide_eq_true strictFar
  have bDir : b.forward = false := decide_eq_false strictFloor.not_gt
  have cDir : c.forward = true := decide_eq_true strictEntry
  have dDir : d.forward = false := decide_eq_false footEntry.not_gt
  have aRight : a.right = far := max_eq_right strictFar.le
  have bLeft : b.left = floor := min_eq_right strictFloor.le
  have bRight : b.right = far := max_eq_left strictFloor.le
  have cLeft : c.left = floor := min_eq_left strictEntry.le
  have cRight : c.right = entry := max_eq_right strictEntry.le
  have dLeft : d.left = foot := min_eq_right footEntry.le
  have dRight : d.right = entry := max_eq_left footEntry.le
  have aOrdered : a.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [aDir,↓reduceIte,a,Run.points] using pairwiseWithEnds upperSorted
      (fun m hm => ⟨(upperBounds m hm).1,(upperBounds m hm).2.trans strictFloor⟩) strictFar
  have bOrdered : b.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [bDir,Bool.false_eq_true,↓reduceIte,b,Run.points] using pairwiseWithEnds (rel := fun x y => y < x) bottomSorted
      (fun m hm => ⟨(bottomBounds m hm).2.1,(bottomBounds m hm).1⟩) strictFloor
  have cOrdered : c.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [cDir,↓reduceIte,c,Run.points] using pairwiseWithEnds ascentSorted ascentBounds strictEntry
  have dOrdered : d.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [dDir,Bool.false_eq_true,↓reduceIte,d,Run.points] using pairwiseWithEnds (rel := fun x y => y < x) lastSorted
      (fun m hm => ⟨(lastBounds m hm).2,(lastBounds m hm).1⟩) footEntry
  have noA (x : Nat) (low : x < floor) :
      b.covers x = false ∧ c.covers x = false ∧ d.covers x = false := by
    simp [Run.covers,bLeft,cLeft,dLeft,low.not_ge,(low.trans floorFoot).not_ge]
  have visibleD {u v : Nat} (gap : (u,v) ∈ d.segments) :
      visibleBalance [b] d u v = gapBalance u v bottom := by
    have ⟨pu,pv⟩ := Run.segment_endpoints_mem gap
    have lo := (d.point_between_edges dOrdered pu).1
    have hi := (d.point_between_edges dOrdered pv).2
    simp only [visibleBalance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
      gapBalance,balanceWhere]
    congr 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m _
    have see (low : u < m.1) (high : m.1 < v) : d.covers m.1 = true := by
      simp [Run.covers,lo.trans low.le,high.le.trans hi]
    by_cases low : u < m.1 <;> by_cases high : m.1 < v <;>
      simp [visible,b,d,low,high,see]
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by change ([3,0,2,1] : List Nat).Nodup; decide,?_⟩
    intro r hr
    simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · change ChecksAgainst a [b,c,d]
      refine ⟨aOrdered,?_,?_⟩
      · intro m hm s hs cover
        obtain ⟨bb,cc,dd⟩ := noA m.1 (upperBounds m hm).2
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp_all
      · intro u v gap covered
        have valid := a.segment_lt aOrdered gap
        have pu := (Run.segment_endpoints_mem gap).1
        have low : u < floor := by
          simp only [a,Run.points,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at pu
          rcases pu with (rfl | hm) | endpoint
          · exact floorPos
          · obtain ⟨m,member,rfl⟩ := List.mem_map.mp hm
            exact (upperBounds m member).2
          · subst u
            have := (a.point_between_edges aOrdered (Run.segment_endpoints_mem gap).2).2
            rw [aRight] at this
            omega
        obtain ⟨s,hs,_,lo,hi⟩ := (constrained_iff [b,c,d] a u v).mp covered u le_rfl valid
        have hits : s.covers u = true := by simp [Run.covers,lo,hi.le]
        obtain ⟨bb,cc,dd⟩ := noA u low
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp_all
    · change ChecksAgainst b []
      exact ⟨bOrdered,by simp,by simp [visibleBalance]⟩
    · change ChecksAgainst c [b,d]
      refine ⟨cOrdered,?_,?_⟩
      · intro m hm s hs cover
        have inView := List.mem_append.mp (ascentMatched m hm)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl | rfl
        · exact inView.elim (fun h => (List.mem_filter.mp h).1) (lastMatched m)
        · rcases inView with onFloor | onArm
          · have left := of_decide_eq_true (List.mem_filter.mp onFloor).2
            simp [Run.covers,dLeft,Nat.not_le_of_gt left] at cover
          · exact onArm
      · intro u v gap _
        change visibleBalance (belowHeight runs c.height) c u v = 0
        rw [visibleBalance_belowHeight le_rfl]
        have endpoints := c.segment_endpoints_mem gap
        rw [visibleBalance_nested (by change 0 < 2; decide : b.height < c.height) (by change 0 < 1; decide : b.height < d.height)
          (by change 1 < 2; decide : d.height < c.height) (by change 2 < 3; decide : c.height < a.height) (dRight.trans cRight.symm)
          (c.point_between_edges cOrdered endpoints.1).1 (c.point_between_edges cOrdered endpoints.2).2]
        exact dLeft.symm ▸ ascentGaps u v gap
    · change ChecksAgainst d [b]
      refine ⟨dOrdered,fun m hm s hs _ => (List.mem_singleton.mp hs).symm ▸ lastMatched m hm,?_⟩
      intro u v gap _
      rw [visibleD gap]
      exact gaps u v gap
  have path : RunConnections runs := by
    refine ⟨?_,?_ ,?_⟩
    · simp [runs,a,b,c,d,stationAbscissas,strictFar.ne,strictFloor.ne.symm,entryFar.ne.symm,strictEntry.ne,
        floorFoot.ne,footEntry.ne.symm,(footEntry.trans entryFar).ne.symm, floorPos.ne,
        (floorPos.trans strictEntry).ne,(floorPos.trans floorFoot).ne]
    · have cMiss : c.covers far = false := by simp [Run.covers,cRight,entryFar.not_ge]
      have dMiss : d.covers far = false := by simp [Run.covers,dRight,entryFar.not_ge]
      have dMissFloor : d.covers floor = false := by simp [Run.covers,dLeft,floorFoot.not_ge]
      have ah : a.height = 3 := rfl
      have bh : b.height = 0 := rfl
      have ch : c.height = 2 := rfl
      have dh : d.height = 1 := rfl
      have endsAB : a.finish = b.start := rfl
      have endsBC : b.finish = c.start := rfl
      have endsCD : c.finish = d.start := rfl
      have bStart : b.start = far := rfl
      have cStart : c.start = floor := rfl
      intro p q pq
      simp [runs] at pq
      rcases pq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [joins,runs,endsAB,aDir,bDir,ah,bh,ch,dh,bStart,cMiss,dMiss]
      · simp [joins,runs,endsBC,bDir,cDir,ah,bh,ch,dh,cStart,dMissFloor]
      · simp [joins,runs,endsCD,cDir,dDir,ah,bh,ch,dh]
    · intro r hr m hm
      have stations : stationAbscissas runs = [0,far,floor,entry,foot] := rfl
      rw [stations]
      simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · obtain ⟨lo,hi⟩ := upperBounds m hm
        simp [lo.ne.symm,(hi.trans strictFloor).ne,hi.ne,(hi.trans strictEntry).ne,(hi.trans floorFoot).ne]
      · obtain ⟨lo,hi,notFoot,notEntry⟩ := bottomBounds m hm
        simp [hi.ne,lo.ne.symm,(floorPos.trans lo).ne.symm,notFoot,notEntry]
      · have inFloor : m ∈ bottom :=
          (List.mem_append.mp (ascentMatched m hm)).elim (fun h => (List.mem_filter.mp h).1) (lastMatched m)
        obtain ⟨lo,hi,notFoot,notEntry⟩ := bottomBounds m inFloor
        simp [hi.ne,lo.ne.symm,(floorPos.trans lo).ne.symm,notFoot,notEntry]
      · obtain ⟨lo,hi⟩ := lastBounds m hm
        simp [hi.ne,(hi.trans entryFar).ne,lo.ne.symm,(floorFoot.trans lo).ne.symm,
          ((floorPos.trans floorFoot).trans lo).ne.symm]
  exact path.check conditions aDir

/-- Place descending marks on a floor starting at the given abscissa. -/
def floorMarks (floor : Nat) (rays : List Ray) : List Mark :=
  (GluingCandidate.descendingValleyMarks rays).map fun m => (floor + m.1,m.2)

/-- Split the floor at the boundary between two lists of rays. -/
theorem floorMarks_append (floor : Nat) (pre tail : List Ray) :
    floorMarks floor (pre ++ tail) = floorMarks (floor + 3 * tail.length) pre ++ floorMarks floor tail := by
  induction pre with
  | nil => rfl
  | cons r pre ih =>
    simp [floorMarks,GluingCandidate.descendingValleyMarks,Nat.mul_add,Nat.add_assoc,
      Nat.add_left_comm,Nat.add_comm] at ih ⊢
    exact ih

/-- Floor marks retain the input labels and occupy descending positions on a grid of spacing three. -/
theorem floorMarks_data (floor : Nat) (rays : List Ray) :
    (floorMarks floor rays).map Prod.snd = rays ∧
    (floorMarks floor rays).Pairwise (fun a b => b.1 < a.1) ∧
    ∀ m ∈ floorMarks floor rays, floor + 3 ≤ m.1 ∧ m.1 ≤ floor + 3 * rays.length ∧
      m.1 % 3 = floor % 3 := by
  have reads : ∀ rays, (floorMarks floor rays).map Prod.snd = rays := by
    intro rays
    induction rays with
    | nil => rfl
    | cons ray tail ih => exact congrArg (List.cons ray) ih
  have sorted : (GluingCandidate.descendingValleyMarks rays).Pairwise (fun a b => b.1 < a.1) :=
    List.pairwise_map.mp (GluingCandidate.descendingValleyMarks_ordered rays)
  have grid : ∀ rays m, m ∈ GluingCandidate.descendingValleyMarks rays → m.1 % 3 = 0 := by
    intro rays
    induction rays with
    | nil => simp [GluingCandidate.descendingValleyMarks]
    | cons r rest ih =>
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · exact ih m hm
  refine ⟨reads rays,List.pairwise_map.mpr (sorted.imp fun h => Nat.add_lt_add_left h _),?_⟩
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have ⟨lo,hi⟩ := GluingCandidate.descendingValleyMarks_bounds rays p hp
  exact ⟨Nat.add_le_add_left lo _, Nat.add_le_add_left hi _, by
    simp only [Nat.add_mod,grid rays p hp,Nat.add_zero,Nat.mod_mod]⟩

/-- A positioned match with zero boundary balances has zero balance in
each segment of the top run, including the two segments at its ends. -/
private theorem zero_gapBalance_of_positioned {lo hi : Nat} {top lower : List Mark}
    (bounds : ∀ m ∈ lower, lo < m.1 ∧ m.1 < hi) (ends : BoundaryBalances 0 0 top lower)
    (inner : ∀ pair ∈ top.zip top.tail, gapBalance pair.1.1 pair.2.1 lower = 0)
    {u v : Nat}
    (seg : (u,v) ∈ (lo :: top.map Prod.fst ++ [hi]).zip (lo :: top.map Prod.fst ++ [hi]).tail) :
    gapBalance u v lower = 0 := by
  cases top with
  | nil =>
    simp at seg
    obtain ⟨rfl,rfl⟩ := seg
    have all : lower.filter (fun m => u < m.1 && m.1 < v) = lower := List.filter_eq_self.mpr fun m hm =>
      by simp [(bounds m hm).1,(bounds m hm).2]
    simpa [gapBalance,balanceWhere,all,BoundaryBalances] using ends
  | cons first rest =>
    let marks := first :: rest
    have nonempty : marks ≠ [] := by simp [marks]
    let final := marks.getLast nonempty
    have mapped : marks.map Prod.fst ≠ [] := fun h => nonempty (List.map_eq_nil_iff.mp h)
    change (u,v) ∈ (lo,first.1) ::
      (marks.map Prod.fst ++ [hi]).zip (marks.map Prod.fst ++ [hi]).tail at seg
    rw [GluingCandidate.zip_adjacent_snoc _ _ mapped,List.getLast_map,← List.map_tail,List.zip_map] at seg
    change leading marks lower = 0 ∧ trailing marks lower = 0 at ends
    rcases List.mem_cons.mp seg with e | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have eq : lower.filter (fun m => u < m.1 && m.1 < first.1) = lower.filter (fun m => m.1 < first.1) :=
        List.filter_congr fun m hm => by simp [(bounds m hm).1]
      simpa [gapBalance,balanceWhere,eq,leading,marks] using ends.1
    · rcases List.mem_append.mp later with inside | last
      · obtain ⟨⟨m,n⟩,mem,eq⟩ := List.mem_map.mp inside
        change (m.1,n.1) = (u,v) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact inner (m,n) mem
      · have eq : (u,v) = (final.1,hi) := List.mem_singleton.mp last
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have all : lower.filter (fun m => final.1 < m.1 && m.1 < v) = lower.filter (fun m => final.1 < m.1) :=
          List.filter_congr fun m hm => by simp [(bounds m hm).2]
        simpa [gapBalance,balanceWhere,all,trailing,List.getLast?_eq_some_getLast nonempty,final] using ends.2

private theorem gapBalance_window {lo hi a b : Nat} (marks : List Mark) (left : lo ≤ a) (right : b ≤ hi) :
    gapBalance a b (marks.filter (fun m => lo < m.1 && m.1 < hi)) = gapBalance a b marks := by
  unfold gapBalance balanceWhere
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro m _
  by_cases lower : a < m.1 <;> by_cases upper : m.1 < b
  · simp [lower,upper,left.trans_lt lower,upper.trans_le right]
  all_goals simp [lower,upper]

private theorem gapBalance_reverse (lo hi : Nat) (marks : List Mark) :
    gapBalance lo hi marks.reverse = gapBalance lo hi marks := by
  simp [gapBalance,balanceWhere,List.filter_reverse,List.map_reverse,balance_reverse]

/-- A match between the middle of two increasing lists can retain the
first and last lower markers as the matching end markers. -/
private theorem positioned_with_matched_extremes {first last : Mark} {middle : List Ray}
    {lower : List Mark}
    (ordered : (first :: lower ++ [last]).Pairwise (fun p q => p.1 < q.1))
    (fit : Arrangable 0 0 middle (lower.map Prod.snd)) :
    ∃ top : List Mark,
      top.map Prod.snd = first.2 :: middle ++ [last.2] ∧
      top.Sublist (first :: lower ++ [last]) ∧
      BoundaryBalances 0 0 top (first :: lower ++ [last]) ∧
      (∀ pair ∈ top.zip top.tail, gapBalance pair.1.1 pair.2.1 (first :: lower ++ [last]) = 0) ∧
      top.head? = some first ∧ top.getLast? = some last := by
  have sorted : lower.Pairwise (fun p q => p.1 < q.1) :=
    (List.pairwise_append.mp (List.pairwise_cons.mp ordered).2).1
  have inside (m : Mark) (hm : m ∈ lower) : first.1 < m.1 ∧ m.1 < last.1 :=
    ⟨(List.pairwise_cons.mp ordered).1 m (List.mem_append_left _ hm),
      (List.pairwise_append.mp (List.pairwise_cons.mp ordered).2).2.2 m hm last (by simp)⟩
  have firstLast : first.1 < last.1 :=
    (List.pairwise_cons.mp ordered).1 last (List.mem_append_right _ (by simp))
  obtain ⟨center,projection,sub,ends,gaps⟩ := fit.positioned lower rfl sorted
  let top := first :: center ++ [last]
  have subAll : top.Sublist (first :: lower ++ [last]) := (sub.append (List.Sublist.refl _)).cons_cons _
  have leftMost (p : Mark) (hp : p ∈ first :: lower ++ [last]) : first.1 ≤ p.1 := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_rfl
    · rcases List.mem_append.mp hp with lo | hi
      · exact (inside p lo).1.le
      · exact (List.mem_singleton.mp hi).symm ▸ firstLast.le
  have rightMost (p : Mark) (hp : p ∈ first :: lower ++ [last]) : p.1 ≤ last.1 := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact firstLast.le
    · rcases List.mem_append.mp hp with lo | hi
      · exact (inside p lo).2.le
      · simp only [List.mem_singleton] at hi
        subst p
        exact le_rfl
  have lastIs : top.getLast? = some last := by
    change ((first :: center) ++ [last]).getLast? = some last
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  refine ⟨top,by simp [top,projection],subAll,?_,?_,rfl,lastIs⟩
  · change leading top (first :: lower ++ [last]) = 0 ∧ trailing top (first :: lower ++ [last]) = 0
    have before : (first :: lower ++ [last]).filter (fun m => m.1 < first.1) = [] :=
      List.filter_eq_nil_iff.mpr fun m hm => by simp [(leftMost m hm).not_gt]
    have after : (first :: lower ++ [last]).filter (fun m => last.1 < m.1) = [] :=
      List.filter_eq_nil_iff.mpr fun m hm => by simp [(rightMost m hm).not_gt]
    constructor
    · change balanceWhere (fun m => m.1 < first.1) (first :: lower ++ [last]) = 0
      unfold balanceWhere
      rw [before]
      rfl
    · rw [trailing,lastIs]
      change balance ((List.filter (fun m => m.1 > last.1) (first :: lower ++ [last])).map Prod.snd) = 0
      rw [after]
      rfl
  · intro pair adj
    obtain ⟨p,q⟩ := pair
    have hp := subAll.subset (List.of_mem_zip adj).1
    have hq := subAll.subset (List.mem_of_mem_tail (List.of_mem_zip adj).2)
    have dropEnds : gapBalance p.1 q.1 (first :: lower ++ [last]) = gapBalance p.1 q.1 lower := by
      simp [gapBalance,balanceWhere,List.filter_append,(leftMost p hp).not_gt,(rightMost q hq).not_gt]
    rw [dropEnds]
    have edge : (p.1,q.1) ∈
        (first.1 :: center.map Prod.fst ++ [last.1]).zip (first.1 :: center.map Prod.fst ++ [last.1]).tail := by
      obtain ⟨left,right,eq⟩ := (adjacent_iff _ _ _).mp adj
      have projected := congrArg (List.map Prod.fst) eq
      apply (adjacent_iff _ _ _).mpr
      exact ⟨left.map Prod.fst,right.map Prod.fst,by simpa [top] using projected⟩
    exact zero_gapBalance_of_positioned inside ends gaps edge

private def TightMatch (top window : List Ray) : Prop :=
  (∃ r, top = [r] ∧ window = [r]) ∨
    ∃ first middle last between, top = first :: middle ++ [last] ∧
      window = first :: between ++ [last] ∧ Arrangable 0 0 middle between

private theorem TightMatch.arrangable {top window : List Ray} (tight : TightMatch top window) :
    Arrangable 0 0 top window := by
  rcases tight with ⟨r,rfl,rfl⟩ | ⟨a,top,b,bottom,rfl,rfl,mid⟩
  · exact .matchRay (gap := []) rfl (.done rfl)
  · have final : Arrangable 0 0 [b] [b] := .matchRay (gap := []) rfl (.done rfl)
    have matched : Arrangable 0 0 (top ++ [b]) (bottom ++ [b]) :=
      mid.append (by simpa only [Int.neg_zero] using final)
    exact .matchRay (gap := []) rfl matched

private theorem positioned_floor_window_tight (base : Nat) {top window : List Ray}
    (tight : TightMatch top window) :
    let lower := (floorMarks base window).reverse
    ∃ topMarks, topMarks.map Prod.snd = top.reverse ∧ topMarks.Sublist lower ∧
      BoundaryBalances 0 0 topMarks lower ∧
      (∀ pair ∈ topMarks.zip topMarks.tail, gapBalance pair.1.1 pair.2.1 lower = 0) ∧
      ∃ lo hi, topMarks.head? = some lo ∧ topMarks.getLast? = some hi ∧
        lo.1 = base + 3 ∧ hi.1 = base + 3 * window.length := by
  rcases tight with ⟨r,rfl,rfl⟩ | ⟨first,middle,last,between,rfl,rfl,fit⟩
  · let m : Mark := (base+3,r)
    refine ⟨[m],rfl,List.Sublist.refl _,?_,by simp, m,m,rfl,rfl,rfl,by simp [m]⟩
    change BoundaryBalances 0 0 [m] [m]
    simp [BoundaryBalances,leading,trailing,balanceWhere,balance]
  · let a : Mark := (base+3,last)
    let b : Mark := (base+3*((first :: between ++ [last]).length),first)
    let inner := (floorMarks (base+3) between).reverse
    have windowEq : (floorMarks base (first :: between ++ [last])).reverse = a :: inner ++ [b] := by
      change (floorMarks base (([first] ++ between) ++ [last])).reverse = _
      rw [floorMarks_append,floorMarks_append,List.reverse_append,List.reverse_append]
      have eq : floorMarks (base+3+3*between.length) [first] = [b] := by
        simp [floorMarks,GluingCandidate.descendingValleyMarks,b]
        omega
      rw [show base + 3 * ([last] : List Ray).length = base+3 by simp,eq]
      rfl
    have sorted : (a :: inner ++ [b]).Pairwise (fun p q => p.1 < q.1) := windowEq ▸
      List.pairwise_reverse.mpr (floorMarks_data base (first :: between ++ [last])).2.1
    have readInner : inner.map Prod.snd = between.reverse := by
      rw [show inner = (floorMarks (base+3) between).reverse from rfl,List.map_reverse,(floorMarks_data _ _).1]
    have matchInner : Arrangable 0 0 middle.reverse (inner.map Prod.snd) := readInner.symm ▸ fit.reverse
    obtain ⟨placed,reads,sub,ends,gaps,hFirst,hLast⟩ := positioned_with_matched_extremes sorted matchInner
    rw [windowEq]
    refine ⟨placed,?_,sub,ends,gaps,a,b,hFirst,hLast,rfl,rfl⟩
    simpa [a,b,List.reverse_cons,List.reverse_append,List.append_assoc] using reads

/-- Realize the nested branch of a three-turn valley by first placing the
final descent on the floor and then matching the ascent to the rays it sees. -/
private theorem exists_positioned_three_turn_rays_with
    (left pre underLast beyondLast ascent right : List Ray)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast))
    (tight : Bool) (windowNonempty : tight = true → 0 < underLast.length)
    (extra : Nat → List Mark → Prop)
    (choose : ∀ base, ∃ lastUp : List Mark,
      let lower := (floorMarks base underLast).reverse
      let points := (base + if tight then 2 else 1) :: lastUp.map Prod.fst ++
        [base + 3 * underLast.length + if tight then 1 else 2]
      lastUp.map Prod.snd = right.reverse ∧ lastUp.Sublist lower ∧
      (∀ p ∈ points.zip points.tail, gapBalance p.1 p.2 lower = 0) ∧
      (tight = true → ∃ lo hi, lastUp.head? = some lo ∧ lastUp.getLast? = some hi ∧
        lo.1 = base + 3 ∧ hi.1 = base + 3 * underLast.length) ∧ extra base lastUp) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ∧
      middle.map Prod.snd = ascent ∧ last.Sublist lower ∧ floor = left.length+2 ∧
      0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      (tight = true → ∃ head tail, last.head? = some head ∧ last.getLast? = some tail ∧
        head.1 + 1 = entry ∧ foot + 1 = tail.1) ∧
      (tight = false →
        entry = floor + 3 * (underLast ++ beyondLast).length + 2 ∧
        far = floor + 3 * (underLast ++ beyondLast).length + 3 * pre.length + 3 ∧
        last.map Prod.snd = right ∧ foot = floor + 3 * beyondLast.length + 1) ∧
      extra (floor + 3 * beyondLast.length) last.reverse := by
  let floor := left.length + 2
  let base := floor + 3 * beyondLast.length
  let covered := base + 3 * underLast.length
  let foot := base + if tight then 2 else 1
  let entry := covered + if tight then 1 else 2
  let far := covered + 3 * pre.length + 3
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
  let leftFloor := floorMarks floor beyondLast
  let rightFloor := floorMarks base underLast
  let exposed := floorMarks covered pre
  have floorPos : 0 < floor := by dsimp [floor]; omega
  have floorFoot : floor < foot := by
    cases tight <;> (dsimp [foot,base]; omega)
  have footEntry : foot < entry := by
    by_cases enabled : tight = true
    · have len := windowNonempty enabled
      simp [foot,entry,covered,enabled]
      omega
    · simp [foot,entry,covered,enabled]
  have entryFar : entry < far := by cases tight <;> (dsimp [entry,far]; omega)
  have lowerParts : lower = exposed ++ rightFloor ++ leftFloor := by
    have baseAbove : covered = floor + 3 * (underLast ++ beyondLast).length := by
      dsimp [covered,base]
      simp only [List.length_append]
      omega
    rw [show lower = floorMarks floor (pre ++ (underLast ++ beyondLast)) by rfl,floorMarks_append,
      ← baseAbove,floorMarks_append]
    simp [exposed,rightFloor,leftFloor,base,List.append_assoc]
  obtain ⟨upperRead,upperSorted,upperBounds⟩ := GluingCandidate.ascendingValleyMarks_data 1 left
  obtain ⟨lowerRead,lowerSorted,lowerBounds⟩ := floorMarks_data floor (pre ++ (underLast ++ beyondLast))
  obtain ⟨leftRead,leftSorted,leftBounds⟩ := floorMarks_data floor beyondLast
  obtain ⟨_,rightSorted,rightBounds⟩ := floorMarks_data base underLast
  have onRight (m : Mark) (hm : m ∈ rightFloor) : foot < m.1 ∧ m.1 < entry := by
    have h := rightBounds m hm
    cases tight <;> simp [foot,entry,covered] <;> omega
  have onLeft (m : Mark) (hm : m ∈ leftFloor) : floor < m.1 ∧ m.1 < foot := by
    have h := leftBounds m hm
    cases tight <;> simp [foot,base] <;> omega
  have onExposed (m : Mark) (hm : m ∈ exposed) : entry < m.1 := by
    have h := (floorMarks_data covered pre).2.2 m hm
    cases tight <;> simp [entry] <;> omega
  have leftWindow : lower.filter (fun m => m.1 < foot) = leftFloor := by
    rw [lowerParts,List.filter_append,List.filter_append,
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [(footEntry.trans (onExposed m hm)).not_gt]),
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [(onRight m hm).1.not_gt]),
      List.filter_eq_self.mpr (fun m hm => by simp [(onLeft m hm).2])]
    rfl
  have rightWindow : lower.filter (fun m => foot < m.1 && m.1 < entry) = rightFloor := by
    rw [lowerParts,List.filter_append,List.filter_append,
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [(onExposed m hm).not_gt]),
      List.filter_eq_self.mpr (fun m hm => by simp [(onRight m hm).1,(onRight m hm).2]),
      List.filter_eq_nil_iff.mpr (fun m hm => by simp [(onLeft m hm).2.not_gt])]
    simp
  have risingRight : rightFloor.reverse.Pairwise (fun l r => l.1 < r.1) := List.pairwise_reverse.mpr rightSorted
  obtain ⟨lastUp,lastRead,lastSub,lastGaps,lastPorts,kept⟩ := choose base
  have lastBounds (m : Mark) (hm : m ∈ lastUp) : foot < m.1 ∧ m.1 < entry :=
    onRight m (List.mem_reverse.mp (lastSub.subset hm))
  let seen := leftFloor.reverse ++ lastUp
  have seenRead : seen.map Prod.snd = (right ++ beyondLast).reverse := by
    change (leftFloor.reverse ++ lastUp).map Prod.snd = _
    rw [List.map_append,List.map_reverse,show leftFloor.map Prod.snd = beyondLast from leftRead,lastRead,
      List.reverse_append]
  have seenSorted : seen.Pairwise (fun l r => l.1 < r.1) := List.pairwise_append.mpr
    ⟨List.pairwise_reverse.mpr leftSorted,risingRight.sublist lastSub,fun m hm n hn =>
      (onLeft m (List.mem_reverse.mp hm)).2.trans (lastBounds n hn).1⟩
  have seenBounds (m : Mark) (hm : m ∈ seen) : floor < m.1 ∧ m.1 < entry := by
    rcases List.mem_append.mp hm with hl | hr
    · have h := onLeft m (List.mem_reverse.mp hl)
      exact ⟨h.1,h.2.trans footEntry⟩
    · have h := lastBounds m hr
      exact ⟨floorFoot.trans h.1,h.2⟩
  have fits : Arrangable 0 0 ascent (right ++ beyondLast).reverse := by simpa using fitAscent.reverse
  obtain ⟨middle,middleRead,middleSub,middleEnds,middleGaps⟩ := fits.positioned seen seenRead seenSorted
  let d : Run := ⟨entry,foot,1,lastUp.reverse⟩
  let c : Run := ⟨floor,entry,2,middle⟩
  have dPoints : d.pointsLeftToRight = foot :: lastUp.map Prod.fst ++ [entry] := by
    rw [Run.pointsLeftToRight_eq]
    simp [d,Run.left,Run.right,Run.forward,Run.marksLeftToRight,footEntry.not_gt,
      min_eq_right footEntry.le,max_eq_left footEntry.le]
  have cPoints : c.pointsLeftToRight = floor :: middle.map Prod.fst ++ [entry] := by
    have lt := floorFoot.trans footEntry
    rw [Run.pointsLeftToRight_eq]
    simp [c,Run.left,Run.right,Run.forward,Run.marksLeftToRight,lt,min_eq_left lt.le,max_eq_right lt.le]
  have boundsD {u v : Nat} (gap : (u,v) ∈ d.segments) : foot ≤ u ∧ v ≤ entry := by
    have points := d.segment_endpoints_mem gap
    have bounded (x : Nat) (hx : x ∈ d.points) : foot ≤ x ∧ x ≤ entry := by
      change x ∈ entry :: lastUp.reverse.map Prod.fst ++ [foot] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨footEntry.le,le_rfl⟩
      · rcases List.mem_append.mp hx with hm | endpoint
        · obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hm
          obtain ⟨lo,hi⟩ := lastBounds m (List.mem_reverse.mp mem)
          exact ⟨lo.le,hi.le⟩
        · rw [List.mem_singleton.mp endpoint]
          exact ⟨le_rfl,footEntry.le⟩
    exact ⟨(bounded u points.1).1,(bounded v points.2).2⟩
  have zerosD (u v : Nat) (gap : (u,v) ∈ d.segments) : gapBalance u v lower = 0 := by
    obtain ⟨lo,hi⟩ := boundsD gap
    change (u,v) ∈ d.pointsLeftToRight.zip d.pointsLeftToRight.tail at gap
    have matchZero : gapBalance u v rightFloor.reverse = 0 := lastGaps (u,v) (dPoints ▸ gap)
    rwa [gapBalance_reverse,← rightWindow,gapBalance_window lower lo hi] at matchZero
  have zerosC (u v : Nat) (gap : (u,v) ∈ c.segments) :
      gapBalance u v ((lower.filter (fun m => m.1 < foot)) ++ lastUp.reverse) = 0 := by
    have zone := zero_gapBalance_of_positioned seenBounds middleEnds middleGaps
      (by
        change (u,v) ∈ c.pointsLeftToRight.zip c.pointsLeftToRight.tail at gap
        simpa only [cPoints] using gap)
    have split (xs ys : List Mark) :
        gapBalance u v (xs ++ ys) = gapBalance u v xs + gapBalance u v ys := by
      simp [gapBalance,balanceWhere,List.filter_append,balance_append]
    rw [leftWindow,split,gapBalance_reverse,← gapBalance_reverse u v leftFloor,← split]
    exact zone
  have bottomGrid (m : Mark) (hm : m ∈ lower) : floor < m.1 ∧ m.1 < far ∧ m.1 ≠ foot ∧ m.1 ≠ entry := by
    obtain ⟨lo,hi,grid⟩ := lowerBounds m hm
    refine ⟨by omega,?_,?_,?_⟩
    · dsimp [far,covered,base]
      simp only [List.length_append] at hi
      omega
    · cases tight <;> simp [foot,base] <;> omega
    · cases tight <;> simp [entry,covered,base] <;> omega
  have subLower : lastUp.reverse.Sublist lower := by
    have sub : lastUp.reverse.Sublist rightFloor := by simpa using lastSub.reverse
    rw [lowerParts]
    exact List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right sub)
  have checked := check_positioned_three_turn_rays floorPos floorFoot footEntry entryFar
    upper lower middle lastUp.reverse upperSorted lowerSorted (seenSorted.sublist middleSub)
    (List.pairwise_reverse.mpr (risingRight.sublist lastSub))
    (fun m hm => by have h := upperBounds m hm; dsimp [floor]; omega)
    bottomGrid (fun m hm => seenBounds m (middleSub.subset hm))
    (fun m hm => lastBounds m (List.mem_reverse.mp hm))
    (fun m hm => by
      rw [leftWindow]
      rcases List.mem_append.mp (middleSub.subset hm) with hl | hd
      · exact List.mem_append_left _ (List.mem_reverse.mp hl)
      · exact List.mem_append_right _ (List.mem_reverse.mpr hd))
    (fun m hm => subLower.subset hm) zerosD zerosC
  have lastReads : lastUp.reverse.map Prod.snd = right := by simp [List.map_reverse,lastRead]
  have window (enabled : tight = false) :
      entry = floor + 3 * (underLast ++ beyondLast).length + 2 ∧
      far = floor + 3 * (underLast ++ beyondLast).length + 3 * pre.length + 3 ∧
      lastUp.reverse.map Prod.snd = right ∧ foot = floor + 3 * beyondLast.length + 1 := by
    simp [entry,far,foot,covered,base,enabled,List.length_append,lastReads]
    omega
  refine ⟨floor,foot,entry,far,middle,lastUp.reverse,checked,?_,middleRead,subLower,rfl,floorPos,floorFoot,footEntry,entryFar,
    ?_,window,by simpa only [List.reverse_reverse] using kept⟩
  swap
  · intro enabled
    obtain ⟨lo,hi,head,last,firstCoord,lastCoord⟩ := lastPorts enabled
    refine ⟨hi,lo,by rwa [List.head?_reverse],by rwa [List.getLast?_reverse],?_,?_⟩
    · simp [entry,covered,enabled,lastCoord]
    · simp [foot,enabled,firstCoord]
  have reads (marks : List Mark) :
      marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
        GluingCandidate.valleyLabels (marks.map Prod.snd) := by
    simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
  simp [word,reads,List.append_assoc,upperRead,lowerRead,middleRead,lastReads]

private theorem positioned_floor_window (base : Nat) {right underLast : List Ray}
    (fit : Arrangable 0 0 right underLast) (tight : Bool)
    (trimmed : tight = true → TightMatch right underLast) :
    ∃ lastUp : List Mark,
      let lower := (floorMarks base underLast).reverse
      let points := (base + if tight then 2 else 1) :: lastUp.map Prod.fst ++
        [base + 3 * underLast.length + if tight then 1 else 2]
      lastUp.map Prod.snd = right.reverse ∧ lastUp.Sublist lower ∧
      (∀ p ∈ points.zip points.tail, gapBalance p.1 p.2 lower = 0) ∧
      (tight = true → ∃ lo hi, lastUp.head? = some lo ∧ lastUp.getLast? = some hi ∧
        lo.1 = base + 3 ∧ hi.1 = base + 3 * underLast.length) ∧ True := by
  let lower := (floorMarks base underLast).reverse
  have ⟨read, sorted, bounds⟩ := floorMarks_data base underLast
  have inside (m : Mark) (mem : m ∈ lower) :
      base + (if tight then 2 else 1) < m.1 ∧
      m.1 < base + 3 * underLast.length + (if tight then 1 else 2) := by
    have h := bounds m (List.mem_reverse.mp mem)
    cases tight <;> simp <;> omega
  have possible : ∃ lastUp, lastUp.map Prod.snd = right.reverse ∧ lastUp.Sublist lower ∧
      BoundaryBalances 0 0 lastUp lower ∧
      (∀ p ∈ lastUp.zip lastUp.tail, gapBalance p.1.1 p.2.1 lower = 0) ∧
      (tight = true → ∃ lo hi, lastUp.head? = some lo ∧ lastUp.getLast? = some hi ∧
        lo.1 = base + 3 ∧ hi.1 = base + 3 * underLast.length) := by
    by_cases enabled : tight = true
    · obtain ⟨lastUp,reads,sub,ends,gaps,ports⟩ := positioned_floor_window_tight base (trimmed enabled)
      exact ⟨lastUp,reads,sub,ends,gaps,fun _ => ports⟩
    · obtain ⟨lastUp,reads,sub,ends,gaps⟩ := fit.reverse.positioned lower
        (by dsimp [lower]; rw [List.map_reverse,read]) (List.pairwise_reverse.mpr sorted)
      exact ⟨lastUp,reads,sub,ends,gaps,fun h => (enabled h).elim⟩
  obtain ⟨lastUp,reads,sub,ends,gaps,ports⟩ := possible
  exact ⟨lastUp,reads,sub,fun _ mem => zero_gapBalance_of_positioned inside ends gaps mem,ports,trivial⟩

private theorem TightMatch.window_nonempty {top window : List Ray} (h : TightMatch top window) :
    0 < window.length := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl,_⟩ <;> simp

/-- Realize the nested branch of a three-turn valley by first placing the
final descent on the floor and then matching the ascent to the rays it sees. -/
theorem exists_positioned_three_turn_rays_of_nested_match
    (left pre underLast beyondLast ascent right : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ∧
      0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far := by
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,_,_,_,fp,ff,fe,ef,_,_,_⟩ :=
    exists_positioned_three_turn_rays_with left pre underLast beyondLast ascent right fitAscent false
      (by simp) (fun _ _ => True) (fun base => positioned_floor_window base fitLast false (by simp))
  exact ⟨floor,foot,entry,far,middle,last,checked,reads,fp,ff,fe,ef⟩

/-- The nested placement puts the exposed floor prefix between the third turn
and the first turn. The first turn lies on the floor grid. -/
theorem exists_positioned_three_turn_rays_of_nested_match_with_floor_window
    (left pre underLast beyondLast ascent right : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ∧
      floor = left.length + 2 ∧ 0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      entry = floor + 3 * (underLast ++ beyondLast).length + 2 ∧
      far = floor + 3 * (underLast ++ beyondLast).length + 3 * pre.length + 3 ∧
      last.map Prod.snd = right := by
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,_,_,loc,fp,ff,fe,ef,_,window,_⟩ :=
    exists_positioned_three_turn_rays_with left pre underLast beyondLast ascent right fitAscent false
      (by simp) (fun _ _ => True) (fun base => positioned_floor_window base fitLast false (by simp))
  obtain ⟨entryAt, farAt, labels, _⟩ := window rfl
  exact ⟨floor,foot,entry,far,middle,last,checked,reads,loc,fp,ff,fe,ef,entryAt,farAt,labels⟩

/-- Place a three-turn valley using a prescribed match in the descent's
floor window. Data about that match is retained for extending the drawing. -/
theorem exists_positioned_three_turn_rays_with_floor_match
    (left pre under beyond ascent right : List Ray)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyond))
    (extra : Nat → List Mark → Prop)
    (choose : ∀ base, ∃ lastUp : List Mark,
      let lower := (floorMarks base under).reverse
      let points := (base+1) :: lastUp.map Prod.fst ++ [base + 3*under.length + 2]
      lastUp.map Prod.snd = right.reverse ∧ lastUp.Sublist lower ∧
      (∀ p ∈ points.zip points.tail, gapBalance p.1 p.2 lower = 0) ∧ extra base lastUp) :
    ∃ (rising descending : List Mark),
      let floor := left.length + 2
      let base := floor + 3*beyond.length
      let foot := base + 1
      let entry := base + 3*under.length + 2
      let far := base + 3*under.length + 3*pre.length + 3
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let bottom := floorMarks floor (pre ++ (under ++ beyond))
      check [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩] = true ∧
      rising.map Prod.snd = ascent ∧ descending.map Prod.snd = right ∧ extra base descending.reverse := by
  obtain ⟨floor,foot,entry,far,middle,last,checked,_,middleRead,_,location,_,_,_,_,_,window,kept⟩ :=
    exists_positioned_three_turn_rays_with left pre under beyond ascent right fitAscent false (by simp) extra
      (fun base => by
        obtain ⟨marks,read,sub,gaps,kept⟩ := choose base
        exact ⟨marks,read,sub,gaps,by simp,kept⟩)
  obtain ⟨entryAt, farAt, lastRead, footAt⟩ := window rfl
  refine ⟨middle,last,?_,middleRead,lastRead,?_⟩
  · have entryAt' : entry = floor + 3*beyond.length + 3*under.length + 2 := by
      simp only [List.length_append] at entryAt
      omega
    have farAt' : far = floor + 3*beyond.length + 3*under.length + 3*pre.length + 3 := by
      simp only [List.length_append] at farAt
      omega
    simpa only [entryAt',farAt',footAt,location] using checked
  · simpa only [location] using kept

/-- The foot of the descent separates its floor window from the floor
rays that are visible directly to the ascent. -/
theorem exists_positioned_three_turn_rays_at_floor_cut
    (left pre underLast beyondLast ascent right : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ∧
      floor = left.length + 2 ∧ 0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      foot = floor + 3 * beyondLast.length + 1 ∧ middle.map Prod.snd = ascent ∧ last.map Prod.snd = right := by
  obtain ⟨floor, foot, entry, far, middle, last, checked, reads, middleRead, _, loc, fp, ff, fe, ef, _, window, _⟩ :=
    exists_positioned_three_turn_rays_with left pre underLast beyondLast ascent right fitAscent false
      (by simp) (fun _ _ => True) (fun base => positioned_floor_window base fitLast false (by simp))
  obtain ⟨_, _, lastRead, footAt⟩ := window rfl
  exact ⟨floor, foot, entry, far, middle, last, checked, reads, loc, fp, ff, fe, ef, footAt, middleRead, lastRead⟩

/-- Four runs of a checked centerline alternate directions, starting rightward. -/
theorem four_run_directions_of_check {a b c d : Run} (checked : check [a,b,c,d] = true) :
    a.forward = true ∧ b.forward = false ∧ c.forward = true ∧ d.forward = false := by
  have path := RunConnections.of_check checked
  have joinAB := path.connectors a b (by simp)
  have joinBC := path.connectors b c (by simp)
  have joinCD := path.connectors c d (by simp)
  simp only [joins,Bool.and_eq_true,bne_iff_ne] at joinAB joinBC joinCD
  have forwardA : a.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true,List.head?_cons,Option.map_some,Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  have forwardB : b.forward = false := by cases dir : b.forward <;> simp_all
  have forwardC : c.forward = true := by cases dir : c.forward <;> simp_all
  have forwardD : d.forward = false := by cases dir : d.forward <;> simp_all
  exact ⟨forwardA,forwardB,forwardC,forwardD⟩

/-- If an east-west-east diagram finishes at an extreme, the last
descent is lower than the first descent. The middle ascent is higher
than the opening arm, which lies inside the span of the first descent. -/
theorem east_west_east_extreme_finish_heights {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (firstEast : b.height < a.height) (west : b.height < c.height)
    (lastEast : d.height < c.height)
    (extreme : ∀ s ∈ [a,b,c], if d.forward then s.right < d.finish else d.finish < s.left) :
    d.height < b.height ∧ a.height < c.height ∧ b.start < c.finish ∧ b.finish < a.start := by
  let runs : List Run := [a,b,c,d]
  have path := RunConnections.of_check checked
  have joinAB := path.connectors a b (by simp)
  have joinBC := path.connectors b c (by simp)
  have joinCD := path.connectors c d (by simp)
  simp only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at joinAB joinBC joinCD
  obtain ⟨forwardA,forwardB,forwardC,forwardD⟩ := four_run_directions_of_check checked
  have ordered := ordered_of_check checked
  have leftB : b.left = b.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have rightB : b.right = b.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have leftC : c.left = c.start := min_eq_left (of_decide_eq_true forwardC).le
  have rightC : c.right = c.finish := max_eq_right (of_decide_eq_true forwardC).le
  have leftD : d.left = d.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have rightD : d.right = d.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have cWide : c.start < c.finish := of_decide_eq_true forwardC
  have bWide : b.finish < b.start := lt_of_le_of_ne
    (Nat.le_of_not_gt (of_decide_eq_false forwardB))
    (b.start_ne_finish (List.all_eq_true.mp ordered b (by simp))).symm
  have dFar : d.finish < b.finish := by simpa [forwardD,leftB] using extreme b (by simp)
  have dCovers : d.covers b.finish = true := by
    have near : d.finish ≤ c.start := joinBC.1.1 ▸ dFar.le
    simp [Run.covers,leftD,rightD,← joinCD.1.1,joinBC.1.1,cWide.le,near]
  have distinct := (RunConditions.of_check checked).heights
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,not_or,List.nodup_nil,and_true] at distinct
  have low : d.height < b.height := by
    by_contra! high
    have bridge := List.all_eq_true.mp joinBC.2 d (by simp [runs] : d ∈ runs)
    have between : b.height < d.height := lt_of_le_of_ne high distinct.2.1.2
    simp [min_eq_left west.le,max_eq_right west.le,between,lastEast,dCovers] at bridge
  have wide : b.start < c.finish := by
    by_contra! small
    have bCovers : b.covers c.finish = true := by
      simp [Run.covers,leftB,rightB,joinBC.1.1,cWide.le,small]
    have bridge := List.all_eq_true.mp joinCD.2 b (by simp [runs] : b ∈ runs)
    simp [min_eq_right lastEast.le,max_eq_left lastEast.le,low,west,bCovers] at bridge
  have cCovers : c.covers a.finish = true := by
    simp [Run.covers,leftC,rightC,joinAB.1.1,← joinBC.1.1,bWide.le,wide.le]
  have high : a.height < c.height := by
    by_contra! lowA
    have bridge := List.all_eq_true.mp joinAB.2 c (by simp [runs] : c ∈ runs)
    have between : c.height < a.height := lt_of_le_of_ne lowA (Ne.symm distinct.1.2.1)
    simp [min_eq_right firstEast.le,max_eq_left firstEast.le,west,between,cCovers] at bridge
  have contained : b.finish < a.start := by
    by_contra! outside
    have aCovers : a.covers b.finish = true := by
      have heading : a.start < a.finish := of_decide_eq_true forwardA
      have left : a.left = a.start := min_eq_left heading.le
      have right : a.right = a.finish := max_eq_right heading.le
      simp [Run.covers,left,right,outside,joinAB.1.1,bWide.le]
    have bridge := List.all_eq_true.mp joinBC.2 a (by simp [runs] : a ∈ runs)
    simp [min_eq_left west.le,max_eq_right west.le,firstEast,high,aCovers] at bridge
  exact ⟨low,high,wide,contained⟩

private theorem visibleBalance_east_west_east_ascent {a b c d : Run} {lo hi : Nat}
    (low : d.height < b.height) (firstEast : b.height < a.height) (high : a.height < c.height)
    (leftEq : b.left = c.left) (rightEq : a.right = b.right)
    (bOrdered : b.wellOrdered = true) (loBound : c.left ≤ lo) (hiBound : hi ≤ c.right) :
    visibleBalance [a,b,c,d] c lo hi = gapBalance lo hi
      ((b.marksLeftToRight.filter (fun m => m.1 < a.left)) ++ a.marksLeftToRight ++
        (d.marksLeftToRight.filter (fun m => b.right < m.1))) := by
  let runs : List Run := [a,b,c,d]
  let left := b.marksLeftToRight.filter (fun m => m.1 < a.left)
  let right := d.marksLeftToRight.filter (fun m => b.right < m.1)
  let seen := left ++ a.marksLeftToRight ++ right
  have west := firstEast.trans high
  have lastEast := low.trans west
  have coversC (x : Nat) (lx : lo < x) (rx : x < hi) : c.covers x = true := by
    simp [Run.covers,loBound.trans lx.le,rx.le.trans hiBound]
  have visA (x : Nat) : visible runs a c x = c.covers x := by
    simp [visible,runs,high,firstEast.not_gt,(low.trans firstEast).not_gt]
  have visB (x : Nat) : visible runs b c x = (c.covers x && !a.covers x) := by
    simp [visible,runs,firstEast,high,west,low.not_gt]
  have visD (x : Nat) : visible runs d c x = (c.covers x && !(a.covers x || b.covers x)) := by
    simp [visible,runs,low,low.trans firstEast,high,west,lastEast]
  let inGap : Mark → Bool := fun m => lo < m.1 && m.1 < hi
  have swap (r : Run) (test : Mark → Bool) :
      balanceWhere test r.marksLeftToRight = balanceWhere test r.marks := by
    cases dir : r.forward <;> simp [Run.marksLeftToRight,dir,balanceWhere,
      List.filter_reverse,List.map_reverse,balance_reverse]
  have aEq : balanceWhere (fun m => inGap m && visible runs a c m.1) a.marks =
      balanceWhere inGap a.marksLeftToRight := by
    rw [swap]
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m _
    by_cases lx : lo < m.1 <;> by_cases rx : m.1 < hi
    · simp [inGap,lx,rx,visA,coversC m.1 lx rx]
    all_goals simp [inGap,lx,rx]
  have bEq : balanceWhere (fun m => inGap m && visible runs b c m.1) b.marks =
      balanceWhere inGap left := by
    unfold left
    simp only [balanceWhere,List.filter_filter]
    change _ = balanceWhere (fun m => inGap m && m.1 < a.left) b.marksLeftToRight
    rw [swap]
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m mem
    have before := (b.mark_inside bOrdered mem).2
    by_cases lx : lo < m.1 <;> by_cases rx : m.1 < hi
    · simp [inGap,lx,rx,visB,Run.covers,loBound.trans lx.le,rx.le.trans hiBound,rightEq,before.le]
      by_cases side : m.1 < a.left
      · simp [side,side.not_ge]
      · simp [side,Nat.le_of_not_gt side]
    all_goals simp [inGap,lx,rx]
  have dEq : balanceWhere (fun m => inGap m && visible runs d c m.1) d.marks =
      balanceWhere inGap right := by
    unfold right
    simp only [balanceWhere,List.filter_filter]
    change _ = balanceWhere (fun m => inGap m && b.right < m.1) d.marksLeftToRight
    rw [swap]
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m _
    by_cases lx : lo < m.1 <;> by_cases rx : m.1 < hi
    · have inB := loBound.trans lx.le
      rw [← leftEq] at inB
      by_cases outside : b.right < m.1
      · simp [inGap,lx,rx,visD,Run.covers,loBound.trans lx.le,rx.le.trans hiBound,rightEq,outside.not_ge,outside]
      · simp [inGap,lx,rx,visD,Run.covers,loBound.trans lx.le,rx.le.trans hiBound,inB,Nat.le_of_not_gt outside,outside]
    all_goals simp [inGap,lx,rx]
  have cEq : balanceWhere (fun m => inGap m && visible runs c c m.1) c.marks = 0 := by
    simp [balanceWhere,visible,balance]
  change visibleBalance runs c lo hi = gapBalance lo hi seen
  simp only [visibleBalance,runs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  change balanceWhere (fun m => inGap m && visible runs a c m.1) a.marks +
    (balanceWhere (fun m => inGap m && visible runs b c m.1) b.marks +
      (balanceWhere (fun m => inGap m && visible runs c c m.1) c.marks +
        balanceWhere (fun m => inGap m && visible runs d c m.1) d.marks)) = _
  rw [aEq,bEq,cEq,dEq,zero_add]
  have split : gapBalance lo hi seen =
      balanceWhere inGap left + balanceWhere inGap a.marksLeftToRight + balanceWhere inGap right := by
    simp only [gapBalance,seen,balanceWhere,List.filter_append,List.map_append,balance_append,inGap]
  rw [split]
  omega

/-- The ascent of an east-west-east extreme finish matches the rays on
the opening arm, the uncovered part of the first descent, and the
part of the last descent beyond the first turn. -/
theorem east_west_east_extreme_finish_visible_match {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (firstEast : b.height < a.height) (west : b.height < c.height)
    (lastEast : d.height < c.height)
    (extreme : ∀ s ∈ [a,b,c], if d.forward then s.right < d.finish else d.finish < s.left) :
    Arrangable 0 0 (c.marksLeftToRight.map Prod.snd)
      (((b.marksLeftToRight.filter (fun m => m.1 < a.left)) ++ a.marksLeftToRight ++
        (d.marksLeftToRight.filter (fun m => b.right < m.1))).map Prod.snd) := by
  let runs : List Run := [a,b,c,d]
  obtain ⟨low,high,wide,contained⟩ := east_west_east_extreme_finish_heights checked firstEast west lastEast extreme
  have path := RunConnections.of_check checked
  have ab := path.connectors a b (by simp)
  have bc := path.connectors b c (by simp)
  have cd := path.connectors c d (by simp)
  simp only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ab bc cd
  obtain ⟨forwardA,forwardB,forwardC,forwardD⟩ := four_run_directions_of_check checked
  have aLeft : a.left = a.start := min_eq_left (of_decide_eq_true forwardA).le
  have aRight : a.right = a.finish := max_eq_right (of_decide_eq_true forwardA).le
  have bLeft : b.left = b.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have bRight : b.right = b.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have cLeft : c.left = c.start := min_eq_left (of_decide_eq_true forwardC).le
  have cRight : c.right = c.finish := max_eq_right (of_decide_eq_true forwardC).le
  have dLeft : d.left = d.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have dRight : d.right = d.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have leftEq : b.left = c.left := by rw [bLeft,cLeft,bc.1.1]
  have rightEq : a.right = b.right := by rw [aRight,bRight,ab.1.1]
  have rightEnd : d.right = c.right := by rw [dRight,cRight,cd.1.1]
  have bBeforeA : b.left < a.left := by simpa only [bLeft,aLeft] using contained
  have bBeforeC : b.right < c.right := by simpa only [bRight,cRight] using wide
  have dBefore : d.left < c.left := by
    rw [← leftEq,dLeft]
    simpa [forwardD] using extreme b (by simp)
  have allOrdered (r : Run) (mem : r ∈ runs) : r.wellOrdered = true :=
    List.all_eq_true.mp (ordered_of_check checked) r mem
  have aMem : a ∈ runs := by simp [runs]
  have bMem : b ∈ runs := by simp [runs]
  have cMem : c ∈ runs := by simp [runs]
  have dMem : d ∈ runs := by simp [runs]
  have memMark (r : Run) (m : Mark) : m ∈ r.marksLeftToRight ↔ m ∈ r.marks := by
    cases dir : r.forward <;> simp [Run.marksLeftToRight,dir]
  have bounds (r : Run) (mem : r ∈ runs) {m : Mark} (mark : m ∈ r.marksLeftToRight) :
      r.left < m.1 ∧ m.1 < r.right :=
    r.mark_inside (allOrdered r mem) ((memMark r m).mp mark)
  let left := b.marksLeftToRight.filter (fun m => m.1 < a.left)
  let right := d.marksLeftToRight.filter (fun m => b.right < m.1)
  let seen := left ++ a.marksLeftToRight ++ right
  have leftSpan (m : Mark) (mem : m ∈ left) : c.left < m.1 ∧ m.1 < a.left := by
    exact ⟨leftEq ▸ (bounds b bMem (List.mem_filter.mp mem).1).1,of_decide_eq_true (List.mem_filter.mp mem).2⟩
  have rightSpan (m : Mark) (mem : m ∈ right) : b.right < m.1 ∧ m.1 < c.right := by
    exact ⟨of_decide_eq_true (List.mem_filter.mp mem).2,rightEnd ▸ (bounds d dMem (List.mem_filter.mp mem).1).2⟩
  have aWidth : a.left < a.right := by simpa [aLeft,aRight] using of_decide_eq_true forwardA
  have seenSpan (m : Mark) (mem : m ∈ seen) : c.left < m.1 ∧ m.1 < c.right := by
    rcases List.mem_append.mp mem with inner | outer
    · rcases List.mem_append.mp inner with before | inside
      · obtain ⟨lo,hi⟩ := leftSpan m before
        exact ⟨lo,hi.trans (aWidth.trans (rightEq ▸ bBeforeC))⟩
      · obtain ⟨lo,hi⟩ := bounds a aMem inside
        exact ⟨(leftEq ▸ bBeforeA).trans lo,(rightEq ▸ hi).trans bBeforeC⟩
    · obtain ⟨lo,hi⟩ := rightSpan m outer
      have bw : b.left < b.right := bBeforeA.trans (rightEq ▸ aWidth)
      exact ⟨(leftEq ▸ bw).trans lo,hi⟩
  have seenSorted : seen.Pairwise (fun p q => p.1 < q.1) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨(b.marks_increasing (allOrdered b bMem)).sublist List.filter_sublist,
        a.marks_increasing (allOrdered a aMem),?_⟩,
      (d.marks_increasing (allOrdered d dMem)).sublist List.filter_sublist,?_⟩
    · intro p hp q hq
      exact (leftSpan p hp).2.trans (bounds a aMem hq).1
    · intro p hp q hq
      have hi : p.1 < a.right := (List.mem_append.mp hp).elim
        (fun m => (leftSpan p m).2.trans aWidth) (fun m => (bounds a aMem m).2)
      exact (rightEq ▸ hi).trans (rightSpan q hq).1
  have matching : c.marksLeftToRight.Sublist seen := by
    let _ : Std.Irrefl (fun p q : Mark => p.1 < q.1) := ⟨fun p => Nat.lt_irrefl p.1⟩
    let _ : Std.Antisymm (fun p q : Mark => p.1 < q.1) := ⟨fun _ _ p q => (Nat.lt_asymm p q).elim⟩
    let sorted := c.marks_increasing (allOrdered c cMem)
    apply List.sublist_of_subperm_of_pairwise (List.subperm_of_subset sorted.nodup ?_) sorted seenSorted
    intro m mem
    have mark := (memMark c m).mp mem
    obtain ⟨lo,hi⟩ := bounds c cMem mem
    by_cases before : m.1 < a.left
    · have covered : b.covers m.1 = true := by
        simp [Run.covers,leftEq,lo.le,before.le.trans (rightEq ▸ aWidth.le)]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr
        ⟨(memMark b m).mpr (match_of_check checked cMem bMem mark west covered),decide_eq_true before⟩))
    · by_cases after : b.right < m.1
      · have covered : d.covers m.1 = true := by simp [Run.covers,rightEnd,dBefore.le.trans lo.le,hi.le]
        exact List.mem_append_right _ (List.mem_filter.mpr
          ⟨(memMark d m).mpr (match_of_check checked cMem dMem mark lastEast covered),decide_eq_true after⟩)
      · have covered : a.covers m.1 = true := by
          simp [Run.covers,rightEq,Nat.le_of_not_gt before,Nat.le_of_not_gt after]
        exact List.mem_append_left _ (List.mem_append_right _
          ((memMark a m).mpr (match_of_check checked cMem aMem mark high covered)))
  have zero {lo hi : Nat} (seg : (lo,hi) ∈ c.segments) : gapBalance lo hi seen = 0 := by
    obtain ⟨p,q⟩ := c.segment_endpoints_mem seg
    have loBound := (c.point_between_edges (allOrdered c cMem) p).1
    have hiBound := (c.point_between_edges (allOrdered c cMem) q).2
    have covered : constrained runs c lo hi = true := (constrained_iff _ _ _ _).mpr fun x hx hx' =>
      ⟨d,dMem,lastEast,dBefore.le.trans (loBound.trans hx),hx'.trans_le (hiBound.trans_eq rightEnd.symm)⟩
    have checkGap := balance_of_check checked cMem seg covered
    rw [visibleBalance_east_west_east_ascent low firstEast high leftEq rightEq
      (allOrdered b bMem) loBound hiBound] at checkGap
    exact checkGap
  exact Run.arrangable_of_positioned_gaps (allOrdered c cMem) matching seenSorted seenSpan
    (fun {_ _} seg => zero seg)

private theorem split_sorted_marks_at (t : Nat) (xs : List Mark)
    (sorted : xs.Pairwise (fun m n => m.1 < n.1)) (away : ∀ m ∈ xs, m.1 ≠ t) :
    xs = xs.filter (fun m => m.1 < t) ++ xs.filter (fun m => t < m.1) := by
  induction xs with
  | nil => rfl
  | cons m rest ih =>
    obtain ⟨ahead,tail⟩ := List.pairwise_cons.mp sorted
    have tailAway := fun n mem => away n (List.mem_cons_of_mem _ mem)
    by_cases earlier : m.1 < t
    · simp only [List.filter_cons,earlier,decide_true,lt_asymm earlier,decide_false,
        Bool.false_eq_true,ite_true,ite_false,List.cons_append]
      simpa only [Bool.false_eq_true,ite_false] using congrArg (List.cons m) (ih tail tailAway)
    · have later : t < m.1 := lt_of_le_of_ne (Nat.le_of_not_gt earlier)
        (Ne.symm (away m List.mem_cons_self))
      have all : ∀ n ∈ rest, t < n.1 := fun n mem => later.trans (ahead n mem)
      have noLeft : rest.filter (fun n => n.1 < t) = [] :=
        List.filter_eq_nil_iff.mpr (fun n mem => by simp [(all n mem).not_gt])
      have allRight : rest.filter (fun n => t < n.1) = rest :=
        List.filter_eq_self.mpr (fun n mem => decide_eq_true (all n mem))
      simp [earlier,later,noLeft,allRight]

/-- An extreme endpoint forces three compatible matches in the
east-west-east diagram. The two lower matches use nested windows,
and the ascent matches the rays visible after inserting the opening arm. -/
theorem east_west_east_extreme_finish_compatible_matches {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (firstEast : b.height < a.height) (west : b.height < c.height)
    (lastEast : d.height < c.height)
    (extreme : ∀ s ∈ [a,b,c], if d.forward then s.right < d.finish else d.finish < s.left) :
    ∃ (beforeB underA beforeD underB beyondD : List Ray),
      b.marksLeftToRight.map Prod.snd = beforeB ++ underA ∧
      d.marksLeftToRight.map Prod.snd = beforeD ++ (underB ++ beyondD) ∧
      Arrangable 0 0 (a.marksLeftToRight.map Prod.snd) underA ∧
      Arrangable 0 0 (b.marksLeftToRight.map Prod.snd) underB ∧
      Arrangable 0 0 (c.marksLeftToRight.map Prod.snd) (beforeB ++ a.marksLeftToRight.map Prod.snd ++ beyondD) := by
  let runs : List Run := [a,b,c,d]
  obtain ⟨low,high,wide,contained⟩ := east_west_east_extreme_finish_heights checked firstEast west lastEast extreme
  have path := RunConnections.of_check checked
  have ab := path.connectors a b (by simp)
  have bc := path.connectors b c (by simp)
  have cd := path.connectors c d (by simp)
  simp only [joins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ab bc cd
  obtain ⟨forwardA,forwardB,_,forwardD⟩ := four_run_directions_of_check checked
  have aLeft : a.left = a.start := min_eq_left (of_decide_eq_true forwardA).le
  have aRight : a.right = a.finish := max_eq_right (of_decide_eq_true forwardA).le
  have bLeft : b.left = b.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have bRight : b.right = b.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardB))
  have dLeft : d.left = d.finish := min_eq_right (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have dRight : d.right = d.start := max_eq_left (Nat.le_of_not_gt (of_decide_eq_false forwardD))
  have rightEq : a.right = b.right := by rw [aRight,bRight,ab.1.1]
  have bLeftD : d.left < b.left := by simpa [dLeft,forwardD] using extreme b (by simp)
  have bRightD : b.right < d.right := by simpa only [bRight,dRight,← cd.1.1] using wide
  have aBefore : b.left < a.left := by simpa only [bLeft,aLeft] using contained
  have bFacing : Facing runs b d b.left b.right := by
    refine ⟨by simp [runs],by simp [runs],low,le_rfl,le_rfl,bLeftD.le,bRightD.le,?_⟩
    intro s mem above below _ _ _
    simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> omega
  have aFacing : Facing runs a b a.left a.right := by
    refine ⟨by simp [runs],by simp [runs],firstEast,le_rfl,le_rfl,aBefore.le,rightEq.le,?_⟩
    intro s mem above below _ _ _
    simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> omega
  let beforeB := b.marksLeftToRight.filter (fun m => m.1 < a.left)
  let underA := b.marksLeftToRight.filter (fun m => a.left < m.1)
  let beforeD := d.marksLeftToRight.filter (fun m => m.1 < b.left)
  let underB := d.marksLeftToRight.filter (fun m => b.left < m.1 && m.1 < b.right)
  let beyondD := d.marksLeftToRight.filter (fun m => b.right < m.1)
  have bSorted := b.marks_increasing (List.all_eq_true.mp (ordered_of_check checked) b (by simp))
  have dSorted := d.marks_increasing (List.all_eq_true.mp (ordered_of_check checked) d (by simp))
  have away (r : Run) (mem : r ∈ runs) (m : Mark) (mark : m ∈ r.marksLeftToRight) :
      m.1 ∉ [a.start,a.finish,b.finish,c.finish,d.finish] := by
    have present : m ∈ r.marks := by cases forward : r.forward <;> simpa [Run.marksLeftToRight,forward] using mark
    exact path.marks r mem m present
  have bSplit : b.marksLeftToRight = beforeB ++ underA := by
    apply split_sorted_marks_at _ _ bSorted
    intro m mem same
    exact away b (by simp [runs]) m mem (by simp [aLeft] at same; simp [same])
  have dSplit : d.marksLeftToRight = beforeD ++ (underB ++ beyondD) := by
    have left : d.marksLeftToRight = beforeD ++
        d.marksLeftToRight.filter (fun m => b.left < m.1) := by
      apply split_sorted_marks_at _ _ dSorted
      intro m mem same
      exact away d (by simp [runs]) m mem (by simp [bLeft] at same; simp [same])
    have right : d.marksLeftToRight.filter (fun m => b.left < m.1) = underB ++ beyondD := by
      have aw : a.left < a.right := by
        simpa only [aLeft,aRight] using (of_decide_eq_true forwardA : a.start < a.finish)
      have bw : b.left < b.right := aBefore.trans (rightEq ▸ aw)
      obtain split := split_sorted_marks_at b.right (d.marksLeftToRight.filter (fun m => b.left < m.1))
        (dSorted.sublist List.filter_sublist) fun m mem same =>
          away d (by simp [runs]) m (List.mem_filter.mp mem).1 (by rw [same,bRight,← ab.1.1]; simp)
      rw [List.filter_filter,List.filter_filter] at split
      have fade : d.marksLeftToRight.filter (fun m => b.right < m.1 && b.left < m.1) = beyondD := by
        apply List.filter_congr
        intro m _
        by_cases after : b.right < m.1 <;> simp [after,bw.trans]
      have same : d.marksLeftToRight.filter (fun m => m.1 < b.right && b.left < m.1) = underB := by
        apply List.filter_congr
        intro m _
        exact Bool.and_comm _ _
      rwa [same,fade] at split
    exact left.trans (congrArg (beforeD ++ ·) right)
  have aMatch := aFacing.arrangable_full_span checked
  have filterA : b.marksLeftToRight.filter (fun m => a.left < m.1 && m.1 < a.right) = underA := by
    apply List.filter_congr
    intro m mem
    have present : m ∈ b.marks := by simpa [Run.marksLeftToRight,forwardB] using mem
    have hi := (b.mark_inside (List.all_eq_true.mp (ordered_of_check checked) b (by simp)) present).2
    simp [rightEq,hi]
  rw [filterA] at aMatch
  exact ⟨beforeB.map Prod.snd,underA.map Prod.snd,beforeD.map Prod.snd,underB.map Prod.snd,beyondD.map Prod.snd,
    by simpa only [List.map_append] using congrArg (List.map Prod.snd) bSplit,
    by simpa only [List.map_append] using congrArg (List.map Prod.snd) dSplit,
    aMatch,bFacing.arrangable_full_span checked,
    by simpa only [List.map_append] using east_west_east_extreme_finish_visible_match checked firstEast west lastEast extreme⟩

private theorem check_positioned_east_west_east {base start turn far : Nat}
    (basePos : 0 < base) (baseStart : base < start) (startTurn : start < turn) (turnFar : turn < far)
    {opening descent ascent floor : List Mark}
    (openOrder : (Run.mk start turn 2 opening).wellOrdered = true)
    (downOrder : (Run.mk turn base 1 descent).wellOrdered = true)
    (upOrder : (Run.mk base far 3 ascent).wellOrdered = true)
    (floorOrder : (Run.mk far 0 0 floor).wellOrdered = true)
    (openingMatch : opening.Sublist descent.reverse)
    (descentMatch : descent.Sublist floor)
    (ascentMatch : ascent.Sublist
      ((descent.reverse.filter (fun m => m.1 < start)) ++ opening ++
        (floor.reverse.filter (fun m => turn < m.1))))
    (clear : ∀ m ∈ floor, m.1 ∉ [0,base,start,turn,far])
    (openBalance : ∀ u v, (u,v) ∈ (Run.mk start turn 2 opening).segments → gapBalance u v descent = 0)
    (downBalance : ∀ u v, (u,v) ∈ (Run.mk turn base 1 descent).segments → gapBalance u v floor = 0)
    (upBalance : ∀ u v, (u,v) ∈ (Run.mk base far 3 ascent).segments →
      gapBalance u v ((descent.reverse.filter (fun m => m.1 < start)) ++ opening ++
        (floor.reverse.filter (fun m => turn < m.1))) = 0) :
    check [⟨start,turn,2,opening⟩,⟨turn,base,1,descent⟩,⟨base,far,3,ascent⟩,⟨far,0,0,floor⟩] = true := by
  let a : Run := ⟨start,turn,2,opening⟩
  let b : Run := ⟨turn,base,1,descent⟩
  let c : Run := ⟨base,far,3,ascent⟩
  let d : Run := ⟨far,0,0,floor⟩
  let runs : List Run := [a,b,c,d]
  change check runs = true
  have baseTurn := baseStart.trans startTurn
  have baseFar := baseTurn.trans turnFar
  have farPos := basePos.trans baseFar
  have aDir : a.forward = true := decide_eq_true startTurn
  have bDir : b.forward = false := decide_eq_false baseTurn.not_gt
  have cDir : c.forward = true := decide_eq_true baseFar
  have dDir : d.forward = false := decide_eq_false farPos.not_gt
  have aLeft : a.left = start := min_eq_left startTurn.le
  have aRight : a.right = turn := max_eq_right startTurn.le
  have bLeft : b.left = base := min_eq_right baseTurn.le
  have bRight : b.right = turn := max_eq_left baseTurn.le
  have cLeft : c.left = base := min_eq_left baseFar.le
  have cRight : c.right = far := max_eq_right baseFar.le
  have dLeft : d.left = 0 := min_eq_right farPos.le
  have dRight : d.right = far := max_eq_left farPos.le
  have lowerA (m : Mark) (mem : m ∈ opening) : m ∈ descent :=
    List.mem_reverse.mp (openingMatch.subset mem)
  have seenC (m : Mark) (mem : m ∈ ascent) :
      (m ∈ descent ∧ m.1 < start) ∨ m ∈ opening ∨ (m ∈ floor ∧ turn < m.1) := by
    have seen := ascentMatch.subset mem
    simp only [List.mem_append,List.mem_filter,List.mem_reverse,decide_eq_true_eq] at seen
    exact seen.elim (fun own => own.imp id Or.inl) (fun own => Or.inr (Or.inr own))
  have oneFloor (top bottom : Run) (ordered : top.wellOrdered = true) (lower : bottom.height < top.height)
      {u v : Nat} (seg : (u,v) ∈ top.segments) :
      visibleBalance [bottom] top u v = gapBalance u v bottom.marks := by
    have ⟨p,q⟩ := top.segment_endpoints_mem seg
    have left := (top.point_between_edges ordered p).1
    have right := (top.point_between_edges ordered q).2
    simp only [visibleBalance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    unfold gapBalance balanceWhere
    congr 2
    apply List.filter_congr
    intro m _
    by_cases lo : u < m.1 <;> by_cases hi : m.1 < v
    · simp [lo,hi,visible,lower,Run.covers,left.trans lo.le,hi.le.trans right]
    all_goals simp [lo,hi]
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by change ([2,1,3,0] : List Nat).Nodup; decide,?_⟩
    intro r mem
    simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · change ChecksAgainst a [b,d]
      refine ⟨openOrder,?_,?_⟩
      · intro m hm s sm _
        rcases List.mem_pair.mp sm with rfl | rfl
        · exact lowerA m hm
        · exact descentMatch.subset (lowerA m hm)
      · intro u v seg _
        have ⟨p,q⟩ := a.segment_endpoints_mem seg
        have l := (a.point_between_edges openOrder p).1
        have r := (a.point_between_edges openOrder q).2
        rw [aLeft] at l
        rw [aRight] at r
        have drop : visibleBalance [b,d] a u v = visibleBalance [b] a u v := by
          simp only [visibleBalance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
          have hidden : balanceWhere (fun m => u < m.1 && m.1 < v && visible [b,d] d a m.1) floor = 0 := by
            unfold balanceWhere
            rw [List.filter_eq_nil_iff.mpr]
            · rfl
            · intro m _
              by_cases left : u < m.1 <;> by_cases right : m.1 < v
              · have covers : b.covers m.1 = true := by
                  simp [Run.covers,bLeft,bRight,baseStart.le.trans (l.trans left.le),right.le.trans r]
                simp [visible,left,right,b,d,a,covers]
              all_goals simp [left,right]
          have same (x : Nat) : visible [b,d] b a x = visible [b] b a x := by simp [visible,a,b,d]
          rw [hidden,Int.add_zero]
          simp [same]
        rw [drop,oneFloor a b openOrder (by change 1 < 2; decide) seg]
        exact openBalance u v seg
    · change ChecksAgainst b [d]
      refine ⟨downOrder,fun m hm s sm _ => List.mem_singleton.mp sm ▸ descentMatch.subset hm,?_⟩
      intro u v seg _
      rw [oneFloor b d downOrder (by change 0 < 1; decide) seg]
      exact downBalance u v seg
    · change ChecksAgainst c [a,b,d]
      refine ⟨upOrder,?_,?_⟩
      · intro m hm s sm covers
        simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
        have fromC := seenC m hm
        rcases sm with rfl | rfl | rfl
        · rcases fromC with ⟨_,before⟩ | present | ⟨_,after⟩
          · simp [Run.covers,aLeft,before.not_ge] at covers
          · exact present
          · simp [Run.covers,aRight,after.not_ge] at covers
        · rcases fromC with ⟨present,_⟩ | present | ⟨_,after⟩
          · exact present
          · exact lowerA m present
          · simp [Run.covers,bRight,after.not_ge] at covers
        · rcases fromC with ⟨present,_⟩ | present | ⟨present,_⟩
          · exact descentMatch.subset present
          · exact descentMatch.subset (lowerA m present)
          · exact present
      · intro u v seg _
        obtain ⟨p,q⟩ := c.segment_endpoints_mem seg
        have lo := (c.point_between_edges upOrder p).1
        have hi := (c.point_between_edges upOrder q).2
        have matchSum := visibleBalance_east_west_east_ascent (a := a) (b := b) (c := c) (d := d)
          (by change 0 < 1; decide) (by change 1 < 2; decide) (by change 2 < 3; decide) (bLeft.trans cLeft.symm) (aRight.trans bRight.symm) downOrder lo hi
        have dropSelf : visibleBalance [a,b,c,d] c u v = visibleBalance [a,b,d] c u v := by
          rw [← visibleBalance_belowHeight (cut := c.height) (runs := runs) le_rfl]
          rfl
        rw [← dropSelf,matchSum]
        simpa only [Run.marksLeftToRight,aDir,bDir,dDir,ite_true,Bool.false_eq_true,ite_false,aLeft,bRight] using
          upBalance u v seg
    · change ChecksAgainst d []
      refine ⟨floorOrder,by simp,?_⟩
      intro u v seg covers
      have step := d.segment_lt floorOrder seg
      obtain ⟨w,mem,_⟩ := (constrained_iff [] d u v).mp covers u le_rfl step
      exact (List.not_mem_nil mem).elim
  have path : RunConnections runs := by
    refine ⟨?_,?_,?_⟩
    · have stations : stationAbscissas runs = [start,turn,base,far,0] := rfl
      rw [stations]
      simp [basePos.ne.symm,baseStart.ne.symm,baseTurn.ne.symm,baseFar.ne,startTurn.ne,
        (startTurn.trans turnFar).ne,(basePos.trans baseStart).ne.symm,
        (basePos.trans baseTurn).ne.symm,farPos.ne.symm,turnFar.ne]
    · intro p q adjacent
      have aMissBase : a.covers base = false := by simp [Run.covers,aLeft,baseStart.not_ge]
      have aMissFar : a.covers far = false := by simp [Run.covers,aRight,turnFar.not_ge]
      have bMissFar : b.covers far = false := by simp [Run.covers,bRight,turnFar.not_ge]
      simp only [runs,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,List.mem_cons,
        List.not_mem_nil,or_false,Prod.mk.injEq] at adjacent
      rcases adjacent with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [joins,runs,a,b,c,d,aDir,bDir,cDir,dDir,aMissBase,aMissFar,bMissFar]
    · intro r mem m hm
      have inFloor : m ∈ floor := by
        simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact descentMatch.subset (lowerA m hm)
        · exact descentMatch.subset hm
        · rcases seenC m hm with ⟨present,_⟩ | present | ⟨present,_⟩
          · exact descentMatch.subset present
          · exact descentMatch.subset (lowerA m present)
          · exact present
        · exact hm
      have stations : stationAbscissas runs = [start,turn,base,far,0] := rfl
      rw [stations]
      simpa [or_assoc,or_left_comm,or_comm] using clear m inFloor
  exact path.check conditions aDir

private def risingFloorMarks (base : Nat) (rays : List Ray) : List Mark :=
  (floorMarks base rays.reverse).reverse

private theorem risingFloorMarks_append (base : Nat) (left right : List Ray) :
    risingFloorMarks base (left ++ right) =
      risingFloorMarks base left ++ risingFloorMarks (base + 3 * left.length) right := by
  simp only [risingFloorMarks,List.reverse_append,floorMarks_append,List.length_reverse]

private theorem risingFloorMarks_data (base : Nat) (rays : List Ray) :
    (risingFloorMarks base rays).map Prod.snd = rays ∧
    (risingFloorMarks base rays).Pairwise (fun m n => m.1 < n.1) ∧
    ∀ m ∈ risingFloorMarks base rays, base + 3 ≤ m.1 ∧ m.1 ≤ base + 3 * rays.length ∧
      m.1 % 3 = base % 3 := by
  obtain ⟨read,ordered,bounds⟩ := floorMarks_data base rays.reverse
  refine ⟨by simp [risingFloorMarks,List.map_reverse,read],
    List.pairwise_reverse.mpr ordered,?_⟩
  intro m mem
  simpa only [List.length_reverse] using bounds m (List.mem_reverse.mp mem)

/-- Realize three compatible matches as an east-west-east drawing.
The middle ascent receives its rays from the opening arm, the portion
of the first descent to its left, and the final descent beyond the turn. -/
theorem exists_east_west_east_extreme_finish_of_compatible_matches
    (opening ascent beforeB underA beforeD underB beyondD : List Ray)
    (marked : opening ≠ [])
    (matchA : Arrangable 0 0 opening underA)
    (matchB : Arrangable 0 0 (beforeB ++ underA) underB)
    (matchC : Arrangable 0 0 ascent (beforeB ++ opening ++ beyondD)) :
    ∃ (before : List Run) (last : Run), check (before ++ [last]) = true ∧
      word (before ++ [last]) = GluingCandidate.valleyLabels opening ++ [Junction.east] ++
        GluingCandidate.valleyLabels (beforeB ++ underA).reverse ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++
        GluingCandidate.valleyLabels (beforeD ++ (underB ++ beyondD)).reverse ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left := by
  let offset := 3 * beforeD.length
  let boundary := offset + 3 * underB.length
  let base := offset + 1
  let turn := boundary + 2
  let far := boundary + 3 * beyondD.length + 3
  let prior := risingFloorMarks 0 beforeD
  let under := risingFloorMarks offset underB
  let beyond := risingFloorMarks boundary beyondD
  let floor := prior ++ under ++ beyond
  have floorEq : floor = risingFloorMarks 0 (beforeD ++ (underB ++ beyondD)) := by
    simp [floor,prior,under,beyond,boundary,offset,risingFloorMarks_append,List.append_assoc]
  obtain ⟨underRead,underSorted,underBounds⟩ := risingFloorMarks_data offset underB
  obtain ⟨bMarks,bRead,bSub,bEnds,bGaps⟩ := matchB.positioned under underRead underSorted
  obtain ⟨p,q,bSplit,readP,readQ⟩ := List.map_eq_append_iff.mp bRead
  obtain ⟨pq,qq,across⟩ := List.pairwise_append.mp (bSplit ▸ underSorted.sublist bSub)
  obtain ⟨aMarks,aRead,aSub,aEnds,aGaps⟩ := matchA.positioned q readQ qq
  have aNonempty : aMarks ≠ [] := fun nil => marked (by simpa [nil] using aRead.symm)
  let start := (p.getLast?.map Prod.fst).getD base + 1
  have underIn (m : Mark) (mem : m ∈ under) : base < m.1 ∧ m.1 + 1 < turn ∧ m.1 % 3 = 0 := by
    obtain ⟨l,h,g⟩ := underBounds m mem
    dsimp [base,turn,boundary,offset] at *
    omega
  have leftUnder (m : Mark) (mem : m ∈ p) : m ∈ under :=
    bSub.subset (bSplit.symm ▸ List.mem_append_left _ mem)
  have rightUnder (m : Mark) (mem : m ∈ q) : m ∈ under :=
    bSub.subset (bSplit.symm ▸ List.mem_append_right _ mem)
  have baseStart : base < start := by
    by_cases empty : p = []
    · simp [start,empty]
    · have used := leftUnder (p.getLast empty) (List.getLast_mem empty)
      have before := (underIn _ used).1
      simp only [start,List.getLast?_eq_some_getLast empty,Option.map_some,Option.getD_some]
      omega
  have startOff : start % 3 ≠ 0 := by
    by_cases empty : p = []
    · simp [start,empty,base,offset]
      omega
    · have used := leftUnder (p.getLast empty) (List.getLast_mem empty)
      have mod := (underIn _ used).2.2
      simp only [start,List.getLast?_eq_some_getLast empty,Option.map_some,Option.getD_some]
      omega
  have pBefore (m : Mark) (mem : m ∈ p) : m.1 < start := by
    have nonempty : p ≠ [] := List.ne_nil_of_mem mem
    let last := p.getLast nonempty
    have split : p = p.dropLast ++ [last] := (List.dropLast_append_getLast nonempty).symm
    have before : m.1 ≤ last.1 := by
      rw [split] at mem pq
      rcases List.mem_append.mp mem with old | lastMem
      · exact ((List.pairwise_append.mp pq).2.2 m old last (by simp)).le
      · exact le_of_eq (congrArg Prod.fst (List.mem_singleton.mp lastMem))
    simpa [start,last,List.getLast?_eq_some_getLast nonempty] using Nat.lt_succ_of_le before
  have qAfter (m : Mark) (mem : m ∈ q) : start < m.1 := by
    have mod := (underIn m (rightUnder m mem)).2.2
    have le : start ≤ m.1 := by
      by_cases empty : p = []
      · have below := (underIn m (rightUnder m mem)).1
        simpa [start,empty] using Nat.succ_le_of_lt below
      · have below := across (p.getLast empty) (List.getLast_mem empty) m mem
        simpa [start,List.getLast?_eq_some_getLast empty] using Nat.succ_le_of_lt below
    exact lt_of_le_of_ne le (fun same => startOff (same ▸ mod))
  have startTurn : start < turn := by
    obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil aMarks aNonempty
    have used := aSub.subset mem
    exact (qAfter m used).trans (by have bound := (underIn m (rightUnder m used)).2.1; omega)
  have turnFar : turn < far := by dsimp [turn,far]; omega
  have baseFar := baseStart.trans (startTurn.trans turnFar)
  have pBounds (m : Mark) (mem : m ∈ p) : base < m.1 ∧ m.1 < far :=
    ⟨(underIn _ (leftUnder m mem)).1,(pBefore m mem).trans (startTurn.trans turnFar)⟩
  have aBounds (m : Mark) (mem : m ∈ aMarks) : start < m.1 ∧ m.1 < turn :=
    ⟨qAfter m (aSub.subset mem),by have bound := (underIn _ (rightUnder m (aSub.subset mem))).2.1; omega⟩
  have outerBounds (m : Mark) (mem : m ∈ beyond) : turn < m.1 ∧ m.1 < far := by
    obtain ⟨lo,hi,_⟩ := (risingFloorMarks_data _ _).2.2 m mem
    dsimp [beyond,turn,far] at *
    omega
  let seen := p ++ aMarks ++ beyond
  have seenRead : seen.map Prod.snd = beforeB ++ opening ++ beyondD := by
    simp [seen,readP,aRead,beyond,(risingFloorMarks_data _ _).1,List.append_assoc]
  have seenSorted : seen.Pairwise (fun m n => m.1 < n.1) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨pq,qq.sublist aSub,?_⟩,
      (risingFloorMarks_data _ _).2.1,?_⟩
    · intro m mm n nm
      exact (pBefore m mm).trans (aBounds n nm).1
    · intro m mm n nm
      have left : m.1 < turn := (List.mem_append.mp mm).elim
        (fun mem => (pBefore m mem).trans startTurn) (fun mem => (aBounds m mem).2)
      exact left.trans (outerBounds n nm).1
  obtain ⟨cMarks,cRead,cSub,cEnds,cGaps⟩ := matchC.positioned seen seenRead seenSorted
  have seenBounds (m : Mark) (mem : m ∈ seen) : base < m.1 ∧ m.1 < far := by
    rcases List.mem_append.mp mem with middle | outer
    · rcases List.mem_append.mp middle with b | a
      · exact pBounds m b
      · exact ⟨baseStart.trans (aBounds m a).1,(aBounds m a).2.trans turnFar⟩
    · exact ⟨(baseStart.trans startTurn).trans (outerBounds m outer).1,(outerBounds m outer).2⟩
  have bBounds (m : Mark) (mem : m ∈ bMarks) : base < m.1 ∧ m.1 < turn := by
    obtain ⟨lo,hi,_⟩ := underIn m (bSub.subset mem)
    exact ⟨lo,(Nat.le_succ _).trans_lt hi⟩
  have floorSorted := (risingFloorMarks_data 0 (beforeD ++ (underB ++ beyondD))).2.1
  have floorBounds (m : Mark) (mem : m ∈ floor) : 0 < m.1 ∧ m.1 < far := by
    rw [floorEq] at mem
    obtain ⟨lo,hi,_⟩ := (risingFloorMarks_data _ _).2.2 m mem
    simp only [List.length_append] at hi
    dsimp [far,boundary,offset]
    omega
  let a : Run := ⟨start,turn,2,aMarks⟩
  let b : Run := ⟨turn,base,1,bMarks.reverse⟩
  let c : Run := ⟨base,far,3,cMarks⟩
  let d : Run := ⟨far,0,0,floor.reverse⟩
  have basePos : 0 < base := by simp [base]
  have farPos := basePos.trans baseFar
  have baseTurn := baseStart.trans startTurn
  have aDir : a.forward = true := decide_eq_true startTurn
  have bDir : b.forward = false := decide_eq_false baseTurn.not_gt
  have cDir : c.forward = true := decide_eq_true baseFar
  have dDir : d.forward = false := decide_eq_false farPos.not_gt
  have aOrder : a.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [aDir,ite_true,a,Run.points] using pairwiseWithEnds (qq.sublist aSub) aBounds startTurn
  have bOrder : b.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [bDir,Bool.false_eq_true,ite_false,b,Run.points] using
      pairwiseWithEnds (rel := fun x y => y < x) (List.pairwise_reverse.mpr (underSorted.sublist bSub))
        (fun m mem => ⟨(bBounds m (List.mem_reverse.mp mem)).2,
          (bBounds m (List.mem_reverse.mp mem)).1⟩) baseTurn
  have cOrder : c.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [cDir,ite_true,c,Run.points] using
      pairwiseWithEnds (seenSorted.sublist cSub) (fun m mem => seenBounds m (cSub.subset mem)) baseFar
  have dOrder : d.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [dDir,Bool.false_eq_true,ite_false,d,Run.points] using
      pairwiseWithEnds (rel := fun x y => y < x) (List.pairwise_reverse.mpr (floorEq.symm ▸ floorSorted))
        (fun m mem => ⟨(floorBounds m (List.mem_reverse.mp mem)).2,
          (floorBounds m (List.mem_reverse.mp mem)).1⟩) farPos
  have aFit : aMarks.Sublist bMarks := aSub.trans (bSplit.symm ▸ List.sublist_append_right _ _)
  have underSub : under.Sublist floor :=
    List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right (List.Sublist.refl _))
  have bFit : bMarks.reverse.Sublist floor.reverse := (bSub.trans underSub).reverse
  have visibleList : bMarks.filter (fun m => m.1 < start) = p ∧ floor.filter (fun m => turn < m.1) = beyond := by
    constructor
    · rw [bSplit,List.filter_append,List.filter_eq_self.mpr (fun m mem => by simp [pBefore m mem]),
        List.filter_eq_nil_iff.mpr (fun m mem => by simp [(qAfter m mem).not_gt]),List.append_nil]
    · have priorBefore (m : Mark) (mem : m ∈ prior) : m.1 < turn := by
        have bound := (risingFloorMarks_data 0 beforeD).2.2 m mem |>.2.1
        dsimp [turn,boundary,offset]
        omega
      simp only [floor,List.filter_append]
      rw [List.filter_eq_nil_iff.mpr (fun m mem => by simp [(priorBefore m mem).not_gt]),
        List.filter_eq_nil_iff.mpr (fun m mem => by simp [((Nat.le_succ _).trans_lt (underIn m mem).2.1).not_gt]),
        List.filter_eq_self.mpr (fun m mem => by simp [(outerBounds m mem).1]),List.nil_append,List.nil_append]
  have clear (m : Mark) (mem : m ∈ floor.reverse) : m.1 ∉ [0,base,start,turn,far] := by
    have belongs := List.mem_reverse.mp mem
    have endpoints := floorBounds m belongs
    have mod := (risingFloorMarks_data 0 (beforeD ++ (underB ++ beyondD))).2.2 m (floorEq ▸ belongs) |>.2.2
    have near : m.1 ≠ base := by dsimp [base,offset]; omega
    have center : m.1 ≠ start := fun same => startOff (same ▸ mod)
    have farSide : m.1 ≠ turn := by dsimp [turn,boundary,offset]; omega
    simp [endpoints.1.ne.symm,near,center,farSide,endpoints.2.ne]
  have aBalance (u v : Nat) (seg : (u,v) ∈ a.segments) : gapBalance u v bMarks.reverse = 0 := by
    have ⟨lo,_⟩ := a.segment_endpoints_mem seg
    have lower : start ≤ u := by
      have place := (a.point_between_edges aOrder lo).1
      simpa [a,Run.left,min_eq_left startTurn.le] using place
    have emptyP : gapBalance u v p = 0 := by
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr (fun m mem => by simp [((pBefore m mem).trans_le lower).not_gt])]
      rfl
    have gapZero : gapBalance u v q = 0 := zero_gapBalance_of_positioned
      (fun m mem => ⟨qAfter m mem,(Nat.le_succ _).trans_lt (underIn _ (rightUnder m mem)).2.1⟩)
      aEnds aGaps (by simpa only [a,Run.segments,Run.pointsLeftToRight,aDir,ite_true,Run.points] using seg)
    have total : gapBalance u v bMarks = gapBalance u v p + gapBalance u v q := by
      simp [bSplit,gapBalance,balanceWhere,List.filter_append,balance_append]
    rw [gapBalance_reverse,total,emptyP,gapZero]
    rfl
  have bBalance (u v : Nat) (seg : (u,v) ∈ b.segments) : gapBalance u v floor.reverse = 0 := by
    have ⟨lo,hi⟩ := b.segment_endpoints_mem seg
    have lower : base ≤ u := by simpa [b,Run.left,min_eq_right baseTurn.le] using
      (b.point_between_edges bOrder lo).1
    have upper : v ≤ turn := by simpa [b,Run.right,max_eq_left baseTurn.le] using
      (b.point_between_edges bOrder hi).2
    have emptyPrior : gapBalance u v prior = 0 := by
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro m mem
        have bounds := (risingFloorMarks_data 0 beforeD).2.2 m mem
        have before : m.1 ≤ u := by dsimp [base,offset] at *; omega
        simp [before.not_gt]
    have emptyBeyond : gapBalance u v beyond = 0 := by
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr (fun m mem => by simp [(upper.trans_lt (outerBounds m mem).1).not_gt])]
      rfl
    have positions : b.pointsLeftToRight = base :: bMarks.map Prod.fst ++ [turn] := by
      rw [Run.pointsLeftToRight_eq]
      simp [b,Run.marksLeftToRight,bDir,Run.left,Run.right,min_eq_right baseTurn.le,max_eq_left baseTurn.le]
    have gapZero : gapBalance u v under = 0 := zero_gapBalance_of_positioned
      (fun m mem => ⟨(underIn m mem).1,(Nat.le_succ _).trans_lt (underIn m mem).2.1⟩)
      bEnds bGaps (by
        change (u,v) ∈ b.pointsLeftToRight.zip b.pointsLeftToRight.tail at seg
        rwa [positions] at seg)
    have total : gapBalance u v floor = gapBalance u v prior + gapBalance u v under + gapBalance u v beyond := by
      simp [floor,gapBalance,balanceWhere,List.filter_append,balance_append,Int.add_assoc]
    rw [gapBalance_reverse,total,emptyPrior,gapZero,emptyBeyond]
    rfl
  have cBalance (u v : Nat) (seg : (u,v) ∈ c.segments) : gapBalance u v seen = 0 :=
    zero_gapBalance_of_positioned seenBounds cEnds cGaps
      (by simpa only [c,Run.segments,Run.pointsLeftToRight,cDir,ite_true,Run.points] using seg)
  have valid : check [a,b,c,d] = true := by
    apply check_positioned_east_west_east basePos baseStart startTurn turnFar aOrder bOrder cOrder dOrder
    · simpa only [List.reverse_reverse] using aFit
    · exact bFit
    · simpa only [List.reverse_reverse,visibleList.1,visibleList.2,seen] using cSub
    · exact clear
    · exact aBalance
    · exact bBalance
    · intro u v seg
      simpa only [List.reverse_reverse,visibleList.1,visibleList.2,seen] using cBalance u v seg
  have letters (ms : List Mark) : ms.map (fun m => if m.2 = .north then Junction.north else .south) =
      GluingCandidate.valleyLabels (ms.map Prod.snd) := by
    simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
  refine ⟨[a,b,c],d,valid,?_,fun s mem => ?_⟩
  · simp [word,a,b,c,d,letters,aRead,bRead,cRead,floorEq,(risingFloorMarks_data _ _).1,
      List.map_reverse,List.append_assoc]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      simp only [dDir,Bool.false_eq_true,ite_false,a,b,c,d,Run.left] <;> omega

/-- Three matches for the ray runs of an east-west-east word. Each
run is supplied in word order, and each descending run is read
backwards when matched along the horizontal axis. -/
def EastWestEastMatches (opening descent ascent finish : List Ray) : Prop :=
  ∃ beforeB underA beforeD underB beyondD : List Ray,
    descent.reverse = beforeB ++ underA ∧ finish.reverse = beforeD ++ (underB ++ beyondD) ∧
    Arrangable 0 0 opening underA ∧ Arrangable 0 0 descent.reverse underB ∧
    Arrangable 0 0 ascent (beforeB ++ opening ++ beyondD)

/-- Once the opening can be matched, it suffices to use the shortest
matched suffix of the first descent. Moving its boundary to that suffix
only inserts rays of zero total balance into the lower word for the ascent. -/
theorem east_west_east_matches_iff_of_shortest_opening
    {opening descent ascent finish under : List Ray} (suffix : under <:+ descent.reverse)
    (fits : Arrangable 0 0 opening under)
    (shortest : ∀ other, other <:+ descent.reverse → Arrangable 0 0 opening other →
      under.length ≤ other.length) :
    EastWestEastMatches opening descent ascent finish ↔
      ∃ beforeD underB beyondD : List Ray,
        finish.reverse = beforeD ++ (underB ++ beyondD) ∧
        Arrangable 0 0 descent.reverse underB ∧
        Arrangable 0 0 ascent ((descent.reverse.take (descent.length - under.length)) ++
          opening ++ beyondD) := by
  obtain ⟨pre, read⟩ := List.suffix_iff_exists_eq_append.mp suffix
  have size : descent.length - under.length = pre.length := by
    have eq := congrArg List.length read
    simp only [List.length_reverse, List.length_append] at eq
    omega
  have front : descent.reverse.take (descent.length - under.length) = pre := by
    rw [size, read, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [front]
  constructor
  · rintro ⟨beforeB, underA, beforeD, underB, beyondD, readB, readD, fitsA, fitsB, fitsC⟩
    have longer := shortest underA (List.suffix_iff_exists_eq_append.mpr ⟨beforeB, readB⟩) fitsA
    have lengths : beforeB.length ≤ pre.length := by
      have eq := congrArg List.length (readB.symm.trans read)
      simp only [List.length_append] at eq
      omega
    have begins : beforeB <+: pre := by
      rw [List.prefix_iff_eq_take]
      have eq := congrArg (List.take beforeB.length) (readB.symm.trans read)
      simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.take_append_of_le_length lengths] using eq
    obtain ⟨between, readPre⟩ := List.prefix_iff_exists_eq_append.mp begins
    have mid : balance between = 0 := by
      have eq := congrArg balance (read.symm.trans readB)
      rw [readPre] at eq
      simp only [balance_append, fitsA.total_balance, fits.total_balance, Int.zero_add,
        Int.add_zero] at eq
      omega
    exact ⟨beforeD, underB, beyondD, readD, fitsB, by
      rw [readPre]
      simpa only [List.append_assoc] using
        (Arrangable.insert_balanced_bottom (pre := beforeB) (tail := opening ++ beyondD)
          (by simpa only [List.append_assoc] using fitsC) mid)⟩
  · rintro ⟨beforeD, underB, beyondD, readD, fitsB, fitsC⟩
    exact ⟨pre, under, beforeD, underB, beyondD, read, readD, fits, fitsB, fitsC⟩

/-- Three compatible matches characterize which east-west-east words
with a marked opening have a checked drawing ending at an extreme. -/
theorem east_west_east_extreme_finish_iff_matches
    (opening descent ascent finish : List Ray) (marked : opening ≠ []) :
    (∃ (before : List Run) (last : Run), check (before ++ [last]) = true ∧
      word (before ++ [last]) = GluingCandidate.valleyLabels opening ++ [Junction.east] ++
        GluingCandidate.valleyLabels descent ++ [Junction.west] ++ GluingCandidate.valleyLabels ascent ++
        [Junction.east] ++ GluingCandidate.valleyLabels finish ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left) ↔
    EastWestEastMatches opening descent ascent finish := by
  constructor
  · rintro ⟨before,last,checked,read,extreme⟩
    obtain ⟨a,b,c,d,shape,firstEast,west,lastEast,openRead,descentRead,ascentRead,finishRead⟩ :=
      GluingCandidate.read_three_turn_rays checked
        (by simpa only [List.append_assoc,List.singleton_append] using read)
    obtain ⟨rfl,endEq⟩ := List.append_inj'
      (show before ++ [last] = [a,b,c] ++ [d] from shape) rfl
    obtain rfl := List.singleton_inj.mp endEq
    obtain ⟨aDir,bDir,cDir,dDir⟩ := four_run_directions_of_check checked
    simpa only [EastWestEastMatches,Run.marksLeftToRight,aDir,bDir,cDir,dDir,Bool.false_eq_true,
      ite_true,ite_false,List.map_reverse,openRead,descentRead,ascentRead,finishRead] using
      east_west_east_extreme_finish_compatible_matches checked firstEast west lastEast extreme
  · rintro ⟨beforeB,underA,beforeD,underB,beyondD,bRead,dRead,matchA,matchB,matchC⟩
    obtain ⟨before,last,valid,read,extreme⟩ := exists_east_west_east_extreme_finish_of_compatible_matches
      opening ascent beforeB underA beforeD underB beyondD marked matchA (bRead ▸ matchB) matchC
    rw [← bRead,← dRead,List.reverse_reverse,List.reverse_reverse] at read
    exact ⟨before,last,valid,read,extreme⟩

/-- An unmarked ascent requires only the total balance of its visible
rays. The opening match replaces a suffix of the first descent with
rays of equal balance while keeping the other matches valid. -/
theorem exists_extreme_finish_of_unmarked_ascent_matches
    (left pre under beyond : List Ray) (descent : List Ray)
    (marked : left ≠ []) {net : Int}
    (firstMatch : Arrangable 0 net left.reverse descent.reverse)
    (underMatch : Arrangable 0 0 descent under)
    (upperMatch : Arrangable 0 0 ([] : List Ray) (descent ++ beyond)) :
    ∃ (before : List Run) (last : Run), check (before ++ [last]) = true ∧
      word (before ++ [last]) = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels descent.reverse ++ [Junction.west,Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (under ++ beyond)).reverse ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨before,ray,after,parts,prefixFit⟩ :=
    firstMatch.prefix_ending_at_match (by simpa using marked)
  have descentRead : descent = after.reverse ++ (before ++ [ray]).reverse := by
    simpa only [List.reverse_append,List.reverse_reverse] using congrArg List.reverse parts
  have openingFit : Arrangable 0 0 left (before ++ [ray]).reverse := by
    simpa only [List.reverse_reverse] using prefixFit.reverse
  have upper : Arrangable 0 0 ([] : List Ray) (after.reverse ++ left ++ beyond) := by
    apply Arrangable.done
    have same := openingFit.total_balance
    have zero := upperMatch.total_balance
    simp only [descentRead,balance_append,balance,Int.add_zero,Int.zero_add] at same zero ⊢
    omega
  obtain ⟨preRuns,last,checked,read,extreme⟩ := exists_east_west_east_extreme_finish_of_compatible_matches
    left [] after.reverse (before ++ [ray]).reverse pre under beyond marked openingFit
    (descentRead ▸ underMatch) upper
  rw [← descentRead] at read
  exact ⟨preRuns,last,checked,by simpa [GluingCandidate.valleyLabels,List.append_assoc] using read,extreme⟩

/-- Place the nested matches with both end segments of the final descent
of unit width. Every other segment of that descent ends at two rays. -/
theorem exists_tight_three_turn_drawing
    (left pre underLast beyondLast ascent right : List Ray)
    (marked : right ≠ []) (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ∧
      floor = left.length+2 ∧ 0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      ∃ head tail, last.head? = some head ∧ last.getLast? = some tail ∧
        head.1 + 1 = entry ∧ foot + 1 = tail.1 := by
  obtain ⟨skipped,retained,trailing,split,_,zero,matched⟩ := fitLast.trim_end_gaps marked
  have arranged := fitAscent.insert_balanced_bottom (gap := trailing) zero
  have shape : pre ++ (underLast ++ beyondLast) = (pre ++ skipped) ++ (retained ++ (trailing ++ beyondLast)) := by
    rw [split]
    simp only [List.append_assoc]
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,_,_,loc,fp,ff,fe,ef,ports,_,_⟩ :=
    exists_positioned_three_turn_rays_with left (pre ++ skipped) retained (trailing ++ beyondLast) ascent right
      (by simpa only [List.append_assoc] using arranged) true (fun _ => TightMatch.window_nonempty matched)
      (fun _ _ => True) (fun base => positioned_floor_window base (TightMatch.arrangable matched) true (fun _ => matched))
  have shape : (pre ++ skipped) ++ (retained ++ (trailing ++ beyondLast)) = pre ++ (underLast ++ beyondLast) := shape.symm
  simp only [shape] at checked reads
  exact ⟨floor,foot,entry,far,middle,last,checked,reads,loc,fp,ff,fe,ef,ports rfl⟩

/-- A marked last arm anchored in a balanced floor suffix gives a
four-run drawing with the first arm above the unmarked third run. -/
theorem exists_positioned_three_turn_valley_at_floor (left pre suffix right : List Ray)
    (marked : right ≠ []) (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    ∃ (floor foot entry far : Nat) (last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let bottom := floorMarks floor (pre ++ suffix)
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,[]⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++ GluingCandidate.valleyLabels (pre ++ suffix) ++
        [Junction.west,Junction.east] ++ GluingCandidate.valleyLabels right ∧
      floor = left.length+2 ∧ 0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      (∃ m, last.head? = some m ∧ m.1 + 1 = entry ∧ m ∈ bottom) ∧
      (∃ m, last.getLast? = some m ∧ foot + 1 = m.1 ∧ m ∈ bottom) := by
  obtain ⟨skipped,retained,trailing,split,_,postBalance,matched⟩ := fits.trim_end_gaps marked
  have total := fits.total_balance
  have sees : Arrangable 0 0 ([] : List Ray).reverse (right ++ trailing) := .done (by
    rw [zero] at total
    rw [balance_append,postBalance]
    omega)
  obtain ⟨floor,foot,entry,far,middle,last,checked,reads,ascentLabels,subLower,loc,fp,ff,fe,ef,ports,_,_⟩ :=
    exists_positioned_three_turn_rays_with left (pre ++ skipped) retained trailing [] right
      sees true (fun _ => TightMatch.window_nonempty matched) (fun _ _ => True)
      (fun base => positioned_floor_window base (TightMatch.arrangable matched) true (fun _ => matched))
  have shape : (pre ++ skipped) ++ (retained ++ trailing) = pre ++ suffix := by
    rw [split]
    simp only [List.append_assoc]
  have empty := List.map_eq_nil_iff.mp ascentLabels
  rw [shape,empty] at checked reads
  rw [shape] at subLower
  obtain ⟨head,tail,firstMark,lastMark,firstCoord,lastCoord⟩ := ports rfl
  exact ⟨floor,foot,entry,far,last,checked,by simpa [GluingCandidate.valleyLabels,List.append_assoc] using reads,
    loc,fp,ff,fe,ef,⟨head,firstMark,firstCoord,subLower.subset (List.mem_of_head? firstMark)⟩,
    ⟨tail,lastMark,lastCoord,subLower.subset (List.mem_of_getLast? lastMark)⟩⟩

theorem exists_positioned_three_turn_valley_of_balanced_suffix (left pre suffix right : List Ray)
    (marked : right ≠ []) (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    ∃ (floor foot entry far : Nat) (last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let bottom := floorMarks floor (pre ++ suffix)
      let runs : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,[]⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++ GluingCandidate.valleyLabels (pre ++ suffix) ++
        [Junction.west,Junction.east] ++ GluingCandidate.valleyLabels right ∧
      0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      (∃ m, last.head? = some m ∧ m.1 + 1 = entry ∧ m ∈ bottom) ∧
      (∃ m, last.getLast? = some m ∧ foot + 1 = m.1 ∧ m ∈ bottom) := by
  obtain ⟨floor,foot,entry,far,last,checked,reads,_,pos,ff,fe,ef,hd,tl⟩ :=
    exists_positioned_three_turn_valley_at_floor left pre suffix right marked zero fits
  exact ⟨floor,foot,entry,far,last,checked,reads,pos,ff,fe,ef,hd,tl⟩

/-- A marked last arm anchored in a balanced floor suffix gives a
four-run drawing with the first arm above the unmarked third run. -/
theorem exists_check_three_turn_valley_of_balanced_suffix (left pre suffix right : List Ray)
    (marked : right ≠ []) (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++ GluingCandidate.valleyLabels (pre ++ suffix) ++
        [Junction.west,Junction.east] ++ GluingCandidate.valleyLabels right := by
  obtain ⟨floor,foot,entry,far,last,checked,reads,_⟩ :=
    exists_positioned_three_turn_valley_of_balanced_suffix left pre suffix right marked zero fits
  exact ⟨_,checked,reads⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayDiagram RayMatching List

/-- A checked three-turn valley either has an anchored left match or
both later arms match the same floor with zero boundary balances. -/
theorem three_turn_rays_matches_of_solveWordCached (left middle ascent right : List Ray)
    (nonempty : left ≠ [])
    (accepted : solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) = true) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ (pre underLast beyondLast : List Ray), middle = pre ++ (underLast ++ beyondLast) ∧
        Arrangable 0 0 right underLast ∧ Arrangable 0 0 ascent.reverse (right ++ beyondLast) := by
  obtain ⟨runs,reads,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  obtain ⟨a,b,c,d,rfl,east,west,lastEast,readA,readB,readC,readD⟩ :=
    read_three_turn_rays checked (by simpa [List.append_assoc] using reads)
  have distinct : a.height ≠ c.height := by
    have uniq := (List.nodup_cons.mp (heights_nodup_of_check checked)).1
    exact fun eq => uniq (by simp [eq])
  rcases lt_or_gt_of_ne distinct with lower | higher
  · let runs : List Run := [a,b,c,d]
    have ab := joins_of_check checked (by simp [runs] : (a,b) ∈ runs.zip runs.tail)
    have bc := joins_of_check checked (by simp [runs] : (b,c) ∈ runs.zip runs.tail)
    simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at ab bc
    have far : a.covers b.finish = false := by
      simpa [Nat.min_eq_left west.le,Nat.max_eq_right west.le,east,lower] using
        bc.2 a (by simp : a ∈ [a,b,c,d])
    have clear (u : Run) (mem : u ∈ runs) (high : b.height < u.height) (low : u.height < a.height) :
        u.covers a.finish = false := by
      simpa [Nat.min_eq_right east.le,Nat.max_eq_left east.le,high,low] using ab.2 u mem
    have marks : a.marks ≠ [] := fun eq => nonempty (readA.symm.trans (by simp [eq]))
    have anchored := lower_outer_arm_arranged checked
      (by simp : a ∈ [a,b,c,d]) (by simp : b ∈ [a,b,c,d]) east marks ab.1.2 false ab.1.1 far clear
    exact Or.inl (by simpa [readA,readB] using anchored)
  · obtain ⟨pre,underLast,beyondLast,parts,_,arm,visibleFit⟩ :=
      nested_three_turn_matches checked east west lastEast higher
    exact Or.inr ⟨pre,underLast,beyondLast,by rwa [readB] at parts,
      by rwa [readD] at arm,by rwa [readC,readD] at visibleFit⟩

/-- For a descent, ascent, and descent with no rays between the last
two turns, the left run must be anchored in the floor, or the final
run must be anchored in a balanced suffix of the floor. -/
theorem three_turn_valley_matches_of_solveWordCached (left middle right : List Ray)
    (nonempty : left ≠ [])
    (accepted : solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++
      [Junction.west,Junction.east] ++ valleyLabels right) = true) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
        ∃ v, Arrangable 0 v right suffix := by
  have read := three_turn_rays_matches_of_solveWordCached left middle [] right nonempty
    (by simpa [valleyLabels,List.append_assoc] using accepted)
  rcases read with leftMatch | ⟨pre,underLast,beyondLast,reads,arm,ascent⟩
  · exact Or.inl leftMatch
  · have balanced : balance (underLast ++ beyondLast) = 0 := by
      have topZero : balance (right ++ beyondLast) = 0 := by simpa [balance] using ascent.total_balance
      have armZero := arm.total_balance
      rw [balance_append] at topZero ⊢
      omega
    have remaining : Arrangable (- (0 : Int)) (balance beyondLast) [] beyondLast := .done (by simp)
    have full := arm.append remaining
    exact Or.inr ⟨underLast ++ beyondLast,⟨pre,reads.symm⟩,balanced,balance beyondLast,by simpa using full⟩

private theorem arranged_length_bound {l r : Int} {top bottom : List Ray}
    (fit : Arrangable l r top bottom) : top.length ≤ bottom.length := by
  induction fit with
  | done => simp
  | matchRay _ _ ih => simp only [List.length_cons,List.length_append]; omega

/-- An anchored left match works with any ray sequences after the west turn,
provided the only subsequent turn is east. -/
theorem accepted_and_folded_of_three_turn_rays_left_match (first : Bool)
    (left middle ascent right : List Ray) (nonempty : left ≠ []) {v : Int}
    (fit : Arrangable 0 v left.reverse middle) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have noWest (rays : List Ray) : Junction.west ∉ valleyLabels rays := by
    intro mem
    obtain ⟨ray,_,eq⟩ := List.mem_map.mp mem
    cases ray <;> cases eq
  have noValley : ¬ [Junction.east,Junction.west] <+ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right := by
    intro sub
    have mem := sub.subset (by simp : Junction.west ∈ [Junction.east,Junction.west])
    simp [List.mem_append,noWest] at mem
  let target := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++
    (valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) by simp [target,List.append_assoc]]
  exact accepted_and_folded_of_arranged_valley_continuation first nonempty fit
    (valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) noValley

/-- The solver accepts a three-turn valley exactly when the first arm
has its anchored floor match, or the last two arms admit the nested
match against the visible sequences below them. -/
theorem solveWordCached_iff_three_turn_rays_matches (left middle ascent right : List Ray)
    (nonempty : left ≠ []) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) = true ↔
      (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ (pre underLast beyondLast : List Ray), middle = pre ++ (underLast ++ beyondLast) ∧
        Arrangable 0 0 right underLast ∧ Arrangable 0 0 ascent.reverse (right ++ beyondLast) := by
  refine ⟨three_turn_rays_matches_of_solveWordCached left middle ascent right nonempty,?_⟩
  rintro (⟨v,fit⟩ | ⟨pre,underLast,beyondLast,rfl,fitLast,fitAscent⟩)
  · exact (accepted_and_folded_of_three_turn_rays_left_match false left middle ascent right nonempty fit).1
  · obtain ⟨floor,foot,entry,far,middle,last,checked,read,_⟩ :=
      exists_positioned_three_turn_rays_of_nested_match left pre underLast beyondLast ascent right fitLast fitAscent
    exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨_,read,checked⟩

/-- For an unmarked central ascent, an anchored left arm still supplies both witnesses. -/
theorem accepted_and_folded_of_three_turn_valley_left_match (first : Bool)
    (left middle right : List Ray) (nonempty : left ≠ []) {v : Int}
    (fit : Arrangable 0 v left.reverse middle) :
    let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let target : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels [] ++ [Junction.east] ++ valleyLabels right by simp [target,valleyLabels,List.append_assoc]]
  exact accepted_and_folded_of_three_turn_rays_left_match first left middle [] right nonempty fit

/-- A marked three-turn valley with an unmarked run between the
last two turns admits a checked drawing exactly in the two matching cases. -/
theorem solveWordCached_iff_three_turn_valley_matches (left middle right : List Ray)
    (nonempty : left ≠ []) (lastMarked : right ≠ []) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++
      valleyLabels right) = true ↔
      (∃ v, Arrangable 0 v left.reverse middle) ∨
        ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
          ∃ v, Arrangable 0 v right suffix := by
  refine ⟨three_turn_valley_matches_of_solveWordCached left middle right nonempty,?_⟩
  rintro (hit | ⟨suffix,⟨pre, rfl⟩,zero,v,fit⟩)
  · obtain ⟨v,fit⟩ := hit
    exact (accepted_and_folded_of_three_turn_valley_left_match false left middle right nonempty fit).1
  · obtain ⟨runs,checked,read⟩ :=
      exists_check_three_turn_valley_of_balanced_suffix left pre suffix right lastMarked zero fit
    exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,read,checked⟩

/-- Without a nonempty balanced suffix on the floor, a marked last
run is possible exactly when the left run matches the floor. -/
theorem solveWordCached_iff_left_match_of_unbalanced_three_turn_valley (left middle right : List Ray)
    (nonempty : left ≠ []) (lastMarked : right ≠ [])
    (unbalanced : ∀ suffix : List Ray, suffix <:+ middle → suffix ≠ [] → balance suffix ≠ 0) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++
      valleyLabels right) = true ↔ ∃ v, Arrangable 0 v left.reverse middle := by
  constructor
  · intro accepts
    rcases three_turn_valley_matches_of_solveWordCached left middle right nonempty accepts
      with leftMatch | ⟨suffix,matched,zero,v,fit⟩
    · exact leftMatch
    · have suffixMarked : suffix ≠ [] := by
        intro eq
        have bound := arranged_length_bound fit
        rw [eq] at bound
        exact lastMarked (List.length_eq_zero_iff.mp (by simpa using bound))
      exact (unbalanced suffix matched suffixMarked zero).elim
  · intro fit
    exact (solveWordCached_iff_three_turn_valley_matches left middle right nonempty lastMarked).mpr
      (Or.inl fit)

/-- If the left run is too long to match and the floor has no nonempty
balanced suffix, a marked last run is impossible. -/
theorem solveWordCached_eq_false_of_unbalanced_three_turn_valley (left middle right : List Ray)
    (long : middle.length < left.length) (lastMarked : right ≠ [])
    (unbalanced : ∀ suffix : List Ray, suffix <:+ middle → suffix ≠ [] → balance suffix ≠ 0) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++
      valleyLabels right) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  have nonempty : left ≠ [] := by intro empty; simp [empty] at long
  obtain ⟨v,fit⟩ :=
    (solveWordCached_iff_left_match_of_unbalanced_three_turn_valley left middle right
      nonempty lastMarked unbalanced).mp accepts
  have bound := arranged_length_bound fit
  simp only [List.length_reverse] at bound
  omega

end MapFolding.GluingCandidate
