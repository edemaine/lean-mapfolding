import MapFolding.ValleyContinuation

/-! The matching conditions for a valley followed by one east turn.
In the nested drawing, the central ascent sees the final descent and the exposed floor. -/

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

private theorem balance_partition (marks : List Mark) (p q : Mark → Bool) :
    balanceWhere p marks =
      balanceWhere (fun m => p m && q m) marks + balanceWhere (fun m => p m && !q m) marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    simp only [balanceWhere] at ih ⊢
    cases hp : p m <;> cases hq : q m <;>
      simp only [List.filter_cons,hp,hq,Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true,
        Bool.false_eq_true, ↓reduceIte,List.map_cons,balance] <;> omega

private theorem balance_after_nested_run {a b c d : Run}
    (bd : b.height < d.height) (dc : d.height < c.height) (ca : c.height < a.height)
    (insideD : c.left ≤ d.left ∧ d.right ≤ c.right)
    (ordered : d.wellOrdered = true)
    (noBoundaryMark : ∀ m ∈ b.marks, m.1 ≠ d.left ∧ m.1 ≠ d.right)
    (conserved : gapBalance d.left d.right b.marks = balance (d.marks.map Prod.snd)) :
    visibleBalance [a,b,c,d] c c.left c.right = gapBalance c.left c.right b.marks := by
  let runs := [a,b,c,d]
  let inside (m : Mark) := c.left < m.1 && m.1 < c.right
  let direct (m : Mark) := inside m && !(d.covers m.1)
  have bc := bd.trans dc
  have band : balanceWhere (fun m => inside m && d.covers m.1) b.marks =
      gapBalance d.left d.right b.marks := by
    unfold gapBalance balanceWhere
    congr 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m hm
    obtain ⟨lo,hi⟩ := noBoundaryMark m hm
    simp only [inside,Run.covers]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  have seenB (x : Nat) : visible runs b c x = (c.covers x && !d.covers x) := by
    have notA : ¬ a.height < c.height := ca.not_gt
    simp [visible,runs,bd,dc,bc,notA]
  have seenD (x : Nat) : visible runs d c x = c.covers x := by
    simp [visible,runs,dc,bd.not_gt,ca.not_gt]
  have inC {x : Nat} (lo : c.left < x) (hi : x < c.right) : c.covers x = true := by
    simp [Run.covers,lo.le,hi.le]
  have fromB :
      balanceWhere (fun m => inside m && visible runs b c m.1) b.marks = balanceWhere direct b.marks := by
    unfold balanceWhere
    congr 1
    apply congrArg (List.map Prod.snd)
    apply List.filter_congr
    intro m _
    by_cases lo : c.left < m.1 <;> by_cases hi : m.1 < c.right <;>
      simp [inside,direct,lo,hi,seenB,inC]
  have fromD :
      balanceWhere (fun m => inside m && visible runs d c m.1) d.marks =
        balance (d.marks.map Prod.snd) := by
    unfold balanceWhere
    rw [List.filter_eq_self.mpr]
    intro m hm
    obtain ⟨low,high⟩ := d.mark_inside ordered hm
    have cl := insideD.1.trans_lt low
    have cr := high.trans_le insideD.2
    simp [inside,cl,cr,seenD,inC cl cr]
  have fromA :
      balanceWhere (fun m => inside m && visible runs a c m.1) a.marks = 0 := by
    simp [balanceWhere,visible,ca.not_gt,balance]
  have fromC :
      balanceWhere (fun m => inside m && visible runs c c m.1) c.marks = 0 := by
    simp [balanceWhere,visible,balance]
  have parts := balance_partition b.marks inside (fun m => d.covers m.1)
  change balanceWhere inside b.marks =
    balanceWhere (fun m => inside m && d.covers m.1) b.marks + balanceWhere direct b.marks at parts
  rw [band,conserved] at parts
  change visibleBalance runs c c.left c.right = balanceWhere inside b.marks
  unfold visibleBalance
  change (balanceWhere (fun m => inside m && visible runs a c m.1) a.marks +
    (balanceWhere (fun m => inside m && visible runs b c m.1) b.marks +
      (balanceWhere (fun m => inside m && visible runs c c m.1) c.marks +
        (balanceWhere (fun m => inside m && visible runs d c m.1) d.marks + 0)))) = _
  rw [fromA,fromB,fromC,fromD,parts]
  omega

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
  let runs := [a,b,c,d]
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
  let runs := [a,b,c,d]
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
  let runs := [a,b,c,d]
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
  let runs := [a,b,c,d]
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
  let runs := [a,b,c,d]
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

private theorem check_positioned_third_turn {floor foot entry far : Nat}
    (floorPos : 0 < floor) (floorFoot : floor < foot) (footEntry : foot < entry) (entryFar : entry < far)
    (upper bottom last : List Mark)
    (upperSorted : upper.Pairwise (fun a b => a.1 < b.1))
    (bottomSorted : bottom.Pairwise (fun a b => b.1 < a.1))
    (lastSorted : last.Pairwise (fun a b => b.1 < a.1))
    (upperBounds : ∀ m ∈ upper, 0 < m.1 ∧ m.1 < floor)
    (bottomBounds : ∀ m ∈ bottom, floor < m.1 ∧ m.1 < far ∧ m.1 ≠ foot ∧ m.1 ≠ entry)
    (lastBounds : ∀ m ∈ last, foot < m.1 ∧ m.1 < entry)
    (lastMatched : ∀ m ∈ last, m ∈ bottom)
    (gaps : ∀ u v, (u,v) ∈ (Run.mk entry foot 1 last).segments → gapBalance u v bottom = 0)
    (lastBalance : gapBalance foot entry bottom = balance (last.map Prod.snd))
    (floorBalance : gapBalance floor entry bottom = 0) :
    check [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,[]⟩,⟨entry,foot,1,last⟩] = true := by
  let a : Run := ⟨0,far,3,upper⟩
  let b : Run := ⟨far,floor,0,bottom⟩
  let c : Run := ⟨floor,entry,2,[]⟩
  let d : Run := ⟨entry,foot,1,last⟩
  refine check_positioned_three_turn_rays floorPos floorFoot footEntry entryFar upper bottom [] last
    upperSorted bottomSorted (by simp) lastSorted upperBounds bottomBounds (by simp) lastBounds
    (by simp) lastMatched gaps ?_
  intro u v gap
  have cLeft : c.left = floor := min_eq_left (floorFoot.trans footEntry).le
  have cRight : c.right = entry := max_eq_right (floorFoot.trans footEntry).le
  have dLeft : d.left = foot := min_eq_right footEntry.le
  have dRight : d.right = entry := max_eq_left footEntry.le
  have dDir : d.forward = false := decide_eq_false footEntry.not_gt
  have dOrdered : d.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [dDir,Bool.false_eq_true,↓reduceIte,d,Run.points] using pairwiseWithEnds
      (rel := fun x y => y < x) lastSorted (fun m hm => ⟨(lastBounds m hm).2,(lastBounds m hm).1⟩) footEntry
  have cut : c.pointsLeftToRight = [floor,entry] := by
    rw [Run.pointsLeftToRight_eq,cLeft,cRight]
    simp [c,Run.marksLeftToRight]
  change (u,v) ∈ c.segments at gap
  change (u,v) ∈ c.pointsLeftToRight.zip c.pointsLeftToRight.tail at gap
  rw [cut] at gap
  simp at gap
  obtain ⟨rfl,rfl⟩ := gap
  have bd : b.height < d.height := by change 0 < 1; decide
  have dc : d.height < c.height := by change 1 < 2; decide
  have ca : c.height < a.height := by change 2 < 3; decide
  have conserved := balance_after_nested_run (a := a) (b := b) (c := c) (d := d)
    bd dc ca (by rw [cLeft,dLeft,cRight,dRight]; exact ⟨floorFoot.le,le_rfl⟩) dOrdered
    (fun m hm => by rw [dLeft,dRight]; exact ⟨(bottomBounds m hm).2.2.1,(bottomBounds m hm).2.2.2⟩)
    (by simpa only [dLeft,dRight] using lastBalance)
  rw [visibleBalance_nested (bd.trans dc) bd dc ca (dRight.trans cRight.symm) le_rfl le_rfl,
    cLeft,cRight,dLeft] at conserved
  exact conserved.trans floorBalance

private def floorMarks (floor : Nat) (rays : List Ray) : List Mark :=
  (GluingCandidate.descendingValleyMarks rays).map fun m => (floor + m.1,m.2)

private theorem floorMarks_append (floor : Nat) (pre tail : List Ray) :
    floorMarks floor (pre ++ tail) = floorMarks (floor + 3 * tail.length) pre ++ floorMarks floor tail := by
  induction pre with
  | nil => rfl
  | cons r pre ih =>
    simp [floorMarks,GluingCandidate.descendingValleyMarks,Nat.mul_add,Nat.add_assoc,
      Nat.add_left_comm,Nat.add_comm] at ih ⊢
    exact ih

private theorem floorMarks_data (floor : Nat) (rays : List Ray) :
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

/-- Realize the nested branch of a three-turn valley by first placing the
final descent on the floor and then matching the ascent to the rays it sees. -/
theorem exists_positioned_three_turn_rays_of_nested_match
    (left pre underLast beyondLast ascent right : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast)) :
    ∃ (floor foot entry far : Nat) (middle last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
      let runs := [⟨0,far,3,upper⟩,⟨far,floor,0,lower⟩,⟨floor,entry,2,middle⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [.west] ++
        GluingCandidate.valleyLabels ascent ++ [.east] ++ GluingCandidate.valleyLabels right ∧
      0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far := by
  let floor := left.length + 2
  let base := floor + 3 * beyondLast.length
  let covered := base + 3 * underLast.length
  let foot := base + 1
  let entry := covered + 2
  let far := covered + 3 * pre.length + 3
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let lower := floorMarks floor (pre ++ (underLast ++ beyondLast))
  let leftFloor := floorMarks floor beyondLast
  let rightFloor := floorMarks base underLast
  let exposed := floorMarks covered pre
  have floorPos : 0 < floor := by dsimp [floor]; omega
  have floorFoot : floor < foot := by dsimp [foot,base]; omega
  have footEntry : foot < entry := by dsimp [foot,entry,covered]; omega
  have entryFar : entry < far := by dsimp [entry,far]; omega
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
  obtain ⟨rightRead,rightSorted,rightBounds⟩ := floorMarks_data base underLast
  have onRight (m : Mark) (hm : m ∈ rightFloor) : foot < m.1 ∧ m.1 < entry := by
    have h := rightBounds m hm
    dsimp [foot,entry,covered]
    omega
  have onLeft (m : Mark) (hm : m ∈ leftFloor) : floor < m.1 ∧ m.1 < foot := by
    have h := leftBounds m hm
    dsimp [foot,base]
    omega
  have onExposed (m : Mark) (hm : m ∈ exposed) : entry < m.1 := by
    have h := (floorMarks_data covered pre).2.2 m hm
    dsimp [entry]
    omega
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
  obtain ⟨lastUp,lastRead,lastSub,lastEnds,lastGaps⟩ := fitLast.reverse.positioned rightFloor.reverse
    (by rw [List.map_reverse]; exact congrArg List.reverse rightRead) risingRight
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
    have matchZero := zero_gapBalance_of_positioned
      (fun m hm => onRight m (List.mem_reverse.mp hm)) lastEnds lastGaps
      (by
        change (u,v) ∈ d.pointsLeftToRight.zip d.pointsLeftToRight.tail at gap
        simpa only [dPoints] using gap)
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
    · dsimp [foot,base]
      omega
    · dsimp [entry,covered,base]
      omega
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
    (fun m hm => by
      have yes : m ∈ rightFloor := List.mem_reverse.mp (lastSub.subset (List.mem_reverse.mp hm))
      rw [lowerParts]
      exact List.mem_append_left _ (List.mem_append_right _ yes))
    zerosD zerosC
  refine ⟨floor,foot,entry,far,middle,lastUp.reverse,checked,?_,floorPos,floorFoot,footEntry,entryFar⟩
  have reads (marks : List Mark) :
      marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
        GluingCandidate.valleyLabels (marks.map Prod.snd) := by
    simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
  have lastReads : lastUp.reverse.map Prod.snd = right := by simp [List.map_reverse,lastRead]
  simp [word,reads,List.append_assoc,upperRead,lowerRead,middleRead,lastReads]

/-- A marked last arm anchored in a balanced floor suffix gives a
four-run drawing with the first arm above the unmarked third run. -/
theorem exists_positioned_three_turn_valley_of_balanced_suffix (left pre suffix right : List Ray)
    (marked : right ≠ []) (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    ∃ (floor foot entry far : Nat) (last : List Mark),
      let upper := GluingCandidate.ascendingValleyMarks 1 left
      let bottom := floorMarks floor (pre ++ suffix)
      let runs := [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,[]⟩,⟨entry,foot,1,last⟩]
      check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [.east] ++ GluingCandidate.valleyLabels (pre ++ suffix) ++
        [.west,.east] ++ GluingCandidate.valleyLabels right ∧
      0 < floor ∧ floor < foot ∧ foot < entry ∧ entry < far ∧
      (∃ m, last.head? = some m ∧ m.1 + 1 = entry ∧ m ∈ bottom) ∧
      (∃ m, last.getLast? = some m ∧ foot + 1 = m.1 ∧ m ∈ bottom) := by
  let floor := left.length + 2
  let entry := floor + 3 * suffix.length + 1
  let far := floor + 3 * (pre ++ suffix).length + 2
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let bottom := floorMarks floor (pre ++ suffix)
  let ys := (floorMarks floor suffix).reverse
  obtain ⟨readsA,sortedA,boundsA⟩ := GluingCandidate.ascendingValleyMarks_data 1 left
  obtain ⟨readsB,sortedB,boundsB⟩ := floorMarks_data floor (pre ++ suffix)
  obtain ⟨readsS,sortedS,boundsS⟩ := floorMarks_data floor suffix
  have yRead : ys.map Prod.snd = suffix.reverse := by simp [ys,List.map_reverse,readsS]
  have ySorted : ys.Pairwise (fun a b => a.1 < b.1) := List.pairwise_reverse.mpr sortedS
  obtain ⟨ts,readsD,subD,ends,gaps⟩ := fits.reverse.positioned ys yRead ySorted
  cases ts with
  | nil => exact (marked (List.reverse_eq_nil_iff.mp readsD.symm)).elim
  | cons p rest =>
    let top := p :: rest
    let foot := p.1 - 1
    let d : Run := ⟨entry,foot,1,top.reverse⟩
    have pBounds := boundsS p (List.mem_reverse.mp (subD.subset List.mem_cons_self))
    have footFloor : floor < foot := by dsimp [foot]; omega
    have footEntry : foot < entry := by dsimp [foot,entry]; omega
    have entryFar : entry < far := by simp [entry,far,List.length_append]
    have footGrid : foot % 3 ≠ floor % 3 := by dsimp [foot]; omega
    have entryGrid : entry % 3 ≠ floor % 3 := by dsimp [entry]; omega
    have part (m : Mark) (hm : m ∈ ys) : floor < m.1 ∧ m.1 < entry := by
      have data := boundsS m (List.mem_reverse.mp hm)
      dsimp [entry]
      omega
    have window : bottom.filter (fun m => floor < m.1 && m.1 < entry) = ys.reverse := by
      unfold bottom
      rw [floorMarks_append,List.filter_append]
      have preEmpty : (floorMarks (floor + 3 * suffix.length) pre).filter
          (fun m => floor < m.1 && m.1 < entry) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m hm
        have low := (floorMarks_data _ _).2.2 m hm
        have outside : ¬ m.1 < entry := by dsimp [entry]; omega
        simp [outside]
      have suffixAll : (floorMarks floor suffix).filter
          (fun m => floor < m.1 && m.1 < entry) = floorMarks floor suffix := by
        apply List.filter_eq_self.mpr
        intro m hm
        have h := part m (List.mem_reverse.mpr hm)
        simp [h.1,h.2]
      simp [preEmpty,suffixAll,ys]
    have crop {lo hi : Nat} (l : floor ≤ lo) (h : hi ≤ entry) :
        gapBalance lo hi bottom = gapBalance lo hi ys := by
      rw [← gapBalance_leftToRight (Run.mk 0 0 0 ys) lo hi]
      change gapBalance lo hi bottom = gapBalance lo hi ys.reverse
      rw [← window]
      unfold gapBalance balanceWhere
      rw [List.filter_filter]
      congr 1
      apply congrArg (List.map Prod.snd)
      apply List.filter_congr
      intro m _
      by_cases low : lo < m.1 <;> by_cases high : m.1 < hi
      · simp [low,high,l.trans_lt low,high.trans_le h]
      all_goals simp [low,high]
    have floorZero : gapBalance floor entry bottom = 0 := by
      change balance ((bottom.filter (fun m => floor < m.1 && m.1 < entry)).map Prod.snd) = 0
      rw [window,List.map_reverse,balance_reverse,yRead,balance_reverse,zero]
    have markedInside (m : Mark) (hm : m ∈ top) : foot < m.1 ∧ m.1 < entry := by
      have hi := (part m (subD.subset hm)).2
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨by dsimp [foot]; omega,hi⟩
      · exact ⟨by
          have q := (List.pairwise_cons.mp (ySorted.sublist subD)).1 m hm
          dsimp [foot]; omega, hi⟩
    have yBound (m : Mark) (hm : m ∈ ys) : m.1 < entry := (part m hm).2
    have trailZero : trailing top ys = 0 := ends.2
    have conserved : gapBalance foot entry bottom = balance (d.marks.map Prod.snd) := by
      have total := (positioned_arrangable (ySorted.sublist subD) ySorted subD gaps).total_balance
      change balance (ys.map Prod.snd) =
        leading top ys + balance (top.map Prod.snd) + trailing top ys at total
      rw [trailZero,Int.add_zero] at total
      have partition := balance_partition ys (fun _ => true) (fun m => m.1 < p.1)
      simp only [Bool.true_and,balanceWhere,List.filter_true] at partition
      change balance (ys.map Prod.snd) = leading top ys +
        balance ((ys.filter (fun m => !decide (m.1 < p.1))).map Prod.snd) at partition
      have behind : ys.filter (fun m => !decide (m.1 < p.1)) =
          ys.filter (fun m => foot < m.1 && m.1 < entry) := by
        apply List.filter_congr
        intro m hm
        by_cases before : m.1 < p.1
        · have misses : ¬ foot < m.1 := by dsimp [foot]; omega
          simp [before,misses]
        · have reaches : foot < m.1 := by dsimp [foot]; omega
          simp [before,reaches,yBound m hm]
      rw [behind] at partition
      rw [crop footFloor.le le_rfl]
      change balance ((ys.filter (fun m => foot < m.1 && m.1 < entry)).map Prod.snd) =
        balance (top.reverse.map Prod.snd)
      rw [List.map_reverse,balance_reverse]
      omega
    have dBackward : d.forward = false := decide_eq_false footEntry.not_gt
    have topNonempty : top ≠ [] := by simp [top]
    let last := top.getLast topNonempty
    have segmentList : d.segments = (foot,p.1) ::
        ((top.zip top.tail).map (fun (m,n) => (m.1,n.1))) ++ [(last.1,entry)] := by
      simp only [Run.segments,dBackward,Bool.false_eq_true,↓reduceIte,Run.points,d,
        List.reverse_cons,List.reverse_append,List.map_reverse,List.reverse_reverse]
      have mappedNonempty : top.map Prod.fst ≠ [] :=
        fun empty => topNonempty (List.map_eq_nil_iff.mp empty)
      change (foot,p.1) :: ((top.map Prod.fst ++ [entry]).zip (top.map Prod.fst ++ [entry]).tail) = _
      rw [GluingCandidate.zip_adjacent_snoc _ _ mappedNonempty,List.getLast_map]
      rw [← List.map_tail,List.zip_map]
      rfl
    have zeroD (u w : Nat) (gap : (u,w) ∈ d.segments) : gapBalance u w bottom = 0 := by
      rw [segmentList] at gap
      rcases List.mem_cons.mp gap with init | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj init
        have empty : bottom.filter (fun m => foot < m.1 && m.1 < p.1) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro m hm
          have impossible : ¬ (foot < m.1 ∧ m.1 < p.1) := by dsimp [foot]; omega
          simp [Bool.and_eq_true,impossible]
        simp [gapBalance,balanceWhere,empty,balance]
      · rcases List.mem_append.mp later with inside | tail
        · obtain ⟨⟨m,n⟩,adj,read⟩ := List.mem_map.mp inside
          change (m.1,n.1) = (u,w) at read
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj read
          rw [crop (footFloor.trans (markedInside m (List.of_mem_zip adj).1).1).le
            (markedInside n (List.mem_of_mem_tail (List.of_mem_zip adj).2)).2.le]
          exact gaps (m,n) adj
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp tail)
          have hm := markedInside last (List.getLast_mem _)
          rw [crop (footFloor.trans hm.1).le le_rfl]
          have same : (ys.filter (fun m => last.1 < m.1 && m.1 < entry)) =
              ys.filter (fun m => last.1 < m.1) := by
            apply List.filter_congr
            intro m h
            simp [yBound m h]
          change balance ((ys.filter (fun m => last.1 < m.1 && m.1 < entry)).map Prod.snd) = 0
          rw [same]
          rw [trailing,List.getLast?_eq_some_getLast topNonempty] at trailZero
          exact trailZero
    have inB (m : Mark) (hm : m ∈ top.reverse) : m ∈ bottom := by
      have ysHas := subD.subset (List.mem_reverse.mp hm)
      have memWindow : m ∈ bottom.filter (fun m => floor < m.1 && m.1 < entry) :=
        window.symm ▸ List.mem_reverse.mpr ysHas
      exact (List.mem_filter.mp memWindow).1
    let near := last.1+1
    have nearLe : near ≤ entry := Nat.succ_le_of_lt (markedInside last (List.getLast_mem _)).2
    have footNear : foot < near := (markedInside last (List.getLast_mem _)).1.trans (Nat.lt_succ_self _)
    have nearFar : near < far := nearLe.trans_lt entryFar
    have markNear (m : Mark) (hm : m ∈ top.reverse) : m.1 < near := by
      have order := List.pairwise_reverse.mpr (ySorted.sublist subD)
      have nonempty : top.reverse ≠ [] := List.reverse_ne_nil_iff.mpr topNonempty
      have head : top.reverse.head? = some last := by rw [List.head?_reverse,List.getLast?_eq_some_getLast topNonempty]
      obtain ⟨rest,reads⟩ := List.head?_eq_some_iff.mp head
      rw [reads] at hm order
      rcases List.mem_cons.mp hm with rfl | later
      · exact Nat.lt_succ_self _
      · exact ((List.pairwise_cons.mp order).1 _ later).trans (Nat.lt_succ_self _)
    have nearGrid : near % 3 ≠ floor % 3 := by
      have grid := (boundsS last (List.mem_reverse.mp (subD.subset (List.getLast_mem _)))).2.2
      dsimp [near]
      omega
    have sameGap (lo : Nat) (low : floor ≤ lo) (high : lo ≤ last.1) :
        gapBalance lo entry bottom = gapBalance lo near bottom := by
      rw [crop low le_rfl,crop low nearLe]
      have entire : ys.filter (fun m => lo < m.1 && m.1 < entry) =
          ys.filter (fun m => lo < m.1) := by
        apply List.filter_congr
        intro m hm
        simp [yBound m hm]
      have shorter : ys.filter (fun m => lo < m.1 && m.1 < near) =
          ys.filter (fun m => decide (lo < m.1) && !decide (last.1 < m.1)) := by
        apply List.filter_congr
        intro m _
        have equivalence : m.1 < near ↔ ¬ last.1 < m.1 := by dsimp [near]; omega
        by_cases lower : lo < m.1 <;> by_cases after : last.1 < m.1 <;> simp [lower,after,equivalence]
      have partition := balance_partition ys (fun m => lo < m.1) (fun m => last.1 < m.1)
      have ahead : ys.filter (fun m => lo < m.1 && last.1 < m.1) =
          ys.filter (fun m => last.1 < m.1) := by
        apply List.filter_congr
        intro m _
        by_cases reaches : last.1 < m.1
        · simp [reaches,high.trans_lt reaches]
        · simp [reaches]
      rw [trailing,List.getLast?_eq_some_getLast topNonempty] at trailZero
      simp only [gapBalance,balanceWhere,entire,shorter]
      unfold balanceWhere at partition trailZero
      change balance ((ys.filter (fun m => last.1 < m.1)).map Prod.snd) = 0 at trailZero
      rwa [ahead,trailZero,Int.zero_add] at partition
    have newGaps (u v : Nat) (gap : (u,v) ∈ (Run.mk near foot 1 top.reverse).segments) :
        gapBalance u v bottom = 0 := by
      have segs : (Run.mk near foot 1 top.reverse).segments =
          (foot,p.1) :: ((top.zip top.tail).map (fun (m,n) => (m.1,n.1))) ++ [(last.1,near)] := by
        have dir : (Run.mk near foot 1 top.reverse).forward = false := decide_eq_false footNear.not_gt
        simp only [Run.segments,dir,Bool.false_eq_true,↓reduceIte,Run.points,
          List.reverse_cons,List.reverse_append,List.map_reverse,List.reverse_reverse]
        have mappedNonempty : top.map Prod.fst ≠ [] :=
          fun empty => topNonempty (List.map_eq_nil_iff.mp empty)
        change (foot,p.1) :: ((top.map Prod.fst ++ [near]).zip (top.map Prod.fst ++ [near]).tail) = _
        rw [GluingCandidate.zip_adjacent_snoc _ _ mappedNonempty,List.getLast_map]
        rw [← List.map_tail,List.zip_map]
        rfl
      rw [segs] at gap
      rcases List.mem_cons.mp gap with first | rest
      · exact zeroD u v (segmentList.symm ▸ List.mem_cons.mpr (Or.inl first))
      · rcases List.mem_append.mp rest with inner | final
        · exact zeroD u v (segmentList.symm ▸ List.mem_cons.mpr (Or.inr (List.mem_append_left _ inner)))
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp final)
          rw [← sameGap _ (footFloor.le.trans (markedInside last (List.getLast_mem _)).1.le) le_rfl]
          exact zeroD _ _ (segmentList.symm ▸ List.mem_cons.mpr (Or.inr (List.mem_append_right _ (by simp))))
    have footBeforeLast : foot ≤ last.1 := (markedInside last (List.getLast_mem _)).1.le
    have checked := check_positioned_third_turn (by dsimp [floor]; omega) footFloor footNear nearFar
      upper bottom top.reverse sortedA sortedB (List.pairwise_reverse.mpr (ySorted.sublist subD))
      (fun m hm => by have h := boundsA m hm; dsimp [floor]; omega)
      (fun m hm => by
        obtain ⟨lo,hi,grid⟩ := boundsB m hm
        exact ⟨by omega,by dsimp [far]; omega,fun eq => footGrid (eq ▸ grid),fun eq => nearGrid (eq ▸ grid)⟩)
      (fun m hm => ⟨(markedInside m (List.mem_reverse.mp hm)).1,markNear m hm⟩) inB newGaps
      ((sameGap foot footFloor.le footBeforeLast).symm.trans conserved)
      ((sameGap floor le_rfl ((Nat.le_of_lt footFloor).trans footBeforeLast)).symm.trans floorZero)
    have rightRead : top.reverse.map Prod.snd = right := by
      rw [List.map_reverse,show top.map Prod.snd = right.reverse from readsD,List.reverse_reverse]
    have labels (marks : List Mark) :
        marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
          GluingCandidate.valleyLabels (marks.map Prod.snd) := by
      simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
    have lastHead : top.reverse.head? = some last := by
      rw [List.head?_reverse,List.getLast?_eq_some_getLast topNonempty]
    refine ⟨floor,foot,near,far,top.reverse,checked,?_,by dsimp [floor]; omega,footFloor,footNear,nearFar,
      ⟨last,lastHead,rfl,inB _ (List.mem_reverse.mpr (List.getLast_mem _))⟩,
      ⟨p,by simp [top],by dsimp [foot]; omega,inB _ (List.mem_reverse.mpr (by simp [top]))⟩⟩
    simp [word,labels,List.append_assoc,readsA,readsB,rightRead]
    rfl

/-- A marked last arm anchored in a balanced floor suffix gives a
four-run drawing with the first arm above the unmarked third run. -/
theorem exists_check_three_turn_valley_of_balanced_suffix (left pre suffix right : List Ray)
    (marked : right ≠ []) (zero : balance suffix = 0) {v : Int} (fits : Arrangable 0 v right suffix) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [.east] ++ GluingCandidate.valleyLabels (pre ++ suffix) ++
        [.west,.east] ++ GluingCandidate.valleyLabels right := by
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
    (accepted : solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++
      [.west] ++ valleyLabels ascent ++ [.east] ++ valleyLabels right) = true) :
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
  · let runs := [a,b,c,d]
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
    (accepted : solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++
      [.west,.east] ++ valleyLabels right) = true) :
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
    let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
      valleyLabels ascent ++ [.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have noWest (rays : List Ray) : Junction.west ∉ valleyLabels rays := by
    intro mem
    obtain ⟨ray,_,eq⟩ := List.mem_map.mp mem
    cases ray <;> cases eq
  have noValley : ¬ [.east,.west] <+ valleyLabels ascent ++ [.east] ++ valleyLabels right := by
    intro sub
    have mem := sub.subset (by simp : Junction.west ∈ [.east,.west])
    simp [List.mem_append,noWest] at mem
  let target := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
    valleyLabels ascent ++ [.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west]) ++
    (valleyLabels ascent ++ [.east] ++ valleyLabels right) by simp [target,List.append_assoc]]
  exact accepted_and_folded_of_arranged_valley_continuation first nonempty fit
    (valleyLabels ascent ++ [.east] ++ valleyLabels right) noValley

/-- The solver accepts a three-turn valley exactly when the first arm
has its anchored floor match, or the last two arms admit the nested
match against the visible sequences below them. -/
theorem solveWordCached_iff_three_turn_rays_matches (left middle ascent right : List Ray)
    (nonempty : left ≠ []) :
    solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
      valleyLabels ascent ++ [.east] ++ valleyLabels right) = true ↔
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
    let w : List Junction := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let target : List Junction := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
  change solveWordCached target = true ∧ FlatFoldable (Assignment.fromJunctions first target.get)
  rw [show target = valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
    valleyLabels [] ++ [.east] ++ valleyLabels right by simp [target,valleyLabels,List.append_assoc]]
  exact accepted_and_folded_of_three_turn_rays_left_match first left middle [] right nonempty fit

/-- A marked three-turn valley with an unmarked run between the
last two turns admits a checked drawing exactly in the two matching cases. -/
theorem solveWordCached_iff_three_turn_valley_matches (left middle right : List Ray)
    (nonempty : left ≠ []) (lastMarked : right ≠ []) :
    solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++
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
    solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++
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
    solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++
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
