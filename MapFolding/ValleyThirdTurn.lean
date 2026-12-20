import MapFolding.ValleyContinuation

/-! A third turn can nest its last run inside the other arm of a valley.
The balance of that arm then constrains the matched suffix of the floor. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem balance_leftToRight (r : Run) :
    balance (r.marksLeftToRight.map Prod.snd) = balance (r.marks.map Prod.snd) := by
  cases h : r.forward <;> simp [Run.marksLeftToRight,h,List.map_reverse,balance_reverse]

private theorem gapBalance_leftToRight (r : Run) (lo hi : Nat) :
    gapBalance lo hi r.marksLeftToRight = gapBalance lo hi r.marks := by
  cases h : r.forward <;> simp [gapBalance,balanceWhere,Run.marksLeftToRight,h,
    List.filter_reverse,List.map_reverse,balance_reverse]

/-- Across the entire width of a facing run, every boundary gap is
covered, so both boundary balances in the local match are zero. -/
theorem Facing.arrangable_full_span {runs : List Run} {top bottom : Run}
    (face : Facing runs top bottom top.left top.right) (checked : check runs = true) :
    Arrangable 0 0 (top.marksLeftToRight.map Prod.snd)
      ((bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < top.right)).map Prod.snd) := by
  let t := top.marksLeftToRight
  let b := bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < top.right)
  have ordered := List.all_eq_true.mp (ordered_of_check checked) top face.top_mem
  have bounds {m : Mark} (hm : m ∈ t) : top.left < m.1 ∧ m.1 < top.right := by
    apply top.mark_inside ordered
    cases d : top.forward <;> simpa [t,Run.marksLeftToRight,d] using hm
  have selected : t.filter (fun m => top.left < m.1 && m.1 < top.right) = t :=
    List.filter_eq_self.mpr (fun m hm => by simp [(bounds hm).1,(bounds hm).2])
  have full : gapBalance top.left top.right bottom.marks = balance (b.map Prod.snd) :=
    (gapBalance_leftToRight bottom _ _).symm
  have zero {lo hi : Nat} (segment : (lo,hi) ∈ top.segments) (l : top.left ≤ lo) (h : hi ≤ top.right) :
      gapBalance lo hi bottom.marks = 0 := by
    have covered := (constrained_iff runs top lo hi).mpr fun x lx hx =>
      ⟨bottom,face.bottom_mem,face.below,face.bottom_left.trans (l.trans lx),
        hx.trans_le (h.trans face.bottom_right)⟩
    rw [← face.visibleBalance_eq checked l h]
    exact balance_of_check checked face.top_mem segment covered
  have segments : top.segments = top.pointsLeftToRight.zip top.pointsLeftToRight.tail := rfl
  change Arrangable 0 0 (t.map Prod.snd) (b.map Prod.snd)
  cases eq : t with
  | nil =>
    have sole : (top.left,top.right) ∈ top.segments := by
      rw [segments, Run.pointsLeftToRight_eq, ← show t = top.marksLeftToRight from rfl, eq]
      simp
    exact .done (by simpa only [Int.add_zero, ← full] using zero sole le_rfl le_rfl)
  | cons p tail =>
    have pBound := bounds (m := p) (by rw [eq]; simp)
    have firstGap : (top.left,p.1) ∈ top.segments := by
      rw [segments, Run.pointsLeftToRight_eq, ← show t = top.marksLeftToRight from rfl, eq]
      simp
    let q := (p :: tail).getLast (by simp)
    have qBound := bounds (m := q) (by rw [eq]; exact List.getLast_mem _)
    have lastGap : (q.1,top.right) ∈ top.segments := by
      rw [segments, Run.pointsLeftToRight_eq, ← show t = top.marksLeftToRight from rfl, eq]
      obtain ⟨pre,read⟩ : ∃ pre, p :: tail = pre ++ [q] :=
        ⟨(p :: tail).dropLast,(List.dropLast_append_getLast (by simp : p :: tail ≠ [])).symm⟩
      rw [read,List.map_append,List.map_singleton]
      exact (adjacent_iff _ _ _).mpr ⟨top.left :: pre.map Prod.fst,[],by simp [List.append_assoc]⟩
    have lead : leading t b = 0 := by
      rw [eq, leading]
      change balance ((b.filter (fun m => m.1 < p.1)).map Prod.snd) = 0
      have cropped : b.filter (fun m => m.1 < p.1) =
          bottom.marksLeftToRight.filter (fun m => top.left < m.1 && m.1 < p.1) := by
        unfold b
        rw [List.filter_filter]
        apply List.filter_congr
        intro m _
        by_cases hp : m.1 < p.1
        · simp [hp,hp.trans pBound.2]
        · simp [hp]
      rw [cropped]
      exact (gapBalance_leftToRight bottom _ _).trans (zero firstGap le_rfl pBound.2.le)
    have trail : trailing t b = 0 := by
      rw [eq,trailing,List.getLast?_eq_some_getLast (by simp)]
      change balance ((b.filter (fun m => q.1 < m.1)).map Prod.snd) = 0
      have cropped : b.filter (fun m => q.1 < m.1) =
          bottom.marksLeftToRight.filter (fun m => q.1 < m.1 && m.1 < top.right) := by
        unfold b
        rw [List.filter_filter]
        apply List.filter_congr
        intro m _
        by_cases hm : q.1 < m.1
        · simp [hm,qBound.1.trans hm]
        · simp [hm]
      rw [cropped]
      exact (gapBalance_leftToRight bottom _ _).trans (zero lastGap qBound.1.le le_rfl)
    have alignment := (GluingStrip.check_iff _).mp (face.check_extract checked)
    let clipped := t.filter (fun m => top.left < m.1 && m.1 < top.right)
    change Arrangable (- - leading clipped b) (trailing clipped b)
      (clipped.map Prod.snd) (b.map Prod.snd) at alignment
    rw [show clipped = t from selected,Int.neg_neg,lead,trail] at alignment
    simpa only [eq] using alignment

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

/-- When the first arm is higher than the unmarked second arm of a
three-turn valley, the final rays match a balanced suffix of the floor.
The match has zero balance at the turn shared by the last two runs. -/
theorem balanced_floor_suffix_of_nested_last_run {a b c d : Run}
    (checked : check [a,b,c,d] = true)
    (east : b.height < a.height) (west : b.height < c.height) (lastEast : d.height < c.height)
    (firstHigh : c.height < a.height) (unmarked : c.marks = []) :
    ∃ suffix : List Ray, suffix <:+ (b.marks.map Prod.snd) ∧ balance suffix = 0 ∧
      ∃ v, Arrangable 0 v (d.marks.map Prod.snd) suffix := by
  let runs := [a,b,c,d]
  have path := RunConnections.of_check checked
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
  have dLeft : d.left = d.finish := Nat.min_eq_right (Nat.le_of_not_gt (of_decide_eq_false dBackward))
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
  have stationLeft : d.left ∈ stationAbscissas runs := by
    simp [dLeft,stationAbscissas,runs]
  have stationRight : d.right ∈ stationAbscissas runs := by
    simp [← sharedR,cRight,stationAbscissas,runs]
  have off {x} (station : x ∈ stationAbscissas runs) (m : Mark) (hm : m ∈ b.marks) :
      m.1 ≠ x := fun eq => path.marks b (by simp) m hm (eq.symm ▸ station)
  have dFaces : Facing runs d b d.left d.right := by
    refine ⟨by simp [runs],by simp [runs],bd,le_rfl,le_rfl,
      insideC.1.trans insideD.1,insideD.2.trans insideC.2,?_⟩
    intro s sm high low x _ _
    simp only [runs,List.mem_cons,List.not_mem_nil,or_false] at sm
    rcases sm with rfl | rfl | rfl | rfl <;> omega
  have middleGap : (c.left,c.right) ∈ c.segments := by
    change (c.left,c.right) ∈ c.pointsLeftToRight.zip c.pointsLeftToRight.tail
    simp [Run.pointsLeftToRight_eq,Run.marksLeftToRight,unmarked]
  have covered := (constrained_iff runs c c.left c.right).mpr fun x lo hi =>
    ⟨b,by simp [runs],west,insideC.1.trans lo,hi.trans_le insideC.2⟩
  have zero := balance_of_check checked (by simp [runs] : c ∈ runs) middleGap covered
  rw [balance_after_nested_run bd lastEast firstHigh insideD
    (List.all_eq_true.mp (ordered_of_check checked) d (by simp))
    (fun m hm => ⟨off stationLeft m hm,off stationRight m hm⟩)
    (dFaces.balance_full_span checked)] at zero
  let floorSuffix := b.marks.filter (fun m => m.1 < c.right)
  have bOrder := List.all_eq_true.mp (ordered_of_check checked) b (by simp [runs] : b ∈ runs)
  have descending : b.marks.Pairwise (fun p q => q.1 < p.1) := by
    simpa [Run.marksLeftToRight,bBackward,List.pairwise_reverse] using b.marks_increasing bOrder
  have splitFloor := split_descending_at_column b.marks c.right descending (off (sharedR.symm ▸ stationRight))
  have floorSuffixBalance : balance (floorSuffix.map Prod.snd) = 0 := by
    have same : b.marks.filter (fun m => c.left < m.1 && m.1 < c.right) = floorSuffix := by
      apply List.filter_congr
      intro m hm
      simp [sharedL,(b.mark_inside bOrder hm).1]
    simpa only [gapBalance,balanceWhere,same] using zero
  have suffix : floorSuffix.map Prod.snd <:+ b.marks.map Prod.snd := by
    refine ⟨(b.marks.filter fun m => c.right < m.1).map Prod.snd,?_⟩
    rw [← List.map_append]
    exact congrArg (List.map Prod.snd) splitFloor.symm
  refine ⟨floorSuffix.map Prod.snd,suffix,floorSuffixBalance,?_⟩
  let window := floorSuffix.filter (fun m => d.left < m.1)
  let rest := floorSuffix.filter (fun m => m.1 < d.left)
  have splitSuffix : floorSuffix = window ++ rest :=
    split_descending_at_column floorSuffix d.left (descending.sublist List.filter_sublist)
      (fun m hm => off stationLeft m (List.mem_filter.mp hm).1)
  have clipped : b.marks.filter (fun m => d.left < m.1 && m.1 < d.right) = window := by
    unfold window floorSuffix
    simp [List.filter_filter,sharedR]
  have positioned := (dFaces.arrangable_full_span checked).reverse
  have aligned : Arrangable 0 0 (d.marks.map Prod.snd) (window.map Prod.snd) := by
    simpa only [Run.marksLeftToRight,bBackward,dBackward,Bool.false_eq_true,↓reduceIte,
      List.filter_reverse,List.map_reverse,List.reverse_reverse,clipped] using positioned
  let v := balance (rest.map Prod.snd)
  have tail : Arrangable (- (0 : Int)) v [] (rest.map Prod.snd) := .done (by simp [v])
  have combined := aligned.append tail
  rw [List.append_nil] at combined
  refine ⟨v,?_⟩
  rw [splitSuffix,List.map_append]
  exact combined

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayDiagram RayMatching List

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
  obtain ⟨runs,reads,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  obtain ⟨a,b,c,d,rfl,east,west,lastEast,readA,readB,emptyC,readD⟩ :=
    read_three_turn_valley checked (by simpa [List.append_assoc] using reads)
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
  · exact Or.inr (by simpa only [readB,readD] using
      balanced_floor_suffix_of_nested_last_run checked east west lastEast higher emptyC)

private theorem arranged_length_bound {l r : Int} {top bottom : List Ray}
    (fit : Arrangable l r top bottom) : top.length ≤ bottom.length := by
  induction fit with
  | done => simp
  | matchRay _ _ ih => simp only [List.length_cons,List.length_append]; omega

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
  · rintro ⟨v,fit⟩
    have noWest : ¬ .west ∈ .east :: valleyLabels right := by
      intro belongs
      rcases List.mem_cons.mp belongs with different | mem
      · cases different
      · obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
        cases r <;> cases eq
    have noValley : ¬ [.east,.west] <+ .east :: valleyLabels right :=
      fun sub => noWest (sub.subset (by simp))
    simpa [List.append_assoc] using
      (accepted_and_folded_of_arranged_valley_continuation false nonempty fit _ noValley).1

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
