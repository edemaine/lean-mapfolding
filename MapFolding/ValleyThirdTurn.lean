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
  have pairwiseWithEnds {rel : Nat → Nat → Prop} {xs : List Mark} {lo hi : Nat}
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
  have aOrdered : a.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [aDir,↓reduceIte,a,Run.points] using pairwiseWithEnds upperSorted
      (fun m hm => ⟨(upperBounds m hm).1,(upperBounds m hm).2.trans strictFloor⟩) strictFar
  have bOrdered : b.wellOrdered = true := by
    apply GluingCandidate.wellOrdered_of_pairwise_points
    simpa only [bDir,Bool.false_eq_true,↓reduceIte,b,Run.points] using pairwiseWithEnds (rel := fun x y => y < x) bottomSorted
      (fun m hm => ⟨(bottomBounds m hm).2.1,(bottomBounds m hm).1⟩) strictFloor
  have cOrdered : c.wellOrdered = true := by simp [Run.wellOrdered,Run.points,c,cDir,strictEntry]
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
      refine ⟨cOrdered,by simp [c],?_⟩
      intro u v gap _
      change (u,v) ∈ c.pointsLeftToRight.zip c.pointsLeftToRight.tail at gap
      simp [Run.pointsLeftToRight_eq,Run.marksLeftToRight,c,cLeft,cRight] at gap
      obtain ⟨atLeft,atRight⟩ := gap
      subst u
      subst v
      change visibleBalance (belowHeight runs c.height) c floor entry = 0
      rw [visibleBalance_belowHeight le_rfl]
      have preserve := balance_after_nested_run (a := a) (b := b) (c := c) (d := d)
        (by change 0 < 1; omega) (by change 1 < 2; omega) (by change 2 < 3; omega)
        ⟨cLeft ▸ dLeft ▸ floorFoot.le,dRight ▸ cRight ▸ le_rfl⟩ dOrdered
        (fun m hm => ⟨dLeft ▸ (bottomBounds m hm).2.2.1,dRight ▸ (bottomBounds m hm).2.2.2⟩)
        (by simpa only [dLeft,dRight] using lastBalance)
      simpa only [runs,cLeft,cRight,b,floorBalance] using preserve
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
      · simp [c] at hm
      · obtain ⟨lo,hi⟩ := lastBounds m hm
        simp [hi.ne,(hi.trans entryFar).ne,lo.ne.symm,(floorFoot.trans lo).ne.symm,
          ((floorPos.trans floorFoot).trans lo).ne.symm]
  exact path.check conditions aDir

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

/-- An anchored left arm supplies both folding witnesses for a
three-turn valley, including whenever the floor suffix cannot match. -/
theorem accepted_and_folded_of_three_turn_valley_left_match (first : Bool)
    (left middle right : List Ray) (nonempty : left ≠ []) {v : Int}
    (fit : Arrangable 0 v left.reverse middle) :
    let w : List Junction := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have noWest : ¬ .west ∈ .east :: valleyLabels right := by
    intro belongs
    rcases List.mem_cons.mp belongs with different | mem
    · cases different
    · obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
      cases r <;> cases eq
  have noValley : ¬ [.east,.west] <+ .east :: valleyLabels right :=
    fun sub => noWest (sub.subset (by simp))
  let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
  change solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get)
  have shape : w = (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west]) ++
      (.east :: valleyLabels right) := by simp [w,List.append_assoc]
  rw [shape]
  exact accepted_and_folded_of_arranged_valley_continuation first nonempty fit _ noValley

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
