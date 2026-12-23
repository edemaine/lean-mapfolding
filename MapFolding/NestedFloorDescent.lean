import MapFolding.CorrectnessReduction
import MapFolding.TerminalDescentProjection

namespace MapFolding.RayDiagram

open RayMatching

private theorem visibleBalance_over_one_floor {floor r : Run} (below : floor.height < r.height)
    (ordered : r.wellOrdered = true) {l h : Nat} (gap : (l,h) ∈ r.segments) :
    visibleBalance [floor] r l h = gapBalance l h floor.marks := by
  have left := (r.point_between_edges ordered (Run.segment_endpoints_mem gap).1).1
  have right := (r.point_between_edges ordered (Run.segment_endpoints_mem gap).2).2
  simp only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
    gapBalance, balanceWhere]
  congr 2
  apply List.filter_congr
  intro m _
  have cover (lo : l < m.1) (hi : m.1 < h) : r.covers m.1 = true := by
    simp [Run.covers, left.trans lo.le, hi.le.trans right]
  by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [visible, below, lo, hi, cover]

private theorem balanceWhere_partition (p q : Mark → Bool) (marks : List Mark) :
    balanceWhere p marks = balanceWhere (fun m => p m && q m) marks +
      balanceWhere (fun m => p m && !q m) marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    cases hp : p m <;> cases hq : q m <;> simp [balanceWhere, hp, hq, balance] at ih ⊢ <;> omega

theorem check_nested_floor_descent {floor foot entry stop far : Nat}
    (floorPos : 0 < floor) (firstWindow : floor < foot) (insideEntry : foot < entry)
    (entryFar : entry < far) (footStop : foot < stop) (beforeTurn : stop < far) (different : stop ≠ entry)
    {upper bottom rising descending added : List Mark}
    (letUpper : ∀ m ∈ upper, m.1 < floor)
    (valid : check [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,
      ⟨entry,foot,2,descending⟩] = true)
    (ordered : (Run.mk foot stop 1 added).wellOrdered = true)
    (fresh : ∀ m ∈ bottom, m.1 ≠ stop)
    (copies : ∀ m ∈ descending, m.1 ≤ stop → m ∈ added)
    (matched : ∀ m ∈ added, m ∈ bottom)
    (preserved : ∀ l h, (l,h) ∈ (Run.mk entry foot 2 descending).segments →
      gapBalance l h added = gapBalance l (min h stop) bottom)
    (balanced : ∀ l h, (l,h) ∈ (Run.mk foot stop 1 added).segments → gapBalance l h bottom = 0) :
    check [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,
      ⟨entry,foot,2,descending⟩,⟨foot,stop,1,added⟩] = true := by
  let a : Run := ⟨0,far,6,upper⟩
  let b : Run := ⟨far,floor,0,bottom⟩
  let c : Run := ⟨floor,entry,4,rising⟩
  let d : Run := ⟨entry,foot,2,descending⟩
  let e : Run := ⟨foot,stop,1,added⟩
  let old := [a,b,c,d]
  let runs := [a,b,c,d,e]
  have oldConditions : RunConditions old := RunConditions.of_check valid
  have oldPath : RunConnections old := RunConnections.of_check valid
  have oldChecks := (RunConditions.iff_checks_against_lower _).mp oldConditions
  have aOrder : a.wellOrdered = true := List.all_eq_true.mp oldConditions.ordered a (by simp [old])
  have bOrder : b.wellOrdered = true := List.all_eq_true.mp oldConditions.ordered b (by simp [old])
  have cOrder : c.wellOrdered = true := List.all_eq_true.mp oldConditions.ordered c (by simp [old])
  have dOrder : d.wellOrdered = true := List.all_eq_true.mp oldConditions.ordered d (by simp [old])
  have floorEntry := firstWindow.trans insideEntry
  have floorFar := floorEntry.trans entryFar
  have posFar := floorPos.trans floorFar
  have aRight : a.right = far := Nat.max_eq_right posFar.le
  have bLeft : b.left = floor := Nat.min_eq_right floorFar.le
  have bRight : b.right = far := Nat.max_eq_left floorFar.le
  have cLeft : c.left = floor := Nat.min_eq_left floorEntry.le
  have cRight : c.right = entry := Nat.max_eq_right floorEntry.le
  have dLeft : d.left = foot := Nat.min_eq_right insideEntry.le
  have dRight : d.right = entry := Nat.max_eq_left insideEntry.le
  have eLeft : e.left = foot := Nat.min_eq_left footStop.le
  have eRight : e.right = stop := Nat.max_eq_right footStop.le
  have atD_if_atE {x : Nat} (hit : e.covers x = true) (high : x ≤ entry) : d.covers x = true := by
    have left : foot ≤ x := by simpa [Run.covers, eLeft, eRight] using
      (show e.left ≤ x from (by simpa [Run.covers] using hit : e.left ≤ x ∧ x ≤ e.right).1)
    simp [Run.covers, dLeft, dRight, left, high]
  have matchD (m : Mark) (mm : m ∈ descending) : m ∈ bottom :=
    match_of_check valid (show d ∈ old by simp [old]) (show b ∈ old by simp [old]) mm (by change 0 < 2; decide)
      (by
        have h := d.mark_inside dOrder mm
        simp [Run.covers, bLeft, bRight, dLeft, dRight] at h ⊢
        omega)
  have atFloor (m : Mark) (mm : m ∈ rising) : m ∈ bottom :=
    match_of_check valid (show c ∈ old by simp [old]) (show b ∈ old by simp [old]) mm (by change 0 < 4; decide)
      (by
        have h := c.mark_inside cOrder mm
        simp [Run.covers, bLeft, bRight, cLeft, cRight] at h ⊢
        omega)
  have reachC (m : Mark) (mm : m ∈ rising) (atE : e.covers m.1 = true) : m ∈ descending :=
    match_of_check valid (show c ∈ old by simp [old]) (show d ∈ old by simp [old]) mm (by change 2 < 4; decide)
      (atD_if_atE atE ((c.mark_inside cOrder mm).2.trans_eq cRight).le)
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by change ([6,0,4,2,1] : List Nat).Nodup; decide, ?_⟩
    intro r mem
    simp only [runs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · change ChecksAgainst a [b,c,d,e]
      refine ⟨aOrder, ?_, ?_⟩
      · intro m mm t tm cover
        have low := letUpper m mm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at tm
        rcases tm with rfl | rfl | rfl | rfl <;>
          simp [Run.covers, bLeft, cLeft, dLeft, eLeft, low.not_ge, (low.trans firstWindow).not_ge] at cover
      · intro l h sg cover
        have bound : l < floor := by
          have used := (Run.segment_endpoints_mem sg).1
          simp only [a, Run.points, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at used
          rcases used with (rfl | mm) | ending
          · exact floorPos
          · obtain ⟨m, mOld, rfl⟩ := List.mem_map.mp mm
            exact letUpper m mOld
          · subst l
            have high := (a.point_between_edges aOrder (Run.segment_endpoints_mem sg).2).2
            have strict := a.segment_lt aOrder sg
            rw [aRight] at high
            omega
        obtain ⟨t, tm, _, lo, hi⟩ := (constrained_iff _ _ _ _).mp cover l le_rfl (a.segment_lt aOrder sg)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at tm
        rcases tm with rfl | rfl | rfl | rfl <;> simp only [bLeft,cLeft,dLeft,eLeft] at lo <;> omega
    · change ChecksAgainst b []
      exact ⟨bOrder, by simp, by simp [visibleBalance]⟩
    · change ChecksAgainst c [b,d,e]
      refine ⟨cOrder, ?_, ?_⟩
      · intro m mm s sm hits
        simp only [List.mem_cons, List.not_mem_nil, or_false] at sm
        rcases sm with rfl | rfl | rfl
        · exact atFloor m mm
        · exact match_of_check valid (show c ∈ old by simp [old]) (show d ∈ old by simp [old]) mm (by change 2 < 4; decide) hits
        · exact copies m (reachC m mm hits) ((by simpa [Run.covers, eLeft, eRight] using hits :
            foot ≤ m.1 ∧ m.1 ≤ stop).2)
      · intro l h sg cover
        have oldC : ChecksAgainst c [b,d] := oldChecks.2 c (by simp [old])
        have stillCovered : constrained [b,d] c l h = true := by
          apply (constrained_iff _ _ _ _).mpr
          intro x lo hi
          obtain ⟨s, sm, low, le, lt⟩ := (constrained_iff _ _ _ _).mp cover x lo hi
          simp only [List.mem_cons,List.not_mem_nil,or_false] at sm
          rcases sm with rfl | rfl | rfl
          · exact ⟨b, by simp, low, le, lt⟩
          · exact ⟨d, by simp, low, le, lt⟩
          · have high := (c.point_between_edges cOrder (Run.segment_endpoints_mem sg).2).2
            rw [cRight] at high
            refine ⟨d, by simp, by change 2 < 4; decide, ?_, ?_⟩
            · simpa only [dLeft,eLeft] using le
            · exact (lt_of_lt_of_le hi high).trans_eq dRight.symm
        let see (rs : List Run) (s : Run) := balanceWhere
          (fun m => l < m.1 && m.1 < h && visible rs s c m.1) s.marks
        have sameB : see [b,d,e] b = see [b,d] b := by
          unfold see balanceWhere
          congr 2
          apply List.filter_congr
          intro m _
          by_cases hx : l < m.1 <;> by_cases hy : m.1 < h <;> simp [hx,hy]
          have high := (c.point_between_edges cOrder (Run.segment_endpoints_mem sg).2).2
          rw [cRight] at high
          by_cases dHit : d.covers m.1 = true
          · simp [visible, b, c, d, e, dHit]
          · have eMiss : e.covers m.1 = false :=
              Bool.eq_false_iff.mpr fun hit => dHit (atD_if_atE hit (hy.le.trans high))
            simp [visible, b,c,d,e,dHit,eMiss]
        have sameD : see [b,d,e] d = see [b,d] d := by simp [see, visible, b,c,d,e]
        have noneE : see [b,d,e] e = 0 := by
          unfold see balanceWhere
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          · intro m mm
            by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [lo,hi]
            have high := (c.point_between_edges cOrder (Run.segment_endpoints_mem sg).2).2
            rw [cRight] at high
            have inE := e.mark_inside ordered mm
            have atE : e.covers m.1 = true := by simp [Run.covers, inE.1.le, inE.2.le]
            have hit := atD_if_atE atE (hi.le.trans high)
            simp [visible, b,c,d,e,hit]
        change see [b,d,e] b + (see [b,d,e] d + (see [b,d,e] e + 0)) = 0
        rw [sameB,sameD,noneE]
        simpa only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, see] using oldC.balanced l h sg stillCovered
    · change ChecksAgainst d [b,e]
      refine ⟨dOrder, ?_, ?_⟩
      · intro m mm s sm hits
        simp only [List.mem_cons, List.not_mem_nil, or_false] at sm
        rcases sm with rfl | rfl
        · exact matchD m mm
        · exact copies m mm ((by simpa [Run.covers, eLeft, eRight] using hits :
            foot ≤ m.1 ∧ m.1 ≤ stop).2)
      · intro l h sg _
        have dSpan : foot ≤ l ∧ h ≤ entry := by
          exact ⟨dLeft ▸ (d.point_between_edges dOrder (Run.segment_endpoints_mem sg).1).1,
            dRight ▸ (d.point_between_edges dOrder (Run.segment_endpoints_mem sg).2).2⟩
        have coverage : constrained [b] d l h = true := by
          apply (constrained_iff _ _ _ _).mpr
          intro x lo hi
          exact ⟨b, by simp, by change 0 < 2; decide, bLeft ▸ firstWindow.le.trans (dSpan.1.trans lo),
            bRight ▸ hi.trans_le (dSpan.2.trans entryFar.le)⟩
        have oldD : ChecksAgainst d [b] := oldChecks.2 d (by simp [old])
        have total := oldD.balanced l h sg coverage
        rw [visibleBalance_over_one_floor (by change 0 < 2; decide : b.height < d.height) dOrder sg] at total
        let see (s : Run) := balanceWhere
          (fun m => l < m.1 && m.1 < h && visible [b,e] s d m.1) s.marks
        have visibleFloor : see b = balanceWhere (fun m => (l < m.1 && m.1 < h) && !(m.1 < stop)) bottom := by
          unfold see balanceWhere
          congr 2
          apply List.filter_congr
          intro m mm
          by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [lo,hi]
          have ltStop : m.1 ≤ stop ↔ m.1 < stop := ⟨fun le => lt_of_le_of_ne le (fresh m mm), Nat.le_of_lt⟩
          simp [visible, b,d,e, Run.covers, dLeft, dRight, eLeft, eRight,
            dSpan.1.trans lo.le, hi.le.trans dSpan.2, ltStop]
        have visibleAdded : see e = gapBalance l h added := by
          unfold see balanceWhere
          unfold gapBalance balanceWhere
          congr 2
          apply List.filter_congr
          intro m _
          by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [lo,hi]
          simp [visible, b,d,e, Run.covers, dLeft, dRight, dSpan.1.trans lo.le, hi.le.trans dSpan.2]
        have partition := balanceWhere_partition (fun m => l < m.1 && m.1 < h)
          (fun m => m.1 < stop) bottom
        have hidden : balanceWhere (fun m => (l < m.1 && m.1 < h) && m.1 < stop) bottom =
            gapBalance l (min h stop) bottom := by
          simp [gapBalance, balanceWhere, Bool.and_assoc]
        change see b + (see e + 0) = 0
        rw [visibleFloor, visibleAdded, preserved l h sg, ← hidden, Int.add_zero, Int.add_comm, ← partition]
        exact total
    · change ChecksAgainst e [b]
      refine ⟨ordered, fun m mm s sm _ => (List.mem_singleton.mp sm).symm ▸ matched m mm, ?_⟩
      intro l h sg _
      rw [visibleBalance_over_one_floor (by change 0 < 1; decide : b.height < e.height) ordered sg]
      exact balanced l h sg
  have aDir : a.forward = true := decide_eq_true posFar
  have bDir : b.forward = false := decide_eq_false floorFar.not_gt
  have cDir : c.forward = true := decide_eq_true floorEntry
  have dDir : d.forward = false := decide_eq_false insideEntry.not_gt
  have eDir : e.forward = true := decide_eq_true footStop
  have freshOld : ∀ r ∈ old, ∀ m ∈ r.marks, m.1 ≠ stop := by
    intro r rm m mm
    simp only [old, List.mem_cons, List.not_mem_nil, or_false] at rm
    rcases rm with rfl | rfl | rfl | rfl
    · exact ((letUpper m mm).trans (firstWindow.trans footStop)).ne
    · exact fresh m mm
    · exact fresh m (atFloor m mm)
    · exact fresh m (matchD m mm)
  have path : RunConnections runs := by
    have stations : stationAbscissas runs = stationAbscissas old ++ [stop] := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [stations, List.nodup_append]
      refine ⟨oldPath.stations, by simp, ?_⟩
      simp [old, stationAbscissas, a,b,c,d]
      omega
    · intro r t join
      simp [runs] at join
      rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [joins, runs, aDir,bDir,cDir,dDir,eDir,a,b,c,d,e, Run.covers, cRight,dRight,dLeft,
          eLeft,eRight, firstWindow.not_ge, entryFar.not_ge,
          beforeTurn.not_ge]
    · intro r rm m mm
      rw [stations]
      simp only [List.mem_append,List.mem_singleton,not_or]
      rcases List.mem_append.mp (show r ∈ old ++ [e] from rm) with retained | new
      · exact ⟨oldPath.marks r retained m mm, freshOld r retained m mm⟩
      · obtain rfl := List.mem_singleton.mp new
        have floorMark := matched m mm
        exact ⟨oldPath.marks b (by simp [old]) m floorMark, fresh m floorMark⟩
  exact path.check conditions aDir

theorem gapBalance_reverse_marks (l h : Nat) (marks : List Mark) :
    gapBalance l h marks.reverse = gapBalance l h marks := by
  simp [gapBalance, balanceWhere, List.filter_reverse, List.map_reverse, balance_reverse]

private theorem gapBalance_split_at {l middle h : Nat} (left : l ≤ middle) (right : middle ≤ h)
    (marks : List Mark) (clear : ∀ m ∈ marks, m.1 ≠ middle) :
    gapBalance l h marks = gapBalance l middle marks + gapBalance middle h marks := by
  induction marks with
  | nil => simp [gapBalance, balanceWhere, balance]
  | cons m tail ih =>
    have ne := clear m (by simp)
    have step := ih (fun p pm => clear p (List.mem_cons_of_mem _ pm))
    rw [gapBalance, gapBalance, gapBalance] at step ⊢
    simp only [balanceWhere, List.filter_cons] at step ⊢
    by_cases low : m.1 < middle
    · have high : m.1 < h := low.trans_le right
      by_cases inside : l < m.1
      · simp [inside, high, low, low.not_gt, balance]
        omega
      · simp [inside, low.not_gt, step]
    · have above : middle < m.1 := by omega
      have lo : l < m.1 := left.trans_lt above
      by_cases inside : m.1 < h
      · simp [inside, low, above, lo, balance]
        omega
      · simp [inside, low, step]

private theorem zip_tail_join {α : Type*} (xs ys : List α) :
    (xs ++ ys).zip (xs ++ ys).tail = xs.zip xs.tail ++
      (xs.getLast?.toList ×ˢ ys.head?.toList) ++ ys.zip ys.tail := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => cases ys <;> simp
    | cons y rest =>
      simpa [List.getLast?_cons_cons] using congrArg (List.cons (x,y)) ih

theorem balanced_joined_segments (xs ys : List Nat) (middle : Nat) (marks : List Mark)
    (low : ∀ a ∈ xs, a ≤ middle) (high : ∀ b ∈ ys, middle ≤ b)
    (clear : ∀ m ∈ marks, m.1 ≠ middle)
    (first : ∀ p ∈ (xs ++ [middle]).zip (xs ++ [middle]).tail, gapBalance p.1 p.2 marks = 0)
    (second : ∀ p ∈ (middle :: ys).zip (middle :: ys).tail, gapBalance p.1 p.2 marks = 0) :
    ∀ p ∈ (xs ++ ys).zip (xs ++ ys).tail, gapBalance p.1 p.2 marks = 0 := by
  intro (a,b) gap
  rw [zip_tail_join] at gap
  rcases List.mem_append.mp gap with prior | later
  · rcases List.mem_append.mp prior with old | spanning
    · exact first _ (by rw [zip_tail_join]; exact List.mem_append_left _ (List.mem_append_left _ old))
    · obtain ⟨last, head⟩ := List.mem_product.mp spanning
      have last' : xs.getLast? = some a := by simpa using last
      have head' : ys.head? = some b := by simpa using head
      have old := first (a,middle) (by rw [zip_tail_join]; simp [last'])
      have new := second (middle,b) (by cases ys <;> simp_all)
      rw [gapBalance_split_at (low a (List.mem_of_getLast? last')) (high b (List.mem_of_head? head')) _ clear,
        old, new, Int.add_zero]
  · exact second _ (by
      change _ ∈ ([middle] ++ ys).zip ([middle] ++ ys).tail
      rw [zip_tail_join]
      exact List.mem_append_right _ later)

theorem ordered_forward_run {start finish height : Nat} {marks : List Mark}
    (width : start < finish) (sorted : marks.Pairwise (fun m p => m.1 < p.1))
    (inside : ∀ m ∈ marks, start < m.1 ∧ m.1 < finish) :
    (Run.mk start finish height marks).wellOrdered = true := by
  apply GluingCandidate.wellOrdered_of_pairwise_points
  have forward : (Run.mk start finish height marks).forward = true := decide_eq_true width
  simp only [forward, ite_true]
  change (start :: (marks.map Prod.fst ++ [finish])).Pairwise (· < ·)
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, List.pairwise_map.mpr sorted, by simp, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with mark | ending
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mark
      exact (inside m mm).1
    · obtain rfl := List.mem_singleton.mp ending
      exact width
  · intro x hx y hy
    obtain ⟨m, mm, rfl⟩ := List.mem_map.mp hx
    obtain rfl := List.mem_singleton.mp hy
    exact (inside m mm).2

private theorem filter_at_mark {marks : List Mark} {a : Mark}
    (sorted : marks.Pairwise (fun m n => m.1 < n.1)) (mem : a ∈ marks) :
    marks.filter (fun m => m.1 = a.1) = [a] := by
  induction marks with
  | nil => simp at mem
  | cons b rest ih =>
    obtain ⟨after, order⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp mem with rfl | later
    · have empty : rest.filter (fun m => m.1 = a.1) = [] :=
        List.filter_eq_nil_iff.mpr (fun m hm => by simp [(after m hm).ne'])
      simp [empty]
    · simp [(after a later).ne, ih order later]

private theorem prefixBalance_step (marks : List Mark) {l h : Nat} (lt : l < h) :
    balanceWhere (fun m => m.1 ≤ h) marks = balanceWhere (fun m => m.1 ≤ l) marks +
      gapBalance l h marks + balanceWhere (fun m => m.1 = h) marks := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    have regions : m.1 ≤ l ∨ (l < m.1 ∧ m.1 < h) ∨ m.1 = h ∨ h < m.1 := by omega
    rcases regions with low | ⟨lo,hi⟩ | eq | high
    · have below := low.trans_lt lt
      simp [gapBalance, balanceWhere, balance, low, below.le, below.ne, Nat.not_lt_of_ge low] at ih ⊢
      omega
    · simp [gapBalance, balanceWhere, balance, lo, hi, hi.le, hi.ne, Nat.not_le_of_gt lo] at ih ⊢
      omega
    · simp [gapBalance, balanceWhere, balance, eq, Nat.not_le_of_gt lt] at ih ⊢
      omega
    · simp [gapBalance, balanceWhere, high.not_gt, high.ne', high.not_ge,
        (lt.trans high).not_ge] at ih ⊢
      omega

private theorem along_segments {α : Type*} {P : α → Prop} (x : α) (xs : List α)
    (first : P x) (step : ∀ p ∈ (x :: xs).zip xs, P p.1 → P p.2) :
    ∀ y ∈ x :: xs, P y := by
  induction xs generalizing x with
  | nil => simpa using first
  | cons z tail ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact first
    · exact ih z (step (x,z) List.mem_cons_self first)
        (fun p hp => step p (List.mem_cons_of_mem _ hp)) y later

/-- A balanced match preserves the signed turn between any two of the
matching run's points, including its endpoints. -/
private theorem gapBalance_at_matched_points {lo hi : Nat} {top bottom : List Mark}
    (width : lo < hi) (sorted : bottom.Pairwise (fun m n => m.1 < n.1))
    (matched : top.Sublist bottom) (inside : ∀ m ∈ bottom, lo < m.1 ∧ m.1 < hi)
    (balanced : ∀ p ∈ (Run.mk lo hi 0 top).segments, gapBalance p.1 p.2 bottom = 0)
    {l h : Nat} (left : l ∈ lo :: top.map Prod.fst ++ [hi])
    (right : h ∈ lo :: top.map Prod.fst ++ [hi]) :
    gapBalance l h top = gapBalance l h bottom := by
  let r : Run := ⟨lo,hi,0,top⟩
  let xs := top.map Prod.fst ++ [hi]
  have points : r.points = lo :: xs := rfl
  have forward : r.forward = true := decide_eq_true width
  have pointsLR : r.pointsLeftToRight = lo :: xs := by simp [Run.pointsLeftToRight, forward, points]
  have ordered := ordered_forward_run (height := 0) width (sorted.sublist matched)
    (fun m mem => inside m (matched.subset mem))
  have atPoint (x : Nat) (p : x ∈ r.points) :
      balanceWhere (fun m => m.1 = x) top = balanceWhere (fun m => m.1 = x) bottom := by
    have endpoints (y : Nat) (clear : ∀ m ∈ bottom, m.1 ≠ y) :
        balanceWhere (fun m => m.1 = y) top = balanceWhere (fun m => m.1 = y) bottom := by
      have noBottom : bottom.filter (fun m => m.1 = y) = [] :=
        List.filter_eq_nil_iff.mpr (fun m hm => by simp [clear m hm])
      have noTop : top.filter (fun m => m.1 = y) = [] :=
        List.filter_eq_nil_iff.mpr (fun m hm => by simp [clear m (matched.subset hm)])
      simp [balanceWhere, noBottom, noTop]
    rw [points] at p
    rcases List.mem_cons.mp p with rfl | later
    · exact endpoints _ (fun m hm => (inside m hm).1.ne')
    · rcases List.mem_append.mp later with mark | finish
      · obtain ⟨m, mem, rfl⟩ := List.mem_map.mp mark
        simp [balanceWhere, filter_at_mark (sorted.sublist matched) mem, filter_at_mark sorted (matched.subset mem)]
      · obtain rfl := List.mem_singleton.mp finish
        exact endpoints _ (fun m hm => (inside m hm).2.ne)
  have prefixAgreement (x : Nat) (mem : x ∈ lo :: xs) :
      balanceWhere (fun m => m.1 ≤ x) top = balanceWhere (fun m => m.1 ≤ x) bottom := by
    refine along_segments (P := fun y => balanceWhere (fun m => m.1 ≤ y) top =
      balanceWhere (fun m => m.1 ≤ y) bottom) lo xs ?_ ?_ x mem
    · have noBottom : bottom.filter (fun m => m.1 ≤ lo) = [] :=
        List.filter_eq_nil_iff.mpr (fun m hm => by simp [(inside m hm).1.not_ge])
      have noTop : top.filter (fun m => m.1 ≤ lo) = [] :=
        List.filter_eq_nil_iff.mpr (fun m hm => by simp [(inside m (matched.subset hm)).1.not_ge])
      simp [balanceWhere, noBottom, noTop]
    · intro ⟨a,b⟩ adj previous
      have seg : (a,b) ∈ r.segments := by
        change _ ∈ r.pointsLeftToRight.zip r.pointsLeftToRight.tail
        rwa [pointsLR]
      have increasing := r.segment_lt ordered seg
      have noTop : gapBalance a b top = 0 := by
        unfold gapBalance balanceWhere
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro m mm
          have point : m.1 ∈ r.points := by
            rw [points]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mm))
          simpa using r.no_point_inside_segment ordered seg point
      rw [prefixBalance_step top increasing, prefixBalance_step bottom increasing, previous,
        noTop, balanced (a,b) seg, atPoint b (Run.segment_endpoints_mem seg).2]
  by_cases lt : l < h
  · have topStep := prefixBalance_step top lt
    have lowerStep := prefixBalance_step bottom lt
    rw [prefixAgreement l left, prefixAgreement h right, atPoint h (points.symm ▸ right)] at topStep
    omega
  · have noneBetween (ms : List Mark) : gapBalance l h ms = 0 := by
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr (fun m _ => by
        have disjoint : ¬ (l < m.1 ∧ m.1 < h) := by omega
        simpa using disjoint)]
      rfl
    rw [noneBetween, noneBetween]

private theorem gapBalance_with_boundary_turns {lo hi : Nat} {top bottom : List Mark} {left right : Int}
    (matched : top.Sublist bottom)
    (bounds : ∀ m ∈ bottom, lo < m.1 ∧ m.1 < hi)
    (ends : BoundaryBalances left right top bottom)
    (gaps : ∀ p ∈ top.zip top.tail, gapBalance p.1.1 p.2.1 bottom = 0) :
    let xs := lo :: top.map Prod.fst ++ [hi]
    ∀ p ∈ xs.zip xs.tail, gapBalance p.1 p.2 bottom =
      (if p.1 = lo then left else 0) + (if p.2 = hi then right else 0) := by
  intro xs p mem
  cases top with
  | nil =>
    have eq : p = (lo,hi) := by simpa [xs] using mem
    subst p
    have all : bottom.filter (fun m => lo < m.1 && m.1 < hi) = bottom :=
      List.filter_eq_self.mpr (fun m hm => by simp [(bounds m hm).1, (bounds m hm).2])
    simpa [gapBalance, balanceWhere, all, BoundaryBalances] using ends
  | cons a tail =>
    let marks := a :: tail
    have nonempty : marks ≠ [] := by simp [marks]
    have mapped : marks.map Prod.fst ≠ [] := fun h => nonempty (List.map_eq_nil_iff.mp h)
    let z := marks.getLast nonempty
    change p ∈ (lo,a.1) :: (marks.map Prod.fst ++ [hi]).zip (marks.map Prod.fst ++ [hi]).tail at mem
    rw [GluingCandidate.zip_adjacent_snoc _ _ mapped, List.getLast_map, ← List.map_tail, List.zip_map] at mem
    have inside (m : Mark) (mm : m ∈ marks) := bounds m (matched.subset mm)
    rcases List.mem_cons.mp mem with rfl | later
    · have eq : bottom.filter (fun m => lo < m.1 && m.1 < a.1) = bottom.filter (fun m => m.1 < a.1) :=
        List.filter_congr (fun m hm => by simp [(bounds m hm).1])
      simpa [gapBalance,balanceWhere,eq,leading,marks,(inside a List.mem_cons_self).2.ne] using ends.1
    · rcases List.mem_append.mp later with middle | last
      · obtain ⟨q, inZip, rfl⟩ := List.mem_map.mp middle
        have first := inside q.1 (List.of_mem_zip inZip).1
        have second := inside q.2 (List.mem_of_mem_tail (List.of_mem_zip inZip).2)
        simp [first.1.ne',second.2.ne,gaps q inZip]
      · obtain rfl := List.mem_singleton.mp last
        have eq : bottom.filter (fun m => z.1 < m.1 && m.1 < hi) = bottom.filter (fun m => z.1 < m.1) :=
          List.filter_congr (fun m hm => by simp [(bounds m hm).2])
        have lastBound := (inside z (List.getLast_mem nonempty)).1.ne'
        have trail : trailing marks bottom = right := ends.2
        unfold trailing at trail
        rw [List.getLast?_eq_some_getLast nonempty] at trail
        simpa [gapBalance,balanceWhere,eq,z,lastBound] using trail

private theorem gapBalance_across_cut (lo hi stop : Nat) {near far : List Mark}
    (before : ∀ m ∈ near, m.1 < stop) (after : ∀ m ∈ far, stop < m.1) :
    gapBalance lo hi (near ++ far) =
      gapBalance lo (min hi stop) near + gapBalance (max lo stop) hi far := by
  have nearCut : near.filter (fun m => lo < m.1 && m.1 < hi) =
      near.filter (fun m => lo < m.1 && m.1 < min hi stop) :=
    List.filter_congr (fun m mem => by simp [before m mem])
  have farCut : far.filter (fun m => lo < m.1 && m.1 < hi) =
      far.filter (fun m => max lo stop < m.1 && m.1 < hi) :=
    List.filter_congr (fun m mem => by simp [after m mem])
  simp only [gapBalance,balanceWhere,List.filter_append,nearCut,farCut,List.map_append,balance_append]

def TerminalWindowMatch (lo stop hi : Nat) (ending : List Ray)
    (last floor : List Mark) : Prop :=
  ∃ added : List Mark,
    let before := lo :: last.map Prod.fst ++ [hi]
    let after := lo :: added.map Prod.fst ++ [stop]
    added.map Prod.snd = ending ∧ added.Sublist floor ∧
    (Run.mk lo stop 1 added).wellOrdered = true ∧
    (∀ m ∈ last, m.1 ≤ stop → m ∈ added) ∧
    (∀ p ∈ before.zip before.tail,
      gapBalance p.1 p.2 added = gapBalance p.1 (min p.2 stop) floor) ∧
    (∀ p ∈ after.zip after.tail, gapBalance p.1 p.2 floor = 0)

theorem terminal_window_match (base : Nat) (covered rest copied remaining ending : List Ray)
    {cut : Int} (marked : ending ≠ [])
    (fit : Arrangable 0 0 ending covered) (copy : Arrangable 0 cut copied ending)
    (continueFit : Arrangable (-cut) 0 remaining rest) :
    ∃ last : List Mark,
      let floor := (floorMarks base (covered ++ rest).reverse).reverse
      let lo := base + 1
      let stop := base + 3*covered.length + 1
      let hi := base + 3*(covered ++ rest).length + 2
      let points := lo :: last.map Prod.fst ++ [hi]
      last.map Prod.snd = copied ++ remaining ∧ last.Sublist floor ∧
      (∀ p ∈ points.zip points.tail, gapBalance p.1 p.2 floor = 0) ∧
      TerminalWindowMatch lo stop hi ending last floor := by
  let near := (floorMarks base covered.reverse).reverse
  let far := (floorMarks (base + 3*covered.length) rest.reverse).reverse
  let lo := base + 1
  let stop := base + 3*covered.length + 1
  let hi := base + 3*(covered ++ rest).length + 2
  have split : (floorMarks base (covered ++ rest).reverse).reverse = near ++ far := by
    simp [near,far,List.reverse_append,floorMarks_append]
  have nearRead : near.map Prod.snd = covered := by simp [near,(floorMarks_data _ _).1]
  have farRead : far.map Prod.snd = rest := by simp [far,(floorMarks_data _ _).1]
  have nearOrder := List.pairwise_reverse.mpr (floorMarks_data base covered.reverse).2.1
  have farOrder := List.pairwise_reverse.mpr (floorMarks_data (base + 3*covered.length) rest.reverse).2.1
  have nearBounds (m : Mark) (mem : m ∈ near) : lo < m.1 ∧ m.1 < stop := by
    obtain ⟨low, high, _⟩ := (floorMarks_data base covered.reverse).2.2 m (List.mem_reverse.mp mem)
    simp only [List.length_reverse] at high
    dsimp [lo,stop]
    omega
  have farBounds (m : Mark) (mem : m ∈ far) : stop < m.1 ∧ m.1 < hi := by
    obtain ⟨low, high, _⟩ := (floorMarks_data (base + 3*covered.length) rest.reverse).2.2 m (List.mem_reverse.mp mem)
    simp only [List.length_reverse] at high
    simp only [stop,hi,List.length_append]
    omega
  obtain ⟨added,addRead,addSub,addEnds,addInner⟩ := fit.positioned near nearRead nearOrder
  have width : lo < stop := by
    have nonempty : added ≠ [] := fun empty => marked (by simpa [empty] using addRead.symm)
    obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨h₁,h₂⟩ := nearBounds a (addSub.subset mem)
    exact h₁.trans h₂
  have stopHi : stop < hi := by simp only [stop,hi,List.length_append]; omega
  have addOrder := nearOrder.sublist addSub
  have addBounds (m : Mark) (mem : m ∈ added) := nearBounds m (addSub.subset mem)
  have ordered := ordered_forward_run (height := 1) width addOrder addBounds
  obtain ⟨shared,sharedRead,sharedSub,sharedEnds,sharedInner⟩ := copy.positioned added addRead addOrder
  obtain ⟨tail,tailRead,tailSub,tailEnds,tailInner⟩ := continueFit.positioned far farRead farOrder
  let xs := lo :: shared.map Prod.fst
  let ys := tail.map Prod.fst ++ [hi]
  let zs := lo :: added.map Prod.fst ++ [stop]
  have firstSmall (x : Nat) (mem : x ∈ xs) : x < stop := by
    rcases List.mem_cons.mp mem with rfl | mark
    · exact width
    · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
      exact (addBounds m (sharedSub.subset mm)).2
  have secondLarge (x : Nat) (mem : x ∈ ys) : stop < x := by
    rcases List.mem_append.mp mem with mark | finish
    · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
      exact (farBounds m (tailSub.subset mm)).1
    · obtain rfl := List.mem_singleton.mp finish
      exact stopHi
  have point (x : Nat) (mem : x ∈ xs) : x ∈ zs := by
    rcases List.mem_cons.mp mem with rfl | mark
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((sharedSub.map Prod.fst).subset mark))
  have stopPoint : stop ∈ zs := by simp [zs]
  have addGaps := gapBalance_with_endpoints nearBounds addEnds addInner
  have conserve {l h : Nat} (left : l ∈ zs) (right : h ∈ zs) :
      gapBalance l h added = gapBalance l h near := by
    apply gapBalance_at_matched_points width nearOrder addSub nearBounds _ left right
    intro p mem
    have eq : (Run.mk lo stop 0 added).pointsLeftToRight = zs := by
      simp [Run.pointsLeftToRight, Run.forward, Run.points, width, zs]
    change p ∈ (Run.mk lo stop 0 added).pointsLeftToRight.zip
      (Run.mk lo stop 0 added).pointsLeftToRight.tail at mem
    rw [eq] at mem
    exact addGaps p mem
  have clip (l h : Nat) := gapBalance_across_cut l h stop (fun m hm => (nearBounds m hm).2)
    (fun m hm => (farBounds m hm).1)
  have firstGaps := gapBalance_with_boundary_turns sharedSub addBounds sharedEnds sharedInner
  have secondGaps := gapBalance_with_boundary_turns tailSub farBounds tailEnds tailInner
  have empty (ms : List Mark) {l h : Nat} (order : h ≤ l) : gapBalance l h ms = 0 := by
    unfold gapBalance balanceWhere
    have noMarks : ms.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m _ => by
        have outside : ¬ (l < m.1 ∧ m.1 < h) := by omega
        simpa using outside
    rw [noMarks]
    rfl
  have preserved (p : Nat × Nat) (mem : p ∈ (xs ++ ys).zip (xs ++ ys).tail) :
      gapBalance p.1 p.2 added = gapBalance p.1 (min p.2 stop) near := by
    rw [zip_tail_join] at mem
    rcases List.mem_append.mp mem with first | later
    · rcases List.mem_append.mp first with old | spanning
      · have ⟨left,right⟩ := List.of_mem_zip old
        have right' := List.mem_of_mem_tail right
        rw [min_eq_left (firstSmall _ right').le]
        exact conserve (point _ left) (point _ right')
      · obtain ⟨left,right⟩ := List.mem_product.mp spanning
        have hx := List.mem_of_getLast? (by simpa using left)
        have hy := List.mem_of_head? (by simpa using right)
        rw [min_eq_right (secondLarge _ hy).le]
        have all : gapBalance p.1 p.2 added = gapBalance p.1 stop added := by
          unfold gapBalance balanceWhere
          congr 2
          exact List.filter_congr (fun m mm => by
            have lt := (addBounds m mm).2
            simp [lt, lt.trans (secondLarge _ hy)])
        rw [all]
        exact conserve (point _ hx) stopPoint
    · have left := secondLarge _ (List.of_mem_zip later).1
      rw [empty _ ((min_le_right _ _).trans left.le)]
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr (fun m mm => by simp [((addBounds m mm).2.trans left).not_gt])]
      rfl
  have zeros (p : Nat × Nat) (mem : p ∈ (xs ++ ys).zip (xs ++ ys).tail) :
      gapBalance p.1 p.2 (near ++ far) = 0 := by
    rw [clip, ← preserved p mem]
    rw [zip_tail_join] at mem
    rcases List.mem_append.mp mem with first | later
    · rcases List.mem_append.mp first with old | spanning
      · have ⟨left,right⟩ := List.of_mem_zip old
        have hiSmall := firstSmall _ (List.mem_of_mem_tail right)
        have loSmall := firstSmall _ left
        have g : p ∈ (xs ++ [stop]).zip (xs ++ [stop]).tail := by
          rw [zip_tail_join]
          exact List.mem_append_left _ (List.mem_append_left _ old)
        rw [firstGaps p g, max_eq_right loSmall.le, empty _ hiSmall.le]
        simp [hiSmall.ne]
      · obtain ⟨left,right⟩ := List.mem_product.mp spanning
        have head : ys.head? = some p.2 := by simpa using right
        have last : xs.getLast? = some p.1 := by simpa using left
        have g₁ : (p.1,stop) ∈ (xs ++ [stop]).zip (xs ++ [stop]).tail := by
          rw [zip_tail_join]
          simp [last]
        have g₂ : (stop,p.2) ∈ (stop :: ys).zip (stop :: ys).tail := by
          change _ ∈ ([stop] ++ ys).zip ([stop] ++ ys).tail
          rw [zip_tail_join]
          simp [head]
        have loSmall := firstSmall _ (List.mem_of_getLast? last)
        have hiLarge := secondLarge _ (List.mem_of_head? head)
        have all : gapBalance p.1 p.2 added = gapBalance p.1 stop added := by
          unfold gapBalance balanceWhere
          congr 2
          exact List.filter_congr (fun m mm => by
            have lt := (addBounds m mm).2
            simp [lt, lt.trans hiLarge])
        rw [all, max_eq_right loSmall.le]
        have begin := firstGaps (p.1,stop) g₁
        have finish := secondGaps (stop,p.2) g₂
        simp at begin finish
        rw [begin,finish]
        omega
    · have loLarge := secondLarge _ (List.of_mem_zip later).1
      have g : p ∈ (stop :: ys).zip (stop :: ys).tail := by
        change _ ∈ ([stop] ++ ys).zip ([stop] ++ ys).tail
        rw [zip_tail_join]
        exact List.mem_append_right _ later
      rw [max_eq_left loLarge.le, secondGaps p g]
      have noMarks : added.filter (fun m => p.1 < m.1 && m.1 < p.2) = [] :=
        List.filter_eq_nil_iff.mpr fun m mm => by simp [((addBounds m mm).2.trans loLarge).not_gt]
      simp [gapBalance,balanceWhere,noMarks,balance,loLarge.ne']
  refine ⟨shared ++ tail, ?_⟩
  rw [split]
  have points : lo :: (shared ++ tail).map Prod.fst ++ [hi] = xs ++ ys := by
    simp [xs,ys,List.append_assoc]
  refine ⟨by simp [sharedRead,tailRead], (sharedSub.trans addSub).append tailSub, ?_, ?_⟩
  · let ps := lo :: (shared ++ tail).map Prod.fst ++ [hi]
    change ∀ p ∈ ps.zip ps.tail, _
    rw [show ps = xs ++ ys from points]
    exact zeros
  refine ⟨added,addRead,List.sublist_append_of_sublist_left addSub,ordered,?_,?_,?_⟩
  · intro m mem left
    rcases List.mem_append.mp mem with shared | later
    · exact sharedSub.subset shared
    · exact ((farBounds m (tailSub.subset later)).1.not_ge left).elim
  · intro p mem
    rw [points] at mem
    rw [clip, min_assoc, min_self, empty _ (le_trans (min_le_right _ _) (le_max_right _ _)), Int.add_zero]
    exact preserved p mem
  · intro p mem
    have hi : p.2 ≤ stop := by
      rcases List.mem_cons.mp (List.mem_of_mem_tail (List.of_mem_zip mem).2) with start | later
      · exact start ▸ width.le
      · rcases List.mem_append.mp later with a | b
        · obtain ⟨m,mm,eq⟩ := List.mem_map.mp a
          exact eq ▸ (addBounds m mm).2.le
        · exact (List.mem_singleton.mp b).le
    rw [clip, min_eq_left hi, empty _ (hi.trans (le_max_right _ _)), Int.add_zero]
    exact addGaps p mem

theorem extends_floor_window {lo hi grid : Nat} {marks : List Mark} {rays : List Ray} {net : Int}
    (ordered : marks.Pairwise (fun m n => m.1 < n.1))
    (bounds : ∀ m ∈ marks, lo < m.1 ∧ m.1 < hi ∧ m.1 % 3 = grid % 3)
    (upperGrid : hi % 3 = grid % 3)
    (fit : Arrangable 0 net rays (marks.map Prod.snd)) (nonempty : rays ≠ []) :
    ∃ (stop : Nat) (selected : List Mark),
      lo < stop ∧ stop < hi ∧ stop % 3 ≠ grid % 3 ∧
      selected.Sublist marks ∧ selected.map Prod.snd = rays ∧
      (∀ m ∈ selected, lo < m.1 ∧ m.1 < stop) ∧
      gapBalance lo stop marks = balance rays ∧
      ∀ p ∈ (lo :: selected.map Prod.fst ++ [stop]).zip (selected.map Prod.fst ++ [stop]),
        gapBalance p.1 p.2 marks = 0 := by
  obtain ⟨before, ray, after, split, keepFit⟩ := fit.prefix_ending_at_match nonempty
  obtain ⟨kept, omitted, parts, labels, _⟩ := List.map_eq_append_iff.mp split
  have pieces := List.pairwise_append.mp (parts ▸ ordered)
  obtain ⟨selected, read, sub, ends, gaps⟩ := keepFit.positioned kept labels pieces.1
  have nonemptyKept : kept ≠ [] := by
    intro empty
    simp [empty] at labels
  let last := kept.getLast nonemptyKept
  have lastMem : last ∈ kept := List.getLast_mem nonemptyKept
  have keepBounds (m : Mark) (mm : m ∈ kept) := bounds m (parts.symm ▸ List.mem_append_left _ mm)
  obtain ⟨lastLo,lastHi,lastGrid⟩ := keepBounds last lastMem
  let stop := last.1 + 1
  have wide : lo < stop := by dsimp [stop]; omega
  have upper : stop < hi := by dsimp [stop]; omega
  have side : stop % 3 ≠ grid % 3 := by dsimp [stop]; omega
  have inside (m : Mark) (mm : m ∈ kept) : lo < m.1 ∧ m.1 < stop := by
    refine ⟨(keepBounds m mm).1, ?_⟩
    have shape := List.dropLast_append_getLast nonemptyKept
    rw [← shape] at mm
    rcases List.mem_append.mp mm with early | atLast
    · have sorted := pieces.1
      rw [← shape, List.pairwise_append] at sorted
      exact (sorted.2.2 m early last (by simp [last])).trans (Nat.lt_succ_self _)
    · obtain rfl : m = last := List.mem_singleton.mp atLast
      exact Nat.lt_succ_self _
  have outside (m : Mark) (mm : m ∈ omitted) : stop ≤ m.1 :=
    pieces.2.2 _ lastMem _ mm
  have total : gapBalance lo stop marks = balance rays := by
    have allKept : kept.filter (fun m => lo < m.1 && m.1 < stop) = kept :=
      List.filter_eq_self.mpr fun m hm => by simp [(inside m hm).1, (inside m hm).2]
    have noOmitted : omitted.filter (fun m => lo < m.1 && m.1 < stop) = [] :=
      List.filter_eq_nil_iff.mpr fun m hm => by simp [(outside m hm).not_gt]
    rw [gapBalance, balanceWhere, parts, List.filter_append, allKept, noOmitted, List.append_nil, labels]
    simpa using keepFit.total_balance
  refine ⟨stop, selected, wide, upper, side, parts.symm ▸ List.sublist_append_of_sublist_left sub,
    read, (fun m mm => inside m (sub.subset mm)), total, ?_⟩
  intro p used
  have hiLe : p.2 ≤ stop := by
    obtain ⟨_, right⟩ := List.of_mem_zip used
    rcases List.mem_append.mp right with selectedMark | endpoint
    · obtain ⟨m, mm, eq⟩ := List.mem_map.mp selectedMark
      rw [← eq]
      exact (inside m (sub.subset mm)).2.le
    · exact (List.mem_singleton.mp endpoint).le
  have omittedGap : omitted.filter (fun m => p.1 < m.1 && m.1 < p.2) = [] :=
    List.filter_eq_nil_iff.mpr fun m mm => by
      simp [((hiLe.trans (outside m mm)).not_gt : ¬ m.1 < p.2)]
  have same : gapBalance p.1 p.2 marks = gapBalance p.1 p.2 kept := by
    simp only [gapBalance, balanceWhere, parts, List.filter_append, omittedGap, List.append_nil]
  rw [same]
  exact gapBalance_with_endpoints inside ends gaps p (by simpa using used)

private theorem exists_check_nested_floor_descent_at_extreme_start
    (left pre underLast beyondLast ascent right extension : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast))
    {net : Int} (fitExtension : Arrangable 0 net extension pre.reverse)
    (continues : extension ≠ []) :
    ∃ head tail, check (head :: tail) = true ∧
      word (head :: tail) = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ++
        [Junction.east] ++ GluingCandidate.valleyLabels (right.reverse ++ extension) ∧
      ∀ s ∈ tail, if head.forward then head.start < s.left else s.right < head.start := by
  obtain ⟨floor, foot, entry, far, rising, descending, valid, reads, floorEq, floorPos,
    floorFoot, footEntry, entryFar, entryEq, farEq, descendingRead⟩ :=
    exists_positioned_three_turn_rays_of_nested_match_with_floor_window
      left pre underLast beyondLast ascent right fitLast fitAscent
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let suffix := underLast ++ beyondLast
  let base := floor + 3 * suffix.length
  let bottom := floorMarks floor (pre ++ suffix)
  let exposed := (floorMarks base pre).reverse
  let b : Run := ⟨far,floor,0,bottom⟩
  let d : Run := ⟨entry,foot,2,descending⟩
  let old : List Run := [⟨0,far,6,upper⟩,b,⟨floor,entry,4,rising⟩,d]
  have bottomEq : bottom = exposed.reverse ++ floorMarks floor suffix := by
    simp [bottom, exposed, base, floorMarks_append]
  have onFloor m (mm : m ∈ exposed) : m ∈ bottom := by
    rw [bottomEq]
    exact List.mem_append_left _ (List.mem_reverse.mpr mm)
  have upperWindow m (mm : m ∈ upper) : m.1 < floor := by
    have mark := (GluingCandidate.ascendingValleyMarks_data 1 left).2.2 m mm
    omega
  change entry = base + 2 at entryEq
  change far = base + 3 * pre.length + 3 at farEq
  have exposedBounds m (mm : m ∈ exposed) : entry < m.1 ∧ m.1 < far ∧ m.1 % 3 = floor % 3 := by
    obtain ⟨lo,hi,grid⟩ := (floorMarks_data base pre).2.2 m (List.mem_reverse.mp mm)
    have baseGrid : base % 3 = floor % 3 := by dsimp [base]; omega
    exact ⟨by omega, by omega, grid.trans baseGrid⟩
  have remainingBounds m (mm : m ∈ floorMarks floor suffix) : m.1 < entry := by
    have hi := ((floorMarks_data floor suffix).2.2 m mm).2.1
    change m.1 ≤ base at hi
    omega
  have noEntry : ∀ m ∈ bottom, m.1 ≠ entry := by
    intro m mm
    rw [bottomEq] at mm
    rcases List.mem_append.mp mm with outer | inner
    · exact (exposedBounds m (List.mem_reverse.mp outer)).1.ne'
    · exact (remainingBounds m inner).ne
  have checkOld : check old = true := by
    let initial : List Run := [⟨0,far,3,upper⟩,b,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩]
    have scale : CoordinateOrder initial id (fun h => 2*h) :=
      ⟨fun _ _ => Iff.rfl, fun _ _ => by omega⟩
    rw [← show initial.map (Run.reindex id (fun h => 2*h)) = old by
      simp [initial, old, b, d, Run.reindex]
      change upper.map (fun m : Mark => (m.1,m.2)) = upper ∧
        bottom.map (fun m : Mark => (m.1,m.2)) = bottom ∧
        rising.map (fun m : Mark => (m.1,m.2)) = rising ∧
        descending.map (fun m : Mark => (m.1,m.2)) = descending
      simp]
    exact scale.check_reindex.trans valid
  have dOrder : d.wellOrdered = true := List.all_eq_true.mp (ordered_of_check checkOld) d (by simp [old])
  have dBack : d.forward = false := decide_eq_false footEntry.not_gt
  have dLeft : d.left = foot := Nat.min_eq_right footEntry.le
  have dRight : d.right = entry := Nat.max_eq_left footEntry.le
  have dMarks m (mm : m ∈ descending) : foot < m.1 ∧ m.1 < entry := by
    simpa only [dLeft,dRight] using d.mark_inside dOrder mm
  have matchingOld m (mm : m ∈ descending) : m ∈ bottom := by
    apply match_of_check checkOld (show d ∈ old by simp [old]) (show b ∈ old by simp [old]) mm
      (by change 0 < 2; decide)
    obtain ⟨lo,hi⟩ := dMarks m mm
    have bottomWide := floorFoot.trans (footEntry.trans entryFar)
    simp [Run.covers, b, Run.left, Run.right, Nat.min_eq_right bottomWide.le, Nat.max_eq_left bottomWide.le,
      (floorFoot.trans lo).le, (hi.trans entryFar).le]
  have floorGaps (l h : Nat) (gap : (l,h) ∈ d.segments) : gapBalance l h bottom = 0 := by
    have conditions := (RunConditions.iff_checks_against_lower _).mp (RunConditions.of_check checkOld)
    have checkD : ChecksAgainst d [b] := conditions.2 d (by simp [old])
    have bottomWide := floorFoot.trans (footEntry.trans entryFar)
    have bLeft : b.left = floor := Nat.min_eq_right bottomWide.le
    have bRight : b.right = far := Nat.max_eq_left bottomWide.le
    have coverage : constrained [b] d l h = true := by
      apply (constrained_iff _ _ _ _).mpr
      intro x low high
      have lBound := (d.point_between_edges dOrder (Run.segment_endpoints_mem gap).1).1
      have hBound := (d.point_between_edges dOrder (Run.segment_endpoints_mem gap).2).2
      rw [dLeft] at lBound
      rw [dRight] at hBound
      exact ⟨b, by simp, by change 0 < 2; decide, bLeft ▸ floorFoot.le.trans (lBound.trans low),
        bRight ▸ (high.trans_le hBound).trans entryFar⟩
    have zero := checkD.balanced l h gap coverage
    rwa [visibleBalance_over_one_floor (by change 0 < 2; decide : b.height < d.height) dOrder gap] at zero
  have exposedFit : Arrangable 0 net extension (exposed.map Prod.snd) := by
    simpa only [exposed, List.map_reverse, (floorMarks_data base pre).1] using fitExtension
  have exposedSorted : exposed.Pairwise (fun m n => m.1 < n.1) :=
    List.pairwise_reverse.mpr (floorMarks_data base pre).2.1
  have farGrid : far % 3 = floor % 3 := by dsimp [base] at farEq; omega
  obtain ⟨stop, selected, entryStop, stopFar, stopGrid, selectedOnFloor, selectedRead, inside, _, extraGaps⟩ :=
    extends_floor_window exposedSorted exposedBounds farGrid exposedFit continues
  let added := descending.reverse ++ selected
  let e : Run := ⟨foot,stop,1,added⟩
  have selectedSorted := exposedSorted.sublist selectedOnFloor
  have oldSorted : descending.reverse.Pairwise (fun m n => m.1 < n.1) := by
    simpa only [Run.marksLeftToRight, dBack, Bool.false_eq_true, ite_false] using d.marks_increasing dOrder
  have ordered : e.wellOrdered = true := by
    apply ordered_forward_run (footEntry.trans entryStop)
    · refine List.pairwise_append.mpr ⟨oldSorted, selectedSorted, ?_⟩
      intro m mm n nm
      exact ((dMarks m (List.mem_reverse.mp mm)).2).trans (inside n nm).1
    · intro m mm
      rcases List.mem_append.mp mm with old | new
      · have there := dMarks m (List.mem_reverse.mp old)
        exact ⟨there.1, there.2.trans entryStop⟩
      · exact ⟨footEntry.trans (inside m new).1, (inside m new).2⟩
  let xs := foot :: descending.reverse.map Prod.fst
  let ys := selected.map Prod.fst ++ [stop]
  have low (a : Nat) (mem : a ∈ xs) : a ≤ entry := by
    rcases List.mem_cons.mp mem with rfl | mark
    · exact footEntry.le
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mark
      exact (dMarks m (List.mem_reverse.mp mm)).2.le
  have high (b : Nat) (mem : b ∈ ys) : entry ≤ b := by
    rcases List.mem_append.mp mem with mark | endpoint
    · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp mark
      exact (inside m mm).1.le
    · obtain rfl := List.mem_singleton.mp endpoint
      exact entryStop.le
  have oldPoints : d.pointsLeftToRight = xs ++ [entry] := by
    rw [Run.pointsLeftToRight_eq, Run.marksLeftToRight, dBack, dLeft, dRight]
    rfl
  have newPoints : e.pointsLeftToRight = xs ++ ys := by
    have rise : e.forward = true := decide_eq_true (footEntry.trans entryStop)
    rw [Run.pointsLeftToRight_eq, Run.marksLeftToRight, rise]
    simp [e, xs, ys, added, Run.left, Run.right, Nat.min_eq_left (footEntry.trans entryStop).le,
      Nat.max_eq_right (footEntry.trans entryStop).le, List.append_assoc]
  have continuationGaps (p : Nat × Nat) (mem : p ∈ (entry :: ys).zip (entry :: ys).tail) :
      gapBalance p.1 p.2 bottom = 0 := by
    have lower : entry ≤ p.1 := by
      rcases List.mem_cons.mp (List.of_mem_zip mem).1 with rfl | after
      · exact le_rfl
      · exact high _ after
    have omitted : (floorMarks floor suffix).filter (fun m => p.1 < m.1 && m.1 < p.2) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by simp [((remainingBounds m mm).le.trans lower).not_gt]
    have same : gapBalance p.1 p.2 bottom = gapBalance p.1 p.2 exposed.reverse := by
      simp only [gapBalance, balanceWhere, bottomEq, List.filter_append, omitted, List.append_nil]
    rw [same, gapBalance_reverse_marks]
    exact extraGaps p mem
  have joinedGaps : ∀ l h, (l,h) ∈ e.segments → gapBalance l h bottom = 0 := by
    intro l h mem
    change (l,h) ∈ e.pointsLeftToRight.zip e.pointsLeftToRight.tail at mem
    rw [newPoints] at mem
    apply balanced_joined_segments xs ys entry bottom low high noEntry ?_ continuationGaps (l,h) mem
    intro p used
    rw [← oldPoints] at used
    exact floorGaps p.1 p.2 used
  refine ⟨⟨0,far,6,upper⟩, [b,⟨floor,entry,4,rising⟩,d,e], ?_, ?_, ?_⟩
  · apply check_nested_floor_descent floorPos floorFoot footEntry entryFar (footEntry.trans entryStop)
      stopFar entryStop.ne.symm upperWindow checkOld ordered
    · intro m mm eq
      have markGrid := ((floorMarks_data floor (pre ++ suffix)).2.2 m mm).2.2
      exact stopGrid (eq ▸ markGrid)
    · intro m mm _
      exact List.mem_append_left _ (List.mem_reverse.mpr mm)
    · intro m mm
      rcases List.mem_append.mp mm with old | new
      · exact matchingOld m (List.mem_reverse.mp old)
      · exact onFloor m (selectedOnFloor.subset new)
    · intro l h sg
      have hEntry : h ≤ entry := by
        simpa only [dRight] using (d.point_between_edges dOrder (Run.segment_endpoints_mem sg).2).2
      rw [min_eq_left (hEntry.trans entryStop.le), floorGaps l h sg]
      unfold gapBalance balanceWhere
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      · intro m mm
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨lo, hi⟩
        rcases List.mem_append.mp mm with old | new
        · exact d.no_point_inside_segment dOrder sg
            (by simp [d, Run.points, List.mem_map_of_mem (List.mem_reverse.mp old)]) ⟨lo, hi⟩
        · exact (inside m new).1.not_gt (hi.trans_le hEntry)
    · exact joinedGaps
  · have labels : added.map Prod.snd = right.reverse ++ extension := by
      simp [added, descendingRead, selectedRead]
    change word (old ++ [e]) = _
    have sameWord : word (old ++ [e]) =
        word [⟨0,far,3,upper⟩,b,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩] ++
          [Junction.east] ++ GluingCandidate.valleyLabels (added.map Prod.snd) := by
      simp [old, b, d, e, word, GluingCandidate.valleyLabels, List.map_map, Function.comp_def, List.append_assoc]
    rw [sameWord, labels, reads]
  · intro s mem
    have floorFar := floorFoot.trans (footEntry.trans entryFar)
    have forward : 0 < far := floorPos.trans floorFar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      simp [Run.forward, forward, Run.left, b, d, e, floorPos,
        floorPos.trans floorFoot, floorPos.trans (floorFoot.trans footEntry),
        floorPos.trans (floorFoot.trans (footEntry.trans entryStop))]

/-- A terminal descent can copy the last run and then continue matching rays
on the exposed floor of a nested three-turn valley. -/
theorem exists_check_nested_floor_descent
    (left pre underLast beyondLast ascent right extension : List Ray)
    (fitLast : Arrangable 0 0 right underLast)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyondLast))
    {net : Int} (fitExtension : Arrangable 0 net extension pre.reverse)
    (continues : extension ≠ []) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ++
        [Junction.east] ++ GluingCandidate.valleyLabels (right.reverse ++ extension) := by
  obtain ⟨head, tail, checked, read, _⟩ := exists_check_nested_floor_descent_at_extreme_start
    left pre underLast beyondLast ascent right extension fitLast fitAscent fitExtension continues
  exact ⟨head :: tail, checked, read⟩

/-- A final descent can match a proper part of the preceding descent's
floor window. The signed turns left at the two sides of the cut cancel. -/
theorem exists_check_descent_within_floor_window
    (left pre covered rest beyond ascent copied remaining ending : List Ray)
    {cut : Int} (marked : ending ≠ []) (fit : Arrangable 0 0 ending covered)
    (copiedFit : Arrangable 0 cut copied ending) (restFit : Arrangable (-cut) 0 remaining rest)
    (fitAscent : Arrangable 0 0 ascent.reverse ((copied ++ remaining).reverse ++ beyond)) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ ((covered ++ rest).reverse ++ beyond)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++
        GluingCandidate.valleyLabels (copied ++ remaining).reverse ++ [Junction.east] ++
        GluingCandidate.valleyLabels ending := by
  let under := (covered ++ rest).reverse
  let floor := left.length + 2
  let base := floor + 3*beyond.length
  let foot := base + 1
  let stop := base + 3*covered.length + 1
  let entry := base + 3*under.length + 2
  let far := base + 3*under.length + 3*pre.length + 3
  let window := (floorMarks base under).reverse
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let bottom := floorMarks floor (pre ++ (under ++ beyond))
  let extra (b : Nat) (last : List Mark) := TerminalWindowMatch (b+1) (b+3*covered.length+1)
    (b+3*under.length+2) ending last (floorMarks b under).reverse
  obtain ⟨rising,descending,initialCheck,risingRead,descendingRead,kept⟩ :=
    exists_positioned_three_turn_rays_with_floor_match left pre under beyond ascent (copied ++ remaining).reverse
      fitAscent extra (fun b => by
        simpa only [extra,under,List.reverse_reverse,List.length_reverse] using
          terminal_window_match b covered rest copied remaining ending marked fit copiedFit restFit)
  obtain ⟨added,addedRead,addSub,ordered,copies,preserved,balanced⟩ := kept
  let a : Run := ⟨0,far,6,upper⟩
  let b : Run := ⟨far,floor,0,bottom⟩
  let c : Run := ⟨floor,entry,4,rising⟩
  let d : Run := ⟨entry,foot,2,descending⟩
  let e : Run := ⟨foot,stop,1,added⟩
  let old := [a,b,c,d]
  let initial : List Run := [⟨0,far,3,upper⟩,b,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩]
  have checkOld : check old = true := by
    have scale : CoordinateOrder initial id (fun h => 2*h) :=
      ⟨fun _ _ => Iff.rfl, fun _ _ => by omega⟩
    rw [← show initial.map (Run.reindex id (fun h => 2*h)) = old by
      simp [initial, old, a, b, c, d, Run.reindex]
      change upper.map (fun m : Mark => (m.1,m.2)) = upper ∧
        bottom.map (fun m : Mark => (m.1,m.2)) = bottom ∧
        rising.map (fun m : Mark => (m.1,m.2)) = rising ∧
        descending.map (fun m : Mark => (m.1,m.2)) = descending
      simp]
    exact scale.check_reindex.trans initialCheck
  have floorPos : 0 < floor := by dsimp [floor]; omega
  have floorFoot : floor < foot := by dsimp [foot,base]; omega
  have footEntry : foot < entry := by dsimp [foot,entry]; omega
  have entryFar : entry < far := by dsimp [entry,far]; omega
  have footStop : foot < stop := by
    have atLeast : foot ≤ stop := by dsimp [foot,stop]; omega
    exact lt_of_le_of_ne atLeast (e.start_ne_finish ordered)
  have stopEntry : stop < entry := by
    simp only [stop,entry,under,List.length_reverse,List.length_append]
    omega
  let exposed := floorMarks (base + 3*under.length) pre
  let outside := floorMarks floor beyond
  have bottomParts : bottom = exposed ++ window.reverse ++ outside := by
    have offset : floor + 3*(under ++ beyond).length = base + 3*under.length := by
      simp only [base,List.length_append]
      omega
    change floorMarks floor (pre ++ (under ++ beyond)) = _
    rw [floorMarks_append, offset, floorMarks_append]
    simp [exposed,window,outside,base,List.append_assoc]
  have exposedBeyond (m : Mark) (mem : m ∈ exposed) : entry < m.1 := by
    have bound := ((floorMarks_data _ _).2.2 m mem).1
    dsimp [entry]
    omega
  have outsideBefore (m : Mark) (mem : m ∈ outside) : m.1 < foot := by
    have bound := ((floorMarks_data _ _).2.2 m mem).2.1
    dsimp [foot,base]
    omega
  have sameGap {l h : Nat} (low : foot ≤ l) (high : h ≤ entry) :
      gapBalance l h bottom = gapBalance l h window := by
    have noRight : exposed.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr (fun m mem => by simp [(high.trans_lt (exposedBeyond m mem)).not_gt])
    have noLeft : outside.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr (fun m mem => by simp [((outsideBefore m mem).trans_le low).not_gt])
    simp only [bottomParts,gapBalance,balanceWhere,List.filter_append,noRight,noLeft,List.nil_append,List.append_nil]
    exact gapBalance_reverse_marks l h window
  have upperBefore (m : Mark) (mem : m ∈ upper) : m.1 < floor := by
    have bound := (GluingCandidate.ascendingValleyMarks_data 1 left).2.2 m mem
    dsimp [floor]
    omega
  have fresh (m : Mark) (mem : m ∈ bottom) : m.1 ≠ stop := by
    have grid := ((floorMarks_data floor (pre ++ (under ++ beyond))).2.2 m mem).2.2
    intro same
    rw [same] at grid
    simp [stop,base,Nat.add_mod] at grid
    omega
  have dOrder := List.all_eq_true.mp (ordered_of_check checkOld) d (by simp [old])
  have dPoints : d.pointsLeftToRight = foot :: descending.reverse.map Prod.fst ++ [entry] := by
    rw [Run.pointsLeftToRight_eq]
    simp [d,Run.left,Run.right,Run.forward,Run.marksLeftToRight,footEntry.not_gt,
      min_eq_right footEntry.le,max_eq_left footEntry.le]
  have ePoints : e.pointsLeftToRight = foot :: added.map Prod.fst ++ [stop] := by
    simp [e,Run.pointsLeftToRight,Run.forward,Run.points,footStop]
  have accepted := check_nested_floor_descent floorPos floorFoot footEntry entryFar footStop
    (stopEntry.trans entryFar) stopEntry.ne upperBefore checkOld ordered fresh
    (fun m mem lt => copies m (List.mem_reverse.mpr mem) lt)
    (fun m mem => by
      rw [bottomParts]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (addSub.subset mem))))
    (fun l h seg => by
      have orderedBounds := (d.point_between_edges dOrder (d.segment_endpoints_mem seg).1).1
      have low : foot ≤ l := by simpa [d,Run.left,min_eq_right footEntry.le] using orderedBounds
      rw [sameGap low ((min_le_right _ _).trans stopEntry.le)]
      change (l,h) ∈ d.pointsLeftToRight.zip d.pointsLeftToRight.tail at seg
      rw [dPoints] at seg
      exact preserved (l,h) seg)
    (fun l h seg => by
      have leftBound := (e.point_between_edges ordered (e.segment_endpoints_mem seg).1).1
      have rightBound := (e.point_between_edges ordered (e.segment_endpoints_mem seg).2).2
      have low : foot ≤ l := by simpa [e,Run.left,min_eq_left footStop.le] using leftBound
      have high : h ≤ stop := by simpa [e,Run.right,max_eq_right footStop.le] using rightBound
      rw [sameGap low (high.trans stopEntry.le)]
      change (l,h) ∈ e.pointsLeftToRight.zip e.pointsLeftToRight.tail at seg
      rw [ePoints] at seg
      exact balanced (l,h) seg)
  refine ⟨[a,b,c,d,e],accepted,?_⟩
  have reads (marks : List Mark) :
      marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
        GluingCandidate.valleyLabels (marks.map Prod.snd) := by
    simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
  simp [word,a,b,c,d,e,reads,(GluingCandidate.ascendingValleyMarks_data 1 left).1,(floorMarks_data floor _).1,
    upper,bottom,under,risingRead,descendingRead,addedRead,List.append_assoc]

private theorem split_after_last_match {left right : Int} {top bottom : List Ray}
    (fit : Arrangable left right top bottom) (marked : top ≠ []) :
    ∃ before after, bottom = before ++ after ∧ Arrangable left 0 top before ∧ balance after = right := by
  induction fit with
  | done => exact (marked rfl).elim
  | @matchRay l r ray top gap tail lead rest ih =>
    cases top with
    | nil =>
      exact ⟨gap ++ [ray], tail, by simp, .matchRay lead (.done rfl), by
        simpa [balance] using rest.total_balance⟩
    | cons a more =>
      obtain ⟨before,after,split,inside,post⟩ := ih (by simp)
      exact ⟨gap ++ ray :: before,after,by simp [split,List.append_assoc],.matchRay lead inside,post⟩

private theorem balanced_floor_block_split {under block right ending : List Ray} {net : Int}
    (fitLast : Arrangable 0 0 right under) (neutral : balance block = 0)
    (fitEnd : Arrangable 0 net ending block.reverse) (marked : ending ≠ []) :
    ∃ covered rest, (covered ++ rest).reverse = under ++ block ∧
      Arrangable 0 0 ending covered ∧ Arrangable (-balance ending) 0 right.reverse rest := by
  obtain ⟨covered,leftover,split,fit,tailTurn⟩ := split_after_last_match fitEnd marked
  have total := fitEnd.total_balance
  rw [balance_reverse,neutral] at total
  have leftoverFit : Arrangable (-balance ending) 0 [] leftover := .done (by omega)
  refine ⟨covered,leftover ++ under.reverse,?_,fit,?_⟩
  · rw [← List.append_assoc, ← split, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  · simpa using leftoverFit.append (cut := 0) (by simpa using fitLast.reverse)

/-- A second descent can stop within a balanced block of floor rays
before reaching any ray of the first descent. -/
theorem exists_check_descent_into_balanced_floor_block
    (left pre under block beyond ascent right ending : List Ray)
    (fitLast : Arrangable 0 0 right under)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyond))
    (neutral : balance block = 0) {net : Int}
    (fitEnd : Arrangable 0 net ending block.reverse) (marked : ending ≠ []) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ under ++ block ++ beyond) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ++
        [Junction.east] ++ GluingCandidate.valleyLabels ending := by
  obtain ⟨covered,rest,floorRead,fit,remaining⟩ := balanced_floor_block_split fitLast neutral fitEnd marked
  have copies : Arrangable 0 (balance ending) [] ending := .done (by simp)
  obtain ⟨runs,accepted,read⟩ := exists_check_descent_within_floor_window left pre
    covered rest beyond ascent [] right.reverse ending marked fit
    copies remaining (by simpa using fitAscent)
  exact ⟨runs,accepted,by simpa only [List.nil_append,List.reverse_reverse,floorRead,List.append_assoc] using read⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayMatching

/-- A nested valley followed by a descent that copies its last run and
continues matching against the exposed floor. -/
def NestedFloorDescent (w : List Junction) : Prop :=
  ∃ left pre underLast beyondLast ascent right extension : List Ray,
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels (right.reverse ++ extension) ∧
    Arrangable 0 0 right underLast ∧
    Arrangable 0 0 ascent.reverse (right ++ beyondLast) ∧
    extension ≠ [] ∧ ∃ net, Arrangable 0 net extension pre.reverse

theorem NestedFloorDescent.accepted {w : List Junction} (family : NestedFloorDescent w) :
    solveWordCached w = true := by
  obtain ⟨left, pre, underLast, beyondLast, ascent, right, extension, rfl, fitLast, fitAscent,
    continues, net, fitExtension⟩ := family
  obtain ⟨runs, check, read⟩ := RayDiagram.exists_check_nested_floor_descent
    left pre underLast beyondLast ascent right extension fitLast fitAscent fitExtension continues
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, read, check⟩

/-- Reversing the nested descent gives a checked drawing whose final run can
extend beyond the rest of the diagram. -/
theorem NestedFloorDescent.reverse_extreme_finish {w : List Junction} (family : NestedFloorDescent w) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = reverseWord w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨left, pre, underLast, beyondLast, ascent, right, extension, rfl, fitLast, fitAscent,
    continues, net, fitExtension⟩ := family
  obtain ⟨head, tail, checked, read, extreme⟩ := RayDiagram.exists_check_nested_floor_descent_at_extreme_start
    left pre underLast beyondLast ascent right extension fitLast fitAscent fitExtension continues
  obtain ⟨past, last, valid, reversed, finish⟩ := RayDiagram.exists_check_reverseWord_of_extreme_start
    (RayDiagram.RunConnections.of_check checked) (RayDiagram.RunConditions.of_check checked) extreme
  exact ⟨past, last, valid, reversed.trans (congrArg reverseWord read), finish⟩

/-- A prefix with a clear finish can be joined to the exposed start of the
nested descent. -/
theorem NestedFloorDescent.accepted_after_clear_finish {front suffix : List Junction}
    (family : NestedFloorDescent suffix) (clear : RayDiagram.HasClearFinish front) :
    solveWordCached (front ++ suffix) = true := by
  obtain ⟨pre, last, checked, read, extreme⟩ := family.reverse_extreme_finish
  exact HasClearFinishSplice.accepted
    ⟨front, reverseWord suffix, by rw [reverseWord_reverseWord], clear,
      ⟨pre, last, checked, read, RayDiagram.ClearFinish.of_strict_extreme extreme⟩⟩

theorem NestedFloorDescent.accepted_either_direction {w : List Junction}
    (family : NestedFloorDescent w ∨ NestedFloorDescent (reverseWord w)) : solveWordCached w = true := by
  rcases family with direct | reverse
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact reverse.accepted

/-- The final descent matches inside a balanced floor block beyond the
last matched ray of the preceding descent. -/
def DescentIntoBalancedFloorBlock (w : List Junction) : Prop :=
  ∃ left pre under block beyond ascent right ending : List Ray,
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ under ++ block ++ beyond) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels ending ∧
    Arrangable 0 0 right under ∧ Arrangable 0 0 ascent.reverse (right ++ beyond) ∧
    balance block = 0 ∧ ending ≠ [] ∧ ∃ net, Arrangable 0 net ending block.reverse

theorem DescentIntoBalancedFloorBlock.accepted {w : List Junction}
    (shape : DescentIntoBalancedFloorBlock w) : solveWordCached w = true := by
  obtain ⟨left, pre, under, block, beyond, ascent, right, ending, rfl,
    fitLast, fitAscent, neutral, marked, net, fitEnd⟩ := shape
  obtain ⟨runs, valid, read⟩ := RayDiagram.exists_check_descent_into_balanced_floor_block
    left pre under block beyond ascent right ending fitLast fitAscent neutral fitEnd marked
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, read, valid⟩

/-- The matches extracted from a floor projection give an accepted
E-W-E-E word when the ascent is unmarked and the final descent is one ray. -/
theorem solveWordCached_of_unmarked_ascent_floor_matches
    (left pre floor right : List Ray) (label : Ray)
    (fit : ∃ under block beyond, floor = under ++ block ++ beyond ∧
      Arrangable 0 0 right under ∧ balance block = 0 ∧
      Arrangable 0 (-label.turn) [label] block.reverse ∧ balance (right ++ beyond) = 0) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ floor) ++
      [Junction.west,Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels [label]) = true := by
  obtain ⟨under,block,beyond,rfl,lastFit,balanced,terminalFit,ascentBalance⟩ := fit
  exact DescentIntoBalancedFloorBlock.accepted
    ⟨left,pre,under,block,beyond,[],right,[label],by simp [valleyLabels,List.append_assoc],
      lastFit,.done (by simpa using ascentBalance),balanced,by simp,-label.turn,terminalFit⟩

theorem DescentIntoBalancedFloorBlock.accepted_either_direction {w : List Junction}
    (shape : DescentIntoBalancedFloorBlock w ∨ DescentIntoBalancedFloorBlock (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

/-- The final descent stops inside the preceding descent's floor window.
The preceding descent matches through it, with opposite turns at the cut. -/
def DescentWithinFloorWindow (w : List Junction) : Prop :=
  ∃ left pre covered rest beyond ascent copied remaining ending : List Ray,
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ ((covered ++ rest).reverse ++ beyond)) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels (copied ++ remaining).reverse ++
      [Junction.east] ++ valleyLabels ending ∧
    ending ≠ [] ∧ Arrangable 0 0 ending covered ∧
    Arrangable 0 0 ascent.reverse ((copied ++ remaining).reverse ++ beyond) ∧
    ∃ cut, Arrangable 0 cut copied ending ∧ Arrangable (-cut) 0 remaining rest

theorem DescentIntoBalancedFloorBlock.within_floor_window {w : List Junction}
    (shape : DescentIntoBalancedFloorBlock w) : DescentWithinFloorWindow w := by
  obtain ⟨left,pre,under,block,beyond,ascent,right,ending,read,
    fitLast,fitAscent,neutral,marked,net,fitEnd⟩ := shape
  obtain ⟨covered,rest,floorRead,fit,remaining⟩ :=
    RayDiagram.balanced_floor_block_split fitLast neutral fitEnd marked
  exact ⟨left,pre,covered,rest,beyond,ascent,[],right.reverse,ending,
    by simpa only [List.nil_append,List.reverse_reverse,floorRead,List.append_assoc] using read,
    marked,fit,by simpa using fitAscent,balance ending,.done (by simp),remaining⟩

theorem DescentWithinFloorWindow.accepted {w : List Junction}
    (shape : DescentWithinFloorWindow w) : solveWordCached w = true := by
  obtain ⟨left,pre,covered,rest,beyond,ascent,copied,remaining,ending,rfl,
    marked,fit,fitAscent,cut,copiedFit,restFit⟩ := shape
  obtain ⟨runs,valid,read⟩ := RayDiagram.exists_check_descent_within_floor_window
    left pre covered rest beyond ascent copied remaining ending marked fit copiedFit restFit fitAscent
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,read,valid⟩

theorem DescentWithinFloorWindow.accepted_either_direction {w : List Junction}
    (shape : DescentWithinFloorWindow w ∨ DescentWithinFloorWindow (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

/-- The terminal ray can copy the last ray of the preceding descent. Its
floor window ends immediately after that matched ray. -/
theorem solveWordCached_of_balanced_suffix_and_same_terminal_ray
    (left pre suffix before : List Ray) (last : Ray)
    (balanced : balance suffix = 0) {net : Int}
    (fit : Arrangable 0 net (before ++ [last]) suffix) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ suffix) ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels [last]) = true := by
  obtain ⟨head,finalMatch,beyond,suffixRead,matched⟩ := fit.prefix_ending_at_match (by simp)
  have total := matched.total_balance
  rw [suffixRead,balance_append] at balanced
  have fitAscent : Arrangable 0 0 ([] : List Ray).reverse ((before ++ [last]) ++ beyond) := .done (by
    rw [balance_append]
    omega)
  have reversed : Arrangable 0 0 (last :: before.reverse) (head ++ [finalMatch]).reverse := by
    simpa using matched.reverse
  generalize floorEq : (head ++ [finalMatch]).reverse = reverseFloor at reversed
  cases reversed with
  | @matchRay _ _ _ _ skipped rest lead remaining =>
    have readBlock : (skipped ++ last :: rest).reverse = head ++ [finalMatch] := by
      rw [← floorEq,List.reverse_reverse]
    apply DescentWithinFloorWindow.accepted
    refine ⟨left,pre,skipped ++ [last],rest,beyond,[],[last],before.reverse,[last],?_,by simp,
      .matchRay lead (.done rfl),?_,0,.matchRay (gap := []) rfl (.done rfl),?_⟩
    · simp only [valleyLabels,List.map_nil,List.map_append,List.singleton_append,
        List.reverse_cons,List.reverse_reverse,readBlock,suffixRead,List.append_assoc]
    · simpa only [List.singleton_append,List.reverse_cons,List.reverse_reverse] using fitAscent
    · simpa only [Int.neg_zero] using remaining

private theorem turns_in_valley_labels (rays : List Ray) :
    (valleyLabels rays).countP (fun j => decide (j = .east ∨ j = .west)) = 0 := by
  induction rays with
  | nil => rfl
  | cons r tail ih => cases r <;> simp [valleyLabels] at ih ⊢ <;> exact ih

open JunctionInterval in
/-- The last host contains every tunnel of the terminal descent. -/
def TerminalDescentInLastHost {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (endOfDescent : Nat) : Prop :=
  ∃ roof : Fin (w.length+1), roof.val = endOfDescent ∧
    ∀ g : Fin (w.length+1), endOfDescent < g.val →
      InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank roof)

open JunctionInterval in
private theorem solveWordCached_of_unmatched_opening_and_terminal_layout
    (first : Bool) (left floor before : List Ray) (last : Ray) (ending : List Ray)
    (markedEnding : ending ≠ [])
    (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
    ∀ layout : TunnelWallOrder first w.get,
      ((¬ ∃ v, Arrangable 0 v [last] ending) ∨
        TerminalDescentInLastHost layout (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
          [Junction.west,Junction.east] ++ valleyLabels (before ++ [last])).length) → solveWordCached w = true := by
  intro w layout constrained
  obtain ⟨pos⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.east] ++ valleyLabels ending)
    left floor [] (before ++ [last]) (by simp [w,valleyLabels,List.append_assoc])
  have ⟨suffix⟩ := (pos.unmarked_floor_suffix layout (by simp)).resolve_left opening
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  let descentPrefix := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
    valleyLabels (before ++ [last])
  have descentEnd : pos.d.start+(before ++ [last]).length = descentPrefix.length := by
    have starts := pos.dBeg
    have west := pos.bEnd
    have beginFloor := pos.bStart
    simp only [descentPrefix,valleyLabels,List.length_append,List.length_map,
      List.length_cons,List.length_nil]
    omega
  obtain ⟨finalEast,finalAt,finalKind⟩ := turn_at_append (w := w) (pre := descentPrefix)
    (turn := .east) (post := valleyLabels ending) (by simp [w,descentPrefix,List.append_assoc])
  obtain ⟨terminal,terminalAt,terminalReads⟩ := ray_interval_of_append (w := w)
    (pre := descentPrefix ++ [Junction.east]) (rays := ending) (post := []) (by simp [w,descentPrefix,List.append_assoc])
  have terminalStart : terminal.start = finalEast.val+1 := by simp [terminalAt,finalAt]
  have outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val := descentEnd.trans finalAt.symm
  have terminalInside (p : Fin (ending.length+1)) : InsideTunnel
      (wallInterval layout.wallRank (terminal.gap p)) (wallInterval layout.wallRank finalEast.castSucc) := by
    rcases constrained with unmatched | ⟨roof,roofAt,inside⟩
    · have hostGap : pos.d.gap (Fin.last (before ++ [last]).length) = finalEast.castSucc := Fin.ext outerEnd
      have held := terminal_descent_stays_in_last_host_of_no_initial_match before ending unmatched
        pos.d terminal layout pos.readD terminalReads finalKind outerEnd terminalStart p
      rwa [ContainsGap,hostGap] at held
    · have roofGap : roof = finalEast.castSucc := Fin.ext (roofAt.trans finalAt.symm)
      rw [← roofGap]
      apply inside
      change descentPrefix.length < terminal.start+p.val
      omega
  obtain ⟨under,block,beyond,floorSplit,lastFit,balanced,terminalFit,ascentBalance⟩ :=
    terminal_floor_matches_of_unmarked_ascent_of_confined_terminal pos.d suffix.floor terminal layout
      pos.readD suffix.reads terminalReads suffix.balanced pos.uKind pos.vKind finalKind
      suffix.entryAt suffix.finish adjacent pos.dBeg outerEnd terminalStart markedEnding terminalInside
      suffix.inside suffix.outside suffix.begins
  exact DescentIntoBalancedFloorBlock.accepted
    ⟨left,suffix.prefixRays,under,block,beyond,[],before ++ [last],ending,
      by
        dsimp only [w]
        conv_lhs => rw [← suffix.split,floorSplit]
        simp [valleyLabels,List.append_assoc],
      lastFit,.done (by simpa using ascentBalance),balanced,markedEnding,-balance ending,terminalFit⟩

open JunctionInterval in
/-- An unmatched opening provides a floor match for a nonempty terminal
run with no initial match for the preceding ray. -/
theorem solveWordCached_complete_of_unmatched_opening_and_no_initial_terminal_match
    (first : Bool) (left floor before : List Ray) (last : Ray) (ending : List Ray)
    (markedEnding : ending ≠ []) (unmatched : ¬ ∃ v, Arrangable 0 v [last] ending)
    (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  exact solveWordCached_of_unmatched_opening_and_terminal_layout
    first left floor before last ending markedEnding opening layout (Or.inl unmatched)

open JunctionInterval in
theorem solveWordCached_complete_of_unmatched_opening_and_absent_terminal_label
    (first : Bool) (left floor before : List Ray) (last : Ray) (ending : List Ray)
    (markedEnding : ending ≠ []) (absent : last ∉ ending)
    (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true :=
  solveWordCached_complete_of_unmatched_opening_and_no_initial_terminal_match first left floor before last ending
    markedEnding (no_initial_ray_match_of_absent absent) opening

open JunctionInterval in
/-- With an unmarked ascent and one terminal ray, a static fold with no
opening match supplies the floor match for either terminal ray label. -/
theorem solveWordCached_complete_of_unmatched_opening_and_single_terminal_ray
    (first : Bool) (left floor before : List Ray) (last label : Ray)
    (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels [label]
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  by_cases same : last = label
  · subst label
    obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
    obtain ⟨pos⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.east] ++ valleyLabels [last])
      left floor [] (before ++ [last]) (by simp [w,valleyLabels,List.append_assoc])
    have ⟨suffix⟩ := (pos.unmarked_floor_suffix layout (by simp)).resolve_left opening
    have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
    obtain ⟨⟨net,fit⟩,_,_⟩ := suffix.match_descent pos.readD pos.uKind pos.vKind adjacent pos.dBeg
    simpa only [w,suffix.split,List.append_assoc] using
      solveWordCached_of_balanced_suffix_and_same_terminal_ray left suffix.prefixRays suffix.rays before last
        suffix.balanced fit
  · exact solveWordCached_complete_of_unmatched_opening_and_absent_terminal_label
      first left floor before last [label] (by simp) (by simpa using same) opening folded

/-- A rejected static fold with this terminal shape must match its opening
arm to the floor. -/
def SingleTerminalRayOpeningMatches (w : List Junction) : Prop :=
  ∀ left floor before : List Ray, ∀ last label : Ray,
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels [label] →
    ∃ v, Arrangable 0 v left.reverse floor

theorem SingleTerminalRayOpeningMatches.of_flatFoldable_of_rejected (first : Bool) {w : List Junction}
    (folded : FlatFoldable (Assignment.fromJunctions first w.get))
    (rejected : solveWordCached w ≠ true) : SingleTerminalRayOpeningMatches w := by
  intro left floor before last label shape
  by_contra opening
  subst w
  exact rejected (solveWordCached_complete_of_unmatched_opening_and_single_terminal_ray
    first left floor before last label opening folded)

/-- Stop an initial part of a match at its last matched ray. -/
private theorem split_arrangable_at_matched_prefix {left right : Int} {copied remaining bottom : List Ray}
    (fit : Arrangable left right (copied ++ remaining) bottom) (marked : copied ≠ []) :
    ∃ covered rest, bottom = covered ++ rest ∧
      Arrangable left 0 copied covered ∧ Arrangable 0 right remaining rest := by
  induction copied generalizing left bottom with
  | nil => exact (marked rfl).elim
  | cons ray tail ih =>
    cases fit with
    | matchRay lead next =>
      rename_i gap other
      by_cases nonempty : tail = []
      · subst tail
        exact ⟨gap ++ [ray],other,by simp [List.append_assoc],
          .matchRay lead (.done (by simp [balance])),next⟩
      · obtain ⟨covered,rest,read,pre,suf⟩ := ih next nonempty
        exact ⟨gap ++ ray :: covered,rest,by simp [read,List.append_assoc],.matchRay lead pre,suf⟩

/-- Each ray can match its copy with empty intervening gaps. -/
private theorem arrangable_identical (rays : List Ray) : Arrangable 0 0 rays rays := by
  induction rays with
  | nil => exact .done (by simp [balance])
  | cons ray tail ih => exact .matchRay (gap := []) rfl ih

open JunctionInterval in
private theorem solveWordCached_complete_of_unmatched_opening_and_terminal_reverse_prefix
    (first : Bool) (left floor right ending : List Ray)
    (rightMarked : right ≠ []) (endMarked : ending ≠ [])
    (copy : ending <+: right.reverse) (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels right ++ [Junction.east] ++ valleyLabels ending
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  obtain ⟨pos⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.east] ++ valleyLabels ending)
    left floor [] right (by simp [w,valleyLabels,List.append_assoc])
  have ⟨suffix⟩ := (pos.unmarked_floor_suffix layout rightMarked).resolve_left opening
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨⟨net,fit⟩,_,_⟩ := suffix.match_descent pos.readD pos.uKind pos.vKind adjacent pos.dBeg
  obtain ⟨head,last,beyond,split,matched⟩ := fit.prefix_ending_at_match rightMarked
  have total := matched.total_balance
  have suffixBalance := suffix.balanced
  rw [split,balance_append] at suffixBalance
  have fitAscent : Arrangable 0 0 ([] : List Ray).reverse (right ++ beyond) := .done (by
    rw [balance_append]
    omega)
  obtain ⟨remaining,readEnd⟩ := copy
  have reverseFit : Arrangable 0 0 (ending ++ remaining) (head ++ [last]).reverse := by
    have rev := matched.reverse
    simpa only [← readEnd] using rev
  obtain ⟨covered,rest,readFloor,fitEnding,fitRest⟩ := split_arrangable_at_matched_prefix reverseFit endMarked
  have original : (ending ++ remaining).reverse = right := by rw [readEnd,List.reverse_reverse]
  have under : (covered ++ rest).reverse = head ++ [last] := by rw [← readFloor,List.reverse_reverse]
  apply DescentWithinFloorWindow.accepted
  refine ⟨left,suffix.prefixRays,covered,rest,beyond,[],ending,remaining,ending,?_,endMarked,
    fitEnding,?_,0,arrangable_identical ending,by simpa only [Int.neg_zero] using fitRest⟩
  · simp only [w,original,under,List.append_assoc,valleyLabels,List.map_nil,List.nil_append,
      List.cons_append,← split,suffix.split]
  · simpa only [original] using fitAscent

private theorem solveWordCached_of_arranged_unmarked_ascent_terminal
    (first : Bool) (left floor before : List Ray) (last : Ray) (ending : List Ray)
    (marked : left ≠ []) {v : Int} (fit : Arrangable 0 v left.reverse floor) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) = true := by
  let suffix := [Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
  have noWest (rays : List Ray) : Junction.west ∉ valleyLabels rays := by
    intro mem
    obtain ⟨ray,_,eq⟩ := List.mem_map.mp mem
    cases ray <;> cases eq
  have noValley : ¬ List.Sublist [Junction.east,Junction.west] suffix := by
    intro sub
    have mem := sub.subset (by simp : Junction.west ∈ [Junction.east,Junction.west])
    simp [suffix,List.mem_append,noWest] at mem
  simpa only [suffix,List.append_assoc,List.cons_append,List.nil_append] using
    (accepted_and_folded_of_arranged_valley_continuation first marked fit suffix noValley).1

/-- An E-W-E-E valley with an unmarked ascent is complete when its
terminal descent is a single ray, cannot match the preceding ray after a
balanced prefix, or copies a prefix of the preceding descent in reverse. -/
theorem solveWordCached_complete_of_unmarked_ascent_and_terminal_descent
    (first : Bool) (left floor before : List Ray) (last : Ray) (ending : List Ray)
    (marked : left ≠ []) (markedEnding : ending ≠ [])
    (shape : ending.length = 1 ∨ (¬ ∃ v, Arrangable 0 v [last] ending) ∨ ending <+: (before ++ [last]).reverse) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  by_cases opening : ∃ v, Arrangable 0 v left.reverse floor
  · obtain ⟨v,fit⟩ := opening
    exact solveWordCached_of_arranged_unmarked_ascent_terminal first left floor before last ending marked fit
  · rcases shape with single | unmatched | copied
    · obtain ⟨label,rfl⟩ := List.length_eq_one_iff.mp single
      exact solveWordCached_complete_of_unmatched_opening_and_single_terminal_ray
        first left floor before last label opening folded
    · exact solveWordCached_complete_of_unmatched_opening_and_no_initial_terminal_match
        first left floor before last ending markedEnding unmatched opening folded
    · exact solveWordCached_complete_of_unmatched_opening_and_terminal_reverse_prefix
        first left floor (before ++ [last]) ending (by simp) markedEnding copied opening folded

/-- An E-W-E-E valley with a marked opening, an unmarked ascent, and a
single terminal ray is complete for either label and either first-descent parity. -/
theorem solveWordCached_complete_of_unmarked_ascent_and_single_terminal_ray
    (first : Bool) (left floor before : List Ray) (last label : Ray) (marked : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels [label]
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true :=
  solveWordCached_complete_of_unmarked_ascent_and_terminal_descent first left floor before last [label]
    marked (by simp) (Or.inl rfl)

def UnmarkedAscentSingleTerminalRayValley (w : List Junction) : Prop :=
  ∃ (left floor before : List Ray) (last label : Ray), left ≠ [] ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels [label]

theorem UnmarkedAscentSingleTerminalRayValley.complete_either_direction {w : List Junction}
    (shape : UnmarkedAscentSingleTerminalRayValley w ∨
      UnmarkedAscentSingleTerminalRayValley (reverseWord w)) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  rcases shape with ⟨left,floor,before,last,label,marked,rfl⟩ | backward
  · exact solveWordCached_complete_of_unmarked_ascent_and_single_terminal_ray
      first left floor before last label marked folded
  · rw [← solveWordCached_reverseWord w]
    have foldedBack := (flatFoldable_iff_reverseWord first w).mp folded
    obtain ⟨left,floor,before,last,label,marked,eq⟩ := backward
    rw [eq] at foldedBack ⊢
    exact solveWordCached_complete_of_unmarked_ascent_and_single_terminal_ray
      first left floor before last label marked foldedBack

def UnmarkedAscentTerminalDescentValley (w : List Junction) : Prop :=
  ∃ (left floor before : List Ray) (last : Ray) (ending : List Ray),
    left ≠ [] ∧ ending ≠ [] ∧
    (ending.length = 1 ∨ (¬ ∃ v, Arrangable 0 v [last] ending) ∨ ending <+: (before ++ [last]).reverse) ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending

theorem UnmarkedAscentTerminalDescentValley.complete_either_direction {w : List Junction}
    (shape : UnmarkedAscentTerminalDescentValley w ∨
      UnmarkedAscentTerminalDescentValley (reverseWord w)) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  rcases shape with ⟨left,floor,before,last,ending,marked,markedEnding,terminal,rfl⟩ | backward
  · exact solveWordCached_complete_of_unmarked_ascent_and_terminal_descent
      first left floor before last ending marked markedEnding terminal folded
  · rw [← solveWordCached_reverseWord w]
    have foldedBack := (flatFoldable_iff_reverseWord first w).mp folded
    obtain ⟨left,floor,before,last,ending,marked,markedEnding,terminal,eq⟩ := backward
    rw [eq] at foldedBack ⊢
    exact solveWordCached_complete_of_unmarked_ascent_and_terminal_descent
      first left floor before last ending marked markedEnding terminal foldedBack

/-- An unmarked ascent with a terminal descent confined to the preceding
descent's last host in some static fold. -/
def UnmarkedAscentConfinedTerminalDescent (w : List Junction) : Prop :=
  ∃ (left floor before : List Ray) (last : Ray) (ending : List Ray),
    left ≠ [] ∧ ending ≠ [] ∧
    let pre := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last])
    w = pre ++ [Junction.east] ++ valleyLabels ending ∧
    ∃ (first : Bool) (layout : TunnelWallOrder first w.get), TerminalDescentInLastHost layout pre.length

theorem UnmarkedAscentConfinedTerminalDescent.accepted {w : List Junction}
    (shape : UnmarkedAscentConfinedTerminalDescent w) : solveWordCached w = true := by
  obtain ⟨left,floor,before,last,ending,marked,markedEnding,rfl,first,layout,inside⟩ := shape
  by_cases opening : ∃ v, Arrangable 0 v left.reverse floor
  · obtain ⟨v,fit⟩ := opening
    exact solveWordCached_of_arranged_unmarked_ascent_terminal first left floor before last ending marked fit
  · exact solveWordCached_of_unmatched_opening_and_terminal_layout
      first left floor before last ending markedEnding opening layout (Or.inr inside)

theorem UnmarkedAscentConfinedTerminalDescent.accepted_either_direction {w : List Junction}
    (shape : UnmarkedAscentConfinedTerminalDescent w ∨
      UnmarkedAscentConfinedTerminalDescent (reverseWord w)) : solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

end MapFolding.GluingCandidate
