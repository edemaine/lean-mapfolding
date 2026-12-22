import MapFolding.CorrectnessReduction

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

private theorem check_nested_floor_descent {floor foot entry stop far : Nat}
    (floorPos : 0 < floor) (firstWindow : floor < foot) (insideEntry : foot < entry)
    (outsideEntry : entry < stop) (beforeTurn : stop < far)
    {upper bottom rising descending added : List Mark}
    (letUpper : ∀ m ∈ upper, m.1 < floor)
    (valid : check [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,
      ⟨entry,foot,2,descending⟩] = true)
    (ordered : (Run.mk foot stop 1 added).wellOrdered = true)
    (fresh : ∀ m ∈ bottom, m.1 ≠ stop)
    (copies : ∀ m ∈ descending, m ∈ added)
    (before : ∀ m ∈ added, m.1 < entry → m ∈ descending)
    (matched : ∀ m ∈ added, m ∈ bottom)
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
  have floorFar := floorEntry.trans (outsideEntry.trans beforeTurn)
  have posFar := floorPos.trans floorFar
  have footStop := insideEntry.trans outsideEntry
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
        · exact copies m (reachC m mm hits)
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
            have mD := d.mark_inside dOrder (before m mm (hi.trans_le high))
            have hit : d.covers m.1 = true := by simp [Run.covers,mD.1.le,mD.2.le]
            simp [visible, b,c,d,e,hit]
        change see [b,d,e] b + (see [b,d,e] d + (see [b,d,e] e + 0)) = 0
        rw [sameB,sameD,noneE]
        simpa only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, see] using oldC.balanced l h sg stillCovered
    · change ChecksAgainst d [b,e]
      refine ⟨dOrder, ?_, ?_⟩
      · intro m mm s sm _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at sm
        rcases sm with rfl | rfl
        · exact matchD m mm
        · exact copies m mm
      · intro l h sg _
        have dSpan : foot ≤ l ∧ h ≤ entry := by
          exact ⟨dLeft ▸ (d.point_between_edges dOrder (Run.segment_endpoints_mem sg).1).1,
            dRight ▸ (d.point_between_edges dOrder (Run.segment_endpoints_mem sg).2).2⟩
        let see (s : Run) := balanceWhere
          (fun m => l < m.1 && m.1 < h && visible [b,e] s d m.1) s.marks
        have noneB : see b = 0 := by
          unfold see balanceWhere
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          · intro m _
            by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [lo,hi]
            have hit : e.covers m.1 = true := by
              simp [Run.covers, eLeft, eRight, dSpan.1.trans lo.le, hi.le.trans (dSpan.2.trans outsideEntry.le)]
            simp [visible,b,d,e,hit]
        have noneE : see e = 0 := by
          unfold see balanceWhere
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          · intro m mm
            by_cases lo : l < m.1 <;> by_cases hi : m.1 < h <;> simp [lo,hi]
            have mark := before m mm (hi.trans_le dSpan.2)
            exact (d.no_point_inside_segment dOrder sg
              (by simp [d, Run.points, List.mem_map_of_mem mark]) ⟨lo,hi⟩).elim
        change see b + (see e + 0) = 0
        simp [noneB, noneE]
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
    · exact ((letUpper m mm).trans (floorEntry.trans outsideEntry)).ne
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
          eLeft,eRight, firstWindow.not_ge, (outsideEntry.trans beforeTurn).not_ge,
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

private theorem gapBalance_reverse_marks (l h : Nat) (marks : List Mark) :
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

private theorem balanced_joined_segments (xs ys : List Nat) (middle : Nat) (marks : List Mark)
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

private theorem ordered_forward_run {start finish height : Nat} {marks : List Mark}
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

private theorem extends_floor_window {lo hi grid : Nat} {marks : List Mark} {rays : List Ray} {net : Int}
    (ordered : marks.Pairwise (fun m n => m.1 < n.1))
    (bounds : ∀ m ∈ marks, lo < m.1 ∧ m.1 < hi ∧ m.1 % 3 = grid % 3)
    (upperGrid : hi % 3 = grid % 3)
    (fit : Arrangable 0 net rays (marks.map Prod.snd)) (nonempty : rays ≠ []) :
    ∃ (stop : Nat) (selected : List Mark),
      lo < stop ∧ stop < hi ∧ stop % 3 ≠ grid % 3 ∧
      selected.Sublist marks ∧ selected.map Prod.snd = rays ∧
      (∀ m ∈ selected, lo < m.1 ∧ m.1 < stop) ∧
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
  refine ⟨stop, selected, wide, upper, side, parts.symm ▸ List.sublist_append_of_sublist_left sub,
    read, fun m mm => inside m (sub.subset mm), ?_⟩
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
      word (head :: tail) = GluingCandidate.valleyLabels left ++ [.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [.west] ++
        GluingCandidate.valleyLabels ascent ++ [.east] ++ GluingCandidate.valleyLabels right ++
        [.east] ++ GluingCandidate.valleyLabels (right.reverse ++ extension) ∧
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
  obtain ⟨stop, selected, entryStop, stopFar, stopGrid, selectedOnFloor, selectedRead, inside, extraGaps⟩ :=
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
  · apply check_nested_floor_descent floorPos floorFoot footEntry entryStop stopFar upperWindow checkOld ordered
    · intro m mm eq
      have markGrid := ((floorMarks_data floor (pre ++ suffix)).2.2 m mm).2.2
      exact stopGrid (eq ▸ markGrid)
    · intro m mm
      exact List.mem_append_left _ (List.mem_reverse.mpr mm)
    · intro m mm lo
      rcases List.mem_append.mp mm with old | new
      · exact List.mem_reverse.mp old
      · exact ((inside m new).1.not_gt lo).elim
    · intro m mm
      rcases List.mem_append.mp mm with old | new
      · exact matchingOld m (List.mem_reverse.mp old)
      · exact onFloor m (selectedOnFloor.subset new)
    · exact joinedGaps
  · have labels : added.map Prod.snd = right.reverse ++ extension := by
      simp [added, descendingRead, selectedRead]
    change word (old ++ [e]) = _
    have sameWord : word (old ++ [e]) =
        word [⟨0,far,3,upper⟩,b,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩] ++
          [.east] ++ GluingCandidate.valleyLabels (added.map Prod.snd) := by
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
      word runs = GluingCandidate.valleyLabels left ++ [.east] ++
        GluingCandidate.valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [.west] ++
        GluingCandidate.valleyLabels ascent ++ [.east] ++ GluingCandidate.valleyLabels right ++
        [.east] ++ GluingCandidate.valleyLabels (right.reverse ++ extension) := by
  obtain ⟨head, tail, checked, read, _⟩ := exists_check_nested_floor_descent_at_extreme_start
    left pre underLast beyondLast ascent right extension fitLast fitAscent fitExtension continues
  exact ⟨head :: tail, checked, read⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open RayMatching

/-- A nested valley followed by a descent that copies its last run and
continues matching against the exposed floor. -/
def NestedFloorDescent (w : List Junction) : Prop :=
  ∃ left pre underLast beyondLast ascent right extension : List Ray,
    w = valleyLabels left ++ [.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++ [.west] ++
      valleyLabels ascent ++ [.east] ++ valleyLabels right ++ [.east] ++ valleyLabels (right.reverse ++ extension) ∧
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

end MapFolding.GluingCandidate
