import MapFolding.CorrectnessReduction
import MapFolding.RayPairInsertion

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

private theorem check_nested_floor_descent {floor foot entry stop far : Nat}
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

/-- A second descent can stop within a balanced block of floor rays
before reaching any ray of the first descent. -/
theorem exists_check_descent_into_balanced_floor_block
    (left pre under block beyond ascent right ending : List Ray)
    (fitLast : Arrangable 0 0 right under)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyond))
    (neutral : balance block = 0) {net : Int}
    (fitEnd : Arrangable 0 net ending block.reverse) (marked : ending ≠ []) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [.east] ++
        GluingCandidate.valleyLabels (pre ++ under ++ block ++ beyond) ++ [.west] ++
        GluingCandidate.valleyLabels ascent ++ [.east] ++ GluingCandidate.valleyLabels right ++
        [.east] ++ GluingCandidate.valleyLabels ending := by
  obtain ⟨floor, foot, entry, far, rising, descending, valid, _, _, floorPos, floorFoot,
    footEntry, entryFar, footAt, risingRead, descendingRead⟩ :=
    exists_positioned_three_turn_rays_at_floor_cut left pre under beyond ascent right fitLast fitAscent
  let scale := 3 * (block.length + 1)
  let place (x : Nat) := scale * x
  let shift (m : Mark) : Mark := (place m.1, m.2)
  let base := place foot
  let limit := place (foot + 1)
  let blockMarks := (floorMarks base block).reverse
  let front := (floorMarks (floor + 3 * beyond.length) (pre ++ under)).map shift
  let back := (floorMarks floor beyond).map shift
  let upper := (GluingCandidate.ascendingValleyMarks 1 left).map shift
  let up := rising.map shift
  let down := descending.map shift
  let a : Run := ⟨0,place far,6,upper⟩
  let b : Run := ⟨place far,place floor,0,front ++ back⟩
  let c : Run := ⟨place floor,place entry,4,up⟩
  let d : Run := ⟨place entry,base,2,down⟩
  let old := [a,b,c,d]
  have scalePos : 0 < scale := by dsimp [scale]; omega
  have increasing : StrictMono place := fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt scalePos
  have scaleStep : limit = base + scale := Nat.mul_succ _ _
  have limitEntry : limit ≤ place entry := increasing.monotone (Nat.succ_le_of_lt footEntry)
  have frontBounds (m : Mark) (mm : m ∈ front) : limit ≤ m.1 := by
    obtain ⟨m, mem, rfl⟩ := List.mem_map.mp mm
    have bound := ((floorMarks_data _ _).2.2 m mem).1
    exact increasing.monotone (by omega)
  have backBounds (m : Mark) (mm : m ∈ back) : m.1 < base := by
    obtain ⟨m, mem, rfl⟩ := List.mem_map.mp mm
    have bound := ((floorMarks_data _ _).2.2 m mem).2.1
    exact increasing (by omega)
  let original : List Run := [⟨0,far,3,GluingCandidate.ascendingValleyMarks 1 left⟩,
    ⟨far,floor,0,floorMarks floor (pre ++ (under ++ beyond))⟩,
    ⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩]
  have scaled : original.map (Run.reindex place (fun h => 2*h)) = old := by
    have floorParts : floorMarks floor (pre ++ (under ++ beyond)) =
        floorMarks (floor + 3 * beyond.length) (pre ++ under) ++ floorMarks floor beyond := by
      rw [← List.append_assoc, floorMarks_append]
    simp [original, old, a, b, c, d, upper, front, back, up, down, base, Run.reindex,
      place, shift, floorParts]
    exact ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have order : CoordinateOrder original place (fun h => 2*h) :=
    ⟨fun _ _ => increasing.lt_iff_lt, fun _ _ => by omega⟩
  have validOld : check old = true := scaled ▸ order.check_reindex.trans valid
  have oldPoints (r : Run) (mem : r ∈ old) (p : Nat) (used : p ∈ r.points) :
      ∃ j, p = place j := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (scaled ▸ mem)
    have points (s : Run) : (s.reindex place (fun h => 2*h)).points = s.points.map place := by
      simp [Run.points, Run.reindex, List.map_map, Function.comp_def]
      intros
      rfl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ((points s) ▸ used)
    exact ⟨j, rfl⟩
  have oldGap (r : Run) (mem : r ∈ old) (p : Nat) (used : p ∈ r.points) :
      p ≤ base ∨ limit ≤ p := by
    obtain ⟨j, rfl⟩ := oldPoints r mem p used
    by_cases before : j ≤ foot
    · exact Or.inl (increasing.monotone before)
    · exact Or.inr (increasing.monotone (by omega))
  have blockRead : blockMarks.map Prod.snd = block.reverse := by
    simp [blockMarks, List.map_reverse, (floorMarks_data base block).1]
  have blockOrder : blockMarks.Pairwise (fun m n => m.1 < n.1) :=
    List.pairwise_reverse.mpr (floorMarks_data base block).2.1
  have blockBounds (m : Mark) (mem : m ∈ blockMarks) : base < m.1 ∧ m.1 < limit ∧ m.1 % 3 = base % 3 := by
    obtain ⟨lo, hi, grid⟩ := (floorMarks_data base block).2.2 m (List.mem_reverse.mp mem)
    exact ⟨by omega, by dsimp [scale] at scaleStep; omega, grid⟩
  have baseGrid : base % 3 = 0 := by simp [base, place, scale, Nat.mul_assoc]
  have limitGrid : limit % 3 = base % 3 := by simp [limit, place, scale, baseGrid, Nat.mul_assoc]
  obtain ⟨stop, selected, baseStop, stopLimit, stopGrid, subset, readSelected, inside, mass, gaps⟩ :=
    extends_floor_window blockOrder blockBounds limitGrid (blockRead.symm ▸ fitEnd) marked
  let bottom := front ++ blockMarks.reverse ++ back
  let newFloor : Run := {b with marks := bottom}
  have orderedFloor : newFloor.wellOrdered = true := by
    have orderedB := List.all_eq_true.mp (ordered_of_check validOld) b (by simp [old])
    have bBack : b.forward = false := decide_eq_false (increasing (floorFoot.trans (footEntry.trans entryFar))).not_gt
    let heads := b.start :: front.map Prod.fst
    let tails := back.map Prod.fst ++ [b.finish]
    have increasingB : b.points.reverse.Pairwise (· < ·) := by
      simpa only [Run.pointsLeftToRight, bBack, Bool.false_eq_true, ite_false] using
        b.pointsLeftToRight_increasing orderedB
    have oldOrder : (heads ++ tails).Pairwise (fun p q => q < p) := by
      simpa [heads, tails, Run.points, b, List.append_assoc] using List.pairwise_reverse.mp increasingB
    obtain ⟨sortedHead, sortedTail, across⟩ := List.pairwise_append.mp oldOrder
    have rightSide (p : Nat) (mem : p ∈ heads) : limit ≤ p := by
      rcases List.mem_cons.mp mem with eq | mm
      · exact eq.symm ▸ limitEntry.trans (increasing.monotone entryFar.le)
      · obtain ⟨m, used, rfl⟩ := List.mem_map.mp mm
        exact frontBounds m used
    have leftSide (p : Nat) (mem : p ∈ tails) : p < base := by
      rcases List.mem_append.mp mem with mm | eq
      · obtain ⟨m, used, rfl⟩ := List.mem_map.mp mm
        exact backBounds m used
      · exact (List.mem_singleton.mp eq) ▸ increasing floorFoot
    apply GluingCandidate.wellOrdered_of_pairwise_points
    change (b.start :: (bottom.map Prod.fst ++ [b.finish])).Pairwise
      (fun p q => if b.forward then p < q else q < p)
    simp only [bBack, Bool.false_eq_true, ↓reduceIte, bottom, List.map_append, List.append_assoc]
    change (heads ++ (blockMarks.reverse.map Prod.fst ++ tails)).Pairwise (fun p q => q < p)
    refine List.pairwise_append.mpr ⟨sortedHead, List.pairwise_append.mpr ⟨?_, sortedTail, ?_⟩, ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_reverse.mpr blockOrder)
    · intro p pm q qm
      obtain ⟨m, mm, rfl⟩ := List.mem_map.mp pm
      exact (leftSide q qm).trans (blockBounds m (List.mem_reverse.mp mm)).1
    · intro p pm q qm
      rcases List.mem_append.mp qm with inBlock | inTail
      · obtain ⟨m, mm, rfl⟩ := List.mem_map.mp inBlock
        exact (blockBounds m (List.mem_reverse.mp mm)).2.1.trans_le (rightSide p pm)
      · exact across p pm q inTail
  have neutralMarks : balance (blockMarks.reverse.map Prod.snd) = 0 := by
    simpa only [List.map_reverse, blockRead, List.reverse_reverse] using neutral
  have validAdded : check [a,newFloor,c,d] = true := by
    apply check_insert_balanced_marks (before := [a]) (after := [c,d]) (r := b)
      validOld front back rfl blockMarks.reverse neutralMarks orderedFloor (left := base+1) (right := limit-1)
    · intro m mm
      obtain ⟨lo, hi, _⟩ := blockBounds m (List.mem_reverse.mp mm)
      omega
    · intro r rm p pm
      exact (oldGap r rm p pm).imp (by omega) (by omega)
    · intro r rm low
      change r ∈ [a,b,c,d] at rm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rm
      rcases rm with rfl | rfl | rfl | rfl <;> simp [a, b, c, d] at low
  have stopFresh (m : Mark) (mm : m ∈ bottom) : m.1 ≠ stop := by
    have grid : m.1 % 3 = base % 3 := by
      rcases List.mem_append.mp mm with before | after
      · rcases List.mem_append.mp before with inFront | inBlock
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp inFront
          simp [shift, place, scale, baseGrid, Nat.mul_assoc]
        · exact (blockBounds m (List.mem_reverse.mp inBlock)).2.2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp after
        simp [shift, place, scale, baseGrid, Nat.mul_assoc]
    exact fun eq => stopGrid (eq ▸ grid)
  have bottomAt (l h : Nat) (lo : base ≤ l) (hi : h ≤ limit) :
      gapBalance l h bottom = gapBalance l h blockMarks := by
    have noneFront : front.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by simp [(hi.trans (frontBounds m mm)).not_gt]
    have noneBack : back.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by simp [((backBounds m mm).le.trans lo).not_gt]
    simp only [bottom, gapBalance, balanceWhere, List.filter_append, noneFront, noneBack, List.nil_append,
      List.append_nil, List.filter_reverse, List.map_reverse, balance_reverse]
  let e : Run := ⟨base,stop,1,selected⟩
  have ordered : e.wellOrdered = true := ordered_forward_run baseStop (blockOrder.sublist subset) inside
  have balanced (l h : Nat) (seg : (l,h) ∈ e.segments) : gapBalance l h bottom = 0 := by
    have endpoints := Run.segment_endpoints_mem seg
    have lo := (e.point_between_edges ordered endpoints.1).1
    have hi := (e.point_between_edges ordered endpoints.2).2
    have eLeft : e.left = base := Nat.min_eq_left baseStop.le
    have eRight : e.right = stop := Nat.max_eq_right baseStop.le
    rw [eLeft] at lo
    rw [eRight] at hi
    rw [bottomAt l h lo (hi.trans stopLimit.le)]
    apply gaps (l,h)
    have pointList : e.pointsLeftToRight = base :: selected.map Prod.fst ++ [stop] := by
      rw [Run.pointsLeftToRight_eq, eLeft, eRight]
      simp [e, Run.marksLeftToRight, Run.forward, baseStop]
    change (l,h) ∈ e.pointsLeftToRight.zip e.pointsLeftToRight.tail at seg
    simpa [pointList] using seg
  have dOrder := List.all_eq_true.mp (ordered_of_check validOld) d (by simp [old])
  have dLeft : d.left = base := Nat.min_eq_right (increasing footEntry).le
  have dPoint (x : Nat) (mem : x ∈ d.points) : base ≤ x ∧ (x ≤ base ∨ limit ≤ x) :=
    ⟨dLeft ▸ (d.point_between_edges dOrder mem).1, oldGap d (by simp [old]) x mem⟩
  have preserve (l h : Nat) (seg : (l,h) ∈ d.segments) :
      gapBalance l h selected = gapBalance l (min h stop) bottom := by
    have ends := Run.segment_endpoints_mem seg
    obtain ⟨lo, lCases⟩ := dPoint l ends.1
    have width := d.segment_lt dOrder seg
    have hi : limit ≤ h := (dPoint h ends.2).2.resolve_left (lo.trans_lt width).not_ge
    rw [min_eq_right (stopLimit.le.trans hi)]
    rcases lCases with atBase | afterBlock
    · obtain rfl : l = base := lo.antisymm' atBase
      rw [bottomAt base stop le_rfl stopLimit.le, mass]
      have all : selected.filter (fun m => base < m.1 && m.1 < h) = selected :=
        List.filter_eq_self.mpr fun m mm => by simp [(inside m mm).1, (inside m mm).2.trans_le (stopLimit.le.trans hi)]
      simp [gapBalance, balanceWhere, all, readSelected]
    · have noneSelected : selected.filter (fun m => l < m.1 && m.1 < h) = [] :=
        List.filter_eq_nil_iff.mpr fun m mm => by simp [((inside m mm).2.le.trans (stopLimit.le.trans afterBlock)).not_gt]
      have noneBottom : bottom.filter (fun m => l < m.1 && m.1 < stop) = [] :=
        List.filter_eq_nil_iff.mpr fun m _ => by
          by_cases lt : l < m.1
          · simp [lt, ((stopLimit.le.trans afterBlock).trans lt.le).not_gt]
          · simp [lt]
      simp [gapBalance, balanceWhere, noneSelected, noneBottom, balance]
  refine ⟨[a,newFloor,c,d,e], ?_, ?_⟩
  · have upBounds (m : Mark) (mm : m ∈ upper) : m.1 < place floor := by
      obtain ⟨m, used, rfl⟩ := List.mem_map.mp mm
      have h := (GluingCandidate.ascendingValleyMarks_data 1 left).2.2 m used
      exact increasing (by omega)
    apply check_nested_floor_descent (increasing floorPos) (increasing floorFoot) (increasing footEntry)
      (increasing entryFar) baseStop (stopLimit.trans_le (limitEntry.trans (increasing.monotone entryFar.le)))
      (stopLimit.trans_le limitEntry).ne upBounds validAdded ordered stopFresh ?_ ?_ preserve balanced
    · intro m mm covered
      have pos := (d.mark_inside dOrder mm).1
      have point : m.1 ∈ d.points := by simp [d, Run.points, List.mem_map_of_mem mm]
      rcases oldGap d (by simp [old]) m.1 point with before | after
      · exact ((dLeft ▸ pos).not_ge before).elim
      · exact (stopLimit.not_ge (after.trans covered)).elim
    · intro m mm
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (subset.subset mm)))
  · have mapShift (marks : List Mark) : (marks.map shift).map Prod.snd = marks.map Prod.snd := by
      rw [List.map_map]
      rfl
    have readFront : front.map Prod.snd = pre ++ under := by simp [front, mapShift, (floorMarks_data _ _).1]
    have readBack : back.map Prod.snd = beyond := by simp [back, mapShift, (floorMarks_data _ _).1]
    have labels (marks : List Mark) :
        marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
          GluingCandidate.valleyLabels (marks.map Prod.snd) := by
      simp [GluingCandidate.valleyLabels, List.map_map, Function.comp_def]
    simp [word, a, newFloor, b, c, d, e, labels, upper, mapShift, (GluingCandidate.ascendingValleyMarks_data 1 left).1,
      up, down, risingRead, descendingRead, bottom, readFront, readBack, blockRead, readSelected, List.append_assoc]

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

/-- The final descent matches inside a balanced floor block beyond the
last matched ray of the preceding descent. -/
def DescentIntoBalancedFloorBlock (w : List Junction) : Prop :=
  ∃ left pre under block beyond ascent right ending : List Ray,
    w = valleyLabels left ++ [.east] ++ valleyLabels (pre ++ under ++ block ++ beyond) ++
      [.west] ++ valleyLabels ascent ++ [.east] ++ valleyLabels right ++ [.east] ++ valleyLabels ending ∧
    Arrangable 0 0 right under ∧ Arrangable 0 0 ascent.reverse (right ++ beyond) ∧
    balance block = 0 ∧ ending ≠ [] ∧ ∃ net, Arrangable 0 net ending block.reverse

theorem DescentIntoBalancedFloorBlock.accepted {w : List Junction}
    (shape : DescentIntoBalancedFloorBlock w) : solveWordCached w = true := by
  obtain ⟨left, pre, under, block, beyond, ascent, right, ending, rfl,
    fitLast, fitAscent, neutral, marked, net, fitEnd⟩ := shape
  obtain ⟨runs, valid, read⟩ := RayDiagram.exists_check_descent_into_balanced_floor_block
    left pre under block beyond ascent right ending fitLast fitAscent neutral fitEnd marked
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, read, valid⟩

theorem DescentIntoBalancedFloorBlock.accepted_either_direction {w : List Junction}
    (shape : DescentIntoBalancedFloorBlock w ∨ DescentIntoBalancedFloorBlock (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

end MapFolding.GluingCandidate
