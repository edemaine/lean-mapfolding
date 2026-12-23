import MapFolding.JoinedFloorWindow

/-! Place a departing terminal descent across both floor windows. -/

namespace MapFolding.RayDiagram

open RayMatching

set_option maxRecDepth 256 in
/-- A matched terminal prefix can leave the descent's floor window and
continue along the exterior floor. Only the two matches at the common
boundary need to have zero initial or final balances. -/
theorem exists_check_departing_terminal_window
    (left pre window beyond ascent right followed extension : List Ray)
    (marked : followed ≠ []) (continues : extension ≠ [])
    (fitWindow : Arrangable 0 0 followed window)
    (fitCopied : Arrangable 0 0 right.reverse followed)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyond))
    {net : Int} (fitExtension : Arrangable 0 net extension pre.reverse) :
    ∃ runs, check runs = true ∧
      word runs = GluingCandidate.valleyLabels left ++ [Junction.east] ++
        GluingCandidate.valleyLabels (pre ++ (window.reverse ++ beyond)) ++ [Junction.west] ++
        GluingCandidate.valleyLabels ascent ++ [Junction.east] ++ GluingCandidate.valleyLabels right ++
        [Junction.east] ++ GluingCandidate.valleyLabels (followed ++ extension) := by
  let under := window.reverse
  let floor := left.length + 2
  let base := floor + 3*beyond.length
  let foot := base + 1
  let cut := base + 3*under.length + 1
  let entry := base + 3*under.length + 2
  let far := base + 3*under.length + 3*pre.length + 3
  let near := (floorMarks base under).reverse
  let exposed := (floorMarks (base + 3*under.length) pre).reverse
  let outside := floorMarks floor beyond
  let upper := GluingCandidate.ascendingValleyMarks 1 left
  let bottom := floorMarks floor (pre ++ (under ++ beyond))
  let retain (b : Nat) (last : List Mark) :=
    last.Sublist (floorMarks b under).reverse ∧
      TerminalWindowMatch (b+1) (b+3*under.length+1) (b+3*under.length+2) followed last
        (floorMarks b under).reverse
  obtain ⟨rising,descending,initial,risingRead,descendingRead,kept⟩ :=
    exists_positioned_three_turn_rays_with_floor_match left pre under beyond ascent right fitAscent retain
      (fun b => by
        obtain ⟨marks,reads,sub,gaps,cert⟩ :=
          terminal_window_match b window [] right.reverse [] followed marked fitWindow fitCopied
            (.done rfl)
        refine ⟨marks,?_,?_,?_,?_,?_⟩
        · simpa only [List.append_nil] using reads
        · simpa only [under,List.append_nil] using sub
        · simpa only [under,List.length_reverse,List.append_nil] using gaps
        · simpa only [under,List.append_nil] using sub
        · simpa only [under,List.length_reverse,List.append_nil] using cert)
  obtain ⟨lastSub,inner,innerRead,innerSub,innerOrder,copied,preserved,innerGaps⟩ := kept
  let old : List Run := [⟨0,far,6,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,4,rising⟩,⟨entry,foot,2,descending⟩]
  have checkedOld : check old = true := by
    let small : List Run := [⟨0,far,3,upper⟩,⟨far,floor,0,bottom⟩,⟨floor,entry,2,rising⟩,⟨entry,foot,1,descending⟩]
    have scaling : CoordinateOrder small id (fun h => 2*h) := ⟨fun _ _ => Iff.rfl, fun _ _ => by omega⟩
    rw [← show small.map (Run.reindex id (fun h => 2*h)) = old by
      simp [small, old, Run.reindex]
      change upper.map (fun m : Mark => (m.1,m.2)) = upper ∧
        bottom.map (fun m : Mark => (m.1,m.2)) = bottom ∧
        rising.map (fun m : Mark => (m.1,m.2)) = rising ∧
        descending.map (fun m : Mark => (m.1,m.2)) = descending
      simp]
    exact scaling.check_reindex.trans initial
  have floorPos : 0 < floor := by dsimp [floor]; omega
  have floorFoot : floor < foot := by dsimp [foot,base]; omega
  have cutEntry : cut < entry := Nat.lt_succ_self _
  have footCut : foot ≤ cut := by dsimp [foot,cut]; omega
  have footEntry := footCut.trans_lt cutEntry
  have lowerParts : bottom = exposed.reverse ++ near.reverse ++ outside := by
    have offset : floor + 3*(under ++ beyond).length = base + 3*under.length := by
      simp only [base,List.length_append]; omega
    change floorMarks floor (pre ++ (under ++ beyond)) = _
    rw [floorMarks_append,offset,floorMarks_append]
    simp [exposed,near,outside,base,List.append_assoc]
  have nearBounds m (mm : m ∈ near) : foot < m.1 ∧ m.1 < cut := by
    obtain ⟨lo,hi,_⟩ := (floorMarks_data base under).2.2 m (List.mem_reverse.mp mm)
    dsimp [foot,cut]
    omega
  have exposedBounds m (mm : m ∈ exposed) : entry < m.1 ∧ m.1 < far ∧ m.1%3 = floor%3 := by
    obtain ⟨lo,hi,grid⟩ := (floorMarks_data (base+3*under.length) pre).2.2 m (List.mem_reverse.mp mm)
    refine ⟨?_,?_,grid.trans ?_⟩
    · dsimp [entry]; omega
    · dsimp [far]; omega
    · dsimp [base]; omega
  have farGrid : far%3 = floor%3 := by dsimp [far,base]; omega
  have exposedFit : Arrangable 0 net extension (exposed.map Prod.snd) := by
    simpa only [exposed,List.map_reverse,(floorMarks_data _ _).1] using fitExtension
  obtain ⟨stop,extra,entryStop,stopFar,stopGrid,extraSub,extraRead,extraBounds,_,extraGaps⟩ :=
    extends_floor_window (List.pairwise_reverse.mpr (floorMarks_data _ _).2.1) exposedBounds
      farGrid exposedFit continues
  have floorGrid m (mm : m ∈ bottom) : m.1%3 = floor%3 := (floorMarks_data _ _).2.2 m mm |>.2.2
  have entryClear m (mm : m ∈ bottom) : m.1 ≠ entry := by
    intro eq
    have g := floorGrid m mm
    rw [eq] at g
    dsimp [entry,base] at g
    omega
  have stopClear m (mm : m ∈ bottom) : m.1 ≠ stop :=
    fun eq => stopGrid (eq ▸ floorGrid m mm)
  have outsideBound m (mm : m ∈ outside) : m.1 < foot := by
    have high := (floorMarks_data floor beyond).2.2 m mm |>.2.1
    exact high.trans_lt (Nat.lt_succ_self _)
  have nearGap {l h : Nat} (lo : foot ≤ l) (hi : h ≤ entry) :
      gapBalance l h bottom = gapBalance l h near := by
    have noLeft : outside.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by simp [((outsideBound m mm).trans_le lo).not_gt]
    have noRight : exposed.reverse.filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by
        simp [(hi.trans_lt (exposedBounds m (List.mem_reverse.mp mm)).1).not_gt]
    rw [lowerParts]
    simp only [gapBalance,balanceWhere,List.filter_append,noLeft,noRight,List.nil_append,List.append_nil]
    exact gapBalance_reverse_marks l h near
  have farGap {l h : Nat} (lo : entry ≤ l) :
      gapBalance l h bottom = gapBalance l h exposed := by
    have none : (near.reverse ++ outside).filter (fun m => l < m.1 && m.1 < h) = [] :=
      List.filter_eq_nil_iff.mpr fun m mm => by
        rcases List.mem_append.mp mm with a | b
        · simp [((nearBounds m (List.mem_reverse.mp a)).2.trans_le (cutEntry.le.trans lo)).not_gt]
        · simp [((outsideBound m b).trans_le (footEntry.le.trans lo)).not_gt]
    rw [lowerParts,List.append_assoc]
    simp only [gapBalance,balanceWhere,List.filter_append,none,List.append_nil]
    exact gapBalance_reverse_marks l h exposed
  have sameTop {l h : Nat} : gapBalance l (min h cut) near = gapBalance l h near := by
    unfold gapBalance balanceWhere
    congr 2
    apply List.filter_congr
    intro m mm
    simp only [Nat.lt_min,(nearBounds m mm).2,and_true]
  let d : Run := ⟨entry,foot,2,descending⟩
  have dOrder : d.wellOrdered = true := List.all_eq_true.mp (ordered_of_check checkedOld) d (by simp [old,d])
  have dPoints : d.pointsLeftToRight = foot :: descending.reverse.map Prod.fst ++ [entry] := by
    rw [Run.pointsLeftToRight_eq,Run.marksLeftToRight]
    simp [d,Run.left,Run.right,Run.forward,footEntry.not_gt,
      Nat.min_eq_right footEntry.le,Nat.max_eq_left footEntry.le]
  have preserves (l h : Nat) (seg : (l,h) ∈ d.segments) :
      gapBalance l h inner = gapBalance l h bottom := by
    have lo := (d.point_between_edges dOrder (Run.segment_endpoints_mem seg).1).1
    have hi := (d.point_between_edges dOrder (Run.segment_endpoints_mem seg).2).2
    change (l,h) ∈ d.pointsLeftToRight.zip d.pointsLeftToRight.tail at seg
    rw [dPoints] at seg
    rw [preserved (l,h) seg,sameTop]
    exact (nearGap (by simpa [d,Run.left,Nat.min_eq_right footEntry.le] using lo)
      (by simpa [d,Run.right,Nat.max_eq_left footEntry.le] using hi)).symm
  have innerBounds m (mm : m ∈ inner) : foot < m.1 ∧ m.1 < entry :=
    ⟨(nearBounds m (innerSub.subset mm)).1,(nearBounds m (innerSub.subset mm)).2.trans cutEntry⟩
  have innerMatched m (mm : m ∈ inner) : m ∈ bottom := by
    rw [lowerParts]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr (innerSub.subset mm)))
  have extraMatched m (mm : m ∈ extra) : m ∈ bottom := by
    rw [lowerParts]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (extraSub.subset mm)))
  let xs := foot :: inner.map Prod.fst
  have lowerBound y (mem : y ∈ xs ++ [cut]) : foot ≤ y := by
    rcases List.mem_append.mp mem with loc | endpoint
    · rcases List.mem_cons.mp loc with rfl | mark
      · exact le_rfl
      · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
        exact (innerBounds m mm).1.le
    · obtain rfl := List.mem_singleton.mp endpoint
      exact footCut
  have upperBound y (mem : y ∈ xs ++ [cut]) : y ≤ cut := by
    rcases List.mem_append.mp mem with loc | endpoint
    · rcases List.mem_cons.mp loc with rfl | mark
      · exact footCut
      · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mark
        exact (nearBounds m (innerSub.subset mm)).2.le
    · obtain rfl := List.mem_singleton.mp endpoint
      exact le_rfl
  have cutGaps p (mem : p ∈ (xs ++ [cut]).zip (xs ++ [cut]).tail) :
      gapBalance p.1 p.2 bottom = 0 := by
    rw [nearGap (lowerBound _ (List.of_mem_zip mem).1)
      ((upperBound _ (List.mem_of_mem_tail (List.of_mem_zip mem).2)).trans cutEntry.le)]
    exact innerGaps p (by simpa only [xs,List.cons_append,List.tail_cons] using mem)
  have lastGap p (mem : p ∈ [cut,entry].zip [entry]) : gapBalance p.1 p.2 bottom = 0 := by
    simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_singleton] at mem
    obtain rfl := mem
    rw [nearGap footCut le_rfl]
    unfold gapBalance balanceWhere
    rw [List.filter_eq_nil_iff.mpr fun m mm => by simp [(nearBounds m mm).2.not_gt]]
    rfl
  have innerBalanced : ∀ p ∈ (foot :: inner.map Prod.fst ++ [entry]).zip (inner.map Prod.fst ++ [entry]),
      gapBalance p.1 p.2 bottom = 0 := by
    exact balanced_joined_segments xs [entry] cut bottom (fun _ mem => upperBound _ (List.mem_append_left _ mem))
      (by intro y mem; obtain rfl := List.mem_singleton.mp mem; exact cutEntry.le)
      (by intro m mem eq; have phase := floorGrid m mem; rw [eq] at phase; dsimp [cut,base] at phase; omega)
      cutGaps lastGap
  have outerBalanced p (mem : p ∈ (entry :: extra.map Prod.fst ++ [stop]).zip (extra.map Prod.fst ++ [stop])) :
      gapBalance p.1 p.2 bottom = 0 := by
    have lo : entry ≤ p.1 := by
      rcases List.mem_cons.mp (List.of_mem_zip mem).1 with eq | selected
      · rw [eq]
      · rcases List.mem_append.mp selected with mark | endpoint
        · obtain ⟨m,mm,eq⟩ := List.mem_map.mp mark
          exact eq ▸ (extraBounds m mm).1.le
        · exact (List.mem_singleton.mp endpoint).symm ▸ entryStop.le
    rw [farGap lo]
    exact extraGaps p mem
  have accepted := check_with_departing_terminal_window floorPos floorFoot footEntry entryStop stopFar
    (fun m mm => by have bound := (GluingCandidate.ascendingValleyMarks_data 1 left).2.2 m mm; dsimp [floor]; omega)
    checkedOld
    ((List.pairwise_reverse.mpr (floorMarks_data base under).2.1).sublist innerSub)
    ((List.pairwise_reverse.mpr (floorMarks_data (base + 3*under.length) pre).2.1).sublist extraSub)
    innerBounds extraBounds entryClear stopClear
    (fun m mm => copied m (List.mem_reverse.mpr mm) (nearBounds _ (lastSub.subset (List.mem_reverse.mpr mm))).2.le)
    innerMatched extraMatched preserves innerBalanced outerBalanced
  refine ⟨old ++ [⟨foot,stop,1,inner ++ extra⟩], accepted,?_⟩
  have reads (marks : List Mark) :
      marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
        GluingCandidate.valleyLabels (marks.map Prod.snd) := by
    simp [GluingCandidate.valleyLabels,List.map_map,Function.comp_def]
  simp [word,old,reads,(GluingCandidate.ascendingValleyMarks_data 1 left).1,(floorMarks_data floor _).1,
    upper,bottom,under,risingRead,descendingRead,innerRead,extraRead,List.append_assoc]

end MapFolding.RayDiagram
