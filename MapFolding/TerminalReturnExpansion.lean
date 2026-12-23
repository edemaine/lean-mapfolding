import MapFolding.TerminalDepartureWindow
import MapFolding.TunnelBlockContraction
import MapFolding.ValleyThirdTurn

/-! Expand a shortcut in the floor of a matched terminal departure. -/

namespace MapFolding.GluingCandidate

open RayMatching

private theorem ray_run_before_turn_inj {xs ys : List Ray} {tailX tailY : List Junction}
    {turn : Junction} (isTurn : turn.switchWalls = false)
    (read : valleyLabels xs ++ turn :: tailX = valleyLabels ys ++ turn :: tailY) :
    xs = ys ∧ tailX = tailY := by
  have onlyRays (rs : List Ray) (tail : List Junction) :
      (valleyLabels rs ++ turn :: tail).takeWhile Junction.switchWalls = valleyLabels rs := by
    rw [List.takeWhile_append_of_pos]
    · simp [isTurn]
    · intro j belongs
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp belongs
      cases r <;> rfl
  have labels := congrArg (List.takeWhile Junction.switchWalls) read
  rw [onlyRays,onlyRays] at labels
  refine ⟨(List.map_inj_right ?_).mp labels,?_⟩
  · intro a b
    cases a <;> cases b <;> decide
  · rw [labels] at read
    exact (List.cons.inj (List.append_cancel_left read)).2

private theorem ray_run_inj {xs ys : List Ray} (read : valleyLabels xs = valleyLabels ys) : xs = ys := by
  exact (ray_run_before_turn_inj (turn := Junction.east) rfl
    (congrArg (· ++ [Junction.east]) read)).1

/-- Read the floor split and the three matches of a departing window when
the rays in the five runs are given. -/
theorem MatchedTerminalDeparture.floor_matches
    {left floor ascent right ending : List Ray}
    (shape : MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    ∃ pre window beyond followed extension,
      followed ≠ [] ∧ extension ≠ [] ∧ ending = followed ++ extension ∧
      floor = pre ++ (window.reverse ++ beyond) ∧
      Arrangable 0 0 followed window ∧ Arrangable 0 0 right.reverse followed ∧
      Arrangable 0 0 ascent.reverse (right ++ beyond) ∧
      ∃ net, Arrangable 0 net extension pre.reverse := by
  obtain ⟨left',pre,window,beyond,ascent',right',followed,extension,marked,continues,read,inner,copy,rising,ext⟩ :=
    shape
  simp only [List.append_assoc,List.singleton_append] at read
  obtain ⟨_,afterOpening⟩ := ray_run_before_turn_inj rfl read
  obtain ⟨floorRead,afterFloor⟩ := ray_run_before_turn_inj rfl afterOpening
  obtain ⟨rfl,afterAscent⟩ := ray_run_before_turn_inj rfl afterFloor
  obtain ⟨rfl,endRead⟩ := ray_run_before_turn_inj rfl afterAscent
  exact ⟨pre,window,beyond,followed,extension,marked,continues,ray_run_inj endRead,floorRead,inner,copy,rising,ext⟩

/-- A balanced insertion into any of the three floor blocks preserves a
matched terminal departure. Each affected match keeps its boundary balance. -/
theorem MatchedTerminalDeparture.insert_balanced_floor
    (left lead tail ascent right ending added : List Ray)
    (balanced : balance added = 0)
    (matched : MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ added ++ tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  obtain ⟨pre,window,beyond,followed,extension,marked,continues,rfl,split,inner,copy,rising,net,exterior⟩ :=
    matched.floor_matches
  have inserted :
      ∃ pre' window' beyond',
        lead ++ added ++ tail = pre' ++ (window'.reverse ++ beyond') ∧
        Arrangable 0 0 followed window' ∧ Arrangable 0 0 ascent.reverse (right ++ beyond') ∧
        Arrangable 0 net extension pre'.reverse := by
    rcases List.append_eq_append_iff.mp split with ⟨part,preEq,tailEq⟩ | ⟨part,leadEq,restEq⟩
    · subst pre
      have fit : Arrangable 0 net extension (part.reverse ++ lead.reverse) := by
        simpa only [List.reverse_append] using exterior
      refine ⟨lead ++ added ++ part,window,beyond,by simp [tailEq,List.append_assoc],inner,rising,?_⟩
      simpa only [List.reverse_append,List.append_assoc] using fit.insert_balanced_bottom
        (gap := added.reverse) (by simpa only [balance_reverse] using balanced)
    · subst lead
      rcases List.append_eq_append_iff.mp restEq.symm with ⟨inside,windowEq,tailEq⟩ | ⟨inside,partEq,beyondEq⟩
      · have fit : Arrangable 0 0 followed (inside.reverse ++ part.reverse) := by
          rw [← List.reverse_append,← windowEq,List.reverse_reverse]
          exact inner
        refine ⟨pre,(part ++ added ++ inside).reverse,beyond,?_,?_,rising,exterior⟩
        · simp only [tailEq,List.reverse_reverse,List.append_assoc]
        · simpa only [List.reverse_append,List.append_assoc] using fit.insert_balanced_bottom
            (gap := added.reverse) (by simpa only [balance_reverse] using balanced)
      · subst part
        subst beyond
        have fit : Arrangable 0 0 ascent.reverse ((right ++ inside) ++ tail) := by
          simpa only [List.append_assoc] using rising
        exact ⟨pre,window,inside ++ added ++ tail,by simp only [List.append_assoc],inner,
          by simpa only [List.append_assoc] using fit.insert_balanced_bottom balanced,exterior⟩
  obtain ⟨pre',window',beyond',read,inner',rising',exterior'⟩ := inserted
  exact ⟨left,pre',window',beyond',ascent,right,followed,extension,marked,continues,
    congrArg (fun floor => valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
      [Junction.east] ++ valleyLabels (followed ++ extension)) read,inner',copy,rising',net,exterior'⟩

/-- When the boundary rays of an excursion are opposite, the ray with
the excursion's balance is one of those boundary rays. The other rays
form a contiguous balanced insertion on its corresponding side. -/
theorem return_block_is_balanced_insertion {entry exit label : Ray} {middle : List Ray}
    (opposite : entry ≠ exit) (weight : balance middle = label.turn) :
    (entry = label ∧ balance (middle ++ [exit]) = 0) ∨
    (exit = label ∧ balance (entry :: middle) = 0) := by
  cases entry <;> cases exit <;> cases label <;>
    simp_all [balance_append,balance,Ray.turn]

/-- Restoring a floor return preserves a match against that floor. -/
theorem arrangable_expand_floor_return
    {top lead tail middle : List Ray} {net : Int} {entry exit label : Ray}
    (opposite : entry ≠ exit) (weight : balance middle = label.turn)
    (fit : Arrangable 0 net top (lead ++ label :: tail)) :
    Arrangable 0 net top (lead ++ entry :: middle ++ exit :: tail) := by
  rcases return_block_is_balanced_insertion opposite weight with ⟨rfl,zero⟩ | ⟨rfl,zero⟩
  · have shorter : Arrangable 0 net top ((lead ++ [entry]) ++ tail) := by
      simpa only [List.append_assoc,List.singleton_append] using fit
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      shorter.insert_balanced_bottom (gap := middle ++ [exit]) zero
  · simpa only [List.append_assoc,List.cons_append] using
      fit.insert_balanced_bottom (gap := entry :: middle) zero

/-- Restoring a return excursion in the floor preserves a matched terminal
departure whenever the shorter floor has one. -/
theorem MatchedTerminalDeparture.expand_floor_return
    (left lead tail ascent right ending middle : List Ray)
    {entry exit label : Ray}
    (opposite : entry ≠ exit) (weight : balance middle = label.turn)
    (matched : MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ label :: tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ entry :: middle ++ exit :: tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  rcases return_block_is_balanced_insertion opposite weight with ⟨rfl,zero⟩ | ⟨rfl,zero⟩
  · have shorter : MatchedTerminalDeparture
        (valleyLabels left ++ [Junction.east] ++ valleyLabels ((lead ++ [entry]) ++ tail) ++
          [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
          [Junction.east] ++ valleyLabels ending) := by
      simpa only [List.append_assoc,List.singleton_append] using matched
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      insert_balanced_floor left (lead ++ [entry]) tail ascent right ending (middle ++ [exit]) zero shorter
  · simpa only [List.append_assoc,List.cons_append] using
      insert_balanced_floor left lead (exit :: tail) ascent right ending (entry :: middle) zero matched

/-- Inserting balanced rays anywhere on the floor preserves a terminal
match confined to its floor window. -/
theorem DescentWithinFloorWindow.insert_balanced_floor
    (left lead tail ascent right ending added : List Ray)
    (balanced : balance added = 0)
    (matched : DescentWithinFloorWindow
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    DescentWithinFloorWindow
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ added ++ tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  obtain ⟨_,pre,covered,rest,beyond,ascent',copied,remaining,ending',read,marked,
    fits,rising,cut,copyFits,restFits⟩ := matched
  simp only [List.append_assoc,List.singleton_append] at read
  obtain ⟨_,afterOpening⟩ := ray_run_before_turn_inj rfl read
  obtain ⟨split,afterFloor⟩ := ray_run_before_turn_inj rfl afterOpening
  rw [List.reverse_append,List.append_assoc] at split
  have balancedReverse : balance added.reverse = 0 := by rwa [balance_reverse]
  have inserted :
      ∃ pre' covered' rest' beyond',
        lead ++ added ++ tail = pre' ++ (rest'.reverse ++ (covered'.reverse ++ beyond')) ∧
        Arrangable 0 0 ending' covered' ∧
        Arrangable 0 0 ascent'.reverse ((copied ++ remaining).reverse ++ beyond') ∧
        Arrangable (-cut) 0 remaining rest' := by
    rcases List.append_eq_append_iff.mp split with ⟨part,rfl,tailEq⟩ | ⟨part,rfl,restEq⟩
    · exact ⟨lead ++ added ++ part,covered,rest,beyond,by simp [tailEq,List.append_assoc],fits,rising,restFits⟩
    · rcases List.append_eq_append_iff.mp restEq.symm with ⟨inside,restRead,tailRead⟩ | ⟨inside,rfl,more⟩
      · have fitRest : Arrangable (-cut) 0 remaining (inside.reverse ++ part.reverse) := by
          rw [← List.reverse_append,← restRead,List.reverse_reverse]
          exact restFits
        refine ⟨pre,covered,(part ++ added ++ inside).reverse,beyond,?_,fits,rising,?_⟩
        · simp only [tailRead,List.append_assoc,List.reverse_reverse]
        · simpa only [List.reverse_append,List.append_assoc] using
            fitRest.insert_balanced_bottom (gap := added.reverse) balancedReverse
      · rcases List.append_eq_append_iff.mp more.symm with ⟨inner,coverRead,tailRead⟩ | ⟨inner,rfl,beyondRead⟩
        · have fitCovered : Arrangable 0 0 ending' (inner.reverse ++ inside.reverse) := by
            rw [← List.reverse_append,← coverRead,List.reverse_reverse]
            exact fits
          refine ⟨pre,(inside ++ added ++ inner).reverse,rest,beyond,?_,?_,rising,restFits⟩
          · simp only [tailRead,List.append_assoc,List.reverse_reverse]
          · simpa only [List.reverse_append,List.append_assoc] using
              fitCovered.insert_balanced_bottom (gap := added.reverse) balancedReverse
        · have fitAscent : Arrangable 0 0 ascent'.reverse (((copied ++ remaining).reverse ++ inner) ++ tail) := by
            simpa only [List.append_assoc,beyondRead] using rising
          refine ⟨pre,covered,rest,inner ++ added ++ tail,by simp only [List.append_assoc],fits,?_,restFits⟩
          simpa only [List.append_assoc] using fitAscent.insert_balanced_bottom balanced
  obtain ⟨pre',covered',rest',beyond',readFloor,coveredFit,ascentFit,restFit⟩ := inserted
  refine ⟨left,pre',covered',rest',beyond',ascent',copied,remaining,ending',?_,marked,
    coveredFit,ascentFit,cut,copyFits,restFit⟩
  simpa only [readFloor,List.reverse_append,List.append_eq,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    congrArg (fun t : List Junction => valleyLabels left ++ [Junction.east] ++
      valleyLabels (lead ++ added ++ tail) ++ Junction.west :: t) afterFloor

/-- The balanced part of a floor return can also be restored in a
terminal match that stays within its floor window. -/
theorem DescentWithinFloorWindow.expand_floor_return
    (left lead tail ascent right ending middle : List Ray)
    {entry exit label : Ray}
    (opposite : entry ≠ exit) (weight : balance middle = label.turn)
    (matched : DescentWithinFloorWindow
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ label :: tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    DescentWithinFloorWindow
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ entry :: middle ++ exit :: tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  rcases return_block_is_balanced_insertion opposite weight with ⟨rfl,zero⟩ | ⟨rfl,zero⟩
  · have shorter : DescentWithinFloorWindow
        (valleyLabels left ++ [Junction.east] ++ valleyLabels ((lead ++ [entry]) ++ tail) ++
          [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
          [Junction.east] ++ valleyLabels ending) := by
      simpa only [List.append_assoc,List.singleton_append] using matched
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      insert_balanced_floor left (lead ++ [entry]) tail ascent right ending (middle ++ [exit]) zero shorter
  · simpa only [List.append_assoc,List.cons_append] using
      insert_balanced_floor left lead (exit :: tail) ascent right ending (entry :: middle) zero matched

/-- Restore rays on the two sides of the opening turn of a matched
terminal departure. The additional floor rays occur after all selected
exterior rays when read outwards, so they contribute to the last gap. -/
theorem MatchedTerminalDeparture.expand_opening_turn
    (left floor ascent right ending upper lower : List Ray)
    (shorter : MatchedTerminalDeparture
      (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    MatchedTerminalDeparture
      (valleyLabels (left ++ upper) ++ [Junction.east] ++ valleyLabels (lower ++ floor) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  obtain ⟨pre,window,beyond,followed,extension,marked,continues,rfl,floorRead,inner,copy,rising,net,ext⟩ :=
    shorter.floor_matches
  have unused : Arrangable (-net) (net+balance lower) [] lower.reverse :=
    .done (by rw [balance_reverse]; omega)
  have extended : Arrangable 0 (net+balance lower) extension (lower ++ pre).reverse := by
    simpa only [List.reverse_append,List.append_nil] using ext.append unused
  refine ⟨left ++ upper,lower ++ pre,window,beyond,ascent,right,followed,extension,marked,continues,
    ?_,inner,copy,rising,_,extended⟩
  simp only [floorRead,List.append_assoc]

/-- Restoring the rays around the opening turn also preserves a
terminal descent whose matches stay inside its floor window. -/
theorem DescentWithinFloorWindow.expand_opening_turn
    (left floor ascent right ending upper lower : List Ray)
    (shorter : DescentWithinFloorWindow
      (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending)) :
    DescentWithinFloorWindow
      (valleyLabels (left ++ upper) ++ [Junction.east] ++ valleyLabels (lower ++ floor) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
  obtain ⟨_,pre,covered,rest,beyond,ascent',copied,remaining,ending',read,marked,fit,rises,cut,copyFit,remains⟩ :=
    shorter
  simp only [List.append_assoc,List.singleton_append] at read
  obtain ⟨_,afterOpening⟩ := ray_run_before_turn_inj rfl read
  obtain ⟨floorRead,afterFloor⟩ := ray_run_before_turn_inj rfl afterOpening
  refine ⟨left ++ upper,lower ++ pre,covered,rest,beyond,ascent',copied,remaining,ending',
    ?_,marked,fit,rises,cut,copyFit,remains⟩
  simpa only [floorRead,List.append_eq,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    congrArg (fun tail : List Junction =>
      valleyLabels (left ++ upper) ++ [Junction.east] ++ valleyLabels (lower ++ floor) ++
        Junction.west :: tail) afterFloor

open TunnelWallOrder in
/-- A floor shortcut gives a smaller flat-foldable word to which the
matched-departure induction hypothesis can be applied. -/
theorem solveWordCached_of_induction_on_floor_return
    (first : Bool) (left lead tail ascent right ending middle : List Ray)
    {entry exit label : Ray}
    (opposite : entry ≠ exit) (weight : balance middle = label.turn)
    (shortcut : let before := valleyLabels left ++ [Junction.east] ++ valleyLabels lead
      let removed := entry.junction :: valleyLabels middle
      let after := valleyLabels tail ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++
        valleyLabels right ++ [Junction.east] ++ valleyLabels ending
      let trailing := exit.junction :: after
      let seam := blockSeam before trailing (by simp [trailing])
      TunnelWallOrder first
        (fun j => if j = seam then label.junction else eraseBlockWord seam (blockWord before removed trailing) j))
    (smaller : ∀ floor : List Ray, floor.length < (lead ++ entry :: middle ++ exit :: tail).length →
      let v := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ [Junction.east] ++
        valleyLabels ending
      FlatFoldable (Assignment.fromJunctions first v.get) → MatchedTerminalDeparture v) :
    solveWordCached
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ entry :: middle ++ exit :: tail) ++
        [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) = true := by
  let before := valleyLabels left ++ [Junction.east] ++ valleyLabels lead
  let after := valleyLabels tail ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++
    valleyLabels right ++ [Junction.east] ++ valleyLabels ending
  let reduced := valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ label :: tail) ++
    [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
    [Junction.east] ++ valleyLabels ending
  have labels (ray : Ray) : (if ray = Ray.north then Junction.north else Junction.south) = ray.junction := by
    cases ray <;> rfl
  have read : reduced = before ++ label.junction :: after := by
    simp only [reduced,before,after,valleyLabels,List.map_append,List.map_cons,labels,
      List.append_assoc,List.cons_append]
  have folded : FlatFoldable (Assignment.fromJunctions first reduced.get) := by
    rw [read]
    exact flatFoldable_of_replaced_block_word before (entry.junction :: valleyLabels middle)
      after exit.junction label.junction shortcut
  have matched := smaller (lead ++ label :: tail) (by
    simp only [List.length_append,List.length_cons]
    omega) folded
  exact (MatchedTerminalDeparture.expand_floor_return left lead tail ascent right ending middle
    opposite weight matched).accepted

end MapFolding.GluingCandidate
