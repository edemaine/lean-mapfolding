import MapFolding.ExteriorFloorReturn
import MapFolding.ExteriorFloorShortcut
import MapFolding.OpeningReturnAscent
import MapFolding.FloorShortcutExpansion

/-! Lift a matched terminal departure through a return across the floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching StackAssembly

/-- For a return entirely within the floor, the shorter word has the
same four turns and lifts opening and terminal matches to the original.
If there is no such match, the shortened exterior floor starts earlier.
A crossing ray must be before the removed floor block or after the
terminal departure. -/
theorem reduce_exterior_floor_return
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (markedOpening : left ≠ [])
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (j : Fin intervals.priorRays.reverse.length)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun intervals.priorRays intervals.prior).takePrefix j.val j.isLt.le) layout.reverse)
    (start : route.host 0 = Fin.last intervals.tailRays.reverse.length)
    (finish : route.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (page : ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.val%2 =
      (terminal.junction departure.edge).val%2)
    (inner : InsideTunnel
      (wallInterval layout.wallRank ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.castSucc)
      (wallInterval layout.wallRank (terminal.junction departure.edge).castSucc))
    (opposite : w.get ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev ≠
      w.get (terminal.junction departure.edge)) :
    let cut := ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev
    ∃ r : Ray, balance (intervals.priorRays.reverse.take j.val) = r.turn ∧
      ExteriorFloorReturnStep layout cut suffix.entry (terminal.junction departure.edge) r ∧
      FloorShortcutExpansion w (w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1)) ∧
      ((let reduced := w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1)
        reduced.length < w.length ∧ reduced.Sublist w ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) ∧
        ((MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
          MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) ∧
        ((∃ net, Arrangable 0 net left.reverse floor) ∨ MatchedTerminalDeparture w ∨
          ∃ next : UnmarkedAscentExteriorData reduced, next.suffix.entry.val < suffix.entry.val ∧
            ExteriorTerminalStops next.layout next.intervals ∧
            ((∃ net, Arrangable 0 net next.left.reverse next.floor) → ∃ net, Arrangable 0 net left.reverse floor))) ∨
        ∃ k : Fin w.length, (k < cut ∨ terminal.junction departure.edge < k) ∧
          k.val%2 = suffix.entry.val%2 ∧ layout.JoinsTunnelInteriors k (terminal.junction departure.edge) ∧
          ∃ a b, let e := link w.get k a
            Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
              (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (!b,suffix.entry.succ)).val) := by
  let ex := (reverseRayRun intervals.priorRays intervals.prior).junction j
  let cut := ex.rev
  let edge := terminal.junction departure.edge
  have entryRay : (w.get suffix.entry).switchWalls = true :=
    (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr (by simp [intervals.prefixRead])
  have depRay : (w.get edge).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  obtain ⟨r,weight,placement,shortcut⟩ := exterior_floor_return_shortens_or_has_crossing_ray intervals aligned
    entryRay depRay j route start finish page inner
  let openingRay := intervals.priorRays.reverse.get j
  let lead := (intervals.priorRays.reverse.drop (j.val+1)).reverse
  let block := (intervals.priorRays.reverse.take j.val).reverse
  have parts : intervals.priorRays = lead ++ openingRay :: block := by
    have split : intervals.priorRays.reverse =
        intervals.priorRays.reverse.take j.val ++
          openingRay :: intervals.priorRays.reverse.drop (j.val+1) :=
      (List.take_append_drop j.val _).symm.trans
        (congrArg ((intervals.priorRays.reverse.take j.val) ++ · )
          (List.drop_eq_getElem_cons j.isLt))
    simpa only [lead,block,List.reverse_reverse,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append] using congrArg List.reverse split
  have floorShape : floor = lead ++ openingRay :: block ++ intervals.label :: suffix.rays := by
    refine suffix.split.symm.trans ?_
    refine (congrArg (· ++ suffix.rays) intervals.prefixRead).trans ?_
    rw [parts]
    simp only [List.cons_append,List.append_assoc,List.nil_append]
  have openingRead : w.get cut = openingRay.junction := by
    have reads := reverseRayRun_read _ _ intervals.priorReads j
    change (w.get cut).reverseTurn = openingRay.junction at reads
    have same := congrArg Junction.reverseTurn reads
    have rayTurn : openingRay.junction.reverseTurn = openingRay.junction := by
      cases openingRay <;> rfl
    simpa only [Junction.reverseTurn_reverseTurn,rayTurn] using same
  have departureRead : w.get edge = intervals.label.junction := by
    have dropRead := List.drop_eq_getElem_cons departure.edge.isLt
    change ending.drop departure.edge.val = ending[departure.edge.val] :: ending.drop (departure.edge.val+1)
      at dropRead
    rw [intervals.continues] at dropRead
    rw [terminalReads]
    exact congrArg Ray.junction (List.cons.inj dropRead).1.symm
  have labelsOpposite : openingRay ≠ intervals.label := by
    intro same
    exact opposite (openingRead.trans (same ▸ departureRead.symm))
  have base : intervals.prior.start = pos.b.start := by
    have lastAt := intervals.priorAt
    have begins := suffix.entryAt
    have offset := suffix.offset
    rw [intervals.prefixRead,List.length_append,List.length_singleton] at offset
    omega
  have readCut : cut.val = pos.b.start+lead.length := by
    have cutRead : cut = intervals.prior.junction (j.cast List.length_reverse).rev := by
      change ex.rev = _
      rw [show ex = _ from reverseRayRun_junction _ _ _,Fin.rev_rev]
    have count := congrArg List.length parts
    have blockLen : block.length = j.val := by
      rw [show block.length = (intervals.priorRays.reverse.take j.val).length from List.length_reverse]
      exact List.length_take_of_le j.isLt.le
    rw [cutRead]
    change intervals.prior.start+((j.cast List.length_reverse).rev).val = _
    simp only [Fin.val_rev,Fin.val_cast,List.length_append,List.length_cons,blockLen] at *
    omega
  let front := valleyLabels left ++ [Junction.east] ++ valleyLabels lead
  let removed := openingRay.junction :: valleyLabels block ++ [intervals.label.junction]
  let tail := valleyLabels suffix.rays ++ [Junction.west,Junction.east] ++
    valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending
  have split : w = (front ++ removed) ++ tail := by
    rw [read,floorShape]
    simp only [front,removed,tail,valleyLabels,List.map_append,List.map_cons,List.append_assoc,
      List.cons_append,List.map_nil,List.nil_append]
    have rayLabel (a : Ray) : (if a = Ray.north then Junction.north else Junction.south) = a.junction := by
      cases a <;> rfl
    rw [rayLabel,rayLabel]
  have frontLen : front.length = cut.val := by
    rw [readCut,pos.bStart]
    simp only [front,valleyLabels,List.length_append,List.length_map,List.length_singleton]
  have removedLen : (front ++ removed).length = suffix.entry.val+1 := by
    have splitLen : intervals.priorRays.length = lead.length+(block.length+1) := by
      have sizes := congrArg List.length parts
      simpa only [List.length_append,List.length_cons,Nat.add_comm 1] using sizes
    have offset := suffix.offset
    have entryAt := suffix.entryAt
    rw [intervals.prefixRead,List.length_append,List.length_singleton] at offset
    calc
      (front ++ removed).length = cut.val+(block.length+2) := by
        rw [List.length_append,frontLen]
        simp only [removed,valleyLabels,List.length_cons,List.length_append,List.length_map,
          List.length_nil]
      _ = suffix.entry.val+1 := by omega
  have takeRead : w.take cut.val = front := by
    calc
      w.take cut.val = (front ++ (removed ++ tail)).take cut.val :=
        congrArg (List.take cut.val) (split.trans (List.append_assoc _ _ _))
      _ = front := by rw [← frontLen,List.take_append_of_le_length le_rfl,List.take_length]
  have dropRead : w.drop (suffix.entry.val+1) = tail := by
    calc
      w.drop (suffix.entry.val+1) = ((front ++ removed) ++ tail).drop (suffix.entry.val+1) :=
        congrArg (List.drop (suffix.entry.val+1)) split
      _ = tail := by rw [← removedLen]; exact List.drop_left
  have blockWeight : balance block = r.turn := by rw [balance_reverse]; exact weight
  have frontTurns : front.filter (fun t => !t.switchWalls) = [Junction.east] := by
    have noTurns (rays : List Ray) : (valleyLabels rays).filter (fun t => !t.switchWalls) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      cases x <;> decide
    simp only [front,List.filter_append,noTurns,List.nil_append,List.append_nil]
    decide
  have expansion : FloorShortcutExpansion w (w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1)) := by
    rw [takeRead,dropRead]
    rcases return_block_is_balanced_insertion labelsOpposite blockWeight with ⟨rfl,zero⟩ | ⟨rfl,zero⟩
    · refine ⟨front ++ [openingRay.junction],tail,block ++ [intervals.label],?_,by simp,zero,?_,?_⟩
      · rw [List.filter_append,frontTurns]
        cases openingRay <;> rfl
      · simpa only [removed,valleyLabels,Ray.junction,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
          List.singleton_append,List.cons_append,List.nil_append] using split
      · simp only [List.append_assoc,List.singleton_append]
    · refine ⟨front,intervals.label.junction :: tail,openingRay :: block,frontTurns,List.cons_ne_nil _ _,
          zero,?_,rfl⟩
      simpa only [removed,valleyLabels,Ray.junction,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using split
  refine ⟨r,weight,placement,expansion,?_⟩
  rcases shortcut with ⟨shorter,order,col,location,compares⟩ | ⟨k,retained,kPage,bridge,cross⟩
  · have folded := (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨order⟩
    have foldedShape : w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1) =
        valleyLabels left ++ [Junction.east] ++ valleyLabels (lead ++ r :: suffix.rays) ++
          [Junction.west] ++ valleyLabels [] ++ [Junction.east] ++ valleyLabels (before ++ [last]) ++
          [Junction.east] ++ valleyLabels ending := by
      rw [takeRead,dropRead]
      simp only [front,tail,valleyLabels,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.nil_append,List.cons_append]
      cases r <;> rfl
    have keeps : (w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1)).Sublist w := by
      have retained : [r.junction].Sublist removed := by
        apply List.singleton_sublist.mpr
        rcases return_block_is_balanced_insertion labelsOpposite blockWeight with ⟨same,_⟩ | ⟨same,_⟩
        · change r.junction ∈ openingRay.junction :: _
          rw [same]
          exact List.mem_cons_self
        · change r.junction ∈ openingRay.junction :: (valleyLabels block ++ [intervals.label.junction])
          rw [same]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      rw [takeRead,dropRead,split]
      simpa only [List.append_assoc,List.singleton_append] using
        (retained.append (List.Sublist.refl tail)).append_left front
    refine Or.inl ⟨shorter,keeps,folded,?_,?_⟩
    · intro matched
      let reduced := w.take cut.val ++ r.junction :: w.drop (suffix.entry.val+1)
      change MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced at matched
      dsimp only [reduced] at matched
      rw [foldedShape] at matched
      rw [read,floorShape]
      rcases matched with terminalMatch | windowMatch
      · have expanded := terminalMatch.expand_floor_return left lead suffix.rays [] (before ++ [last])
          ending block labelsOpposite blockWeight
        exact Or.inl (by simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append,
          show valleyLabels [] = [] from rfl] using expanded)
      · have expanded := windowMatch.expand_floor_return left lead suffix.rays [] (before ++ [last])
          ending block labelsOpposite blockWeight
        exact Or.inr (by simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append,
          show valleyLabels [] = [] from rfl] using expanded)
    · have cutOrder : cut < suffix.entry := by
        simp only [List.length_append,frontLen] at removedLen
        have atLeast : 2 ≤ removed.length := by simp [removed,valleyLabels]
        change cut.val < suffix.entry.val
        omega
      have floorLengths : (lead ++ r :: suffix.rays).length + (suffix.entry.val-cut.val) = floor.length := by
        have sizes := congrArg List.length floorShape
        simp only [List.length_append,List.length_cons] at sizes ⊢
        simp only [List.length_append,frontLen,removed,valleyLabels,List.length_cons,List.length_map,
          List.length_nil] at removedLen
        have : cut.val < suffix.entry.val := cutOrder
        omega
      have next := earlier_exterior_stop_of_shortened_floor order pos suffix outerEnd terminalStart departure
        inner cutOrder markedOpening floorLengths
        (by simpa only [List.append_assoc,List.singleton_append,List.nil_append,show valleyLabels [] = [] from rfl]
          using foldedShape) col location compares
      rcases next with ⟨net,fit⟩ | matched | ⟨next,leftRead,floorRead,earlier,stops⟩
      · exact Or.inl ⟨net,floorShape.symm ▸ arrangable_expand_floor_return labelsOpposite blockWeight fit⟩
      · have expanded := (foldedShape ▸ matched).expand_floor_return left lead suffix.rays [] (before ++ [last]) ending
          block labelsOpposite blockWeight
        refine Or.inr (Or.inl ?_)
        simpa only [read,floorShape,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append,
          show valleyLabels [] = [] from rfl] using expanded
      · refine Or.inr (Or.inr ⟨next,earlier.trans cutOrder,stops,?_⟩)
        intro opening
        rw [leftRead,floorRead] at opening
        obtain ⟨net,fit⟩ := opening
        exact ⟨net,floorShape.symm ▸ arrangable_expand_floor_return labelsOpposite blockWeight fit⟩
  · have external : k < cut ∨ edge < k := by
      rcases retained with beforeReturn | afterEntry
      · exact Or.inl beforeReturn
      · exact Or.inr (cut_entering_departure_tunnel_is_after_departure pos suffix terminal finalKind outerEnd
          terminalStart terminalReads departure afterEntry
          (bridge.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)))
    exact Or.inr ⟨k,external,kPage,bridge,cross⟩

end MapFolding.GluingCandidate
