import MapFolding.UnmarkedAscentDeparture

/-! A terminal run that copies the preceding descent and crosses one floor ray. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

private theorem matched_length_le {a b : Int} {upper lower : List Ray} (fit : Arrangable a b upper lower) :
    upper.length ≤ lower.length := by
  induction fit with
  | done => simp
  | matchRay _ _ ih =>
    simp only [List.length_cons, List.length_append]
    omega

/-- A ray entry is the last marker of the exterior floor prefix. -/
theorem floor_prefix_ends_at_entry_ray
    {w : List Junction} {first : Bool} {left floor right : List Ray} {label : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] right)
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (entryRead : w.get suffix.entry = label.junction) :
    ∃ prior, suffix.prefixRays = prior ++ [label] := by
  cases preRead : suffix.prefixRays.reverse with
  | nil =>
    have empty : suffix.prefixRays = [] := by
      simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse preRead
    have atOpen : suffix.entry = pos.e := by
      apply Fin.ext
      have offset := suffix.offset
      have enters := suffix.entryAt
      have starts := pos.bBeg
      simp only [empty,List.length_nil,Nat.add_zero] at offset
      omega
    rw [atOpen,pos.eKind] at entryRead
    cases label <;> cases entryRead
  | cons first exposed =>
    have prefixRead : suffix.prefixRays = exposed.reverse ++ [first] := by
      simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse preRead
    have floorRead : floor = exposed.reverse ++ first :: suffix.rays := by
      exact suffix.split.symm.trans (by rw [prefixRead,List.append_assoc,List.singleton_append])
    have jLt : exposed.length < floor.length := by rw [floorRead]; simp
    let j : Fin floor.length := ⟨exposed.length,jLt⟩
    have atEntry : pos.b.junction j = suffix.entry := by
      apply Fin.ext
      have offset := suffix.offset
      have enters := suffix.entryAt
      simp only [prefixRead,List.length_append,List.length_reverse,List.length_singleton] at offset
      change pos.b.start+exposed.length = suffix.entry.val
      omega
    have firstRead : (floor.get j) = first := by
      change floor[exposed.length] = first
      have getEq : floor[exposed.length] = (exposed.reverse ++ first :: suffix.rays)[exposed.length]'
          (floorRead ▸ jLt) := List.getElem_of_eq floorRead jLt
      rw [getEq,List.getElem_append_right (by simp)]
      simp
    rw [← atEntry,pos.readB,firstRead] at entryRead
    have labelEq : first = label := by
      cases first <;> cases label <;> first | rfl | cases entryRead
    exact ⟨exposed.reverse, by rw [prefixRead,labelEq]⟩

/-- A matched extension continues a copied descent along the exposed floor. -/
theorem solveWordCached_of_copied_terminal_and_extension
    {w : List Junction} {first : Bool} {left floor before ending extension : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (marked : extension ≠ []) {net : Int}
    (extensionFit : Arrangable 0 net extension suffix.prefixRays.reverse)
    (copies : ending = (before ++ [last]).reverse ++ extension)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨⟨v,fit⟩,_,_⟩ := suffix.match_descent pos.readD pos.uKind pos.vKind adjacent pos.dBeg
  obtain ⟨under,lastRay,beyond,split,underFit⟩ := fit.prefix_ending_at_match (by simp)
  have balanceSuffix := suffix.balanced
  rw [split,balance_append] at balanceSuffix
  have total := underFit.total_balance
  have balanced : balance ((before ++ [last]) ++ beyond) = 0 := by
    rw [balance_append]
    omega
  refine NestedFloorDescent.accepted ⟨left,suffix.prefixRays,under ++ [lastRay],beyond,[],
    before ++ [last],extension,?_,underFit,.done (by simpa using balanced),marked,net,extensionFit⟩
  simpa only [← split,suffix.split,copies,valleyLabels,List.map_nil,List.nil_append,
    List.cons_append,List.append_assoc] using read

/-- If the terminal descent copies the entire preceding descent and then
leaves through one last ray, a ray entry on the floor supplies its extension. -/
theorem solveWordCached_of_copied_terminal_and_single_departure
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last label : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (copies : ending = (before ++ [last]).reverse ++ [label])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have atDeparture : departure.edge.val = (before ++ [last]).length := by
    have fits := matched_length_le departure.matchPrefix
    have count : ending.length = (before ++ [last]).length+1 := by
      rw [copies,List.length_append,List.length_reverse,List.length_singleton]
    have bounded := departure.edge.isLt
    simp only [List.length_take,List.length_reverse,min_eq_left bounded.le] at fits
    omega
  have departureRead : w.get (terminal.junction departure.edge) = label.junction := by
    rw [terminalReads]
    congr 1
    change ending[departure.edge.val] = label
    have same : ending[departure.edge.val] = ((before ++ [last]).reverse ++ [label])[departure.edge.val]'
        (copies ▸ departure.edge.isLt) := List.getElem_of_eq copies departure.edge.isLt
    rw [same,List.getElem_append_right (by simp only [List.length_reverse, atDeparture, Nat.le_refl])]
    simp only [List.length_reverse,atDeparture,Nat.sub_self,List.getElem_cons_zero]
  have entryRead := (terminal_departure_matches_floor_entry layout pos suffix terminal
    finalKind outerEnd terminalStart terminalReads departure).2 entryRay
  rw [departureRead] at entryRead
  obtain ⟨exposed,prefixRead⟩ := floor_prefix_ends_at_entry_ray pos suffix entryRead
  have extension : Arrangable 0 (balance exposed) [label] suffix.prefixRays.reverse := by
    rw [prefixRead,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact .matchRay (gap := []) rfl (.done (by simp [balance_reverse]))
  exact solveWordCached_of_copied_terminal_and_extension pos suffix (by simp) extension copies read

/-- With a ray entry on the floor, a terminal descent that copies the
preceding descent and adds one ray is accepted, whether it exits or stays
inside the preceding descent. -/
theorem solveWordCached_of_copied_terminal_and_extra_ray
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last label : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (copies : ending = (before ++ [last]).reverse ++ [label])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have marked : ending ≠ [] := by rw [copies]; simp
  rcases solveWordCached_or_terminal_departure_of_unmarked_ascent layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads marked read with accepted | departed
  · exact accepted
  · obtain ⟨departure⟩ := departed
    exact solveWordCached_of_copied_terminal_and_single_departure layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads departure entryRay copies read

end MapFolding.GluingCandidate
