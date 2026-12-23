import MapFolding.TerminalDepartureDiagram
import MapFolding.UnmarkedAscentDeparture

/-! Recover the balanced floor match for the part of a terminal descent before it leaves the ascent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

/-- The terminal prefix before a departure matches a complete floor window.
Both that match and the match from the preceding descent into the terminal
prefix have zero boundary balances. -/
theorem terminal_departure_has_floor_window
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v) :
    ∃ window beyond,
      suffix.rays = window.reverse ++ beyond ∧ Arrangable 0 0 (ending.take departure.edge.val) window ∧
        Arrangable 0 0 (before ++ [last]).reverse (ending.take departure.edge.val) ∧
        balance ((before ++ [last]) ++ beyond) = 0 := by
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨projected⟩ :=
    exists_unmarked_floor_projection pos.d suffix.floor layout pos.readD suffix.reads suffix.balanced
      pos.uKind pos.vKind finalKind suffix.entryAt suffix.finish adjacent pos.dBeg outerEnd
      suffix.inside suffix.outside suffix.begins
  let following := ending.take departure.edge.val
  have len : following.length = departure.edge.val := List.length_take_of_le departure.edge.isLt.le
  let clipped : JunctionInterval w.length following.length :=
    ⟨terminal.start, by rw [len]; exact Nat.add_le_add_left departure.edge.isLt.le _ |>.trans terminal.fits⟩
  let route : pos.d.RayProjection clipped layout :=
    departure.route.reindex rfl len.symm rfl rfl
  have routeStart : route.host 0 = Fin.last (before ++ [last]).length := by
    apply Fin.ext
    refine (RayProjection.reindex_host_val departure.route rfl len.symm rfl rfl 0).trans ?_
    simp only [Fin.cast_zero,departure.start]
  have clipReads (j : Fin following.length) : w.get (clipped.junction j) = (following.get j).junction := by
    let i : Fin ending.length := j.castLE (len.trans_le departure.edge.isLt.le)
    rw [show clipped.junction j = terminal.junction i from rfl,terminalReads]
    exact congrArg Ray.junction List.getElem_take.symm
  have marked : 0 < following.length := by
    have nonempty : 0 < (before ++ [last]).length := by simp
    rw [len]
    refine Nat.pos_of_ne_zero fun zero => ?_
    have eq : (Fin.last departure.edge.val : Fin (departure.edge.val+1)) = 0 := Fin.ext zero
    have finish := departure.finish
    rw [eq,departure.start] at finish
    exact nonempty.ne' (congrArg Fin.val finish)
  obtain ⟨covered,rest,beyond,_,_,_,split,_,fit,_,_,balanced⟩ :=
    terminal_window_of_full_projection pos.d suffix.floor clipped layout pos.readD suffix.reads clipReads
      suffix.balanced pos.vKind finalKind suffix.entryAt (by have := suffix.finish; omega)
      pos.dBeg outerEnd terminalStart (by simp) marked suffix.inside suffix.outside projected route routeStart
  have b₁ := departure.matchPrefix.total_balance
  have b₂ := fit.total_balance
  have b₃ := suffix.balanced
  change balance following = _ at b₁
  rw [balance_reverse] at b₁
  rw [split,balance_append,balance_reverse,balance_append] at b₃
  rw [balance_append] at balanced
  have neutral : balance rest = 0 := by omega
  have extra : Arrangable (-0) 0 [] rest := .done (by simpa using neutral)
  exact ⟨covered ++ rest,beyond,split,by simpa only [List.append_nil] using fit.append extra,
    departure.matchPrefix, by simpa only [balance_append] using balanced⟩

/-- The terminal prefix matches inside the descent's floor window and
the part after the departure matches the exterior floor. -/
def MatchedTerminalDeparture (w : List Junction) : Prop :=
  ∃ (left pre window beyond ascent right followed extension : List Ray),
    followed ≠ [] ∧ extension ≠ [] ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ (window.reverse ++ beyond)) ++
      [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++
      [Junction.east] ++ valleyLabels (followed ++ extension) ∧
    Arrangable 0 0 followed window ∧ Arrangable 0 0 right.reverse followed ∧
    Arrangable 0 0 ascent.reverse (right ++ beyond) ∧ ∃ net, Arrangable 0 net extension pre.reverse

theorem MatchedTerminalDeparture.accepted {w : List Junction}
    (shape : MatchedTerminalDeparture w) : solveWordCached w = true := by
  obtain ⟨left,pre,window,beyond,ascent,right,followed,extension,marked,continues,rfl,inner,copy,fit,net,ext⟩ :=
    shape
  obtain ⟨runs,checked,reads⟩ := RayDiagram.exists_check_departing_terminal_window left pre window beyond
    ascent right followed extension marked continues inner copy fit ext
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,reads,checked⟩

theorem MatchedTerminalDeparture.accepted_either_direction {w : List Junction}
    (shape : MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

/-- The inner floor match and a matched continuation give a checked drawing
through the departure with arbitrary exterior floor balance. -/
theorem MatchedTerminalDeparture.of_matched_extension
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    {net : Int}
    (fitExtension : Arrangable 0 net (ending.drop departure.edge.val) suffix.prefixRays.reverse)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    MatchedTerminalDeparture w := by
  obtain ⟨window,beyond,split,inner,copy,fitAscent⟩ :=
    terminal_departure_has_floor_window layout pos suffix terminal finalKind outerEnd terminalStart
      terminalReads departure
  let extension := ending.drop departure.edge.val
  have continues : extension ≠ [] := by
    intro empty
    have len := congrArg List.length empty
    change (ending.drop departure.edge.val).length = 0 at len
    have bound := departure.edge.isLt
    rw [List.length_drop] at len
    omega
  have marked : ending.take departure.edge.val ≠ [] := by
    intro empty
    have zero := congrArg List.length empty
    rw [List.length_take_of_le departure.edge.isLt.le,List.length_nil] at zero
    have atStart : (Fin.last departure.edge.val : Fin (departure.edge.val+1)) = 0 := Fin.ext zero
    have finish := departure.finish
    rw [atStart,departure.start] at finish
    have lengths := congrArg Fin.val finish
    simp only [Fin.val_last,Fin.val_zero,List.length_append,List.length_singleton] at lengths
    omega
  have endRead : ending.take departure.edge.val ++ extension = ending :=
    List.take_append_drop _ _
  have floorRead : suffix.prefixRays ++ (window.reverse ++ beyond) = floor :=
    (congrArg (suffix.prefixRays ++ ·) split).symm.trans suffix.split
  refine ⟨left,suffix.prefixRays,window,beyond,[],before ++ [last],_,extension,marked,continues,
    ?_,inner,copy,.done (by simpa using fitAscent),net,fitExtension⟩
  simpa only [floorRead,endRead,valleyLabels,List.map_nil,List.nil_append,List.cons_append,List.append_assoc]
    using read

theorem solveWordCached_of_departure_with_matched_extension
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    {net : Int}
    (fitExtension : Arrangable 0 net (ending.drop departure.edge.val) suffix.prefixRays.reverse)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true :=
  (MatchedTerminalDeparture.of_matched_extension layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure fitExtension read).accepted

/-- If the exterior floor is balanced, its match can extend the window
of a departing terminal run. The extra terminal rays and unused floor
rays contribute opposite balances at the last cut. -/
theorem solveWordCached_of_departure_into_balanced_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (balancedExterior : balance suffix.prefixRays = 0)
    {net : Int}
    (fitExtension : Arrangable 0 net (ending.drop departure.edge.val) suffix.prefixRays.reverse)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have _ := balancedExterior
  exact solveWordCached_of_departure_with_matched_extension layout pos suffix terminal
    finalKind outerEnd terminalStart terminalReads departure fitExtension read

end MapFolding.GluingCandidate
