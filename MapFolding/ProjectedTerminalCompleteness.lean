import MapFolding.ProjectedTerminalPositions

/-! Complete unmarked ascents whose terminal descent projects through the preceding descent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

private theorem same_start_same_interval {n k : Nat} {a b : JunctionInterval n k}
    (same : a.start = b.start) : a = b := by
  cases a with
  | mk aStart aFits =>
    cases b with
    | mk bStart bFits =>
      change aStart = bStart at same
      subst bStart
      rfl

set_option maxRecDepth 128 in
set_option maxHeartbeats 65000 in
/-- Read the three floor-window matches from a full terminal projection. -/
theorem descentWithinFloorWindow_of_projected_unmarked_ascent
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (left floor before : List Ray) (last : Ray) (ending : List Ray) (markedEnding : ending ≠ [])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (opening : ¬ ∃ v, Arrangable 0 v left.reverse floor)
    (outer : JunctionInterval w.length (before ++ [last]).length)
    (terminal : JunctionInterval w.length ending.length)
    (outerBegin : outer.start = left.length + floor.length + 3)
    (terminalBegin : terminal.start = outer.start + (before ++ [last]).length + 1)
    (route : outer.RayProjection terminal layout)
    (routeStart : route.host 0 = Fin.last (before ++ [last]).length) :
    DescentWithinFloorWindow w := by
  obtain ⟨pos⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.east] ++ valleyLabels ending)
    left floor [] (before ++ [last]) (by simpa [valleyLabels,List.append_assoc] using read)
  have ⟨suffix⟩ := (pos.unmarked_floor_suffix layout (by simp)).resolve_left opening
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  have descentStart : outer = pos.d := by
    apply same_start_same_interval
    have noMarks := pos.cEnd
    have floorEnd := pos.bEnd
    have rise := pos.cBeg
    have beginFloor := pos.bStart
    have atDescent := pos.dBeg
    simp only [List.length_nil] at noMarks
    omega
  subst outer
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
    (turn := .east) (post := valleyLabels ending) (by simpa [descentPrefix,List.append_assoc] using read)
  obtain ⟨endingRun,endingAt,terminalReads⟩ := ray_interval_of_append (w := w)
    (pre := descentPrefix ++ [Junction.east]) (rays := ending) (post := [])
    (by simpa [descentPrefix,List.append_assoc] using read)
  have terminalEq : terminal = endingRun := by
    apply same_start_same_interval
    simp only [List.length_append,List.length_singleton] at endingAt
    omega
  subst terminal
  have terminalStart : endingRun.start = finalEast.val+1 := by simp [endingAt,finalAt]
  have outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val := descentEnd.trans finalAt.symm
  exact descentWithinFloorWindow_of_projected_positions layout pos suffix endingRun route routeStart
    finalKind outerEnd terminalStart terminalReads markedEnding read

end MapFolding.GluingCandidate

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

/-- A marked E-W-E-E valley whose opening has no floor match and whose terminal run projects
through the preceding descent in some static fold. -/
def UnmarkedAscentProjectedTerminalDescent (w : List Junction) : Prop :=
  ∃ (left floor before : List Ray) (last : Ray) (ending : List Ray),
    left ≠ [] ∧ ending ≠ [] ∧ (¬ ∃ v, Arrangable 0 v left.reverse floor) ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending ∧
    ∃ (first : Bool) (layout : TunnelWallOrder first w.get)
      (outer : JunctionInterval w.length (before ++ [last]).length)
      (terminal : JunctionInterval w.length ending.length),
      outer.start = left.length + floor.length + 3 ∧ terminal.start = outer.start + (before ++ [last]).length + 1 ∧
      ∃ route : outer.RayProjection terminal layout, route.host 0 = Fin.last (before ++ [last]).length

theorem UnmarkedAscentProjectedTerminalDescent.accepted {w : List Junction}
    (shape : UnmarkedAscentProjectedTerminalDescent w) :
    solveWordCached w = true := by
  obtain ⟨left,floor,before,last,ending,_,markedEnding,opening,read,first,layout,outer,terminal,
    outerBegin,terminalBegin,route,routeStart⟩ := shape
  exact (descentWithinFloorWindow_of_projected_unmarked_ascent layout left floor before last ending
    markedEnding read opening outer terminal outerBegin terminalBegin route routeStart).accepted

theorem UnmarkedAscentProjectedTerminalDescent.accepted_either_direction {w : List Junction}
    (shape : UnmarkedAscentProjectedTerminalDescent w ∨
      UnmarkedAscentProjectedTerminalDescent (reverseWord w)) : solveWordCached w = true := by
  rcases shape with forward | backward
  · exact forward.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

end MapFolding.GluingCandidate
