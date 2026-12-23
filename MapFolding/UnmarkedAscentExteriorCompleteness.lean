import MapFolding.ExteriorTerminalProjection

/-! Reduce completeness for a marked four-turn valley to its exterior floor traversal. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

/-- An E-W-E-E valley with an unmarked ascent and marked outer ray runs. -/
def UnmarkedAscentFourTurnValley (w : List Junction) : Prop :=
  ∃ (left floor before ending : List Ray) (last : Ray),
    left ≠ [] ∧ ending ≠ [] ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending

/-- The positions and wall order at a terminal departure from an
unmarked ascent. -/
structure UnmarkedAscentExteriorData (w : List Junction) where
  left : List Ray
  floor : List Ray
  before : List Ray
  ending : List Ray
  last : Ray
  markedOpening : left ≠ []
  first : Bool
  layout : TunnelWallOrder first w.get
  pos : ThreeTurnRayPositions w left floor [] (before ++ [last])
  suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v
  terminal : JunctionInterval w.length ending.length
  finalEast : Fin w.length
  finalKind : w.get finalEast = Junction.east
  outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val
  terminalStart : terminal.start = finalEast.val+1
  terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction
  departure : TerminalDeparture pos.d terminal layout pos.v
  intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays
  read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
    valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending

/-- The opening run matches the floor, or the terminal run has a complete match. -/
def UnmarkedAscentExteriorData.HasMatch {w : List Junction} (d : UnmarkedAscentExteriorData w) : Prop :=
  (∃ net, Arrangable 0 net d.left.reverse d.floor) ∨
    MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w

theorem UnmarkedAscentExteriorData.HasMatch.accepted {w : List Junction}
    {d : UnmarkedAscentExteriorData w} (matched : d.HasMatch) : solveWordCached w = true := by
  rcases matched with ⟨net,fit⟩ | terminal | window
  · rw [d.read]
    exact solveWordCached_of_arranged_unmarked_ascent_terminal d.first d.left d.floor d.before
      d.last d.ending d.markedOpening fit
  · exact terminal.accepted
  · exact window.accepted

/-- A static fold in which an exterior floor projection stops before
reaching the terminal endpoint. -/
def UnmarkedAscentExteriorStop (w : List Junction) : Prop :=
  ∃ d : UnmarkedAscentExteriorData w, ExteriorTerminalStops d.layout d.intervals

private theorem ExteriorTerminalStops.tail_nonempty
    {n : Nat} {first : Bool} {word : Fin n → Junction} {ending : List Ray}
    {layout : TunnelWallOrder first word} {entry : Fin n}
    {terminal : JunctionInterval n ending.length} {edge : Fin ending.length} {floorPrefix : List Ray}
    {intervals : TerminalExteriorIntervals (word := word) entry terminal edge floorPrefix}
    (stops : ExteriorTerminalStops layout intervals) : intervals.tailRays ≠ [] := by
  intro empty
  have zero : Fin.last intervals.tailRays.reverse.length = 0 := by
    apply Fin.ext
    simp only [empty,List.reverse_nil,List.length_nil,Fin.val_last,Fin.val_zero]
  rcases stops with ⟨route,start,short⟩ | ⟨j,route,start,short,_⟩
  · exact short 0 (start.trans zero)
  · exact short 0 (start.trans zero)

/-- The only remaining case for this valley has a longer terminal run
and a static exterior projection stopping short of the terminal end. -/
theorem solveWordCached_or_exterior_stop_of_unmarked_ascent
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (markedOpening : left ≠ []) (markedEnding : ending ≠ [])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true ∨
      ((before ++ [last]).length+1 < ending.length ∧ UnmarkedAscentExteriorStop w) := by
  by_cases opening : ∃ v, Arrangable 0 v left.reverse floor
  · obtain ⟨v,fit⟩ := opening
    rw [read]
    exact Or.inl (solveWordCached_of_arranged_unmarked_ascent_terminal first left floor before last ending
      markedOpening fit)
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  obtain ⟨pos⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.east] ++ valleyLabels ending)
    left floor [] (before ++ [last]) (by simpa [valleyLabels,List.append_assoc] using read)
  have ⟨suffix⟩ := (pos.unmarked_floor_suffix layout (by simp)).resolve_left opening
  let descentPrefix := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
    valleyLabels (before ++ [last])
  have descentEnd : pos.d.start+(before ++ [last]).length = descentPrefix.length := by
    have starts := pos.dBeg
    have west := pos.bEnd
    have beginFloor := pos.bStart
    have ascentStart := pos.cBeg
    have ascentEnd := pos.cEnd
    simp only [List.length_nil,Nat.add_zero] at ascentEnd
    simp only [descentPrefix,valleyLabels,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  obtain ⟨finalEast,finalAt,finalKind⟩ := turn_at_append (w := w) (pre := descentPrefix)
    (turn := Junction.east) (post := valleyLabels ending) (by simpa [descentPrefix,List.append_assoc] using read)
  obtain ⟨terminal,terminalAt,terminalReads⟩ := ray_interval_of_append (w := w)
    (pre := descentPrefix ++ [Junction.east]) (rays := ending) (post := [])
    (by simpa [descentPrefix,List.append_assoc] using read)
  have terminalStart : terminal.start = finalEast.val+1 := by simp [terminalAt,finalAt]
  have outerEnd := descentEnd.trans finalAt.symm
  rcases solveWordCached_or_terminal_departure_of_unmarked_ascent layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads markedEnding read with accepted | departed
  · exact Or.inl accepted
  obtain ⟨departure⟩ := departed
  rcases solveWordCached_or_departure_stops_on_exterior_floor layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads departure read with accepted | stopped
  · exact Or.inl accepted
  · obtain ⟨intervals,stops⟩ := stopped
    have enough : (before ++ [last]).length ≤ departure.edge.val := by
      let clipped := terminal.takePrefix departure.edge.val departure.edge.isLt.le
      have reaches : pos.d.ReachesFarEnd clipped layout :=
        ⟨departure.edge.val,le_rfl,clipped.takePrefix_all ▸ departure.route,departure.start,departure.finish⟩
      have rays (j : Fin (before ++ [last]).length) : (w.get (pos.d.junction j)).switchWalls = true := by
        rw [pos.readD]
        cases (before ++ [last]).get j <;> rfl
      exact (reaches.outer_length_le_ray_count rays).trans (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _))
    have count := congrArg List.length intervals.continues
    have extra := List.length_pos_of_ne_nil stops.tail_nonempty
    simp only [List.length_drop,List.length_cons] at count
    exact Or.inr ⟨by omega, ⟨⟨left,floor,before,ending,last,markedOpening,first,layout,pos,suffix,terminal,finalEast,
      finalKind,outerEnd,terminalStart,terminalReads,departure,intervals,read⟩,stops⟩⟩

/-- Completeness for an unmarked ascent when the terminal run has at most
one more ray than the preceding descent. -/
theorem solveWordCached_complete_of_short_terminal_descent
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (markedOpening : left ≠ []) (markedEnding : ending ≠ [])
    (short : ending.length ≤ (before ++ [last]).length+1)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true :=
  (solveWordCached_or_exterior_stop_of_unmarked_ascent markedOpening markedEnding read folded).resolve_right
    fun ⟨long,_⟩ => long.not_ge short

theorem UnmarkedAscentFourTurnValley.exterior_stop_of_rejected {w : List Junction}
    (shape : UnmarkedAscentFourTurnValley w) {first : Bool}
    (folded : FlatFoldable (Assignment.fromJunctions first w.get))
    (rejected : solveWordCached w ≠ true) :
    UnmarkedAscentExteriorStop w := by
  obtain ⟨left,floor,before,ending,last,markedOpening,markedEnding,read⟩ := shape
  exact ((solveWordCached_or_exterior_stop_of_unmarked_ascent
    markedOpening markedEnding read folded).resolve_left rejected).2

theorem UnmarkedAscentFourTurnValley.exterior_stop_either_direction_of_rejected {w : List Junction}
    (shape : UnmarkedAscentFourTurnValley w ∨ UnmarkedAscentFourTurnValley (reverseWord w))
    {first : Bool} (folded : FlatFoldable (Assignment.fromJunctions first w.get))
    (rejected : solveWordCached w ≠ true) :
    UnmarkedAscentExteriorStop w ∨ UnmarkedAscentExteriorStop (reverseWord w) := by
  rcases shape with forward | back
  · exact Or.inl (forward.exterior_stop_of_rejected folded rejected)
  · have foldedBack := (flatFoldable_iff_reverseWord first w).mp folded
    have rejectedBack : solveWordCached (reverseWord w) ≠ true := by
      rw [solveWordCached_reverseWord]
      exact rejected
    exact Or.inr (back.exterior_stop_of_rejected foldedBack rejectedBack)

end MapFolding.GluingCandidate
