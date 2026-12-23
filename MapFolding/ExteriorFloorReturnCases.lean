import MapFolding.ExteriorFloorReturnReduction
import MapFolding.ExteriorOpeningCases

/-! Record the matched prefix or shortcut at a stopping exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A stopped exterior projection supplies either a matched proper prefix
of the terminal descent or a floor return. A floor return gives a crossing
ray or a shorter accepted word with an earlier exterior entry and neither terminal match. -/
def UnmarkedAscentExteriorFloorCases (w : List Junction) : Prop :=
  ∃ d : UnmarkedAscentExteriorData w,
    let outer := reverseRayRun d.intervals.tailRays d.intervals.tail
    let prior := reverseRayRun d.intervals.priorRays d.intervals.prior
    let border := d.terminal.junction d.departure.edge
    (∃ route : outer.RayProjection prior d.layout.reverse,
      route.host 0 = Fin.last d.intervals.tailRays.reverse.length ∧ (∀ p, route.host p ≠ 0) ∧
      ExteriorOpeningCases d route ∧
      ∃ kept rest, d.ending = kept ++ rest ∧ rest ≠ [] ∧
        MatchedTerminalDeparture
          (valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++ [Junction.west,Junction.east] ++
            valleyLabels (d.before ++ [d.last]) ++ [Junction.east] ++ valleyLabels kept)) ∨
    ∃ j : Fin d.intervals.priorRays.reverse.length,
      let cut := (prior.junction j).rev
      ∃ route : outer.RayProjection (prior.takePrefix j.val j.isLt.le) d.layout.reverse,
        route.host 0 = Fin.last d.intervals.tailRays.reverse.length ∧ (∀ p, route.host p ≠ 0) ∧
        route.host (Fin.last j.val) = Fin.last d.intervals.tailRays.reverse.length ∧
        cut.val%2 = border.val%2 ∧
        InsideTunnel (wallInterval d.layout.wallRank cut.castSucc) (wallInterval d.layout.wallRank border.castSucc) ∧
        w.get cut ≠ w.get border ∧
        ∃ r : Ray, balance (d.intervals.priorRays.reverse.take j.val) = r.turn ∧
          ((let reduced := w.take cut.val ++ r.junction :: w.drop (d.suffix.entry.val+1)
            reduced.length < w.length ∧ solveWordCached reduced = true ∧
            ¬ (MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) ∧
            ∃ next : UnmarkedAscentExteriorData reduced, next.suffix.entry.val < cut.val ∧
              ExteriorTerminalStops next.layout next.intervals) ∨
            ∃ k : Fin w.length, (k < cut ∨ border < k) ∧ k.val%2 = d.suffix.entry.val%2 ∧
              d.layout.JoinsTunnelInteriors k border ∧
              ∃ a b, let e := link w.get k a
                Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
                  (d.layout.wallRank (b,cut.castSucc)).val
                  (d.layout.wallRank (!b,d.suffix.entry.succ)).val)

/-- Apply the shorter-word induction hypothesis to a floor shortcut.
Either terminal match in the shortened word would lift to the original. -/
theorem UnmarkedAscentExteriorStop.floorCases {w : List Junction}
    (stop : UnmarkedAscentExteriorStop w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (rejected : solveWordCached w ≠ true)
    (noMatch : ¬ (MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w)) :
    UnmarkedAscentExteriorFloorCases w := by
  obtain ⟨d,stop⟩ := stop
  refine ⟨d,?_⟩
  rcases stop with ⟨route,start,short⟩ | ⟨j,route,start,short,finish,page,inside,opposite⟩
  · exact Or.inl ⟨route,start,short,d.openingCases smaller noMatch route start short,
      matched_prefix_of_exhausted_exterior_floor d.layout d.pos
      d.suffix d.terminal d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure d.intervals
      route start short⟩
  · obtain ⟨r,weight,outcome⟩ := reduce_exterior_floor_return d.read d.markedOpening d.pos d.suffix d.terminal
      d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure d.intervals j route start finish page
      inside opposite
    refine Or.inr ⟨j,route,start,short,finish,page,inside,opposite,r,weight,?_⟩
    rcases outcome with ⟨shorter,folded,lift,next⟩ | crossing
    · refine Or.inl ⟨shorter,smaller _ shorter ?_,fun h => noMatch (lift h),next.resolve_left rejected⟩
      exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mpr
        ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mp folded)
    · exact Or.inr crossing

end MapFolding.GluingCandidate
