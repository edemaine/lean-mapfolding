import MapFolding.ExteriorFloorReturnReduction
import MapFolding.ExteriorOpeningCases
import MapFolding.ExteriorFloorTerminalComposition

/-! Record the matched prefix or shortcut at a stopping exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly AlternatingRayContraction

/-- After contracting all unobstructed floor returns, the projection
uses up the floor or encounters a retained ray crossing its shortcut. -/
def UnmarkedAscentExteriorFloorCases (w : List Junction) : Prop :=
  ∃ v : List Junction, v.Sublist w ∧ (v.length < w.length → solveWordCached v = true) ∧
    ∃ d : UnmarkedAscentExteriorData v, ¬ d.HasMatch ∧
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
          v.get cut ≠ v.get border ∧
          ∃ r : Ray, balance (d.intervals.priorRays.reverse.take j.val) = r.turn ∧
            ExteriorFloorReturnStep d.layout cut d.suffix.entry border r ∧
            FloorShortcutExpansion v (v.take cut.val ++ r.junction :: v.drop (d.suffix.entry.val+1)) ∧
            ∃ k : Fin v.length,
              ((k < cut ∧ (k.val < d.pos.e.val ∨ HasEqualRayPairBetween v.get k cut)) ∨
                (border.val+3 < k.val ∧ HasEqualRayPairBetween v.get border k ∧
                  TerminalDescentReentryAtBridge d k ∧
                  ∀ reentry : Fin v.length, border < reentry → reentry < k →
                    reentry.val%2 = d.pos.v.val%2 → NearTerminalReturn d reentry k →
                    ExteriorFloorTerminalOutcome d cut reentry k r)) ∧
              k.val%2 = d.suffix.entry.val%2 ∧
              d.layout.JoinsTunnelInteriors k border ∧
              ∃ a b, let e := link v.get k a
                Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
                  (d.layout.wallRank (b,cut.castSucc)).val
                  (d.layout.wallRank (!b,d.suffix.entry.succ)).val

private theorem exterior_floor_cases_of
    {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (stop : ExteriorTerminalStops d.layout d.intervals)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (noMatches : ¬ d.HasMatch) :
    UnmarkedAscentExteriorFloorCases w := by
  have noMatch : ¬ (MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) :=
    fun h => noMatches (Or.inr h)
  rcases stop with ⟨route,start,short⟩ | ⟨j,route,start,short,finish,page,inside,opposite⟩
  · refine ⟨w,List.Sublist.refl _,fun lt => (Nat.lt_irrefl _ lt).elim,d,noMatches,Or.inl ?_⟩
    exact ⟨route,start,short,d.openingCases smaller noMatches route start short,
      matched_prefix_of_exhausted_exterior_floor d.layout d.pos
      d.suffix d.terminal d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure d.intervals
      route start short⟩
  · obtain ⟨r,weight,placement,expansion,outcome⟩ := reduce_exterior_floor_return d.read d.markedOpening d.pos d.suffix d.terminal
      d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure d.intervals j route start finish page
      inside opposite
    rcases outcome with ⟨shorter,keeps,_,lift,next⟩ | crossing
    · rcases next with opening | matched | ⟨next,earlier,stops,liftOpening⟩
      · exact (noMatches (Or.inl opening)).elim
      · exact (noMatch (Or.inl matched)).elim
      have noNext : ¬ next.HasMatch := by
        intro result
        exact noMatches (result.imp liftOpening lift)
      obtain ⟨v,sub,_,last,lastNoMatches,ends⟩ :=
        exterior_floor_cases_of next stops (fun v len folded => smaller v (len.trans shorter) folded) noNext
      refine ⟨v,sub.trans keeps,fun _ => smaller v (sub.length_le.trans_lt shorter) ?_,last,lastNoMatches,ends⟩
      exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mpr
        ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mp
          ((flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨last.layout⟩))
    · refine ⟨w,List.Sublist.refl _,fun lt => (Nat.lt_irrefl _ lt).elim,d,noMatches,Or.inr ?_⟩
      obtain ⟨k,location,kPage,bridge,links⟩ := crossing
      refine ⟨j,route,start,short,finish,page,inside,opposite,r,weight,placement,expansion,k,?_,kPage,bridge,links⟩
      have aligned := terminal_departure_aligns_floor_entry d.layout d.pos d.suffix d.terminal d.finalKind
        d.outerEnd d.terminalStart d.terminalReads d.departure
      rcases location with early | late
      · exact Or.inl ⟨early,d.earlier_floor_bridge_repeats early (d.floor_cut_before_west j)
          (kPage.trans (aligned.page.symm.trans page.symm)) bridge
          (d.floor_return_joins_departure j route finish inside)⟩
      · have page := aligned.page.trans kPage.symm
        refine Or.inr ⟨d.terminal_bridge_at_least_four_later late page bridge,
          d.terminal_bridge_repeats late page bridge,d.reentry_by_terminal_bridge late page bridge,?_⟩
        intro reentry later ordered reentryPage near
        exact near.compose_exterior_floor_return ordered reentryPage (page.symm.trans d.departure.page)
          later placement expansion inside smaller
termination_by d.suffix.entry.val
decreasing_by exact earlier

/-- Repeatedly contract clear floor returns. The shorter-word induction
accepts every strictly shortened result, and a match would lift back
through the removed floor blocks. -/
theorem UnmarkedAscentExteriorStop.floorCases {w : List Junction}
    (stop : UnmarkedAscentExteriorStop w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (noMatches : ∀ data : UnmarkedAscentExteriorData w, ¬ data.HasMatch) :
    UnmarkedAscentExteriorFloorCases w := by
  obtain ⟨d,stop⟩ := stop
  exact exterior_floor_cases_of d stop smaller (noMatches d)

end MapFolding.GluingCandidate
