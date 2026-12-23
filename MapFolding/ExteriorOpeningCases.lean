import MapFolding.TerminalDescentReentry
import MapFolding.OpeningTailMatch
import MapFolding.UniformRayMatch
import MapFolding.UnmarkedAscentExteriorCompleteness

/-! Continue an exhausted exterior floor projection across the opening turn. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly AlternatingRayContraction

/-- A continuation past the floor can reach the terminal end, cover the
opening run before that end, or return through an opening ray. A return
either gives a shorter accepted word or identifies a crossing ray. -/
def ExteriorOpeningCases {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (floorProjection : (reverseRayRun d.intervals.tailRays d.intervals.tail).RayProjection
      (reverseRayRun d.intervals.priorRays d.intervals.prior) d.layout.reverse) : Prop :=
  let outer := reverseRayRun d.intervals.tailRays d.intervals.tail
  let opening := reverseRayRun d.left d.pos.a
  let initial := floorProjection.host (Fin.last d.intervals.priorRays.reverse.length)
  let border := d.terminal.junction d.departure.edge
  let marker := if tunnelPhase d.first w.get d.suffix.entry.castSucc then Ray.north else Ray.south
  (∃ count ≤ d.left.reverse.length, ∃ near far : List Ray, ∃ net : Int,
    let opened := (d.left.reverse.take count).map Ray.reflectRows
    d.intervals.tailRays = near ++ far ∧ far ≠ [] ∧ Arrangable 0 net near d.intervals.priorRays.reverse ∧
    Arrangable (-net-marker.turn)
      (balance (d.intervals.priorRays.reverse ++ marker :: opened)-balance d.intervals.tailRays)
      far opened) ∨
  (∃ route : outer.RayProjection opening d.layout.reverse, route.host 0 = initial ∧
    ∀ p, route.host p ≠ 0) ∨
  ∃ j : Fin d.left.reverse.length,
    let cut := (opening.junction j).rev
    let equal := balance d.intervals.priorRays = balance (d.left.reverse.take j.val)
    let large := if equal then cut else d.suffix.entry
    let small := if equal then d.suffix.entry.succ else cut.castSucc
    ∃ route : outer.RayProjection (opening.takePrefix j.val j.isLt.le) d.layout.reverse,
      route.host 0 = initial ∧ (∀ p, route.host p ≠ 0) ∧
      route.host (Fin.last j.val) = Fin.last d.intervals.tailRays.reverse.length ∧
      border.rev.val%2 = (opening.junction j).val%2 ∧
      ¬ outer.ContainsGap d.layout.reverse (Fin.last d.intervals.tailRays.reverse.length) (opening.junction j).succ ∧
      ((let reduced := w.take cut.val ++ (if equal then Junction.east else Junction.west) ::
          w.drop (d.suffix.entry.val+1)
        reduced.length < w.length ∧ solveWordCached reduced = true ∧
          (equal → Ray.north ∈ d.left.reverse.take j.val ∧ Ray.south ∈ d.left.reverse.take j.val ∧
            ¬ (MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) ∧
            ¬ Arrangable 0 0 (d.left.drop cut.val).reverse d.suffix.prefixRays)) ∨
      ∃ k : Fin w.length,
        ((k.val+1 < cut.val ∧ HasEqualRayPairBetween w.get k cut) ∨
          (border.val+3 < k.val ∧ HasEqualRayPairBetween w.get border k ∧
            TerminalDescentReentryBefore d k.succ)) ∧
        k.val%2 = d.suffix.entry.val%2 ∧ (w.get k).switchWalls = true ∧
        d.layout.JoinsTunnelInteriors k large ∧ d.layout.JoinsTunnelInteriors k border ∧
        ¬ InsideTunnel (wallInterval d.layout.wallRank k.castSucc) (wallInterval d.layout.wallRank small) ∧
        ¬ InsideTunnel (wallInterval d.layout.wallRank k.succ) (wallInterval d.layout.wallRank small) ∧
        ∃ a b, let e := link w.get k a
          Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
            (d.layout.wallRank (b,cut.castSucc)).val (d.layout.wallRank (b,d.suffix.entry.succ)).val)

/-- Follow the opening rays and use the shorter-word induction for an
unobstructed opening return. -/
theorem UnmarkedAscentExteriorData.openingCases
    {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (smaller : ∀ v, v.length < w.length →
      FlatFoldable (Assignment.fromJunctions false v.get) → solveWordCached v = true)
    (noMatches : ¬ d.HasMatch)
    (floorProjection : (reverseRayRun d.intervals.tailRays d.intervals.tail).RayProjection
      (reverseRayRun d.intervals.priorRays d.intervals.prior) d.layout.reverse)
    (start : floorProjection.host 0 = Fin.last d.intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0) :
    ExteriorOpeningCases d floorProjection := by
  let outer := reverseRayRun d.intervals.tailRays d.intervals.tail
  let opening := reverseRayRun d.left d.pos.a
  let border := d.terminal.junction d.departure.edge
  have later : d.pos.e.val < d.terminal.start := by
    have := d.pos.bBeg
    have := d.pos.bEnd
    have := d.pos.cBeg
    have := d.pos.cEnd
    have := d.pos.dBeg
    have := d.outerEnd
    have := d.terminalStart
    omega
  have entryRay : (w.get d.suffix.entry).switchWalls = true :=
    (floor_entry_is_ray_iff_exterior_nonempty d.pos d.suffix).mpr (by simp [d.intervals.prefixRead])
  have departureRay : (w.get border).switchWalls = true := by
    rw [show border = d.terminal.junction d.departure.edge from rfl,d.terminalReads]
    cases d.ending.get d.departure.edge <;> rfl
  have aligned := terminal_departure_aligns_floor_entry d.layout d.pos d.suffix d.terminal d.finalKind
    d.outerEnd d.terminalStart d.terminalReads d.departure
  obtain ⟨count,within,route,joined,result⟩ := maximal_opening_projection_of_exhausted_exterior_floor
    d.pos d.suffix d.intervals later departureRay floorProjection short
  by_cases reached : ∃ p, route.host p = 0
  · obtain ⟨p,finish⟩ := reached
    have kept : p.val ≤ count := Nat.le_of_lt_succ p.isLt
    have shortened : p.val ≤ d.left.reverse.length := kept.trans within
    let clip : outer.RayProjection (opening.takePrefix p.val shortened) d.layout.reverse :=
      (route.takePrefix p.val kept).reindex rfl rfl rfl rfl
    have readClip (i : Fin (p.val+1)) :
        (clip.host i).val = (route.host (i.castLE (Nat.succ_le_succ kept))).val :=
      (route.takePrefix p.val kept).reindex_host_val rfl rfl rfl rfl i
    have atZero : clip.host 0 = floorProjection.host (Fin.last d.intervals.priorRays.reverse.length) := by
      apply Fin.ext
      rw [readClip,Fin.castLE_zero,joined]
    have atEnd : clip.host (Fin.last p.val) = 0 := by
      apply Fin.ext
      rw [readClip,show (Fin.last p.val).castLE (Nat.succ_le_succ kept) = p from Fin.ext rfl,finish]
    obtain ⟨near,far,net,split,nearFit,farFit⟩ := matched_tail_of_projection_through_opening
      d.pos d.suffix d.intervals later entryRay departureRay aligned floorProjection start short
      clip atZero.symm atEnd
    have farMarked : far ≠ [] := by
      intro empty
      have fits : Arrangable 0 net (d.ending.drop d.departure.edge.val) d.suffix.prefixRays.reverse := by
        have prefixRead : d.suffix.prefixRays.reverse = d.intervals.label :: d.intervals.priorRays.reverse := by
          simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using
            congrArg List.reverse d.intervals.prefixRead
        rw [d.intervals.continues,prefixRead,split,empty,List.append_nil]
        exact .matchRay (gap := []) rfl nearFit
      exact noMatches (Or.inr (Or.inl (MatchedTerminalDeparture.of_matched_extension d.layout d.pos d.suffix
        d.terminal d.finalKind d.outerEnd d.terminalStart d.terminalReads d.departure fits d.read)))
    exact Or.inl ⟨p.val,shortened,near,far,net,split,farMarked,nearFit,farFit⟩
  push Not at reached
  rcases result with rfl | ⟨j,rfl,exits⟩
  · let full : outer.RayProjection opening d.layout.reverse := opening.takePrefix_all ▸ route
    have hosts (p : Fin (d.left.reverse.length+1)) : full.host p = route.host p := by
      dsimp only [full]
    exact Or.inr (Or.inl ⟨full,(hosts 0).trans joined,fun p => hosts p ▸ reached p⟩)
  rcases exits with ⟨atEnd,_⟩ | ⟨finish,page,leaves⟩
  · exact (reached _ atEnd).elim
  refine Or.inr (Or.inr ⟨j,route,joined,reached,finish,page,leaves,?_⟩)
  rcases opening_return_shortens_or_has_crossing_ray d.read d.pos d.suffix d.terminal d.finalKind
      d.outerEnd d.terminalStart d.terminalReads d.departure d.intervals floorProjection start short
      j route joined.symm finish page leaves with shortened | crossing
  · obtain ⟨len,folded,lift,arranged⟩ := shortened
    refine Or.inl ⟨len,smaller _ len ?_,?_⟩
    · exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mpr
        ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mp folded)
    · intro equal
      let cut := (opening.junction j).rev
      obtain ⟨net,fit⟩ := arranged equal
      have noOpening : ¬ Arrangable 0 0 (d.left.drop cut.val).reverse d.suffix.prefixRays := by
        intro openingFit
        have combined := openingFit.append (by simpa only [Int.neg_zero] using fit)
        rw [← List.reverse_append,List.take_append_drop,d.suffix.split] at combined
        exact noMatches (Or.inl ⟨net,combined⟩)
      have noUniform : ¬ ∃ r, ∀ b ∈ d.left.reverse.take j.val, b = r := by
        rintro ⟨r,uniform⟩
        have preFit := arrangable_of_uniform_rays r uniform equal.symm
        have atLast : outer.ContainsGap d.layout.reverse (Fin.last d.intervals.tailRays.reverse.length)
            (opening.junction j).castSucc := finish ▸ route.contains (Fin.last j.val)
        have sameLabel := (opening_ray_matches_departure_of_return d.pos d.suffix d.intervals
          later entryRay departureRay aligned j page atLast leaves).2
        have readCut := reverseRayRun_read d.left d.pos.a d.pos.readA j
        have label : (d.left.reverse.get j).junction = d.intervals.label.junction := by
          have depart := List.drop_eq_getElem_cons d.departure.edge.isLt
          rw [d.intervals.continues] at depart
          have reads := d.terminalReads d.departure.edge
          change (w.get cut).reverseTurn = (d.left.reverse.get j).junction at readCut
          change w.get cut = w.get border at sameLabel
          have readDeparture : d.intervals.label = d.ending.get d.departure.edge := (List.cons.inj depart).1
          rw [sameLabel,show border = _ from rfl,reads,← readDeparture] at readCut
          exact readCut.symm.trans (by cases d.intervals.label <;> rfl)
        have sameRay : d.left.reverse.get j = d.intervals.label := by
          generalize d.left.reverse.get j = a at label ⊢
          generalize d.intervals.label = b at label ⊢
          cases a <;> cases b <;> cases label <;> rfl
        have cutAt : cut.val = d.left.length-(j.val+1) := by
          change ((reverseRayRun d.left d.pos.a).junction j).rev.val = _
          rw [reverseRayRun_junction,Fin.rev_rev]
          change d.pos.a.start + ((j.cast List.length_reverse).rev).val = _
          simp only [d.pos.aStart,Fin.val_rev,Fin.val_cast,Nat.zero_add]
        have removed : (d.left.drop cut.val).reverse = d.left.reverse.take j.val ++ [d.intervals.label] := by
          have size : d.left.length-cut.val = j.val+1 := by
            rw [cutAt]
            have length := j.isLt
            simp only [List.length_reverse] at length
            omega
          rw [List.reverse_drop,size,List.take_succ_eq_append_getElem j.isLt,← sameRay]
          rfl
        have single : Arrangable (-0) 0 [d.intervals.label] [d.intervals.label] :=
          .matchRay (gap := []) rfl (.done rfl)
        have combined := preFit.append single
        apply noOpening
        rw [removed]
        exact (congrArg (Arrangable 0 0 (d.left.reverse.take j.val ++ [d.intervals.label]))
          d.intervals.prefixRead.symm).mp combined
      refine ⟨?_,?_,fun h => noMatches (Or.inr (lift equal h)),noOpening⟩
      · by_contra absent
        apply noUniform
        refine ⟨Ray.south,fun b mem => ?_⟩
        cases b
        · exact (absent mem).elim
        · rfl
      · by_contra absent
        apply noUniform
        refine ⟨Ray.north,fun b mem => ?_⟩
        cases b
        · rfl
        · exact (absent mem).elim
  · obtain ⟨k,location,kPage,kRay,largeBridge,bridge,kLeft,kRight,links⟩ := crossing
    refine Or.inr ⟨k,?_,kPage,kRay,largeBridge,bridge,kLeft,kRight,links⟩
    rcases location with early | late
    · have joins := opening_exit_joins_departure d.pos d.suffix d.intervals later entryRay departureRay
        aligned j page (finish ▸ route.contains (Fin.last j.val)) leaves
      have cutPage : (opening.junction j).rev.val%2 = border.val%2 := by
        have exitFits := (opening.junction j).isLt
        have borderFits := border.isLt
        change border.rev.val%2 = (opening.junction j).val%2 at page
        simp only [Fin.val_rev] at page ⊢
        omega
      exact Or.inl ⟨early,d.opening_bridges_repeat (by exact Nat.lt_of_succ_lt early)
        (d.opening_cut_before_turn j) (kPage.trans (aligned.page.symm.trans cutPage.symm)) bridge joins⟩
    · have later : border < k := Nat.lt_of_succ_lt late
      have page := aligned.page.trans kPage.symm
      exact Or.inr ⟨d.terminal_bridge_at_least_four_later later page bridge,
        d.terminal_bridge_repeats later page bridge,d.reentry_by_terminal_bridge later page bridge⟩

end MapFolding.GluingCandidate
