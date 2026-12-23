import MapFolding.OpeningReturnAscent
import MapFolding.OpeningReturnOpposite

/-! Identify a retained ray when an opening-return shortcut is obstructed. -/

namespace MapFolding

open JunctionInterval TunnelWallOrder RayMatching StackAssembly

namespace TunnelWallOrder

/-- The two tunnels of a cut lie inside the two tunnels of the reference
cut, in either orientation. -/
def JoinsTunnelInteriors
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (cut reference : Fin n) : Prop :=
  let t := wallInterval layout.wallRank
  (InsideTunnel (t cut.castSucc) (t reference.castSucc) ∧ InsideTunnel (t cut.succ) (t reference.succ)) ∨
    (InsideTunnel (t cut.castSucc) (t reference.succ) ∧ InsideTunnel (t cut.succ) (t reference.castSucc))

/-- Nesting the two tunnel pairs composes regardless of their orientation. -/
theorem JoinsTunnelInteriors.trans
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {cut middle outer : Fin n}
    (near : layout.JoinsTunnelInteriors cut middle)
    (far : layout.JoinsTunnelInteriors middle outer) :
    layout.JoinsTunnelInteriors cut outer := by
  let t := wallInterval layout.wallRank
  have trans {a b c : Fin (n+1)} (h : InsideTunnel (t a) (t b)) (g : InsideTunnel (t b) (t c)) :
      InsideTunnel (t a) (t c) := ⟨g.1.trans h.1,h.2.trans g.2⟩
  rcases near with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases far with ⟨c,d⟩ | ⟨c,d⟩
  · exact Or.inl ⟨trans a c,trans b d⟩
  · exact Or.inr ⟨trans a c,trans b d⟩
  · exact Or.inr ⟨trans a d,trans b c⟩
  · exact Or.inl ⟨trans a d,trans b c⟩

/-- A cut joining the interiors of the two disjoint tunnels of a ray
must itself be a ray. -/
theorem JoinsTunnelInteriors.isRay
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {cut reference : Fin n}
    (joins : layout.JoinsTunnelInteriors cut reference)
    (ray : (word reference).switchWalls = true) : (word cut).switchWalls = true := by
  have separated := ray_tunnels_disjoint layout ray
  have orderLeft := layout.ordered cut.castSucc
  have orderRight := layout.ordered cut.succ
  have step := layout.step cut
  cases h : word cut
  · rfl
  · rfl
  all_goals
    simp only [h,Junction.switchWalls,TunnelStep] at step ⊢
    rcases joins with ⟨left,right⟩ | ⟨left,right⟩ <;> rcases separated with lo | hi <;>
      simp only [InsideTunnel,BelowTunnel,wallInterval] at * <;> omega

end TunnelWallOrder

namespace GluingCandidate

/-- The opening exit joins the interiors of the terminal departure in
the same traversal direction. -/
theorem opening_exit_joins_departure
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (aligned : TerminalDepartureAlignment layout suffix.entry (terminal.junction edge))
    (j : Fin left.reverse.length)
    (exitPage : (terminal.junction edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (atPort : (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).castSucc)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ) :
    layout.JoinsTunnelInteriors ((reverseRayRun left pos.a).junction j).rev (terminal.junction edge) := by
  let edgeCut := terminal.junction edge
  let exit := (reverseRayRun left pos.a).junction j
  let t := wallInterval layout.wallRank
  have held := atPort
  have crosses := (opening_ray_matches_departure_of_return pos suffix intervals terminalLater entryRay departureRay
    aligned j exitPage held leaves).1
  have port := (reversed_tail_boundary intervals.tail intervals.prior layout intervals.tailAt intervals.priorAt
    entryRay departureRay aligned.page aligned.inner aligned.innerPhase).1
  have portGap : (reverseRayRun intervals.tailRays intervals.tail).gap
      (Fin.last intervals.tailRays.reverse.length) = edgeCut.rev.castSucc := Fin.ext port
  rw [ContainsGap,portGap] at held
  change InsideTunnel (t exit.castSucc.rev) (t edgeCut.rev.castSucc.rev) at held
  change InsideTunnel (t exit.succ.rev) (t edgeCut.rev.succ.rev) at crosses
  exact Or.inl ⟨by simpa only [Fin.rev_succ,Fin.rev_rev] using crosses,
    by simpa only [Fin.rev_castSucc,Fin.rev_rev] using held⟩

/-- An opening return either contracts in the direction determined by its
balance or has an obstructing retained ray on the same page. The ray is
before the opening exit or after the terminal departure. -/
theorem opening_return_shortens_or_has_crossing_ray
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : floorProjection.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0)
    (j : Fin left.reverse.length)
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix j.val j.isLt.le) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (exitPage : (terminal.junction departure.edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ)
    :
    let cut := ((reverseRayRun left pos.a).junction j).rev
    let equal := balance intervals.priorRays = balance (left.reverse.take j.val)
    let turn := if equal then Junction.east else Junction.west
    let reduced := w.take cut.val ++ turn :: w.drop (suffix.entry.val+1)
    let large := if equal then cut else suffix.entry
    let small := if equal then suffix.entry.succ else cut.castSucc
    (reduced.length < w.length ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) ∧
      (equal → (MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
        MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) ∧
      (equal → ∃ net, Arrangable 0 net (left.take cut.val).reverse suffix.rays)) ∨
    ∃ k : Fin w.length, (k.val+1 < cut.val ∨ (terminal.junction departure.edge).val+1 < k.val) ∧
      k.val%2 = suffix.entry.val%2 ∧ (w.get k).switchWalls = true ∧
      layout.JoinsTunnelInteriors k large ∧
      layout.JoinsTunnelInteriors k (terminal.junction departure.edge) ∧
      ¬ InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank small) ∧
      ¬ InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank small) ∧
      ∃ a b, let e := link w.get k a
        Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (b,suffix.entry.succ)).val := by
  classical
  let cut := ((reverseRayRun left pos.a).junction j).rev
  let edge := terminal.junction departure.edge
  let t := wallInterval layout.wallRank
  have entryRay : (w.get suffix.entry).switchWalls = true :=
    (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr (by simp [intervals.prefixRead])
  have departureRay : (w.get edge).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have later : pos.e.val < terminal.start := by
    have floorStart := pos.bBeg
    have floorEnd := pos.bEnd
    have ascentStart := pos.cBeg
    have ascend := pos.cEnd
    have descentStart := pos.dBeg
    omega
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  have joinsEntry : layout.JoinsTunnelInteriors suffix.entry edge := Or.inr ⟨aligned.outer,aligned.inner⟩
  have joinsExit := opening_exit_joins_departure pos suffix intervals later entryRay departureRay aligned
    j exitPage (finish ▸ openingProjection.contains (Fin.last j.val)) leaves
  have cutPage : cut.val%2 = suffix.entry.val%2 := by
    let exit := (reverseRayRun left pos.a).junction j
    have edgeFits := edge.isLt
    have exitFits := exit.isLt
    have readPage : edge.rev.val%2 = exit.val%2 := exitPage
    have originalPage : edge.val%2 = suffix.entry.val%2 := aligned.page
    simp only [Fin.val_rev] at readPage
    change exit.rev.val%2 = _
    simp only [Fin.val_rev]
    omega
  have strictlyOutside {k : Fin w.length} (retained : k < cut ∨ edge < k)
      (page : k.val%2 = suffix.entry.val%2) : k.val+1 < cut.val ∨ edge.val+1 < k.val := by
    have departurePage : edge.val%2 = suffix.entry.val%2 := aligned.page
    rcases retained with before | after
    · have lt : k.val < cut.val := before
      exact Or.inl (by omega)
    · have lt : edge.val < k.val := after
      exact Or.inr (by omega)
  have cutBeforeEntry : cut < suffix.entry := by
    have cutIndex : cut = pos.a.junction (j.cast List.length_reverse).rev := by
      change ((reverseRayRun left pos.a).junction j).rev = _
      rw [reverseRayRun_junction,Fin.rev_rev]
    have atOpening := pos.aEnd
    have edgeFits := ((j.cast List.length_reverse).rev).isLt
    have startAt := suffix.entryAt
    have offset := suffix.offset
    have floorAt := pos.bBeg
    change cut.val < suffix.entry.val
    rw [cutIndex]
    change pos.a.start+((j.cast List.length_reverse).rev).val < suffix.entry.val
    omega
  have entryBeforeEdge : suffix.entry < edge := by
    have startAt := suffix.entryAt
    have floorEnd := suffix.finish
    have ascentStart := pos.cBeg
    have ascentEnd := pos.cEnd
    have descentStart := pos.dBeg
    change suffix.entry.val < terminal.start+departure.edge.val
    omega
  obtain ⟨_,_,_,_,outerBalanced,outerUnbalanced⟩ := opening_return_geometry pos suffix intervals later
    entryRay departureRay aligned floorProjection start short j openingProjection joinHost finish exitPage leaves
  dsimp only
  by_cases equal : balance intervals.priorRays = balance (left.reverse.take j.val)
  · have shortWord :
        (w.take cut.val ++ (if balance intervals.priorRays = balance (left.reverse.take j.val)
          then Junction.east else Junction.west) :: w.drop (suffix.entry.val+1)) =
        w.take cut.val ++ Junction.east :: w.drop (suffix.entry.val+1) :=
      congrArg (fun turn => w.take cut.val ++ turn :: w.drop (suffix.entry.val+1)) (ite_eq_left equal)
    rw [shortWord]
    simp only [ite_eq_left equal]
    have cutRay : (w.get cut).switchWalls = true := by
      have readCut := reverseRayRun_read left pos.a pos.readA j
      change (w.get cut).reverseTurn = _ at readCut
      rw [← Junction.switchWalls_reverseTurn,readCut]
      cases left.reverse.get j <;> rfl
    by_cases obstruction : ∃ k : Fin w.length, (k < cut ∨ edge < k) ∧
        k.val%2 = suffix.entry.val%2 ∧ layout.JoinsTunnelInteriors k cut ∧
        ¬ InsideTunnel (t k.castSucc) (t suffix.entry.succ) ∧
        ¬ InsideTunnel (t k.succ) (t suffix.entry.succ)
    · obtain ⟨k,retained,page,bridge,left,right⟩ := obstruction
      have castDistinct : k.castSucc ≠ suffix.entry.succ := by
        intro same
        have index : k.val = suffix.entry.val+1 := congrArg Fin.val same
        omega
      have succDistinct : k.succ ≠ suffix.entry.succ := by
        intro same
        have idx := Fin.succ_injective _ same
        exact retained.elim (fun early => (early.trans cutBeforeEntry).ne idx)
          (fun late => (entryBeforeEdge.trans late).ne' idx)
      obtain ⟨a,b,cross⟩ := exists_crossing_of_bridge_outside_small_tunnel layout castDistinct succDistinct
        (ray_tunnels_disjoint layout cutRay).symm (outerBalanced.mp equal) bridge.symm left right
      refine Or.inr ⟨k,strictlyOutside retained page,page,bridge.isRay cutRay,bridge,bridge.trans joinsExit,left,right,a,b,?_⟩
      dsimp only at cross ⊢
      simpa only [Alternates,
        Nat.min_comm (layout.wallRank (b,suffix.entry.succ)).val (layout.wallRank (b,cut.castSucc)).val,
        Nat.max_comm (layout.wallRank (b,suffix.entry.succ)).val (layout.wallRank (b,cut.castSucc)).val] using cross
    · have clear (k : Fin w.length) (external : k < cut ∨ edge < k)
          (page : k.val%2 = suffix.entry.val%2) (bridge : layout.JoinsTunnelInteriors k cut) :
          InsideTunnel (t k.castSucc) (t suffix.entry.succ) ∨
            InsideTunnel (t k.succ) (t suffix.entry.succ) := by
        by_contra! blocked
        exact obstruction ⟨k,external,page,bridge,blocked.1,blocked.2⟩
      obtain ⟨shorter,folded,lift,fit⟩ := reduce_balanced_opening_return_of_outer_rays read pos suffix
        terminal finalKind outerEnd terminalStart terminalReads departure intervals floorProjection start short j
        openingProjection joinHost finish exitPage leaves equal clear
      exact Or.inl ⟨shorter,folded,fun _ => lift,fun _ => fit⟩
  · have shortWord :
        (w.take cut.val ++ (if balance intervals.priorRays = balance (left.reverse.take j.val)
          then Junction.east else Junction.west) :: w.drop (suffix.entry.val+1)) =
        w.take cut.val ++ Junction.west :: w.drop (suffix.entry.val+1) :=
      congrArg (fun turn => w.take cut.val ++ turn :: w.drop (suffix.entry.val+1)) (ite_eq_right equal)
    rw [shortWord]
    simp only [ite_eq_right equal]
    by_cases obstruction : ∃ k : Fin w.length, (k < cut ∨ edge < k) ∧
        k.val%2 = suffix.entry.val%2 ∧ layout.JoinsTunnelInteriors k suffix.entry ∧
        ¬ InsideTunnel (t k.castSucc) (t cut.castSucc) ∧
        ¬ InsideTunnel (t k.succ) (t cut.castSucc)
    · obtain ⟨k,retained,page,bridge,left,right⟩ := obstruction
      have castDistinct : k.castSucc ≠ cut.castSucc := by
        intro same
        have idx := Fin.castSucc_injective _ same
        exact retained.elim (fun early => early.ne idx)
          (fun late => ((cutBeforeEntry.trans entryBeforeEdge).trans late).ne' idx)
      have succDistinct : k.succ ≠ cut.castSucc := by
        intro same
        have index : k.val+1 = cut.val := congrArg Fin.val same
        have samePage := page.trans cutPage.symm
        omega
      obtain ⟨a,b,cross⟩ := exists_crossing_of_bridge_outside_small_tunnel layout castDistinct succDistinct
        (ray_tunnels_disjoint layout entryRay) (outerUnbalanced equal) bridge left right
      exact Or.inr ⟨k,strictlyOutside retained page,page,bridge.isRay entryRay,bridge,bridge.trans joinsEntry,left,right,a,b,cross⟩
    · have clear (k : Fin w.length) (retained : k < cut ∨ suffix.entry < k)
          (page : k.val%2 = cut.val%2) (bridge : layout.JoinsTunnelInteriors k suffix.entry) :
          InsideTunnel (t k.castSucc) (t cut.castSucc) ∨ InsideTunnel (t k.succ) (t cut.castSucc) := by
        have external : k < cut ∨ edge < k := by
          rcases retained with before | after
          · exact Or.inl before
          · have inside {p : Fin (w.length+1)} (h : InsideTunnel (t p) (t suffix.entry.castSucc)) :
                InsideTunnel (t p) (t edge.succ) := ⟨aligned.outer.1.trans h.1,h.2.trans aligned.outer.2⟩
            exact Or.inr (cut_entering_departure_tunnel_is_after_departure pos suffix terminal
              finalKind outerEnd terminalStart terminalReads departure after
              (bridge.elim (fun h => Or.inl (inside h.1)) (fun h => Or.inr (inside h.2))))
        by_contra! blocked
        exact obstruction ⟨k,external,page.trans cutPage,bridge,blocked.1,blocked.2⟩
      obtain ⟨shorter,folded⟩ := reduce_unbalanced_opening_return pos suffix intervals later entryRay
        departureRay aligned floorProjection start short j openingProjection joinHost finish exitPage leaves equal clear
      exact Or.inl ⟨shorter,folded,fun h => (equal h).elim,fun h => (equal h).elim⟩

end GluingCandidate
end MapFolding
