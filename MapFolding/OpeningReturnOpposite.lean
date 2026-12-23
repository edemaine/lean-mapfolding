import MapFolding.OpeningReturnBalance
import MapFolding.OpeningReturnWord

/-! Contract an opening return whose balance reverses the turn direction. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching

/-- An unbalanced opening return contracts to a west turn in the original
traversal when the retained bridge rays clear that turn. -/
theorem reduce_unbalanced_opening_return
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
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : floorProjection.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0)
    (j : Fin left.reverse.length)
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix j.val j.isLt.le) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (exitPage : (terminal.junction edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ)
    (unequal : balance intervals.priorRays ≠ balance (left.reverse.take j.val))
    (clearBridge : let cut := ((reverseRayRun left pos.a).junction j).rev
      ∀ k : Fin w.length, (k < cut ∨ suffix.entry < k) → k.val%2 = cut.val%2 →
      ((InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank suffix.entry.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank suffix.entry.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank suffix.entry.succ) ∧
          InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank suffix.entry.castSucc))) →
      InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank cut.castSucc) ∨
        InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank cut.castSucc)) :
    let cut := ((reverseRayRun left pos.a).junction j).rev
    let reduced := w.take cut.val ++ Junction.west :: w.drop (suffix.entry.val+1)
    reduced.length < w.length ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) := by
  let exit := (reverseRayRun left pos.a).junction j
  let cut := exit.rev
  let reduced := w.take cut.val ++ Junction.west :: w.drop (suffix.entry.val+1)
  obtain ⟨_,nested,balanced,phase,_,outerNested⟩ := opening_return_geometry pos suffix intervals terminalLater
    entryRay departureRay aligned floorProjection start short j openingProjection joinHost finish exitPage leaves
  have innerNested := nested.resolve_left (fun west => unequal (balanced.mpr west))
  have step : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank suffix.entry.succ) :=
    outerNested unequal
  have exits : (w.get cut).switchWalls = true := by
    have read := reverseRayRun_read left pos.a pos.readA j
    change (w.get cut).reverseTurn = _ at read
    rw [← Junction.switchWalls_reverseTurn,read]
    cases left.reverse.get j <;> rfl
  have ordered : cut < suffix.entry := by
    have read : cut = pos.a.junction (j.cast List.length_reverse).rev := by
      change exit.rev = _
      rw [show exit = _ from reverseRayRun_junction left pos.a j,Fin.rev_rev]
    have beforeOpening : cut.val < pos.e.val := by
      rw [read]
      have rayFits := ((j.cast List.length_reverse).rev).isLt
      have openingAt := pos.aEnd
      change pos.a.start+((j.cast List.length_reverse).rev).val < pos.e.val
      omega
    have afterOpening : pos.e.val ≤ suffix.entry.val := by
      have startAt := suffix.entryAt
      have offset := suffix.offset
      have floorAt := pos.bBeg
      omega
    exact beforeOpening.trans_le afterOpening
  have page : cut.val%2 = suffix.entry.val%2 := by
    have eFits := (terminal.junction edge).isLt
    have xFits := exit.isLt
    change (terminal.junction edge).rev.val%2 = exit.val%2 at exitPage
    simp only [Fin.val_rev] at exitPage
    simp only [cut,Fin.val_rev]
    have origPage := aligned.page
    omega
  have order := exists_order_of_nested_return_word layout ordered page exits entryRay innerNested
    step phase.symm clearBridge
  have cutLt : cut.val < suffix.entry.val := ordered
  have inWord := suffix.entry.isLt
  refine ⟨?_,?_⟩
  · change reduced.length < w.length
    simp only [reduced,List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  · dsimp only at order
    rw [List.ofFn_get] at order
    obtain ⟨shorter,_⟩ := order
    exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨shorter⟩

end MapFolding.GluingCandidate
