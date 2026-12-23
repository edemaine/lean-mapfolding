import MapFolding.ValleyThirdTurnStatic
import MapFolding.TerminalDepartureTransport

/-! A retained floor gap inside the ascent cannot be an exterior entry. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

/-- If the shortcut begins inside the ascent and retains the old floor
suffix, any exterior entry of the shorter floor lies before the shortcut. -/
theorem floor_entry_precedes_shortcut
    {w reduced : List Junction} {first shorterFirst : Bool}
    {floor shortFloor right shortRight : List Ray}
    {layout : TunnelWallOrder first w.get} {shorter : TunnelWallOrder shorterFirst reduced.get}
    {b : JunctionInterval w.length floor.length} {c : JunctionInterval w.length right.length}
    {shortB : JunctionInterval reduced.length shortFloor.length} {shortC : JunctionInterval reduced.length shortRight.length}
    {opening west east : Fin w.length} {shortOpening shortWest shortEast : Fin reduced.length}
    (suffix : UnmarkedFloorSuffix b c layout opening west east)
    (newSuffix : UnmarkedFloorSuffix shortB shortC shorter shortOpening shortWest shortEast)
    {cut : Fin w.length}
    (cutInside : InsideTunnel (wallInterval layout.wallRank cut.castSucc) (wallInterval layout.wallRank east.castSucc))
    (cutOrder : cut < suffix.entry)
    (westShift : shortWest.val+(suffix.entry.val-cut.val) = west.val)
    {col : Fin (reduced.length+1) → Fin (w.length+1)}
    (location : ∀ p, (col p).val = if p.val ≤ cut.val then p.val else p.val + (suffix.entry.val-cut.val))
    (eastCol : col shortEast.castSucc = east.castSucc)
    (compares : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) :
    newSuffix.entry.val < cut.val := by
  let d := suffix.entry.val-cut.val
  have order : cut.val < suffix.entry.val := cutOrder
  by_contra! later
  have endNew := newSuffix.finish
  have atNew := newSuffix.entryAt
  have hi : newSuffix.entry.val ≤ shortWest.val := by omega
  have retainedInside : InsideTunnel (wallInterval layout.wallRank (col newSuffix.entry.castSucc))
      (wallInterval layout.wallRank east.castSucc) := by
    rcases Nat.eq_or_lt_of_le later with same | after
    · have seam : col newSuffix.entry.castSucc = cut.castSucc := Fin.ext (by
        rw [location]
        change (if newSuffix.entry.val ≤ cut.val then newSuffix.entry.val else newSuffix.entry.val+d) = cut.val
        rw [ite_eq_left same.ge,same])
      rw [seam]
      exact cutInside
    · let p : Fin (suffix.rays.length+1) := ⟨newSuffix.entry.val-cut.val-1, by
        have := suffix.finish
        have := suffix.entryAt
        omega⟩
      have atSuffix : col newSuffix.entry.castSucc = suffix.floor.gap p := Fin.ext (by
        rw [location,ite_eq_right (show ¬ newSuffix.entry.castSucc.val ≤ cut.val from after.not_ge)]
        change newSuffix.entry.val+d = suffix.floor.start+(newSuffix.entry.val-cut.val-1)
        have := suffix.entryAt
        dsimp only [d]
        omega)
      rw [atSuffix]
      exact suffix.inside p
  have newInside : InsideTunnel (wallInterval shorter.wallRank newSuffix.entry.castSucc)
      (wallInterval shorter.wallRank shortEast.castSucc) :=
    (inside_iff_of_retained_walls compares _ _).mpr (eastCol.symm ▸ retainedInside)
  have exposed := newSuffix.outside
  cases side : (reduced.get newSuffix.entry).switchWalls <;>
    simp only [side,InsideTunnel,wallInterval] at exposed newInside <;>
    have ordered := shorter.ordered newSuffix.entry.castSucc <;>
    omega


/-- An east shortcut that retains exactly the old floor suffix forces an
opening match when its left column is already inside the ascent. -/
theorem arrangable_of_retained_floor_suffix
    {w reduced : List Junction} {first shorterFirst : Bool}
    {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get} (shorter : TunnelWallOrder shorterFirst reduced.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {cut : Fin w.length} (ordered : cut < suffix.entry)
    (cutInside : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank pos.v.castSucc))
    {newLeft : List Ray} (atCut : newLeft.length = cut.val)
    (read : reduced = valleyLabels newLeft ++ [Junction.east] ++ valleyLabels suffix.rays ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (col : Fin (reduced.length+1) → Fin (w.length+1))
    (location : ∀ p, (col p).val = if p.val ≤ cut.val then p.val else p.val + (suffix.entry.val-cut.val))
    (compares : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) :
    ∃ net, Arrangable 0 net newLeft.reverse suffix.rays := by
  obtain ⟨newPos⟩ := three_turn_ray_positions (w := reduced) (trailing := [Junction.east] ++ valleyLabels ending)
    newLeft suffix.rays [] (before ++ [last]) (by simpa [valleyLabels,List.append_assoc] using read)
  rcases newPos.unmarked_floor_suffix shorter (by simp) with fit | existsSuffix
  · exact fit
  obtain ⟨newSuffix⟩ := existsSuffix
  have cutOrder : cut.val < suffix.entry.val := ordered
  have bStart := newPos.bStart
  have bEnd := newPos.bEnd
  have westShift : newPos.u.val+(suffix.entry.val-cut.val) = pos.u.val := by
    have atEntry := suffix.entryAt
    have finish := suffix.finish
    omega
  have oldAscend : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  have newAscend : newPos.u.val+1 = newPos.v.val := newPos.cBeg.symm.trans (by simpa using newPos.cEnd)
  have eastCol : col newPos.v.castSucc = pos.v.castSucc := by
    apply Fin.ext
    rw [location]
    change (if newPos.v.val ≤ cut.val then newPos.v.val else newPos.v.val+(suffix.entry.val-cut.val)) = pos.v.val
    rw [ite_eq_right (by omega)]
    omega
  have earlier := floor_entry_precedes_shortcut suffix newSuffix cutInside ordered westShift location eastCol compares
  have offset := newSuffix.offset
  have entryAt := newSuffix.entryAt
  omega

end MapFolding.GluingCandidate
