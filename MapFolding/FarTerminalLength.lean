import MapFolding.FarTerminalFloorBoundary

/-! Count the terminal rays consumed by two traversals of the descent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

private theorem UnmarkedAscentExteriorData.length_before_departure
    {w : List Junction} (d : UnmarkedAscentExteriorData w) :
    (d.before ++ [d.last]).length ≤ d.departure.edge.val := by
  let prefixRun := d.terminal.takePrefix d.departure.edge.val d.departure.edge.isLt.le
  have traverses : d.pos.d.ReachesFarEnd prefixRun d.layout :=
    ⟨d.departure.edge.val,le_rfl,prefixRun.takePrefix_all ▸ d.departure.route,
      d.departure.start,d.departure.finish⟩
  have rays (j : Fin (d.before ++ [d.last]).length) :
      (w.get (d.pos.d.junction j)).switchWalls = true := by
    rw [d.pos.readD]
    cases (d.before ++ [d.last]).get j <;> rfl
  exact (traverses.outer_length_le_ray_count rays).trans (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _))

private theorem UnmarkedAscentExteriorData.length_of_terminal_return
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry anchor : Fin w.length} {separation : Nat}
    (gap : (d.terminal.junction d.departure.edge).val+separation ≤ reentry.val)
    (laterMatch : (d.before ++ [d.last]).length ≤ anchor.val-1-reentry.val)
    (beforeAnchor : reentry < anchor) :
    2*(d.before ++ [d.last]).length+separation+2 ≤ d.ending.length := by
  have earlier := d.length_before_departure
  have endAt := d.terminal_finishes_word
  have bound := anchor.isLt
  have order : reentry.val < anchor.val := beforeAnchor
  change d.terminal.start+d.departure.edge.val+separation ≤ reentry.val at gap
  omega

/-- The two copies, two departures and the far re-entry require this
many terminal rays. Odd descents leave at least one intervening ray. -/
theorem UnmarkedAscentExteriorData.length_of_far_terminal_return
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry anchor : Fin w.length}
    (afterDeparture : d.terminal.junction d.departure.edge < reentry)
    (beforeAnchor : reentry < anchor) (entryPage : reentry.val%2 = d.finalEast.val%2)
    (laterMatch : (d.before ++ [d.last]).length ≤ anchor.val-1-reentry.val) :
    2*(d.before ++ [d.last]).length+3+(d.before ++ [d.last]).length%2 ≤ d.ending.length := by
  have gap : (d.terminal.junction d.departure.edge).val+(1+(d.before ++ [d.last]).length%2) ≤ reentry.val := by
    have order : (d.terminal.junction d.departure.edge).val < reentry.val := afterDeparture
    have phase := d.departure.page
    have begins := d.pos.dBeg
    have ends := d.outerEnd
    omega
  have length := d.length_of_terminal_return gap laterMatch beforeAnchor
  omega

/-- A far re-entry matching the floor cannot immediately follow the
original departure. The folded side then gives a stronger length bound. -/
theorem FarTerminalFloorRay.length_of_terminal_return
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry anchor : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry)
    (afterDeparture : d.terminal.junction d.departure.edge < reentry)
    (beforeAnchor : reentry < anchor) (entryPage : reentry.val%2 = d.finalEast.val%2)
    (laterMatch : (d.before ++ [d.last]).length ≤ anchor.val-1-reentry.val) :
    2*(d.before ++ [d.last]).length+4+((d.before ++ [d.last]).length+1)%2 ≤ d.ending.length := by
  let border := d.terminal.junction d.departure.edge
  let t := wallInterval d.layout.wallRank
  have later : border.val < reentry.val := afterDeparture
  have notNext : reentry.val ≠ border.val+1 := by
    intro consecutive
    have borderRay : (w.get border).switchWalls = true := by
      rw [show border = d.terminal.junction d.departure.edge from rfl,d.terminalReads]
      cases d.ending.get d.departure.edge <;> rfl
    have outer := d.departure.before_inside_ascent d.pos.vKind d.pos.dBeg
    have apart := disjoint_of_leaving_host d.layout outer d.departure.outside
      (ray_tunnels_disjoint d.layout borderRay)
    have eq : reentry.castSucc = border.succ := Fin.ext consecutive
    have between := pair.insideAfter
    rw [eq] at between
    have width : (t cut.succ).1 < (t cut.succ).2 := d.layout.ordered _
    rcases apart with below | above
    · exact Nat.lt_asymm ((between.2.trans below).trans pair.insideAscent.1) width
    · exact Nat.lt_asymm ((pair.insideAscent.2.trans above).trans between.1) width
  have gap : border.val+(2+((d.before ++ [d.last]).length+1)%2) ≤ reentry.val := by
    have page := d.departure.page
    change border.val%2 = d.pos.v.val%2 at page
    have begins := d.pos.dBeg
    have ends := d.outerEnd
    omega
  have length := d.length_of_terminal_return gap laterMatch beforeAnchor
  omega

end MapFolding.GluingCandidate
