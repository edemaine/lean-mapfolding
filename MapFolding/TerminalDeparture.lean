import MapFolding.TerminalDescentProjection

/-! Track the terminal ray that first leaves the enclosing ascent tunnel. -/

namespace MapFolding.JunctionInterval

open RayMatching TunnelWallOrder

/-- If the preceding descent starts just after an east turn and stays in its
outer tunnel, any terminal ray that escapes past the first host must also
leave that outer tunnel. -/
theorem terminal_ray_leaves_ascent_tunnel
    {n a b : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {terminal : JunctionInterval n b}
    (layout : TunnelWallOrder first word)
    {east : Fin n} (isEast : word east = .east) (afterEast : outer.start = east.val+1)
    (marked : 0 < a) (afterOuter : outer.start+a ≤ terminal.start)
    (route : outer.RayProjection terminal layout)
    {edge : Fin n} (edgeAt : edge.val = terminal.start+b)
    (edgeRay : (word edge).switchWalls = true)
    (finish : route.host (Fin.last b) = 0)
    (freePage : edge.val%2 ≠ (outer.junction ⟨0,marked⟩).val%2)
    (leaves : ¬ outer.ContainsGap layout 0 edge.succ) :
    edge.val%2 = east.val%2 ∧
      ¬ InsideTunnel (wallInterval layout.wallRank edge.succ)
        (wallInterval layout.wallRank east.castSucc) := by
  have samePage : edge.val%2 = east.val%2 := by
    change edge.val%2 ≠ (outer.start+0)%2 at freePage
    omega
  refine ⟨samePage, ?_⟩
  have turn : (word east).switchWalls = false := by rw [isEast]; rfl
  have beforeEdge : east < edge := by change east.val < edge.val; omega
  have port : outer.gap 0 = east.succ := Fin.ext (by change outer.start+0 = east.val+1; omega)
  have endGap : terminal.gap (Fin.last b) = edge.castSucc := Fin.ext edgeAt.symm
  have before : InsideTunnel (wallInterval layout.wallRank edge.castSucc)
      (wallInterval layout.wallRank east.succ) := by
    simpa only [ContainsGap, finish, endGap, port] using route.contains (Fin.last b)
  have beforeOuter : InsideTunnel (wallInterval layout.wallRank edge.castSucc)
      (wallInterval layout.wallRank east.castSucc) := by
    have inner := layout.turn_inner_inside east turn
    simp only [turnInner,turnOuter,isEast,ite_true] at inner
    exact ⟨inner.1.trans before.1, before.2.trans inner.2⟩
  intro afterInside
  have stays := layout.ray_stays_in_turn_inner beforeEdge.ne samePage.symm turn edgeRay
    (by simpa only [turnOuter,isEast,ite_true] using beforeOuter)
    (by simpa only [turnOuter,isEast,ite_true] using afterInside)
  apply leaves
  simpa only [ContainsGap,port,turnInner,isEast,ite_true] using stays.mp
    (by simpa only [turnInner,isEast,ite_true] using before)

/-- The first departure from the host run follows a prefix that matches
the entire reversed host run with zero boundary balances. -/
theorem terminal_prefix_matches_before_departure
    {n : Nat} {first : Bool} {word : Fin n → Junction} {right ending : List Ray}
    (outer : JunctionInterval n right.length) (terminal : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (right.get j).junction)
    (terminalReads : ∀ j, word (terminal.junction j) = (ending.get j).junction)
    (marked : 0 < right.length)
    {east : Fin n} (eastKind : word east = .east)
    (outerEnd : outer.start+right.length = east.val) (terminalAt : terminal.start = east.val+1)
    {k : Nat} {within : k ≤ ending.length}
    (route : outer.RayProjection (terminal.takePrefix k within) layout)
    (start : route.host 0 = Fin.last right.length) (finish : route.host (Fin.last k) = 0)
    (edge : Fin ending.length) (edgeAt : edge.val = k)
    (freePage : (terminal.junction edge).val%2 ≠ (outer.junction ⟨0,marked⟩).val%2)
    (leaves : ¬ outer.ContainsGap layout 0 (terminal.junction edge).succ) :
    Arrangable 0 0 right.reverse (ending.take k) := by
  have departureAt : terminal.start+k = (terminal.junction edge).val := by
    change terminal.start+k = terminal.start+edge.val
    rw [edgeAt]
  clear edgeAt
  have count : k = (ending.take k).length := (List.length_take_of_le within).symm
  generalize prefixEq : ending.take k = followed at count ⊢
  subst k
  let clipped := terminal.takePrefix followed.length within
  let departure := terminal.junction edge
  have clippedReads (j : Fin followed.length) : word (clipped.junction j) = (followed.get j).junction := by
    rw [show clipped.junction j = terminal.junction (j.castLE within) from rfl, terminalReads]
    congr 1
    have agree : followed[j.val] = (ending.take followed.length)[j.val]'(prefixEq.symm ▸ j.isLt) := by
      apply List.getElem_of_eq
      exact prefixEq.symm
    exact List.getElem_take.symm.trans agree.symm
  have depAt : clipped.start+followed.length = departure.val := departureAt
  have edgeRay : (word departure).switchWalls = true := by
    change (word (terminal.junction edge)).switchWalls = true
    rw [terminalReads]
    cases ending.get edge <;> rfl
  have held : outer.ContainsGap layout 0 departure.castSucc := by
    have last := route.contains (Fin.last followed.length)
    change outer.ContainsGap layout (route.host (Fin.last followed.length)) (clipped.gap (Fin.last followed.length)) at last
    simpa only [finish, show clipped.gap (Fin.last followed.length) = departure.castSucc from Fin.ext depAt]
      using last
  have separated := disjoint_of_leaving_host layout held leaves (ray_tunnels_disjoint layout edgeRay)
  have exterior := layout.wall_outside_of_disjoint_or_enclosing (separated.imp id Or.inl)
  have parity : outer.start%2 ≠ departure.val%2 := by
    change departure.val%2 ≠ (outer.start+0)%2 at freePage
    omega
  have sameBalance := RayProjection.balance_of_backward_projection_from_east_at_exit outer clipped layout
    outerReads clippedReads marked eastKind outerEnd terminalAt depAt parity
    (fun a => (exterior a).imp (·.le) (·.le)) route start finish
  have fit := RayProjection.arrangable_of_reaches_far_end outer clipped layout outerReads clippedReads
    outerEnd terminalAt eastKind ⟨followed.length, le_rfl, route, start, finish⟩
  simpa only [balance_reverse, sameBalance, sub_self] using fit

/-- The part of the terminal run up to its first exit from the host run. -/
structure TerminalDeparture
    {n : Nat} {first : Bool} {word : Fin n → Junction} {right ending : List Ray}
    (outer : JunctionInterval n right.length) (terminal : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word) (east : Fin n) where
  edge : Fin ending.length
  route : outer.RayProjection (terminal.takePrefix edge.val edge.isLt.le) layout
  start : route.host 0 = Fin.last right.length
  finish : route.host (Fin.last edge.val) = 0
  matchPrefix : Arrangable 0 0 right.reverse (ending.take edge.val)
  page : (terminal.junction edge).val%2 = east.val%2
  outside : ¬ InsideTunnel (wallInterval layout.wallRank (terminal.junction edge).succ)
    (wallInterval layout.wallRank east.castSucc)

/-- A maximal terminal projection either covers the entire terminal run
or matches the entire host run and exits on the central east turn's page. -/
theorem terminal_projection_or_departure
    {n : Nat} {first : Bool} {word : Fin n → Junction} {right ending : List Ray}
    (outer : JunctionInterval n right.length) (terminal : JunctionInterval n ending.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (right.get j).junction)
    (terminalReads : ∀ j, word (terminal.junction j) = (ending.get j).junction)
    (marked : 0 < right.length)
    {east finalEast : Fin n} (eastKind : word east = .east) (finalKind : word finalEast = .east)
    (outerAt : outer.start = east.val+1) (outerEnd : outer.start+right.length = finalEast.val)
    (terminalAt : terminal.start = finalEast.val+1) :
    (∃ route : outer.RayProjection terminal layout, route.host 0 = Fin.last right.length) ∨
      Nonempty (TerminalDeparture outer terminal layout east) := by
  have aRays (j : Fin right.length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases right.get j <;> rfl
  have bRays (j : Fin ending.length) : (word (terminal.junction j)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get j <;> rfl
  obtain ⟨k,within,route,start,full | ⟨edge,edgeAt,finish,page,leaves⟩⟩ :=
    exists_maximal_projection_from_east outer terminal layout marked aRays bRays
      finalKind outerEnd terminalAt
  · subst k
    exact Or.inl ⟨route, start⟩
  · have fits := terminal_prefix_matches_before_departure outer terminal layout outerReads terminalReads
      marked finalKind outerEnd terminalAt route start finish edge edgeAt page leaves
    have atEdge : (terminal.junction edge).val = terminal.start+k := congrArg (terminal.start + ·) edgeAt
    have ⟨side, exterior⟩ := terminal_ray_leaves_ascent_tunnel
      (terminal := terminal.takePrefix k within) layout eastKind outerAt marked
      (by change outer.start+right.length ≤ terminal.start; omega)
      route (edge := terminal.junction edge) atEdge (bRays edge) finish page leaves
    subst k
    exact Or.inr ⟨⟨edge, route, start, finish, fits, side, exterior⟩⟩

end MapFolding.JunctionInterval
