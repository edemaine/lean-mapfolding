import MapFolding.TerminalDeparture

/-! Restrict a departure to retained columns of a shortened word. -/

namespace MapFolding

namespace TunnelWallOrder

/-- Retained column pairs preserve tunnel containment when their walls
keep their relative order. -/
theorem inside_iff_of_retained_walls
    {n m : Nat} {first shorterFirst : Bool} {word : Fin n → Junction}
    {shortWord : Fin m → Junction} {layout : TunnelWallOrder first word}
    {shorter : TunnelWallOrder shorterFirst shortWord}
    {col : Fin (m+1) → Fin (n+1)}
    (compares : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2))
    (p q : Fin (m+1)) :
    InsideTunnel (wallInterval shorter.wallRank p) (wallInterval shorter.wallRank q) ↔
      InsideTunnel (wallInterval layout.wallRank (col p)) (wallInterval layout.wallRank (col q)) := by
  simp only [InsideTunnel,wallInterval]
  exact (compares (false,q) (false,p)).and (compares (true,p) (true,q))

end TunnelWallOrder

namespace JunctionInterval

/-- Restrict a departure when both ray runs move by the same offset and
the retained columns keep their relative order. -/
def TerminalDeparture.restrict
    {n m : Nat} {first shorterFirst : Bool} {word : Fin n → Junction} {shortWord : Fin m → Junction}
    {layout : TunnelWallOrder first word} {shorter : TunnelWallOrder shorterFirst shortWord}
    {right ending : List RayMatching.Ray}
    {outer : JunctionInterval n right.length} {terminal : JunctionInterval n ending.length}
    {shortOuter : JunctionInterval m right.length} {shortTerminal : JunctionInterval m ending.length}
    {east : Fin n} {shortEast : Fin m}
    (departure : TerminalDeparture outer terminal layout east)
    {d : Nat} (outerAt : shortOuter.start+d = outer.start)
    (terminalAt : shortTerminal.start+d = terminal.start)
    (eastAt : shortEast.val+d = east.val)
    {col : Fin (m+1) → Fin (n+1)}
    (outerCols : ∀ i, col (shortOuter.gap i) = outer.gap i)
    (terminalCols : ∀ i, col (shortTerminal.gap i) = terminal.gap i)
    (eastCol : col shortEast.castSucc = east.castSucc)
    (compares : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) :
    TerminalDeparture shortOuter shortTerminal shorter shortEast where
  edge := departure.edge
  route :=
    { host := departure.route.host
      contains := by
        intro p
        change InsideTunnel (wallInterval shorter.wallRank (shortTerminal.gap (p.castLE (Nat.succ_le_succ departure.edge.isLt.le))))
          (wallInterval shorter.wallRank (shortOuter.gap (departure.route.host p)))
        apply (TunnelWallOrder.inside_iff_of_retained_walls compares _ _).mpr
        rw [outerCols,terminalCols]
        exact departure.route.contains p
      follows := by
        intro j
        rcases departure.route.follows j with same | ⟨k,side,slots⟩
        · exact Or.inl same
        refine Or.inr ⟨k,?_,slots⟩
        change (outer.start+k.val)%2 = (terminal.start+j.val)%2 at side
        change (shortOuter.start+k.val)%2 = (shortTerminal.start+j.val)%2
        omega }
  start := departure.start
  finish := departure.finish
  matchPrefix := departure.matchPrefix
  page := by
    have h := departure.page
    change (terminal.start+departure.edge.val)%2 = east.val%2 at h
    change (shortTerminal.start+departure.edge.val)%2 = shortEast.val%2
    omega
  outside := by
    intro inside
    have kept := (TunnelWallOrder.inside_iff_of_retained_walls compares _ _).mp inside
    rw [eastCol,← shortTerminal.gap_succ,terminalCols,terminal.gap_succ] at kept
    exact departure.outside kept

/-- The gap immediately before a departure fits within the ascent's east turn. -/
theorem TerminalDeparture.before_inside_ascent
    {n : Nat} {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}
    {right ending : List RayMatching.Ray} {outer : JunctionInterval n right.length}
    {terminal : JunctionInterval n ending.length} {east : Fin n}
    (departure : TerminalDeparture outer terminal layout east)
    (eastKind : word east = .east) (outerAt : outer.start = east.val+1) :
    InsideTunnel (wallInterval layout.wallRank (terminal.junction departure.edge).castSucc)
      (wallInterval layout.wallRank east.castSucc) := by
  have contained := departure.route.contains (Fin.last departure.edge.val)
  have depAt : (terminal.takePrefix departure.edge.val departure.edge.isLt.le).gap
      (Fin.last departure.edge.val) = (terminal.junction departure.edge).castSucc := Fin.ext rfl
  have rightAt : outer.gap 0 = east.succ := Fin.ext outerAt
  rw [ContainsGap,departure.finish,depAt,rightAt] at contained
  have step := layout.step east
  rw [eastKind] at step
  exact ⟨step.1.trans contained.1,contained.2.trans step.2⟩

end JunctionInterval
end MapFolding
