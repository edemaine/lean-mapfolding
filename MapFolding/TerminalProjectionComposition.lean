import MapFolding.TerminalRayRunProjection
import MapFolding.ValleyThreeProjection

/-! Compose the floor and terminal projections through the preceding descent. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayProjection

/-- Project the reversed floor into the reversed terminal descent while both
runs are projected inside the first descent. Record the next ray
when the projection stops before the end of the floor. -/
theorem exists_nested_backward_projection_with_stop
    {n aLength bLength cLength : Nat} {first : Bool} {word : Fin n → Junction}
    {host : JunctionInterval n aLength} {terminal : JunctionInterval n bLength}
    {floor : JunctionInterval n cLength} {layout : TunnelWallOrder first word}
    (onTerminal : host.RayProjection terminal layout) (onFloor : host.RayProjection floor layout)
    (hostMarked : 0 < aLength) (terminalMarked : 0 < bLength)
    (hostRays : ∀ j, (word (host.junction j)).switchWalls = true)
    (terminalRays : ∀ j, (word (terminal.junction j)).switchWalls = true)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (terminalEnd : onTerminal.host (Fin.last bLength) = 0)
    (floorStart : onFloor.host 0 = 0) (floorEnd : onFloor.host (Fin.last cLength) = Fin.last aLength)
    {west edge : Fin n} (westKind : word west = .west)
    (atWest : terminal.start+bLength = west.val) (westBeforeFloor : west.val < floor.start)
    (incidentPage : (host.junction ⟨0,hostMarked⟩).val % 2 ≠ west.val % 2)
    (firstHost : host.gap 0 = west.succ)
    (starts : terminal.ContainsGap layout (Fin.last bLength) (floor.gap 0))
    {roof : Fin (n+1)}
    (terminalUnder : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank roof))
    (exterior : ¬ InsideTunnel (wallInterval layout.wallRank edge.succ) (wallInterval layout.wallRank roof))
    (atEdge : floor.start+cLength = edge.val) :
    ∃ k, ∃ within : k ≤ cLength, ∃ route : terminal.RayProjection (floor.takePrefix k within) layout,
      route.host 0 = Fin.last bLength ∧ route.host (Fin.last k) = 0 ∧
      (k = cLength ∨ ∃ cut : Fin cLength, cut.val = k ∧
        (floor.junction cut).val%2 ≠ (terminal.junction ⟨0,terminalMarked⟩).val%2 ∧
        ¬ terminal.ContainsGap layout 0 (floor.junction cut).succ) := by
  have stays (k : Nat) (strict : k < cLength)
      (route : terminal.RayProjection (floor.takePrefix k strict.le) layout)
      (start : route.host 0 = Fin.last bLength) (atLast : route.host (Fin.last k) = Fin.last bLength)
      (page : (terminal.start+bLength)%2 = (floor.junction ⟨k,strict⟩).val%2) :
      terminal.ContainsGap layout (Fin.last bLength) (floor.junction ⟨k,strict⟩).succ := by
    let j : Fin cLength := ⟨k,strict⟩
    let cut := floor.junction j
    have agrees (p : Fin (k+1)) :
        onTerminal.host (route.host p) = onFloor.host (p.castLE (Nat.succ_le_succ strict.le)) :=
      (onTerminal.comp route).host_eq_of_start (onFloor.takePrefix k strict.le) hostRays (by
        change onTerminal.host (route.host 0) = onFloor.host 0
        rw [start,terminalEnd,floorStart]) p
    have before : onFloor.host j.castSucc = 0 := by
      have same := (agrees (Fin.last k)).symm
      rw [atLast,terminalEnd] at same
      exact same
    have after : onFloor.host j.succ = 0 := by
      rcases onFloor.follows j with same | ⟨r,side,⟨src,_⟩ | ⟨src,_⟩⟩
      · exact same.trans before
      · have zero : r.val = 0 := congrArg Fin.val (src.symm.trans before)
        have eq : r = ⟨0,hostMarked⟩ := Fin.ext zero
        have crossingPage := side.trans page.symm
        rw [eq,atWest] at crossingPage
        exact (incidentPage crossingPage).elim
      · have zero := congrArg Fin.val (src.symm.trans before)
        simp at zero
    have leftIn : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
        (wallInterval layout.wallRank west.succ) := by
      have held := onFloor.contains j.castSucc
      simpa only [ContainsGap,before,firstHost,floor.gap_castSucc] using held
    have rightIn : InsideTunnel (wallInterval layout.wallRank cut.succ)
        (wallInterval layout.wallRank west.succ) := by
      have held := onFloor.contains j.succ
      simpa only [ContainsGap,after,firstHost,floor.gap_succ] using held
    have kind : (word west).switchWalls = false := by rw [westKind]; rfl
    have beforeCut : west.val < cut.val := by change west.val < floor.start+k; omega
    have different : Junction.west ≠ .east := by decide
    have bands := layout.ray_stays_in_turn_inner (Fin.ne_of_lt beforeCut) (atWest ▸ page)
      kind (floorRays j)
      (by simpa only [turnOuter,westKind,different,ite_false] using leftIn)
      (by simpa only [turnOuter,westKind,different,ite_false] using rightIn)
    have atPort : terminal.gap (Fin.last bLength) = west.castSucc := Fin.ext atWest
    have held := route.contains (Fin.last k)
    change terminal.ContainsGap layout (route.host (Fin.last k)) cut.castSucc at held
    simp only [ContainsGap,atLast,atPort] at held
    have source : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
        (wallInterval layout.wallRank (turnInner word west)) := by
      simpa only [turnInner,westKind,different,ite_false] using held
    simpa only [ContainsGap,atPort,turnInner,westKind,different,ite_false] using bands.mp source
  obtain ⟨k,within,route,start,stops⟩ := exists_maximal_backward_ray_projection terminal floor layout
    terminalMarked terminalRays (by omega) starts stays
  refine ⟨k,within,route,start,?_,?_⟩
  rcases stops with full | ⟨_,_,atFirst,_,_⟩
  · subst k
    change terminal.RayProjection floor layout at route
    let lastHost := route.host (Fin.last cLength)
    have agreement := (onTerminal.comp route).host_eq_of_start onFloor hostRays
      (by change onTerminal.host (route.host 0) = onFloor.host 0; rw [start,terminalEnd,floorStart])
      (Fin.last cLength)
    have notLast : lastHost ≠ Fin.last bLength := by
      intro eq
      change onTerminal.host lastHost = onFloor.host (Fin.last cLength) at agreement
      rw [eq,terminalEnd,floorEnd] at agreement
      have impossible := congrArg Fin.val agreement
      simp at impossible
      omega
    by_contra nonzero
    obtain ⟨neighbor,adj⟩ := terminal.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide))
      (Nat.pos_of_ne_zero (fun eq => nonzero (Fin.ext eq))) (Fin.lt_last_iff_ne_last.mpr notLast)
    have apart (i : Fin bLength) : terminal.junction i ≠ edge := by
      intro eq
      have positions := congrArg Fin.val eq
      change terminal.start+i.val = edge.val at positions
      have := i.isLt
      omega
    have atEnd : floor.gap (Fin.last cLength) = edge.castSucc := Fin.ext atEdge
    have held : terminal.ContainsGap layout lastHost edge.castSucc := atEnd ▸ route.contains (Fin.last cLength)
    rcases terminal.follows_ray_on_side layout terminalRays edge apart lastHost neighbor adj false held
        with here | moved
    · exact exterior ⟨(terminalUnder lastHost).1.trans here.1,here.2.trans (terminalUnder lastHost).2⟩
    · exact exterior ⟨(terminalUnder neighbor).1.trans moved.1,moved.2.trans (terminalUnder neighbor).2⟩
  · exact atFirst
  · rcases stops with full | ⟨cut,cutAt,_,page,leaves⟩
    · exact Or.inl full
    · exact Or.inr ⟨cut,cutAt,page,leaves⟩

/-- Project the reversed floor into the reversed terminal descent while both
runs are projected inside the first descent. -/
theorem exists_nested_backward_projection_at_exterior
    {n aLength bLength cLength : Nat} {first : Bool} {word : Fin n → Junction}
    {host : JunctionInterval n aLength} {terminal : JunctionInterval n bLength}
    {floor : JunctionInterval n cLength} {layout : TunnelWallOrder first word}
    (onTerminal : host.RayProjection terminal layout) (onFloor : host.RayProjection floor layout)
    (hostMarked : 0 < aLength) (terminalMarked : 0 < bLength)
    (hostRays : ∀ j, (word (host.junction j)).switchWalls = true)
    (terminalRays : ∀ j, (word (terminal.junction j)).switchWalls = true)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (terminalEnd : onTerminal.host (Fin.last bLength) = 0)
    (floorStart : onFloor.host 0 = 0) (floorEnd : onFloor.host (Fin.last cLength) = Fin.last aLength)
    {west edge : Fin n} (westKind : word west = .west)
    (atWest : terminal.start+bLength = west.val) (westBeforeFloor : west.val < floor.start)
    (incidentPage : (host.junction ⟨0,hostMarked⟩).val % 2 ≠ west.val % 2)
    (firstHost : host.gap 0 = west.succ)
    (starts : terminal.ContainsGap layout (Fin.last bLength) (floor.gap 0))
    {roof : Fin (n+1)}
    (terminalUnder : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank roof))
    (exterior : ¬ InsideTunnel (wallInterval layout.wallRank edge.succ) (wallInterval layout.wallRank roof))
    (atEdge : floor.start+cLength = edge.val) :
    ∃ k, ∃ within : k ≤ cLength, ∃ route : terminal.RayProjection (floor.takePrefix k within) layout,
      route.host 0 = Fin.last bLength ∧ route.host (Fin.last k) = 0 := by
  obtain ⟨k,within,route,start,finish,_⟩ := exists_nested_backward_projection_with_stop
    onTerminal onFloor hostMarked terminalMarked hostRays terminalRays floorRays
    terminalEnd floorStart floorEnd westKind atWest westBeforeFloor incidentPage firstHost starts
    terminalUnder exterior atEdge
  exact ⟨k,within,route,start,finish⟩

/-- A first forward crossing of the higher host is a first backward
crossing of the terminal host during the composed traversal. -/
theorem forward_crossing_retained_in_backward_projection
    {n aLength bLength cLength : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n aLength} {terminal : JunctionInterval n bLength}
    {floor : JunctionInterval n cLength} {layout : TunnelWallOrder first word}
    (up : outer.RayProjection terminal layout) (high : outer.RayProjection floor layout)
    {k : Nat} (within : k ≤ cLength) (low : terminal.RayProjection (floor.takePrefix k within) layout)
    (start : low.host 0 = Fin.last bLength) (finish : low.host (Fin.last k) = 0)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (sameStart : up.host (Fin.last bLength) = high.host 0)
    {i : Fin aLength} (hit : high.ForwardCrossing i) (before : hit.cut.val < k) :
    ∃ j, (low.firstCrossing start finish j).cut.castLE within = hit.cut := by
  let lift := fun p : Fin (k+1) => p.castLE (Nat.succ_le_succ within)
  have agree (p : Fin (k+1)) : up.host (low.host p) = high.host (lift p) :=
    (up.comp low).host_eq_of_start (high.takePrefix k within) outerRays
      (by change up.host (low.host 0) = high.host 0; rw [start,sameStart]) p
  let cut : Fin k := ⟨hit.cut.val,before⟩
  have tgt : up.host (low.host cut.succ) = i.succ := (agree _).trans hit.target
  have earlier (p : Fin (k+1)) (lt : p.val ≤ cut.val) (same : low.host p = low.host cut.succ) :
      False := by
    have eq := (agree p).symm.trans ((congrArg up.host same).trans tgt)
    have bound := hit.before (lift p) lt
    rw [eq,Fin.val_succ] at bound
    omega
  rcases low.follows cut with stays | ⟨j,_,⟨source,target⟩ | ⟨source,target⟩⟩
  · exact (earlier cut.castSucc le_rfl stays.symm).elim
  · let pass := low.firstCrossing start finish j
    have early : pass.cut < cut := by
      by_contra! late
      have h := pass.above cut.castSucc late
      rw [source] at h
      exact (Nat.lt_irrefl _) h
    exact (earlier pass.cut.castSucc early.le (pass.source.trans target.symm)).elim
  · let pass := low.firstCrossing start finish j
    have eq : pass.cut = cut := by
      rcases lt_trichotomy pass.cut cut with early | same | late
      · exact (earlier pass.cut.succ early (pass.target.trans target.symm)).elim
      · exact same
      · have h := pass.above cut.succ late
        rw [target] at h
        exact ((Nat.lt_irrefl _) h).elim
    exact ⟨j,Fin.ext (congrArg (fun z : Fin k => z.val) eq)⟩

/-- A higher first crossing through the matched part of the floor is
one of the lower first crossings. -/
theorem composed_crossing_selected
    {n a b c k : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {terminal : JunctionInterval n b}
    {floor : JunctionInterval n c} {layout : TunnelWallOrder first word}
    {within : k ≤ c} (up : outer.RayProjection terminal layout)
    (high : outer.RayProjection floor layout)
    (low : terminal.RayProjection (floor.takePrefix k within) layout)
    (start : low.host 0 = Fin.last b) (finish : low.host (Fin.last k) = 0)
    (switches : ∀ j, (word (outer.junction j)).switchWalls = true)
    (sameStart : up.host (Fin.last b) = high.host 0)
    {i : Fin a} (crossing : high.ForwardCrossing i)
    {lastCut : Fin c} (lastFits : lastCut.val < k)
    (covered : crossing.cut ≤ lastCut) :
    ∃ j : Fin b, (low.firstCrossing start finish j).cut.castLE within = crossing.cut :=
  forward_crossing_retained_in_backward_projection up high within low
    start finish switches sameStart crossing ((show crossing.cut.val ≤ lastCut.val from covered).trans_lt lastFits)

/-- A floor projection that reaches both ends of a descent visits every
host tunnel. If an enclosing tunnel contains the floor and the first host,
it contains all the host tunnels. -/
theorem RayProjection.all_hosts_enclosed
    {n aLength bLength : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (start : route.host 0 = 0) (finish : route.host (Fin.last bLength) = Fin.last aLength)
    {roof : Fin (n+1)}
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank roof))
    (firstInside : InsideTunnel (wallInterval layout.wallRank (outer.gap 0))
      (wallInterval layout.wallRank roof))
    (distinct : ∀ p, outer.gap p ≠ roof) :
    ∀ p, InsideTunnel (wallInterval layout.wallRank (outer.gap p))
      (wallInterval layout.wallRank roof) := by
  let ceiling : JunctionInterval n 0 := ⟨roof.val, Nat.le_of_lt_succ roof.isLt⟩
  have roofGap : ceiling.gap 0 = roof := Fin.ext rfl
  let constant : ceiling.RayProjection middle layout :=
    ⟨fun _ => 0, fun p => by simpa only [ContainsGap,roofGap] using inside p, fun _ => Or.inl rfl⟩
  have noShared (p : Fin (aLength+1)) (q : Fin 1) : outer.gap p ≠ ceiling.gap q := by
    rw [show q = 0 by apply Fin.ext; have := q.isLt; omega,roofGap]
    exact distinct p
  have firstHeld : ceiling.ContainsGap layout (constant.host 0) (outer.gap (route.host 0)) := by
    simpa only [constant,ContainsGap,roofGap,start] using firstInside
  have under (p : Fin (bLength+1)) : InsideTunnel (wallInterval layout.wallRank (outer.gap (route.host p)))
      (wallInterval layout.wallRank roof) := by
    simpa only [constant,ContainsGap,roofGap] using
      route.nesting_of_start constant outerRays (fun i => i.elim0) (fun _ i => i.elim0)
        noShared firstHeld p
  intro p
  refine Fin.cases ?_ (fun i => ?_) p
  · simpa only [start] using under 0
  · simpa only [(route.forwardCrossing start finish i).target] using
      under (route.forwardCrossing start finish i).cut.succ

end MapFolding.JunctionInterval
