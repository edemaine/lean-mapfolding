import MapFolding.ValleyThirdTurnStack
import MapFolding.TwoTurnCorrectness
import MapFolding.ValleyThreeProjection
import MapFolding.CoveredRunCeiling

/-! Static counterparts to the floor-balance constraints at three turns. -/

namespace MapFolding.GluingCandidate

open List RayMatching ComponentAssembly TunnelWallOrder StackAssembly JunctionInterval

private theorem no_immediate_ray_entry_before_peak
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    {p j k l : Fin w.length}
    (advanceP : p.val+1 = j.val) (advanceJ : j.val+1 = k.val) (advanceK : k.val+1 = l.val)
    (entry : (w.get p).switchWalls = true) (rise : w.get j = .west) (fall : w.get k = .east)
    (lastRay : (w.get l).switchWalls = true)
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank p.castSucc) (wallInterval layout.wallRank j.succ)) :
    False := by
  let t := wallInterval layout.wallRank
  have firstCol : p.succ = j.castSucc := Fin.ext advanceP
  have middleCol : j.succ = k.castSucc := Fin.ext advanceJ
  have lastCol : k.succ = l.castSucc := Fin.ext advanceK
  have jTurn : (w.get j).switchWalls = false := by rw [rise]; rfl
  have kTurn : (w.get k).switchWalls = false := by rw [fall]; rfl
  have westNotEast : Junction.west ≠ .east := by decide
  have rising : InsideTunnel (t p.succ) (t k.castSucc) := by
    simpa only [turnInner,turnOuter,rise,westNotEast,ite_false,← firstCol,middleCol] using
      layout.turn_inner_inside j jTurn
  have falling : InsideTunnel (t k.succ) (t k.castSucc) := by
    simpa only [turnInner,turnOuter,fall,ite_true] using layout.turn_inner_inside k kTurn
  have different : k ≠ p := by intro eq; have := congrArg Fin.val eq; omega
  have sameSide : k.val % 2 = p.val % 2 := by omega
  have bands := TunnelForest.turn_ray_regions layout different sameSide kTurn entry
  simp only [turnInner,turnOuter,fall,ite_true] at bands
  have enters : InsideTunnel (t p.succ) (t k.succ) := by
    rcases bands with direct | inside
    · exact direct.2.resolve_left (fun bad => bad rising)
    · exact (outside (middleCol.symm ▸ inside.1)).elim
  have distinct : l ≠ j := by intro eq; have := congrArg Fin.val eq; omega
  have side : l.val % 2 = j.val % 2 := by omega
  have impossible := layout.same_side_ray_turn_force_inside distinct side lastRay jTurn
    (g := k.succ) (Or.inl lastCol)
  simp only [turnInner,turnOuter,rise,westNotEast,ite_false,← firstCol,middleCol] at impossible
  exact Nat.lt_asymm (impossible enters).1 falling.1

private theorem valley_left_reaches_or_encloses_ascent
    {w : List Junction} {first : Bool} {leftLength middleLength : Nat}
    (left : JunctionInterval w.length leftLength) (middle : JunctionInterval w.length middleLength)
    (layout : TunnelWallOrder first w.get)
    (leftRays : ∀ j : Fin leftLength, (w.get (left.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (w.get (middle.junction j)).switchWalls = true)
    {east west : Fin w.length} (eastKind : w.get east = .east) (westKind : w.get west = .west)
    (leftEnd : left.start + leftLength = east.val) (middleStart : middle.start = east.val+1)
    (middleEnd : middle.start + middleLength = west.val)
    (enclosed : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank west.succ)) :
    left.ReachesFarEnd middle layout ∨
      InsideTunnel (wallInterval layout.wallRank west.succ) (wallInterval layout.wallRank east.castSucc) := by
  let t := wallInterval layout.wallRank
  have aPort : left.gap (Fin.last leftLength) = east.castSucc := Fin.ext leftEnd
  have bPort : middle.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using middleStart)
  have firstInside : InsideTunnel (t (middle.gap 0)) (t east.castSucc) := by
    simpa only [turnInner,turnOuter,eastKind,ite_true,bPort] using
      layout.turn_inner_inside east (by rw [eastKind]; rfl)
  have distinct : east.castSucc ≠ west.succ := by
    intro eq
    have values := congrArg Fin.val eq
    change east.val = west.val+1 at values
    omega
  have options := LaminarTunnels.containers_comparable (layout.laminar distinct)
    (layout.ordered (middle.gap 0)).le firstInside (enclosed 0)
  rcases options with aWithin | cWithin
  · obtain ⟨k,hk,proj,atStart,atEnd⟩ := left.exists_prefix_projection_from_east middle layout
      leftRays middleRays eastKind leftEnd middleStart
    by_cases reached : proj.host (Fin.last k) = 0
    · exact Or.inl ⟨k,hk,proj,atStart,reached⟩
    have full := atEnd.resolve_left reached
    subst k
    change left.RayProjection middle layout at proj
    let outer : JunctionInterval w.length 0 := ⟨west.val+1, by have := west.isLt; omega⟩
    have atC : outer.gap (0 : Fin 1) = west.succ := rfl
    let other : outer.RayProjection middle layout :=
      ⟨fun _ => 0, fun p => by
        change InsideTunnel (t (middle.gap p)) (t (outer.gap 0))
        rw [atC]
        exact enclosed p, fun _ => Or.inl rfl⟩
    have insideStart : outer.ContainsGap layout (other.host 0) (left.gap (proj.host 0)) := by
      change InsideTunnel (t (left.gap (proj.host 0))) (t (outer.gap 0))
      rw [atStart,aPort,atC]
      exact aWithin
    have noShared (p : Fin (leftLength+1)) (q : Fin 1) : left.gap p ≠ outer.gap q := by
      intro eq
      have indices := congrArg Fin.val eq
      change left.start + p.val = west.val + 1 + q.val at indices
      have := p.isLt
      omega
    have insideEnd := proj.nesting_of_start other leftRays (fun j => j.elim0) (fun _ k => k.elim0)
      noShared insideStart (Fin.last middleLength)
    have nestedEnd : InsideTunnel (t (left.gap (proj.host (Fin.last middleLength)))) (t west.succ) := by
      change InsideTunnel (t (left.gap (proj.host (Fin.last middleLength)))) (t (outer.gap 0)) at insideEnd
      rwa [atC] at insideEnd
    exact (proj.cannot_finish_inside_west_outer leftRays middleRays leftEnd middleStart middleEnd
      eastKind westKind atStart reached nestedEnd).elim
  · exact Or.inr cWithin

private theorem rayRun_reads_suffix {w : List Junction} {letters : List Ray}
    (middle : JunctionInterval w.length letters.length)
    (reads : ∀ j, w.get (middle.junction j) = (letters.get j).junction)
    {cut n : Nat} (length : cut+n = letters.length)
    (run : RayRun w (middle.start+cut) n) :
    List.ofFn run.rayAt = letters.drop cut := by
  have size : (letters.drop cut).length = n := by simp; omega
  apply List.ext_get
  · simp [size]
  · intro i hi hj
    have hn : i < n := by simpa using hi
    let ij : Fin letters.length := ⟨cut+i,by omega⟩
    have atJ := reads ij
    simp only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_drop]
    unfold RayRun.rayAt
    let index : Fin w.length := ⟨middle.start+cut+i,by have := run.bound; omega⟩
    change (if w.get index = .north then Ray.north else Ray.south) = letters.get ij
    have same : index = middle.junction ij := Fin.ext (Nat.add_assoc _ _ _)
    rw [same,atJ]
    cases letters.get ij <;> rfl

private theorem start_exposed_of_external_entry {w : List Junction} {first : Bool} {len : Nat}
    (middle : JunctionInterval w.length len) (layout : TunnelWallOrder first w.get)
    {entry : Fin w.length} (starts : middle.start = entry.val+1) (ceiling : Gap w)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank ceiling))
    (outside :
      (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val < (wallInterval layout.wallRank ceiling).1 ∨
        (wallInterval layout.wallRank ceiling).2 < (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val) :
    RayProjection.StartWallExposed middle layout := by
  intro j odd a
  exact start_wall_clear_of_external_entry middle layout starts ceiling j odd
    (inside j.castSucc) (inside j.succ) outside a

private theorem anchored_right_match_in_floor_suffix
    {w : List Junction} {first : Bool} {suffix right : List Ray}
    (middle : JunctionInterval w.length suffix.length) (outer : JunctionInterval w.length right.length)
    (layout : TunnelWallOrder first w.get)
    (readM : ∀ j, w.get (middle.junction j) = (suffix.get j).junction)
    (readA : ∀ j, w.get (outer.junction j) = (right.get j).junction)
    {entry west east : Fin w.length} (westKind : w.get west = .west) (eastKind : w.get east = .east)
    (middleStarts : middle.start = entry.val+1) (middleEnds : middle.start+suffix.length = west.val)
    (adjacent : west.val+1 = east.val) (outerStarts : outer.start = east.val+1)
    (even : suffix.length % 2 = 0)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (enters : outer.ContainsGap layout 0 (middle.gap 0))
    (outside :
      (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val < (wallInterval layout.wallRank east.castSucc).1 ∨
        (wallInterval layout.wallRank east.castSucc).2 < (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val) :
    ∃ v, Arrangable 0 v right suffix ∧ right.length ≤ suffix.length ∧
      (right.length = suffix.length → outer.ContainsGap layout (Fin.last right.length) west.castSucc) := by
  have raysM (j : Fin suffix.length) : (w.get (middle.junction j)).switchWalls = true := by
    rw [readM]
    cases suffix.get j <;> rfl
  have raysA (j : Fin right.length) : (w.get (outer.junction j)).switchWalls = true := by
    rw [readA]
    cases right.get j <;> rfl
  have side : outer.start % 2 = middle.start % 2 := by omega
  have phase : tunnelPhase first w.get (outer.gap 0) = tunnelPhase first w.get (middle.gap 0) := by
    have outerPort : outer.gap 0 = east.succ := Fin.ext (by simpa [JunctionInterval.gap] using outerStarts)
    have middlePort : middle.gap (Fin.last suffix.length) = west.castSucc := Fin.ext middleEnds
    have corner : east.castSucc = west.succ := Fin.ext adjacent.symm
    have rise : (w.get west).switchWalls = false := by rw [westKind]; rfl
    have fall : (w.get east).switchWalls = false := by rw [eastKind]; rfl
    rw [outerPort,tunnelPhase_succ,fall,Bool.xor_false,corner,tunnelPhase_succ,rise,Bool.xor_false,← middlePort]
    rw [RayProjection.phase_along_ray_run middle raysM (Fin.last suffix.length)]
    simp only [Fin.val_last,even,decide_eq_false_iff_not.mpr (by decide : ¬ (0 : Nat) = 1),Bool.xor_false]
  obtain ⟨n,within,route,begins,reaches⟩ := exists_forward_projection_under_adjacent_turns outer middle
    layout raysA raysM westKind eastKind adjacent outerStarts middleEnds inside enters
  have exposed := start_exposed_of_external_entry (middle.takePrefix n within) layout middleStarts east.castSucc
    (fun p => inside (p.castLE (Nat.succ_le_succ within))) outside
  have bound := route.length_le_of_forward_endpoints begins reaches
  refine ⟨_, RayProjection.arrangable_of_forward_projection outer middle layout readA readM side phase
    route begins reaches exposed, bound.trans within, fun same => ?_⟩
  have full : n = suffix.length := by omega
  have reachesWest : (middle.takePrefix n within).gap (Fin.last n) = west.castSucc :=
    Fin.ext (by simpa only [JunctionInterval.takePrefix, JunctionInterval.gap, Fin.val_last,
      Fin.val_castSucc, full] using middleEnds)
  have contains := route.contains (Fin.last n)
  rwa [reaches, reachesWest] at contains

private theorem ray_intervals (left middle right : List Ray)
    (nonempty : right ≠ []) :
    let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    ∃ (a : JunctionInterval w.length left.length) (b : JunctionInterval w.length middle.length)
      (c : JunctionInterval w.length right.length) (e u d r : Fin w.length),
      (∀ i, w.get (a.junction i) = (left.get i).junction) ∧
      (∀ i, w.get (b.junction i) = (middle.get i).junction) ∧
      (∀ i, w.get (c.junction i) = (right.get i).junction) ∧
      w.get e = .east ∧ w.get u = .west ∧ w.get d = .east ∧ (w.get r).switchWalls = true ∧
      a.start + left.length = e.val ∧ b.start = e.val+1 ∧ b.start+middle.length = u.val ∧
      u.val+1 = d.val ∧ d.val+1 = r.val ∧ c.start = d.val+1 := by
  let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
  have ls (rs : List Ray) : (valleyLabels rs).length = rs.length := by simp [valleyLabels]
  have size : w.length = left.length + middle.length + right.length + 3 := by
    simp only [w,List.length_append,List.length_cons,List.length_nil,ls]
    omega
  have hasRight := List.length_pos_of_ne_nil nonempty
  let a : JunctionInterval w.length left.length := ⟨0,by omega⟩
  let b : JunctionInterval w.length middle.length := ⟨left.length+1,by omega⟩
  let c : JunctionInterval w.length right.length := ⟨left.length+1+middle.length+2,by omega⟩
  let e : Fin w.length := ⟨left.length,by omega⟩
  let u : Fin w.length := ⟨left.length+1+middle.length,by omega⟩
  let d : Fin w.length := ⟨left.length+1+middle.length+1,by omega⟩
  let r : Fin w.length := ⟨left.length+1+middle.length+2,by omega⟩
  have labels (rs : List Ray) (i : Fin rs.length) : (valleyLabels rs).get (i.cast (ls rs).symm) =
      (rs.get i).junction := by
    simp only [valleyLabels,List.get_eq_getElem,List.getElem_map]
    cases rs.get i <;> rfl
  have wordRead : w = valleyLabels left ++ .east :: (valleyLabels middle ++ .west :: .east :: valleyLabels right) := by
    simp [w,List.append_assoc]
  have readLeft (i : Fin left.length) : w.get (a.junction i) = (left.get i).junction := by
    have lt : i.val < (valleyLabels left).length := by simp [ls]
    simp only [List.get_eq_getElem,wordRead,JunctionInterval.junction,a,Nat.zero_add]
    rw [List.getElem_append_left lt]
    exact labels left i
  have readMiddle (i : Fin middle.length) : w.get (b.junction i) = (middle.get i).junction := by
    simp only [List.get_eq_getElem,wordRead,JunctionInterval.junction,b]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx : left.length+1+i.val-(valleyLabels left).length = i.val+1 := by rw [ls]; omega
    simp only [idx,List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [ls])]
    exact labels middle i
  have eKind : w.get e = .east := by
    simp only [List.get_eq_getElem,wordRead,e]
    rw [List.getElem_append_right (by simp [ls])]
    simp [ls]
  have uKind : w.get u = .west := by
    simp only [List.get_eq_getElem,wordRead,u]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx : left.length+1+middle.length-(valleyLabels left).length = middle.length+1 := by rw [ls]; omega
    simp only [idx,List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp [ls])]
    simp [ls]
  have dKind : w.get d = .east := by
    simp only [List.get_eq_getElem,wordRead,d]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx : left.length+1+middle.length+1-(valleyLabels left).length = middle.length+2 := by rw [ls]; omega
    simp only [idx,show middle.length+2 = (middle.length+1)+1 from rfl,List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx' : middle.length+1-(valleyLabels middle).length = 1 := by rw [ls]; omega
    simp [idx']
  have readRight (i : Fin right.length) : w.get (c.junction i) = (right.get i).junction := by
    simp only [List.get_eq_getElem,wordRead,c,JunctionInterval.junction]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx : left.length+1+middle.length+2+i.val-(valleyLabels left).length =
        (middle.length+2+i.val)+1 := by rw [ls]; omega
    simp only [idx,List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [ls]; omega)]
    have idx' : middle.length+2+i.val-(valleyLabels middle).length = (i.val+1)+1 := by rw [ls]; omega
    simp only [idx',List.getElem_cons_succ]
    exact labels right i
  have rKind : (w.get r).switchWalls = true := by
    let i : Fin right.length := ⟨0,hasRight⟩
    have atHead : c.junction i = r := rfl
    rw [← atHead,readRight]
    cases right.get i <;> rfl
  exact ⟨a,b,c,e,u,d,r,readLeft,readMiddle,readRight,eKind,uKind,dKind,rKind,
    by simp [a,e],rfl,rfl,rfl,rfl,rfl⟩



/-- The suffix of the floor beneath an unmarked ascent, together with
the entry wall that exposes the start of its forward projection. -/
structure UnmarkedFloorSuffix {w : List Junction} {first : Bool} {middle right : List Ray}
    (b : JunctionInterval w.length middle.length) (c : JunctionInterval w.length right.length)
    (layout : TunnelWallOrder first w.get) (opening west east : Fin w.length) where
  prefixRays : List Ray
  rays : List Ray
  split : prefixRays ++ rays = middle
  floor : JunctionInterval w.length rays.length
  offset : floor.start = b.start + prefixRays.length
  entry : Fin w.length
  entryAt : floor.start = entry.val+1
  finish : floor.start+rays.length = west.val
  reads : ∀ j, w.get (floor.junction j) = (rays.get j).junction
  balanced : balance rays = 0
  inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
    (wallInterval layout.wallRank east.castSucc)
  outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
      (wallInterval layout.wallRank east.castSucc).1 ∨
    (wallInterval layout.wallRank east.castSucc).2 <
      (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val
  begins : c.ContainsGap layout 0 (floor.gap 0)
  openingIfFull : rays.length = middle.length →
    InsideTunnel (wallInterval layout.wallRank opening.succ) (wallInterval layout.wallRank east.succ)

/-- A ray-free ascent supplies a balanced suffix with its entry conditions,
or encloses the whole floor and needs the opening turn to enclose the ascent. -/
private theorem unmarked_floor_or_full_ascent {w : List Junction} {first : Bool}
    {middle right : List Ray}
    (b : JunctionInterval w.length middle.length) (c : JunctionInterval w.length right.length)
    (layout : TunnelWallOrder first w.get)
    (readB : ∀ j, w.get (b.junction j) = (middle.get j).junction)
    {e u d r : Fin w.length} (eKind : w.get e = .east) (uKind : w.get u = .west)
    (dKind : w.get d = .east) (rKind : (w.get r).switchWalls = true)
    (bStart : b.start = e.val + 1)
    (bEnd : b.start + middle.length = u.val) (uEnd : u.val + 1 = d.val)
    (dEnd : d.val + 1 = r.val) (cStart : c.start = d.val + 1) :
    let Suffix := Nonempty (UnmarkedFloorSuffix b c layout e u d)
    Suffix ∨
      ((∀ i, InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)) ∧
        (InsideTunnel (wallInterval layout.wallRank u.succ) (wallInterval layout.wallRank e.castSucc) → Suffix)) := by
  classical
  let inside (i : Fin (middle.length + 1)) :=
    InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)
  have rayB (j : Fin middle.length) : (w.get (b.junction j)).switchWalls = true := by
    rw [readB]
    cases middle.get j <;> rfl
  by_cases allIn : ∀ i, inside i
  · refine Or.inr ⟨allIn, ?_⟩
    intro insideOuter
    let chain : RayRun w b.start middle.length :=
      ⟨b.fits, fun j lo hi => by
        let i : Fin middle.length := ⟨j.val - b.start, by omega⟩
        have read : b.junction i = j := Fin.ext (by change b.start + (j.val - b.start) = j.val; omega)
        exact read ▸ rayB i⟩
    have startPos : 0 < b.start := by omega
    have finishBefore : b.start + middle.length < w.length := bEnd ▸ u.isLt
    have startAt : (⟨b.start - 1, by omega⟩ : Gap w) = e.castSucc := Fin.ext (by simp; omega)
    have endAt : (⟨b.start + middle.length + 1, by omega⟩ : Gap w) = u.succ :=
      Fin.ext (by change b.start + middle.length + 1 = u.val + 1; omega)
    have inHost (p : Gap w) (mem : p ∈ rayRunColumns w b.start middle.length) :
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank u.succ) := by
      obtain ⟨lo, hi⟩ := mem_rayRunColumns.mp mem
      let i : Fin (middle.length + 1) := ⟨p.val - b.start, by omega⟩
      have same : b.gap i = p := Fin.ext (by change b.start + (p.val - b.start) = p.val; omega)
      exact same ▸ allIn i
    obtain ⟨even, balanced⟩ := chain.balance_of_nested_enclosing_turns layout startPos finishBefore
      (by simpa only [show (⟨b.start - 1, by omega⟩ : Fin w.length) = e from Fin.ext (by simp; omega)] using eKind)
      (by simpa only [show (⟨b.start + middle.length, finishBefore⟩ : Fin w.length) = u from Fin.ext bEnd] using uKind)
      (fun p mem => endAt.symm ▸ inHost p mem) (endAt.symm ▸ startAt.symm ▸ insideOuter)
    have reads := rayRun_reads_suffix b readB (cut := 0) (by simp)
        (show RayRun w (b.start+0) middle.length from chain)
    rw [List.drop_zero] at reads
    let t := wallInterval layout.wallRank
    have gapB : b.gap 0 = e.succ := Fin.ext (by simpa [JunctionInterval.gap] using bStart)
    have gapC : u.succ = d.castSucc := Fin.ext uEnd
    have side : e.val%2 = d.val%2 := by omega
    have eTurn : (w.get e).switchWalls = false := by rw [eKind]; rfl
    have dTurn : (w.get d).switchWalls = false := by rw [dKind]; rfl
    have different : e ≠ d := by intro eq; have := congrArg Fin.val eq; omega
    have forges := layout.same_side_turns_force_inside different side eTurn dTurn
    have kindE : w.get e = .east := eKind
    have kindD : w.get d = .east := dKind
    change InsideTunnel (t (turnOuter w.get d)) (t (turnOuter w.get e)) →
      InsideTunnel (t (turnInner w.get e)) (t (turnOuter w.get d)) →
        InsideTunnel (t (turnInner w.get e)) (t (turnInner w.get d)) at forges
    simp only [turnInner,turnOuter,kindE,kindD,ite_true] at forges
    have enters : c.ContainsGap layout 0 (b.gap 0) := by
      change InsideTunnel (t (b.gap 0)) (t (c.gap 0))
      have port : c.gap 0 = d.succ := Fin.ext (by simpa [JunctionInterval.gap] using cStart)
      rw [gapB,port]
      exact forges (gapC ▸ insideOuter) (gapC ▸ gapB ▸ allIn 0)
    have outerLeft : (layout.wallRank ((w.get e).switchWalls,e.castSucc)).val < (t d.castSucc).1 := by
      rw [eTurn]
      exact (gapC ▸ insideOuter).1
    have cPort : c.gap 0 = d.succ := Fin.ext (by simpa [JunctionInterval.gap] using cStart)
    exact ⟨⟨[],middle,rfl,b,by simp,e,bStart,bEnd,readB,reads ▸ balanced,
      (fun p => gapC ▸ allIn p),Or.inl outerLeft,enters,
      fun _ => by simpa only [ContainsGap,cPort,gapB] using enters⟩⟩
  · let exits := (Finset.univ : Finset (Fin (middle.length+1))).filter (fun i => ¬ inside i)
    have existsExit : exits.Nonempty := by
      obtain ⟨i,yes⟩ := not_forall.mp allIn
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩⟩
    let i := exits.max' existsExit
    have outside : ¬ inside i := (Finset.mem_filter.mp (exits.max'_mem existsExit)).2
    have higherInside (j : Fin (middle.length+1)) (after : i.val < j.val) : inside j := by
      by_contra outsideJ
      have bound := exits.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,outsideJ⟩)
      exact after.not_ge bound
    have endGap : b.gap (Fin.last middle.length) = u.castSucc := Fin.ext bEnd
    have uIsTurn : (w.get u).switchWalls = false := by rw [uKind]; rfl
    have endInside : inside (Fin.last middle.length) := by
      change InsideTunnel (wallInterval layout.wallRank (b.gap (Fin.last middle.length)))
        (wallInterval layout.wallRank u.succ)
      rw [endGap]
      have westNotEast : Junction.west ≠ .east := by decide
      have kind : w.get u = .west := uKind
      have encloses := layout.turn_inner_inside u uIsTurn
      change InsideTunnel (wallInterval layout.wallRank (turnInner w.get u))
        (wallInterval layout.wallRank (turnOuter w.get u)) at encloses
      simpa only [turnInner,turnOuter,kind,westNotEast,ite_false] using encloses
    have boundI : i.val < middle.length := by
      have atMost := i.isLt
      by_contra! no
      have eq : i = Fin.last middle.length := Fin.ext (by simp; omega)
      exact outside (eq.symm ▸ endInside)
    let j := b.junction (⟨i.val,boundI⟩ : Fin middle.length)
    have jRay : (w.get j).switchWalls = true := rayB _
    have atExit : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc)
        (wallInterval layout.wallRank u.succ) := outside
    let skip := i.val+1
    let n := middle.length-skip
    have splitLen : skip+n = middle.length := by dsimp [skip,n]; omega
    have nPositive : 0 < n := by
      by_contra! no
      have next : j.val+1 = u.val := by change b.start+i.val+1 = u.val; dsimp [n,skip] at no; omega
      exact no_immediate_ray_entry_before_peak layout next uEnd dEnd jRay uKind dKind rKind atExit
    have offset : j.val+1 = b.start+skip := by change b.start+i.val+1 = b.start+(i.val+1); omega
    have reachesWest : u.val = j.val+1+n := by rw [← bEnd,offset]; omega
    let run : RayRun w (j.val+1) n :=
      ⟨reachesWest ▸ u.isLt.le, fun cut lo hi => by
        rw [offset] at lo hi
        let q : Fin middle.length := ⟨cut.val-b.start, by omega⟩
        have atQ : b.junction q = cut := Fin.ext (by change b.start+(cut.val-b.start) = cut.val; omega)
        exact atQ ▸ rayB q⟩
    have inHost (p : Gap w) (pm : p ∈ rayRunColumns w (j.val+1) n) :
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank u.succ) := by
      obtain ⟨lo,hi⟩ := mem_rayRunColumns.mp pm
      rw [offset] at lo hi
      let q : Fin (middle.length+1) := ⟨p.val-b.start,by omega⟩
      have atQ : b.gap q = p := Fin.ext (by change b.start+(p.val-b.start) = p.val; omega)
      have insideQ := higherInside q (by change i.val < p.val-b.start; dsimp [skip] at lo; omega)
      exact atQ ▸ insideQ
    have ⟨even,balanced⟩ := run.balance_of_last_ray_entry layout reachesWest jRay uKind inHost atExit
    have reads := rayRun_reads_suffix b readB splitLen (offset ▸ run)
    let suffix := middle.drop skip
    have size : suffix.length = n := by simp [suffix]; omega
    let suffixRun : JunctionInterval w.length suffix.length :=
      ⟨b.start+skip,by rw [size,Nat.add_assoc,splitLen]; exact b.fits⟩
    have readsSuffix (p : Fin suffix.length) : w.get (suffixRun.junction p) = (suffix.get p).junction := by
      let q : Fin middle.length := ⟨skip+p.val,by have := p.isLt; omega⟩
      have atQ : suffixRun.junction p = b.junction q := Fin.ext (Nat.add_assoc _ _ _)
      rw [atQ,readB]
      simp [List.get_eq_getElem,suffix,q]
    have gapC : u.succ = d.castSucc := Fin.ext uEnd
    have inSuffix (p : Fin (suffix.length+1)) :
        InsideTunnel (wallInterval layout.wallRank (suffixRun.gap p)) (wallInterval layout.wallRank d.castSucc) := by
      rw [← gapC]
      apply inHost
      apply mem_rayRunColumns.mpr
      change j.val+1 ≤ b.start+skip+p.val ∧ b.start+skip+p.val ≤ j.val+1+n
      rw [offset]
      have := p.isLt
      omega
    have sourceRay : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc)
        (wallInterval layout.wallRank d.castSucc) := gapC ▸ atExit
    have gapHead : suffixRun.gap 0 = j.succ := Fin.ext (by simpa [suffixRun,JunctionInterval.gap] using offset.symm)
    have dTurn : (w.get d).switchWalls = false := by rw [dKind]; rfl
    have different : d ≠ j := by intro eq; have := congrArg Fin.val eq; omega
    have sameSide : d.val%2 = j.val%2 := by omega
    have regions := TunnelForest.turn_ray_regions layout different sameSide dTurn jRay
    have kindD : w.get d = .east := dKind
    simp only [turnInner,turnOuter,kindD,ite_true] at regions
    have enters : c.ContainsGap layout 0 (suffixRun.gap 0) := by
      change InsideTunnel (wallInterval layout.wallRank (suffixRun.gap 0))
        (wallInterval layout.wallRank (c.gap 0))
      have port : c.gap 0 = d.succ := Fin.ext (by simpa [JunctionInterval.gap] using cStart)
      rw [gapHead,port]
      rcases regions with direct | both
      · exact direct.2.resolve_left (fun bad => bad (gapHead ▸ inSuffix 0))
      · exact (sourceRay both.1).elim
    have outsideWall := external_wall_of_ray_entry layout j jRay (gapHead ▸ inSuffix 0)
      sourceRay (w.get j).switchWalls
    have balancedSuffix : balance suffix = 0 := by
      change balance (middle.drop skip) = 0
      rw [← reads]
      exact balanced
    have positive : 0 < skip := Nat.succ_pos _
    have skipBound : skip ≤ middle.length := by omega
    exact Or.inl ⟨⟨middle.take skip,suffix,List.take_append_drop skip middle,suffixRun,
      by simp [suffixRun,List.length_take_of_le skipBound],j,offset.symm,
      by change b.start+skip+suffix.length = u.val; omega,readsSuffix,balancedSuffix,
      inSuffix,outsideWall,enters,fun same => False.elim (by omega)⟩⟩

/-- The exposed, balanced suffix supplies the forward match for the descent. -/
theorem UnmarkedFloorSuffix.match_descent {w : List Junction} {first : Bool}
    {middle right : List Ray} {b : JunctionInterval w.length middle.length}
    {c : JunctionInterval w.length right.length} {layout : TunnelWallOrder first w.get}
    {opening west east : Fin w.length} (suffix : UnmarkedFloorSuffix b c layout opening west east)
    (readC : ∀ j, w.get (c.junction j) = (right.get j).junction)
    (westKind : w.get west = .west) (eastKind : w.get east = .east)
    (adjacent : west.val+1 = east.val) (starts : c.start = east.val+1) :
    (∃ v, Arrangable 0 v right suffix.rays) ∧ right.length ≤ suffix.rays.length ∧
      (right.length = suffix.rays.length → c.ContainsGap layout (Fin.last right.length) west.castSucc) := by
  obtain ⟨net, fit, bound, finish⟩ := anchored_right_match_in_floor_suffix suffix.floor c layout
    suffix.reads readC westKind eastKind suffix.entryAt suffix.finish adjacent starts
    (RayChain.even_length_of_balance suffix.balanced) suffix.inside suffix.begins suffix.outside
  exact ⟨⟨net, fit⟩, bound, finish⟩

private theorem UnmarkedFloorSuffix.three_turn_matches {w : List Junction} {first : Bool}
    {middle right : List Ray} {b : JunctionInterval w.length middle.length}
    {c : JunctionInterval w.length right.length} {layout : TunnelWallOrder first w.get}
    {opening west east : Fin w.length} (suffix : UnmarkedFloorSuffix b c layout opening west east)
    (readC : ∀ j, w.get (c.junction j) = (right.get j).junction)
    (westKind : w.get west = .west) (eastKind : w.get east = .east)
    (adjacent : west.val+1 = east.val) (starts : c.start = east.val+1) :
    ∃ tail : List Ray, tail <:+ middle ∧ balance tail = 0 ∧
      (∃ v, Arrangable 0 v right tail) ∧ right.length ≤ middle.length ∧
      (right.length = middle.length →
        InsideTunnel (wallInterval layout.wallRank opening.succ) (wallInterval layout.wallRank east.succ) ∧
        c.ContainsGap layout (Fin.last right.length) west.castSucc) := by
  obtain ⟨fits, bound, finish⟩ := suffix.match_descent readC westKind eastKind adjacent starts
  have size : suffix.prefixRays.length+suffix.rays.length = middle.length := by
    simpa only [List.length_append] using congrArg List.length suffix.split
  exact ⟨suffix.rays,⟨suffix.prefixRays,suffix.split⟩,suffix.balanced,fits,by omega,
    fun equal => ⟨suffix.openingIfFull (by omega),finish (by omega)⟩⟩

private theorem unmarked_match_or_full_ascent {w : List Junction} {first : Bool}
    {middle right : List Ray}
    (b : JunctionInterval w.length middle.length) (c : JunctionInterval w.length right.length)
    (layout : TunnelWallOrder first w.get)
    (readB : ∀ j, w.get (b.junction j) = (middle.get j).junction)
    (readC : ∀ j, w.get (c.junction j) = (right.get j).junction)
    {e u d r : Fin w.length} (eKind : w.get e = .east) (uKind : w.get u = .west)
    (dKind : w.get d = .east) (rKind : (w.get r).switchWalls = true)
    (bStart : b.start = e.val + 1)
    (bEnd : b.start + middle.length = u.val) (uEnd : u.val + 1 = d.val)
    (dEnd : d.val + 1 = r.val) (cStart : c.start = d.val + 1) :
    let Matches := ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
      (∃ v, Arrangable 0 v right suffix) ∧ right.length ≤ middle.length ∧
      (right.length = middle.length →
        InsideTunnel (wallInterval layout.wallRank e.succ) (wallInterval layout.wallRank d.succ) ∧
        c.ContainsGap layout (Fin.last right.length) u.castSucc)
    Matches ∨
      ((∀ i, InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)) ∧
        (InsideTunnel (wallInterval layout.wallRank u.succ) (wallInterval layout.wallRank e.castSucc) → Matches)) := by
  rcases unmarked_floor_or_full_ascent b c layout readB eKind uKind dKind rKind
    bStart bEnd uEnd dEnd cStart with balanced | ⟨covered, finish⟩
  · obtain ⟨suffix⟩ := balanced
    exact Or.inl (suffix.three_turn_matches readC uKind dKind uEnd cStart)
  · exact Or.inr ⟨covered, fun held => by
      obtain ⟨suffix⟩ := finish held
      exact suffix.three_turn_matches readC uKind dKind uEnd cStart⟩


private theorem of_list_words (P : ∀ {n : Nat}, (Fin n → Junction) → Prop)
    (lists : ∀ w : List Junction, P w.get) {n : Nat} (word : Fin n → Junction) : P word := by
  let w := List.ofFn word
  have len : w.length = n := List.length_ofFn
  have transfer {k : Nat} (h : w.length = k) (letters : Fin k → Junction)
      (reads : ∀ i, letters (i.cast h) = w.get i) : P letters := by
    subst k
    have eq : letters = w.get := by
      funext i
      simpa only [Fin.cast_eq_self] using reads i
    rw [eq]
    exact lists w
  apply transfer len
  intro i
  simp [w,List.get_eq_getElem]

  rfl

theorem unmarked_match_or_full_ascent_of_word {n : Nat} {word : Fin n → Junction} {first : Bool}
    {middle right : List Ray}
    (b : JunctionInterval n middle.length) (c : JunctionInterval n right.length)
    (layout : TunnelWallOrder first word)
    (readB : ∀ j, word (b.junction j) = (middle.get j).junction)
    (readC : ∀ j, word (c.junction j) = (right.get j).junction)
    {e u d r : Fin n} (eKind : word e = .east) (uKind : word u = .west)
    (dKind : word d = .east) (rKind : (word r).switchWalls = true)
    (bStart : b.start = e.val + 1)
    (bEnd : b.start + middle.length = u.val) (uEnd : u.val + 1 = d.val)
    (dEnd : d.val + 1 = r.val) (cStart : c.start = d.val + 1) :
    let Matches := ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
      (∃ v, Arrangable 0 v right suffix) ∧ right.length ≤ middle.length ∧
      (right.length = middle.length →
        InsideTunnel (wallInterval layout.wallRank e.succ) (wallInterval layout.wallRank d.succ) ∧
        c.ContainsGap layout (Fin.last right.length) u.castSucc)
    Matches ∨
      ((∀ i, InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)) ∧
        (InsideTunnel (wallInterval layout.wallRank u.succ) (wallInterval layout.wallRank e.castSucc) → Matches)) := by
  let P : ∀ {n : Nat}, (Fin n → Junction) → Prop := fun {n} word =>
    ∀ {first : Bool}
        {middle right : List Ray}
        (b : JunctionInterval n middle.length) (c : JunctionInterval n right.length)
        (layout : TunnelWallOrder first word)
        (readB : ∀ j, word (b.junction j) = (middle.get j).junction)
        (readC : ∀ j, word (c.junction j) = (right.get j).junction)
        {e u d r : Fin n} (eKind : word e = .east) (uKind : word u = .west)
        (dKind : word d = .east) (rKind : (word r).switchWalls = true)
        (bStart : b.start = e.val + 1)
        (bEnd : b.start + middle.length = u.val) (uEnd : u.val + 1 = d.val)
        (dEnd : d.val + 1 = r.val) (cStart : c.start = d.val + 1),
        let Matches := ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
          (∃ v, Arrangable 0 v right suffix) ∧ right.length ≤ middle.length ∧
          (right.length = middle.length →
            InsideTunnel (wallInterval layout.wallRank e.succ) (wallInterval layout.wallRank d.succ) ∧
            c.ContainsGap layout (Fin.last right.length) u.castSucc)
        Matches ∨
          ((∀ i, InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)) ∧
            (InsideTunnel (wallInterval layout.wallRank u.succ) (wallInterval layout.wallRank e.castSucc) → Matches))
  exact (of_list_words P (fun w => @unmarked_match_or_full_ascent w) word)
    b c layout readB readC eKind uKind dKind rKind bStart bEnd uEnd dEnd cStart

private theorem three_turn_unmarked_floor {w : List Junction} {first : Bool}
    {left middle right : List Ray}
    (a : JunctionInterval w.length left.length) (b : JunctionInterval w.length middle.length)
    (c : JunctionInterval w.length right.length) (layout : TunnelWallOrder first w.get)
    (readA : ∀ j, w.get (a.junction j) = (left.get j).junction)
    (readB : ∀ j, w.get (b.junction j) = (middle.get j).junction)
    {e u d r : Fin w.length} (eKind : w.get e = .east) (uKind : w.get u = .west)
    (dKind : w.get d = .east) (rKind : (w.get r).switchWalls = true)
    (aEnd : a.start + left.length = e.val) (bStart : b.start = e.val + 1)
    (bEnd : b.start + middle.length = u.val) (uEnd : u.val + 1 = d.val)
    (dEnd : d.val + 1 = r.val) (cStart : c.start = d.val + 1) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      Nonempty (UnmarkedFloorSuffix b c layout e u d) := by
  rcases unmarked_floor_or_full_ascent b c layout readB eKind uKind dKind rKind
    bStart bEnd uEnd dEnd cStart with matched | ⟨allIn, finish⟩
  · exact Or.inr matched
  have rays {xs : List Ray} {i : JunctionInterval w.length xs.length}
      (read : ∀ j, w.get (i.junction j) = (xs.get j).junction) (j : Fin xs.length) :
      (w.get (i.junction j)).switchWalls = true := by
    rw [read]
    cases xs.get j <;> rfl
  rcases valley_left_reaches_or_encloses_ascent a b layout (rays readA) (rays readB) eKind uKind
    aEnd bStart bEnd allIn with reaches | contains
  · exact Or.inl ⟨_, RayProjection.arrangable_of_reaches_far_end a b layout readA readB aEnd bStart eKind reaches⟩
  · exact Or.inr (finish contains)

/-- A static fold of a three-turn valley matches the left arm to the
floor or the last arm to a balanced suffix of the floor. -/
theorem three_turn_valley_matches_of_flatFoldable (first : Bool)
    (left middle right : List Ray) (lastMarked : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right).get)) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
        ∃ v, Arrangable 0 v right suffix := by
  obtain ⟨a, b, c, e, u, d, r, readA, readB, readC, eKind, uKind, dKind, rKind,
    aEnd, bStart, bEnd, uEnd, dEnd, cStart⟩ := ray_intervals left middle right lastMarked
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  rcases three_turn_unmarked_floor a b c layout readA readB eKind uKind dKind rKind
      aEnd bStart bEnd uEnd dEnd cStart with fits | balanced
  · exact Or.inl fits
  · obtain ⟨suffix⟩ := balanced
    exact Or.inr ⟨suffix.rays,⟨suffix.prefixRays,suffix.split⟩,suffix.balanced,
      (suffix.match_descent readC uKind dKind uEnd cStart).1⟩

/-- A static fold supplies one of the two checked matchings of a
three-turn valley, so Morgan's solver accepts it. -/
theorem solveWordCached_complete_of_three_turn_valley (first : Bool)
    (left middle right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right).get)) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right) = true :=
  (solveWordCached_iff_three_turn_valley_matches left middle right firstMarked lastMarked).mpr
    (three_turn_valley_matches_of_flatFoldable first left middle right lastMarked folded)

/-- Read a consecutive ray run at the end of a specified prefix. -/
theorem ray_interval_of_append {w pre post : List Junction} {rays : List Ray}
    (reads : w = pre ++ (valleyLabels rays ++ post)) :
    ∃ run : JunctionInterval w.length rays.length,
      run.start = pre.length ∧ ∀ i, w.get (run.junction i) = (rays.get i).junction := by
  have size : w.length = pre.length+rays.length+post.length := by
    simp [reads,valleyLabels,Nat.add_assoc]
  let run : JunctionInterval w.length rays.length := ⟨pre.length,by omega⟩
  refine ⟨run,rfl,?_⟩
  intro i
  have bound : i.val < (valleyLabels rays).length := by simp [valleyLabels]
  change w[pre.length+i.val]'(by have := i.isLt; omega) = _
  rw [List.getElem_of_eq reads, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left,List.getElem_append_left bound]
  simp only [valleyLabels,List.getElem_map,List.get_eq_getElem]
  cases rays.get i <;> rfl

/-- Read the specified junction immediately after a prefix. -/
theorem turn_at_append {w pre post : List Junction} {turn : Junction}
    (reads : w = pre ++ turn :: post) : ∃ j : Fin w.length, j.val = pre.length ∧ w.get j = turn := by
  have within : pre.length < w.length := by simp [reads]
  refine ⟨⟨pre.length,within⟩,rfl,?_⟩
  change w[pre.length] = _
  rw [List.getElem_of_eq reads,List.getElem_append_right le_rfl]
  simp only [Nat.sub_self,List.getElem_cons_zero]

/-- The four ray intervals and three turns of an east-west-east subword. -/
structure ThreeTurnRayPositions (w : List Junction) (left middle ascent right : List Ray) where
  a : JunctionInterval w.length left.length
  b : JunctionInterval w.length middle.length
  c : JunctionInterval w.length ascent.length
  d : JunctionInterval w.length right.length
  e : Fin w.length
  u : Fin w.length
  v : Fin w.length
  readA : ∀ i, w.get (a.junction i) = (left.get i).junction
  readB : ∀ i, w.get (b.junction i) = (middle.get i).junction
  readC : ∀ i, w.get (c.junction i) = (ascent.get i).junction
  readD : ∀ i, w.get (d.junction i) = (right.get i).junction
  eKind : w.get e = .east
  uKind : w.get u = .west
  vKind : w.get v = .east
  aStart : a.start = 0
  bStart : b.start = left.length + 1
  aEnd : a.start + left.length = e.val
  bBeg : b.start = e.val + 1
  bEnd : b.start + middle.length = u.val
  cBeg : c.start = u.val + 1
  cEnd : c.start + ascent.length = v.val
  dBeg : d.start = v.val + 1

/-- Recover the positions from the word, allowing a continuation after the last ray run. -/
theorem three_turn_ray_positions {w trailing : List Junction} (left middle ascent right : List Ray)
    (shape : w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ (valleyLabels right ++ trailing)) :
    Nonempty (ThreeTurnRayPositions w left middle ascent right) := by
  let preB := valleyLabels left ++ [Junction.east]
  let preC := preB ++ valleyLabels middle ++ [Junction.west]
  let preD := preC ++ valleyLabels ascent ++ [Junction.east]
  obtain ⟨a,aStart,readA⟩ := ray_interval_of_append
    (w := w) (pre := []) (rays := left)
    (post := [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ trailing)
    (by simp [shape,List.append_assoc])
  obtain ⟨b,bStart,readB⟩ := ray_interval_of_append
    (w := w) (pre := preB) (rays := middle)
    (post := [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ trailing) (by simp [shape,preB,List.append_assoc])
  obtain ⟨c,cStart,readC⟩ := ray_interval_of_append
    (w := w) (pre := preC) (rays := ascent)
    (post := [Junction.east] ++ valleyLabels right ++ trailing) (by simp [shape,preC,preB,List.append_assoc])
  obtain ⟨d,dStart,readD⟩ := ray_interval_of_append
    (w := w) (pre := preD) (rays := right) (post := trailing) (by simp [shape,preD,preC,preB])
  obtain ⟨e,eAt,eKind⟩ := turn_at_append (w := w) (pre := valleyLabels left) (turn := .east)
    (post := valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ trailing)
    (by simp [shape,List.append_assoc])
  obtain ⟨u,uAt,uKind⟩ := turn_at_append (w := w) (pre := preB ++ valleyLabels middle) (turn := .west)
    (post := valleyLabels ascent ++ [Junction.east] ++ valleyLabels right ++ trailing)
    (by simp [shape,preB,List.append_assoc])
  obtain ⟨v,vAt,vKind⟩ := turn_at_append (w := w) (pre := preC ++ valleyLabels ascent) (turn := .east)
    (post := valleyLabels right ++ trailing) (by simp [shape,preC,preB,List.append_assoc])
  have aEnd : a.start+left.length = e.val := by simp [aStart,eAt,valleyLabels]
  have bBeg : b.start = e.val+1 := by simp [bStart,eAt,preB]
  have bEnd : b.start+middle.length = u.val := by simp [bStart,uAt,valleyLabels]
  have cBeg : c.start = u.val+1 := by simp [cStart,uAt,preC,Nat.add_assoc]
  have cEnd : c.start+ascent.length = v.val := by simp [cStart,vAt,valleyLabels]
  have dBeg : d.start = v.val+1 := by simp [dStart,vAt,preD,Nat.add_assoc]
  exact ⟨⟨a, b, c, d, e, u, v, readA, readB, readC, readD, eKind, uKind, vKind, aStart,
    by simpa [preB, valleyLabels] using bStart, aEnd, bBeg, bEnd, cBeg, cEnd, dBeg⟩⟩

/-- An unmarked ascent gives either a match for the opening arm or an
exposed, balanced floor suffix for the descent. -/
theorem ThreeTurnRayPositions.unmarked_floor_suffix {w : List Junction} {first : Bool}
    {left middle right : List Ray} (pos : ThreeTurnRayPositions w left middle [] right)
    (layout : TunnelWallOrder first w.get) (marked : right ≠ []) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      Nonempty (UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v) := by
  let ray : Fin right.length := ⟨0, List.length_pos_of_ne_nil marked⟩
  have kind : (w.get (pos.d.junction ray)).switchWalls = true := by
    rw [pos.readD]
    cases right.get ray <;> rfl
  exact three_turn_unmarked_floor pos.a pos.b pos.d layout pos.readA pos.readB
    pos.eKind pos.uKind pos.vKind kind pos.aEnd pos.bBeg pos.bEnd
    (pos.cBeg.symm.trans (by simpa using pos.cEnd))
    (by simpa [JunctionInterval.junction, ray] using pos.dBeg.symm) pos.dBeg

/-- When the ascent is empty, a nested match between equal-length runs
contains both floor endpoints in the corresponding descent tunnels. -/
theorem ThreeTurnRayPositions.unmarked_matches {w : List Junction} {first : Bool}
    {left middle right : List Ray} (pos : ThreeTurnRayPositions w left middle [] right)
    (layout : TunnelWallOrder first w.get) (marked : right ≠ []) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
        (∃ v, Arrangable 0 v right suffix) ∧ right.length ≤ middle.length ∧
        (right.length = middle.length →
          InsideTunnel (wallInterval layout.wallRank pos.e.succ) (wallInterval layout.wallRank pos.v.succ) ∧
          pos.d.ContainsGap layout (Fin.last right.length) pos.u.castSucc) := by
  rcases pos.unmarked_floor_suffix layout marked with fits | balanced
  · exact Or.inl fits
  · obtain ⟨suffix⟩ := balanced
    have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
    exact Or.inr (suffix.three_turn_matches pos.readD pos.uKind pos.vKind adjacent pos.dBeg)

/-- A nested valley has an unoccupied floor prefix before the two
projected matches. -/
structure ThreeTurnNestedSuffix {w : List Junction} {first : Bool}
    {left middle ascent right : List Ray} (pos : ThreeTurnRayPositions w left middle ascent right)
    (layout : TunnelWallOrder first w.get) where
  before : List Ray
  tail : List Ray
  split : middle = before ++ tail
  floor : JunctionInterval w.length tail.length
  floorEnd : floor.start + tail.length = pos.u.val
  hosts : pos.c.RayProjection floor layout
  starts : hosts.host 0 = Fin.last ascent.length
  finishes : hosts.host (Fin.last tail.length) = 0
  crossings : NestedValleyCrossings (descent := pos.d) hosts starts finishes

/-- Read the two geometric alternatives of a marked three-turn valley
without discarding the projection's crossing positions. -/
theorem three_turn_projection_or_nested_crossings {w : List Junction} {first : Bool}
    {left middle ascent right : List Ray} (pos : ThreeTurnRayPositions w left middle ascent right)
    (layout : TunnelWallOrder first w.get) (marked : 0 < ascent.length) :
    (pos.a.ReachesFarEnd pos.b layout ∧ ∃ v, Arrangable 0 v left.reverse middle) ∨
      Nonempty (ThreeTurnNestedSuffix pos layout) := by
  have rays {rs : List Ray} {run : JunctionInterval w.length rs.length}
      (reads : ∀ j, w.get (run.junction j) = (rs.get j).junction) (j : Fin rs.length) :
      (w.get (run.junction j)).switchWalls = true := by
    rw [reads]
    cases rs.get j <;> rfl
  rcases three_turn_valley_nested_entry pos.a pos.b pos.c layout marked
    (rays pos.readA) (rays pos.readB) (rays pos.readC) pos.eKind pos.uKind pos.vKind
    pos.aEnd pos.bBeg pos.bEnd pos.cBeg pos.cEnd with reaches | ⟨k, within, route, starts,
      finishes, entry, atEntry, entrySide, inside, outside⟩
  · exact Or.inl ⟨reaches, ⟨_, RayProjection.arrangable_of_reaches_far_end pos.a pos.b layout
      pos.readA pos.readB pos.aEnd pos.bBeg pos.eKind reaches⟩⟩
  · let skip := middle.length - k
    have tailLen : (middle.drop skip).length = k := by rw [List.length_drop]; omega
    generalize tailEq : middle.drop skip = tail at tailLen
    subst k
    let floor := pos.b.takeSuffix tail.length within
    have readFloor (i : Fin tail.length) : w.get (floor.junction i) = (tail.get i).junction := by
      let j : Fin middle.length := ⟨skip + i.val, by have := i.isLt; omega⟩
      have same : floor.junction i = pos.b.junction j := Fin.ext (Nat.add_assoc _ _ _)
      rw [same, pos.readB]
      simp only [j, List.get_eq_getElem, List.getElem_of_eq tailEq.symm, List.getElem_drop]
    have floorEnd : floor.start + tail.length = pos.u.val := by
      change pos.b.start + (middle.length - tail.length) + tail.length = _
      have := pos.bEnd
      omega
    obtain ⟨crossings⟩ := nested_valley_crossings_of_projection layout pos.c pos.d floor
      pos.readC pos.readD readFloor marked pos.uKind pos.vKind atEntry floorEnd pos.cBeg pos.cEnd
      pos.dBeg entrySide outside route starts finishes inside
    exact Or.inr ⟨⟨middle.take skip, tail, (List.take_append_drop _ _).symm.trans
      (congrArg (middle.take skip ++ ·) tailEq), floor, floorEnd, route, starts, finishes, crossings⟩⟩

/-- On a marked three-turn valley, keep the opening projection in the given
stack when the opening arm is reached. Otherwise the final arm matches
inside the floor of that same stack. -/
theorem three_turn_rays_projection_or_nested_match
    {w trailing : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get)
    (left middle ascent right : List Ray)
    (shape : w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ (valleyLabels right ++ trailing))
    (cMarked : 0 < ascent.length) (lastMarked : right ≠ []) :
    ((∃ (a : JunctionInterval w.length left.length) (b : JunctionInterval w.length middle.length),
      a.start = 0 ∧ b.start = left.length + 1 ∧ a.ReachesFarEnd b layout) ∧
      ∃ v, Arrangable 0 v left.reverse middle) ∨
      (∃ (c : JunctionInterval w.length ascent.length) (d : JunctionInterval w.length right.length),
        c.start = left.length + middle.length + 2 ∧
        d.start = left.length + middle.length + ascent.length + 3 ∧
        ∃ proj : c.RayProjection d layout, proj.host 0 = Fin.last ascent.length) ∧
      ∃ pre underLast beyondLast : List Ray, middle = pre ++ (underLast ++ beyondLast) ∧
        Arrangable 0 0 right underLast ∧ Arrangable 0 0 ascent.reverse (right ++ beyondLast) := by
  obtain ⟨pos⟩ := three_turn_ray_positions left middle ascent right shape
  rcases three_turn_projection_or_nested_crossings pos layout cMarked with leftFit | nested
  · exact Or.inl ⟨⟨pos.a, pos.b, pos.aStart, pos.bStart, leftFit.1⟩, leftFit.2⟩
  · obtain ⟨nested⟩ := nested
    have ascentRays (j : Fin ascent.length) : (w.get (pos.c.junction j)).switchWalls = true := by
      rw [pos.readC]
      cases ascent.get j <;> rfl
    obtain ⟨under, beyond, readFloor, matchD, matchC⟩ :=
      nested.crossings.arrangable ascentRays (List.length_pos_of_ne_nil lastMarked)
    have cStart : pos.c.start = left.length + middle.length + 2 := by
      have := pos.aStart
      have := pos.aEnd
      have := pos.bBeg
      have := pos.bEnd
      have := pos.cBeg
      omega
    have dStart : pos.d.start = left.length + middle.length + ascent.length + 3 := by
      have := pos.cEnd
      have := pos.dBeg
      omega
    exact Or.inr ⟨⟨pos.c, pos.d, cStart, dStart, nested.crossings.descentHosts,
      nested.crossings.descentBegins⟩, nested.before, under, beyond,
      nested.split.trans (congrArg (nested.before ++ ·) readFloor), matchD, matchC⟩

/-- A flat fold of a three-turn valley with marked outer runs has the
left match or the nested pair of matches checked by Morgan's solver. -/
theorem three_turn_rays_matches_of_flatFoldable (first : Bool)
    (left middle ascent right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels right).get)) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ pre underLast beyondLast : List Ray, middle = pre ++ (underLast ++ beyondLast) ∧
        Arrangable 0 0 right underLast ∧ Arrangable 0 0 ascent.reverse (right ++ beyondLast) := by
  by_cases unmarked : ascent = []
  · subst ascent
    apply (solveWordCached_iff_three_turn_rays_matches left middle [] right firstMarked).mp
    have labels : valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
        valleyLabels [] ++ [Junction.east] ++ valleyLabels right =
        valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right := by
      simp [valleyLabels,List.append_assoc]
    rw [labels] at folded ⊢
    exact solveWordCached_complete_of_three_turn_valley first left middle right firstMarked lastMarked folded
  let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  change FlatFoldable (Assignment.fromJunctions first w.get) at folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  rcases three_turn_rays_projection_or_nested_match (trailing := []) layout left middle ascent right
    (by simp only [List.append_nil, w]) (List.length_pos_of_ne_nil unmarked) lastMarked with opening | nested
  · exact Or.inl opening.2
  · exact Or.inr nested.2

/-- Morgan's solver is correct for three alternating turns with marked
outer runs, with or without rays on the central ascent. -/
theorem solveWordCached_iff_flatFoldable_of_three_turn_rays (first : Bool)
    (left middle ascent right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  exact ⟨solveWordCached_sound_of_three_turn_rays first left middle ascent right firstMarked lastMarked,
    fun folded => (solveWordCached_iff_three_turn_rays_matches left middle ascent right firstMarked).mpr
      (three_turn_rays_matches_of_flatFoldable first left middle ascent right firstMarked lastMarked folded)⟩

theorem ThreeTurnValleyWithMarkedEnds.solver_correct {w : List Junction}
    (shape : ThreeTurnValleyWithMarkedEnds w) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,ascent,right,firstMarked,lastMarked,reads | reads⟩ := shape
  · rw [reads]
    exact solveWordCached_iff_flatFoldable_of_three_turn_rays first left middle ascent right firstMarked lastMarked
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact solveWordCached_iff_flatFoldable_of_three_turn_rays first left middle ascent right firstMarked lastMarked

/-- Morgan's solver is correct for three alternating turns with a
ray-free third run and marked outer runs. -/
theorem solveWordCached_iff_flatFoldable_of_three_turn_valley (first : Bool)
    (left middle right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ []) :
    let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  constructor
  · intro accepted
    rcases (solveWordCached_iff_three_turn_valley_matches left middle right firstMarked lastMarked).mp accepted
      with ⟨v,fit⟩ | ⟨suffix,terminal,zero,v,fit⟩
    · exact (accepted_and_folded_of_three_turn_valley_left_match first left middle right firstMarked fit).2
    · obtain ⟨pre,rfl⟩ := terminal
      exact flatFoldable_of_three_turn_valley_right_match first left pre suffix right lastMarked zero fit
  · exact solveWordCached_complete_of_three_turn_valley first left middle right firstMarked lastMarked

/-- Both decision models agree on an unmarked third run when the
floor has no nonempty balanced suffix. -/
theorem solveWordCached_iff_flatFoldable_of_unbalanced_three_turn_valley (first : Bool)
    (left middle right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ [])
    (unbalanced : ∀ suffix : List Ray, suffix <:+ middle → suffix ≠ [] → balance suffix ≠ 0) :
    let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have criteria :=
    solveWordCached_iff_left_match_of_unbalanced_three_turn_valley left middle right firstMarked lastMarked unbalanced
  constructor
  · intro accepted
    obtain ⟨v,fit⟩ := criteria.mp accepted
    exact (accepted_and_folded_of_three_turn_valley_left_match first left middle right firstMarked fit).2
  · exact solveWordCached_complete_of_three_turn_valley first left middle right firstMarked lastMarked

/-- Three alternating turns with a ray-free third run and marked outer runs,
in either traversal direction. -/
def MarkedThreeTurnValley (w : List Junction) : Prop :=
  ∃ (left middle right : List Ray), left ≠ [] ∧ right ≠ [] ∧
    let shape := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem MarkedThreeTurnValley.solver_correct {w : List Junction}
    (shape : MarkedThreeTurnValley w) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,right,firstMarked,lastMarked,reads | reads⟩ := shape
  · rw [reads]
    exact solveWordCached_iff_flatFoldable_of_three_turn_valley first left middle right firstMarked lastMarked
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact solveWordCached_iff_flatFoldable_of_three_turn_valley first left middle right firstMarked lastMarked

theorem MarkedThreeTurnValley.solver_complete {w : List Junction}
    (shape : MarkedThreeTurnValley w) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) : solveWordCached w = true := by
  obtain ⟨left,middle,right,firstMarked,lastMarked,reads | reads⟩ := shape
  · subst w
    exact solveWordCached_complete_of_three_turn_valley first left middle right firstMarked lastMarked folded
  · rw [← solveWordCached_reverseWord w, reads]
    have reversed := (flatFoldable_iff_reverseWord first w).mp folded
    rw [reads] at reversed
    exact solveWordCached_complete_of_three_turn_valley first left middle right firstMarked lastMarked reversed

/-- A three-turn valley with a ray-free third run and a floor
without a nonempty balanced suffix, in either traversal direction. -/
def UnbalancedThreeTurnValley (w : List Junction) : Prop :=
  ∃ (left middle right : List Ray), left ≠ [] ∧ right ≠ [] ∧
    (∀ suffix : List Ray, suffix <:+ middle → suffix ≠ [] → balance suffix ≠ 0) ∧
    let shape := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem UnbalancedThreeTurnValley.solver_correct {w : List Junction}
    (shape : UnbalancedThreeTurnValley w) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,right,firstMarked,lastMarked,unbalanced,reads | reads⟩ := shape
  · rw [reads]
    exact solveWordCached_iff_flatFoldable_of_unbalanced_three_turn_valley first left middle right
      firstMarked lastMarked unbalanced
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact solveWordCached_iff_flatFoldable_of_unbalanced_three_turn_valley first left middle right
      firstMarked lastMarked unbalanced


/-- A three-turn valley factor with neither an anchored left match
nor an anchored right match on a balanced floor suffix, in either traversal direction. -/
def UnarrangedThreeTurnValleyFactor (w : List Junction) : Prop :=
  ∃ (left middle right : List Ray), left ≠ [] ∧ right ≠ [] ∧
    (¬ ∃ v, Arrangable 0 v left.reverse middle) ∧
    (¬ ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧ ∃ v, Arrangable 0 v right suffix) ∧
    let shape := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    shape <:+: w ∨ shape <:+: reverseWord w

theorem UnarrangedThreeTurnValleyFactor.not_flatFoldable {w : List Junction}
    (bad : UnarrangedThreeTurnValleyFactor w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,right,firstMarked,lastMarked,noLeft,noRight,factor | factor⟩ := bad
  all_goals
    intro folded
    obtain ⟨leading,trailing,reads⟩ := factor
    have source : FlatFoldable (Assignment.fromJunctions first
        (leading ++ ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++
          valleyLabels right) ++ trailing)).get) := by
      rw [← List.append_assoc,reads]
      first | exact folded | exact (flatFoldable_iff_reverseWord first w).mp folded
    have restricted := flatFoldable_of_factor first _ _ _ source
    exact (three_turn_valley_matches_of_flatFoldable first left middle right lastMarked restricted).elim
      noLeft noRight

/-- At an empty outer run, the last turn is terminal. The nested
criterion then reduces to the right match of the two-turn core. -/
theorem solveWordCached_iff_flatFoldable_of_alternating_three_turns (first : Bool)
    (left middle ascent right : List Ray) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro w
  have onlyRays (rs : List Ray) {j : Junction} (mem : j ∈ valleyLabels rs) : j.switchWalls = true := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    cases r <;> rfl
  have rays (rs : List Ray) : (valleyLabels rs).filter (fun j => !j.switchWalls) = [] :=
    List.filter_eq_nil_iff.mpr (fun j hj => by simp [onlyRays rs hj])
  by_cases noLeft : left = []
  · subst left
    let core := valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    have shape : w = [Junction.east] ++ core := by simp [w,core,valleyLabels,List.append_assoc]
    have noValley : ¬ [Junction.east,.west] <+ core := by
      intro bad
      have turns := bad.filter (fun j : Junction => !j.switchWalls)
      simp only [core,List.filter_append,rays,List.filter_cons,List.filter_nil,
        List.nil_append,List.append_nil] at turns
      exact (by decide : ¬ [Junction.east,.west] <+ [.west,.east]) turns
    rw [shape,flatFoldable_iff_prepend_terminal_turns first [.east] core (by simp)]
    exact ⟨fun _ => flatFoldable_of_no_east_before_west first noValley,
      fun _ => solveWordCached_prepend_turns (solveWordCached_of_no_east_before_west noValley) (by simp)⟩
  by_cases noRight : right = []
  · subst right
    let core := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent
    have shape : w = core ++ [Junction.east] := by simp [w,core,valleyLabels]
    rw [shape,flatFoldable_iff_append_terminal_turns first core [.east] (by simp)]
    have atMostTwo : (core.filter (fun j => !j.switchWalls)).length ≤ 2 := by
      simp only [core,List.filter_append,rays,List.filter_cons,List.filter_nil,
        List.nil_append,List.append_nil]
      decide
    have coreCorrect := solveWordCached_iff_flatFoldable_of_at_most_two_turns first core atMostTwo
    constructor
    · intro accepted
      have yes : solveWordCached w = true := shape.symm ▸ accepted
      rcases (solveWordCached_iff_three_turn_rays_matches left middle ascent [] noLeft).mp yes
        with ⟨_,matchLeft⟩ | ⟨pre,u,v,parts,_,matchAscent⟩
      · have built := (accepted_and_folded_of_three_turn_rays_left_match first left middle ascent [] noLeft matchLeft).2
        change FlatFoldable (Assignment.fromJunctions first w.get) at built
        rwa [shape,flatFoldable_iff_append_terminal_turns first core [.east] (by simp)] at built
      · by_cases noAscent : ascent = []
        · subst ascent
          have eq : core = (valleyLabels left ++ [Junction.east] ++ valleyLabels middle) ++ [Junction.west] := by
            simp [core,valleyLabels]
          rw [eq,flatFoldable_iff_append_terminal_turns first _ [.west] (by simp)]
          apply flatFoldable_of_no_east_before_west first
          intro bad
          have belongs := bad.subset (by simp : Junction.west ∈ [Junction.east,.west])
          simp only [List.mem_append,List.mem_singleton] at belongs
          rcases belongs with (n | n) | n
          · exact Bool.false_ne_true (onlyRays left n)
          · cases n
          · exact Bool.false_ne_true (onlyRays middle n)
        · have rev : Arrangable 0 0 ascent v.reverse := by simpa using matchAscent.reverse
          have extra : Arrangable (- (0 : Int)) (balance (u.reverse ++ pre.reverse)) [] (u.reverse ++ pre.reverse) :=
            .done (by simp)
          have fit : Arrangable 0 (balance (u.reverse ++ pre.reverse)) ascent middle.reverse := by
            rw [parts,List.reverse_append,List.reverse_append,List.append_assoc]
            simpa using rev.append extra
          apply coreCorrect.mp
          exact (solveWordCached_iff_arrangable_valley left middle ascent noLeft noAscent).mpr (Or.inr ⟨_,fit⟩)
    · exact fun folded => solveWordCached_append_turn (coreCorrect.mpr folded) true
  · exact solveWordCached_iff_flatFoldable_of_three_turn_rays first left middle ascent right noLeft noRight

/-- Exactly three turns, alternating in either traversal direction. -/
def AlternatingThreeTurnValley (w : List Junction) : Prop :=
  ∃ left middle ascent right : List Ray,
    let shape := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    w = shape ∨ reverseWord w = shape

theorem AlternatingThreeTurnValley.solver_correct {w : List Junction}
    (shape : AlternatingThreeTurnValley w) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,middle,ascent,right,reads | reads⟩ := shape
  · rw [reads]
    exact solveWordCached_iff_flatFoldable_of_alternating_three_turns first left middle ascent right
  · rw [← solveWordCached_reverseWord w,flatFoldable_iff_reverseWord first w,reads]
    exact solveWordCached_iff_flatFoldable_of_alternating_three_turns first left middle ascent right

/-- A folded word cannot contain a rejected alternating three-turn valley. -/
def RejectedAlternatingThreeTurnFactor (w : List Junction) : Prop :=
  ∃ core, AlternatingThreeTurnValley core ∧ solveWordCached core = false ∧ core <:+: w

theorem RejectedAlternatingThreeTurnFactor.not_flatFoldable {w : List Junction}
    (bad : RejectedAlternatingThreeTurnFactor w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨core,shape,rejected,leading,trailing,rfl⟩ := bad
  intro folded
  have restricted := flatFoldable_of_factor first leading core trailing (by
    rw [← List.append_assoc]
    exact folded)
  exact Bool.noConfusion (rejected.symm.trans ((shape.solver_correct _).mpr restricted))

/-- A three-turn floor either has its nested ray matches or projects all
the way into the ascent, including when the ascent is ray-free. -/
theorem matches_or_full_projection_of_valley_ascent
    {n floorLength ascentLength descentLength : Nat} {word : Fin n → Junction} {first : Bool}
    {floorLetters ascentLetters descentLetters : List Ray}
    (floor : JunctionInterval n floorLength) (ascent : JunctionInterval n ascentLength)
    (descent : JunctionInterval n descentLength) (layout : TunnelWallOrder first word)
    (floorSize : floorLetters.length = floorLength) (ascentSize : ascentLetters.length = ascentLength)
    (descentSize : descentLetters.length = descentLength)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get (j.cast floorSize.symm)).junction)
    (readAscent : ∀ j, word (ascent.junction j) = (ascentLetters.get (j.cast ascentSize.symm)).junction)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get (j.cast descentSize.symm)).junction)
    (descentMarked : descentLetters ≠ [])
    {east west finalEast : Fin n}
    (eastKind : word east = .east) (westKind : word west = .west) (finalKind : word finalEast = .east)
    (floorStart : floor.start = east.val + 1) (floorEnd : floor.start + floorLength = west.val)
    (ascentStart : ascent.start = west.val + 1) (ascentEnd : ascent.start + ascentLength = finalEast.val)
    (descentStart : descent.start = finalEast.val + 1) :
    let Matches := ∃ pre under beyond, floorLetters = pre ++ (under ++ beyond) ∧
      Arrangable 0 0 descentLetters under ∧ Arrangable 0 0 ascentLetters.reverse (descentLetters ++ beyond)
    Matches ∨ ∃ route : ascent.RayProjection floor layout, route.host (Fin.last floorLength) = 0 ∧
      (InsideTunnel (wallInterval layout.wallRank (ascent.gap (route.host 0)))
        (wallInterval layout.wallRank east.castSucc) → Matches) := by
  subst floorLength ascentLength descentLength
  simp only [Fin.cast_eq_self] at readFloor readAscent readDescent
  by_cases marked : 0 < ascentLetters.length
  · have rays {xs : List Ray} {i : JunctionInterval n xs.length}
        (read : ∀ j, word (i.junction j) = (xs.get j).junction) (j : Fin xs.length) :
        (word (i.junction j)).switchWalls = true := by
      rw [read]
      cases xs.get j <;> rfl
    have finish (entry : NestedValleyEntry floor ascent layout finalEast) :=
      entry.arrangable rfl rfl rfl readFloor readAscent readDescent marked
        (List.length_pos_of_ne_nil descentMarked) westKind finalKind floorEnd ascentStart ascentEnd descentStart
    rcases nested_entry_or_full_ascent_projection floor ascent layout marked (rays readFloor) (rays readAscent)
      eastKind westKind finalKind floorStart floorEnd ascentStart ascentEnd with
      nested | ⟨route, atEnd, convert⟩
    · exact Or.inl (finish nested)
    · exact Or.inr ⟨route, atEnd, fun inside => finish (convert inside)⟩
  have empty : ascentLetters = [] := List.length_eq_zero_iff.mp (by omega)
  subst ascentLetters
  let r := descent.junction ⟨0, List.length_pos_of_ne_nil descentMarked⟩
  have rSide : (word r).switchWalls = true := by
    change (word (descent.junction _)).switchWalls = true
    rw [readDescent]
    cases descentLetters.get ⟨0, List.length_pos_of_ne_nil descentMarked⟩ <;> rfl
  have adjacent : west.val + 1 = finalEast.val := by simp_all
  have rStart : finalEast.val + 1 = r.val := descentStart.symm
  have convert {suffix : List Ray} (part : suffix <:+ floorLetters) (balanced : balance suffix = 0)
      {net : Int} (fit : Arrangable 0 net descentLetters suffix) :
      ∃ pre under beyond, floorLetters = pre ++ (under ++ beyond) ∧
        Arrangable 0 0 descentLetters under ∧ Arrangable 0 0 [] (descentLetters ++ beyond) := by
    obtain ⟨pre, split⟩ := part
    obtain ⟨before, last, beyond, read, fitted⟩ := fit.prefix_ending_at_match descentMarked
    refine ⟨pre, before ++ [last], beyond, split.symm.trans ?_, fitted, .done ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using congrArg (pre ++ ·) read
    · have total := fitted.total_balance
      rw [read, balance_append] at balanced
      rw [balance_append]
      omega
  rcases unmarked_match_or_full_ascent_of_word floor descent layout readFloor readDescent
    eastKind westKind finalKind rSide floorStart floorEnd adjacent rStart descentStart with
    ⟨_, part, balanced, ⟨_, fit⟩, _⟩ | ⟨allIn, finish⟩
  · exact Or.inl (convert part balanced fit)
  let route : ascent.RayProjection floor layout :=
    ⟨fun _ => 0, fun i => by
      change InsideTunnel (wallInterval layout.wallRank (floor.gap i)) (wallInterval layout.wallRank (ascent.gap 0))
      rw [show ascent.gap 0 = west.succ from Fin.ext (by simpa [gap] using ascentStart)]
      exact allIn i, fun _ => Or.inl rfl⟩
  refine Or.inr ⟨route, rfl, ?_⟩
  intro inside
  have peak : ascent.gap (route.host 0) = west.succ := Fin.ext (by simpa [route, gap] using ascentStart)
  rw [peak] at inside
  obtain ⟨_, part, balanced, ⟨_, fit⟩, _⟩ := finish inside
  exact convert part balanced fit

end MapFolding.GluingCandidate
