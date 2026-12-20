import MapFolding.ValleyThirdTurnStack
import MapFolding.ValleyProjectionBalance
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

private theorem valley_left_match_or_balanced_middle_of_enclosed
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
      (InsideTunnel (wallInterval layout.wallRank west.succ) (wallInterval layout.wallRank east.castSucc) ∧
        ∃ chain : RayRun w middle.start middleLength, middleLength % 2 = 0 ∧
          balance (List.ofFn chain.rayAt) = 0) := by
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
  · let chain : RayRun w middle.start middleLength :=
      ⟨middle.fits, fun j lo hi => by
        let i : Fin middleLength := ⟨j.val-middle.start,by omega⟩
        have read : middle.junction i = j := Fin.ext (by change middle.start+(j.val-middle.start) = j.val; omega)
        exact read ▸ middleRays i⟩
    have startPos : 0 < middle.start := by omega
    have finishBefore : middle.start+middleLength < w.length := middleEnd ▸ west.isLt
    have startAt : (⟨middle.start-1,by omega⟩ : Gap w) = east.castSucc := Fin.ext (by simp; omega)
    have endAt : (⟨middle.start+middleLength+1,by omega⟩ : Gap w) = west.succ :=
      Fin.ext (by change middle.start+middleLength+1 = west.val+1; omega)
    have inside (p : Gap w) (pm : p ∈ rayRunColumns w middle.start middleLength) :
        InsideTunnel (t p) (t west.succ) := by
      obtain ⟨lo,hi⟩ := mem_rayRunColumns.mp pm
      let i : Fin (middleLength+1) := ⟨p.val-middle.start,by omega⟩
      have atP : middle.gap i = p := Fin.ext (by change middle.start+(p.val-middle.start) = p.val; omega)
      exact atP ▸ enclosed i
    have balanced := chain.balance_of_nested_enclosing_turns layout startPos finishBefore
      (by simpa only [show (⟨middle.start-1,by omega⟩ : Fin w.length) = east from Fin.ext (by simp; omega)] using eastKind)
      (by simpa only [show (⟨middle.start+middleLength,finishBefore⟩ : Fin w.length) = west from Fin.ext middleEnd] using westKind)
      (fun p pm => endAt.symm ▸ inside p pm) (endAt.symm ▸ startAt.symm ▸ cWithin)
    exact Or.inr ⟨cWithin,chain,balanced.1,balanced.2⟩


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
  let cut := middle.junction j
  have different : cut ≠ entry := by
    intro eq
    have val := congrArg Fin.val eq
    change middle.start+j.val = entry.val at val
    omega
  have page : cut.val%2 = entry.val%2 := by
    change (middle.start+j.val)%2 = _
    omega
  let b := (w.get entry).switchWalls
  have keep := layout.same_side_link_between different page a b
  have firstAt : middle.gap 0 = entry.succ := Fin.ext (by simp [JunctionInterval.gap,starts])
  change ¬ BetweenWalls (layout.wallRank (middle.wall (link (middle.letters w.get) j a).1)).val
    (layout.wallRank (middle.wall (link (middle.letters w.get) j a).2)).val
      (layout.wallRank (middle.wall (false,0))).val
  rw [show middle.wall (false,0) = (false,entry.succ) from congrArg (Prod.mk false) firstAt]
  have old1 : middle.wall (link (middle.letters w.get) j a).1 = (a,cut.castSucc) := by
    simp [JunctionInterval.wall,link,cut,middle.gap_castSucc]
  have old2 : middle.wall (link (middle.letters w.get) j a).2 = (a ^^ (w.get cut).switchWalls,cut.succ) := by
    simp [JunctionInterval.wall,link,cut,middle.gap_succ,JunctionInterval.letters]
  rw [old1,old2]
  simp only [link,show (w.get entry).switchWalls = b from rfl,Bool.xor_self] at keep
  apply mt keep.mpr
  have covers (p : Fin (len+1)) (a : Bool) :
      (wallInterval layout.wallRank ceiling).1 < (layout.wallRank (a,middle.gap p)).val ∧
      (layout.wallRank (a,middle.gap p)).val < (wallInterval layout.wallRank ceiling).2 := by
    have n := inside p
    have ordered := layout.ordered (middle.gap p)
    cases a
    · exact ⟨n.1,ordered.trans n.2⟩
    · exact ⟨n.1.trans ordered,n.2⟩
  have left := covers j.castSucc a
  have right := covers j.succ (a ^^ (w.get cut).switchWalls)
  rw [middle.gap_castSucc] at left
  rw [middle.gap_succ] at right
  rcases outside with low | high
  · rintro (⟨cross,_⟩ | ⟨cross,_⟩)
    · exact (low.trans left.1).not_gt cross
    · exact (low.trans right.1).not_gt cross
  · rintro (⟨_,cross⟩ | ⟨_,cross⟩)
    · exact (right.2.trans high).not_gt cross
    · exact (left.2.trans high).not_gt cross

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
    ∃ v, Arrangable 0 v right suffix := by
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
  exact ⟨_,RayProjection.arrangable_of_forward_projection outer middle layout readA readM side phase
    route begins reaches exposed⟩

private theorem external_wall_of_ray_entry {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (j : Fin w.length) (ray : (w.get j).switchWalls = true)
    {ceiling : Gap w}
    (entry : InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank ceiling))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank ceiling))
    (a : Bool) :
    (layout.wallRank (a,j.castSucc)).val < (wallInterval layout.wallRank ceiling).1 ∨
      (wallInterval layout.wallRank ceiling).2 < (layout.wallRank (a,j.castSucc)).val := by
  let t := wallInterval layout.wallRank
  have disjoint : BelowTunnel (t j.castSucc) (t j.succ) ∨ BelowTunnel (t j.succ) (t j.castSucc) := by
    have apart := layout.disjoint_ray_columns j ray
    cases face : goingRight w j.val
    · simpa [leftTunnelColumn,rightTunnelColumn,face,or_comm,t] using apart
    · simpa [leftTunnelColumn,rightTunnelColumn,face,t] using apart
  have good := layout.ordered j.castSucc
  change (t j.castSucc).1 < (t j.castSucc).2 at good
  have diff : j.castSucc ≠ ceiling := by
    intro eq
    rw [← eq] at entry
    have valid := layout.ordered j.succ
    change (t j.succ).1 < (t j.succ).2 at valid
    change InsideTunnel (t j.succ) (t j.castSucc) at entry
    simp only [InsideTunnel,BelowTunnel] at entry disjoint
    rcases disjoint with low | high <;> omega
  rcases layout.laminar diff with low | high | within | wraps
  · cases a
    · exact Or.inl (good.trans low)
    · exact Or.inl low
  · cases a
    · exact Or.inr high
    · exact Or.inr (high.trans good)
  · exact (outside within).elim
  · change InsideTunnel (t ceiling) (t j.castSucc) at wraps
    change InsideTunnel (t j.succ) (t ceiling) at entry
    have side := layout.ordered j.succ
    change (t j.succ).1 < (t j.succ).2 at side
    simp only [InsideTunnel,BelowTunnel] at wraps entry disjoint
    rcases disjoint with low | high <;> omega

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


/-- A static fold of a three-turn valley matches the left arm to the
floor or the last arm to a balanced suffix of the floor. -/
theorem three_turn_valley_matches_of_flatFoldable (first : Bool)
    (left middle right : List Ray) (lastMarked : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right).get)) :
    (∃ v, Arrangable 0 v left.reverse middle) ∨
      ∃ suffix : List Ray, suffix <:+ middle ∧ balance suffix = 0 ∧
        ∃ v, Arrangable 0 v right suffix := by
  classical
  let w : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
  change FlatFoldable (Assignment.fromJunctions first w.get) at folded
  obtain ⟨a,b,c,e,u,d,r,readA,readB,readC,eKind,uKind,dKind,rKind,aEnd,bStart,bEnd,uEnd,dEnd,cStart⟩ :=
    ray_intervals left middle right lastMarked
  obtain ⟨layout⟩ : Nonempty (TunnelWallOrder first w.get) :=
    (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  let inside (i : Fin (middle.length+1)) :=
    InsideTunnel (wallInterval layout.wallRank (b.gap i)) (wallInterval layout.wallRank u.succ)
  have rayA (j : Fin left.length) : (w.get (a.junction j)).switchWalls = true := by
    rw [readA]
    cases left.get j <;> rfl
  have rayB (j : Fin middle.length) : (w.get (b.junction j)).switchWalls = true := by
    rw [readB]
    cases middle.get j <;> rfl
  by_cases allIn : ∀ i, inside i
  · rcases valley_left_match_or_balanced_middle_of_enclosed a b layout rayA rayB eKind uKind
      aEnd bStart bEnd allIn with reaches | ⟨insideOuter,run,even,balanced⟩
    · exact Or.inl ⟨_, RayProjection.arrangable_of_reaches_far_end a b layout readA readB aEnd bStart eKind reaches⟩
    · have reads := rayRun_reads_suffix b readB (cut := 0) (by simp)
        (show RayRun w (b.start+0) middle.length from run)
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
      have remaining := anchored_right_match_in_floor_suffix b c layout readB readC uKind dKind bStart bEnd
        uEnd cStart even (fun p => gapC ▸ allIn p) enters (Or.inl outerLeft)
      exact Or.inr ⟨middle,⟨[],rfl⟩,reads ▸ balanced,remaining⟩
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
    have remaining := anchored_right_match_in_floor_suffix suffixRun c layout readsSuffix readC uKind dKind
      offset.symm (by change b.start+skip+suffix.length = u.val; omega)
      uEnd cStart (size ▸ even) inSuffix enters outsideWall
    exact Or.inr ⟨suffix,⟨middle.take skip,List.take_append_drop skip middle⟩,balancedSuffix,remaining⟩

/-- A static fold supplies one of the two checked matchings of a
three-turn valley, so Morgan's solver accepts it. -/
theorem solveWordCached_complete_of_three_turn_valley (first : Bool)
    (left middle right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right).get)) :
    solveWordCached (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right) = true :=
  (solveWordCached_iff_three_turn_valley_matches left middle right firstMarked lastMarked).mpr
    (three_turn_valley_matches_of_flatFoldable first left middle right lastMarked folded)

/-- Morgan's solver is correct for three alternating turns with a
ray-free third run and marked outer runs. -/
theorem solveWordCached_iff_flatFoldable_of_three_turn_valley (first : Bool)
    (left middle right : List Ray) (firstMarked : left ≠ []) (lastMarked : right ≠ []) :
    let w : List Junction := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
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
    let w : List Junction := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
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
    let shape := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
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
    let shape := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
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
    let shape := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west,.east] ++ valleyLabels right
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

end MapFolding.GluingCandidate
