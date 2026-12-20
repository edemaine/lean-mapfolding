import MapFolding.TerminalRayCeiling

/-! When a prefix retains a whole component and all its exterior ports,
the component's wall order transfers to the original diagram. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- Transport the full local order of a component that survives in an
initial interval, including new exposed ports at its highest gap. -/
theorem Blocks.hasCheckedComponentOrder_from_prefix_with_outer_ports
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (small : Blocks first xs) {k : Fin (small.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {ord : WordDrawingOrder xs hs} {inj : Function.Injective hs}
    (suffix : List Junction) (read : word = short ++ suffix)
    (interval : JunctionInterval word.length short.length) (zero : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (small.columns k).map interval.gapEmbedding = blocks.columns i)
    (overlap : ∀ p q, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (newRoot : ∀ j p, p ∈ blocks.columns i → GapIncident p j → short.length ≤ j.val →
      (gapSegment order injective p).IsTop)
    (portsRetained : ∀ j l : Fin word.length, j.val % 2 = l.val % 2 →
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index l.castSucc ≠ blocks.index l.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word l) = i →
      j.val < short.length ∧ l.val < short.length)
    (maximal : ∀ q ∈ small.columns k, (gapSegment order injective (interval.gap q)).IsTop →
      (gapSegment ord inj q).IsTop)
    (orders : small.HasCheckedComponentOrder ord inj k) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨old, enclosed, ports⟩ := orders
  have phase : tunnelPhase first word.get (interval.gap 0) = first := by
    rw [show interval.gap 0 = 0 from Fin.ext (by simp [JunctionInterval.gap,zero])]
    rfl
  let source : PartialWallOrder (tunnelPhase first word.get (interval.gap 0))
      (interval.letters word.get) (small.columns k) := phase.symm ▸ letters.symm ▸ old.order
  have sourceCoord : source.coord = old.order.coord := by
    generalize tunnelPhase first word.get (interval.gap 0) = b at phase source
    generalize interval.letters word.get = w at letters source
    subst b
    subst w
    rfl
  obtain ⟨lifted, rank, exposed⟩ := interval.exists_transferred_partial_wall_order source
  let result : PartialWallOrder first word.get (blocks.columns i) := image ▸ lifted
  have coords : result.coord = lifted.coord := by
    generalize blocks.columns i = retained at image result
    subst retained
    rfl
  have exposedCast (side : Nat) (w : Wall word.length) : result.Exposed side w ↔ lifted.Exposed side w := by
    generalize blocks.columns i = retained at image result
    subst retained
    rfl
  have cover (p : Gap short) (pm : p ∈ small.columns k) : interval.gap p ∈ blocks.columns i :=
    image ▸ Finset.mem_map.mpr ⟨p,pm,rfl⟩
  have inImage (p : Gap word) (pm : p ∈ blocks.columns i) :
      ∃ q ∈ small.columns k, interval.gap q = p := Finset.mem_map.mp (image.symm ▸ pm)
  have tunnel (p : Gap short) (pm : p ∈ small.columns k) :
      coordinateInterval result.coord (interval.gap p) = coordinateInterval old.order.coord p := by
    rw [coords, ← sourceCoord]
    exact Prod.ext (rank (false,p) pm) (rank (true,p) pm)
  have enters (j : Fin short.length) :
      interval.gap (rightTunnelColumn short j) = rightTunnelColumn word (interval.junction j) := by
    have val : (interval.junction j).val = j.val := by simp [JunctionInterval.junction,zero]
    have right : goingRight word (interval.junction j).val = goingRight short j.val := by
      rw [val,read]
      simp only [goingRight, List.take_append_of_le_length j.isLt.le]
    simp only [rightTunnelColumn, right]
    split <;> simp
  have exits (j : Fin short.length) :
      interval.gap (leftTunnelColumn short j) = leftTunnelColumn word (interval.junction j) := by
    have val : (interval.junction j).val = j.val := by simp [JunctionInterval.junction,zero]
    have right : goingRight word (interval.junction j).val = goingRight short j.val := by
      rw [val,read]
      simp only [goingRight, List.take_append_of_le_length j.isLt.le]
    simp only [leftTunnelColumn, right]
    split <;> simp
  have side (j : Fin short.length) :
      RayStationStack.leftBelow first word (interval.junction j) = RayStationStack.leftBelow first short j := by
    have same := congrFun letters j
    change word.get (interval.junction j) = short.get j at same
    unfold RayStationStack.leftBelow
    rw [same, show (interval.junction j).val = j.val by simp [JunctionInterval.junction,zero]]
  have liftIncident {p : Gap short} {j : Fin short.length} :
      GapIncident p j → GapIncident (interval.gap p) (interval.junction j) := by
    rintro (rfl | rfl)
    · exact Or.inl (interval.gap_castSucc j)
    · exact Or.inr (interval.gap_succ j)
  have lowerIncident {p : Gap short} {j : Fin short.length} :
      GapIncident (interval.gap p) (interval.junction j) → GapIncident p j := by
    rintro (lo | hi)
    · exact Or.inl (interval.gapEmbedding.injective (lo.trans (interval.gap_castSucc _).symm))
    · exact Or.inr (interval.gapEmbedding.injective (hi.trans (interval.gap_succ _).symm))
  have lowerCut (j : Fin word.length) (occurs : j.val < short.length) :
      ∃ k, interval.junction k = j := by
    exact ⟨⟨j.val,occurs⟩, Fin.ext (by simp [JunctionInterval.junction,zero])⟩
  have oldCross {j : Fin short.length} {q : Gap short} (qm : q ∈ small.columns k) (port : GapIncident q j)
      (cross : blocks.index (interval.junction j).castSucc ≠ blocks.index (interval.junction j).succ) :
      small.index j.castSucc ≠ small.index j.succ := by
    intro together
    have both : RetainedCut (small.columns k) j := by
      rcases port with rfl | rfl
      · exact ⟨qm, small.mem_columns.mpr ((small.mem_columns.mp qm).trans together)⟩
      · exact ⟨small.mem_columns.mpr ((small.mem_columns.mp qm).trans together.symm), qm⟩
    have lo := cover _ both.1
    have hi := cover _ both.2
    rw [interval.gap_castSucc] at lo
    rw [interval.gap_succ] at hi
    exact cross ((blocks.mem_columns.mp lo).symm.trans (blocks.mem_columns.mp hi))
  have lives (p : Gap short) (mem : interval.gap p ∈ blocks.columns i) : p ∈ small.columns k := by
    have h : interval.gapEmbedding p ∈ (small.columns k).map interval.gapEmbedding := image.symm ▸ mem
    simpa only [Finset.mem_map'] using h
  let localOrder : blocks.LocalWallOrder height i := ⟨result, by
    intro p q pm qm ov lo
    obtain ⟨s, sm, rfl⟩ := inImage p pm
    obtain ⟨t, tm, rfl⟩ := inImage q qm
    rw [tunnel s sm, tunnel t tm]
    exact old.contains sm tm (overlap s t ov) ((levels s) ▸ (levels t) ▸ lo), by
    intro j cross p port pm wall
    by_cases occurs : j.val < short.length
    · obtain ⟨j', rfl⟩ := lowerCut j occurs
      obtain ⟨q, qm, rfl⟩ := inImage p pm
      have shortPort := lowerIncident port
      have free := old.exposed (oldCross qm shortPort cross) shortPort qm wall
      have carry : source.Exposed (j'.val % 2) (wall,q) := by
        generalize tunnelPhase first word.get (interval.gap 0) = b at phase source
        generalize interval.letters word.get = w at letters source
        subst b
        subst w
        exact free
      exact (exposedCast _ _).mpr (exposed j' (wall,q) qm carry)
    · have high := newRoot j p pm port (Nat.le_of_not_gt occurs)
      obtain ⟨q,qm,rfl⟩ := inImage p pm
      apply result.exposed_of_enclosing pm _ _ wall
      intro p other ne
      obtain ⟨s, sm, rfl⟩ := inImage p other
      rw [tunnel s sm, tunnel q qm]
      exact enclosed sm qm (fun same => ne (congrArg interval.gap same)) (maximal q qm high)⟩
  refine ⟨localOrder, ?_, ?_⟩
  · intro p q pm qm ne highest
    obtain ⟨s, sm, rfl⟩ := inImage p pm
    obtain ⟨t, tm, rfl⟩ := inImage q qm
    change InsideTunnel (coordinateInterval result.coord (interval.gap s))
      (coordinateInterval result.coord (interval.gap t))
    rw [tunnel s sm, tunnel t tm]
    exact enclosed sm tm (fun same => ne (congrArg interval.gap same)) (maximal t tm highest)
  · intro j l same crossJ crossL atJ atL
    have memJ := blocks.mem_columns.mpr atJ.symm
    have memL := blocks.mem_columns.mpr atL.symm
    obtain ⟨jBefore,lBefore⟩ := portsRetained j l same crossJ crossL atJ atL
    obtain ⟨j', rfl⟩ := lowerCut j jBefore
    obtain ⟨l', rfl⟩ := lowerCut l lBefore
    have rightPort {w : List Junction} (s : Fin w.length) : GapIncident (rightTunnelColumn w s) s := by
      cases heading : goingRight w s.val <;> simp [rightTunnelColumn, GapIncident, heading]
    have leftPort {w : List Junction} (s : Fin w.length) : GapIncident (leftTunnelColumn w s) s := by
      cases heading : goingRight w s.val <;> simp [leftTunnelColumn, GapIncident, heading]
    rw [← enters] at memJ
    rw [← exits] at memL
    have jMem := lives _ memJ
    have lMem := lives _ memL
    have parity : j'.val % 2 = l'.val % 2 := by
      simpa [JunctionInterval.junction,zero] using same
    have inside := ports parity (oldCross jMem (rightPort j') crossJ)
      (oldCross lMem (leftPort l') crossL) (small.mem_columns.mp jMem).symm (small.mem_columns.mp lMem).symm
    change if RayStationStack.leftBelow first word (interval.junction l') then
        BelowTunnel (coordinateInterval result.coord (rightTunnelColumn word (interval.junction j')))
          (coordinateInterval result.coord (leftTunnelColumn word (interval.junction l')))
      else BelowTunnel (coordinateInterval result.coord (leftTunnelColumn word (interval.junction l')))
        (coordinateInterval result.coord (rightTunnelColumn word (interval.junction j')))
    rw [side, ← enters, ← exits, tunnel _ jMem, tunnel _ lMem]
    exact inside

/-- Transport the full local order of a component that survives in an
initial interval, including its exterior comparisons. -/
theorem Blocks.hasCheckedComponentOrder_from_prefix
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (small : Blocks first xs) {k : Fin (small.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {ord : WordDrawingOrder xs hs} {inj : Function.Injective hs}
    (suffix : List Junction) (read : word = short ++ suffix)
    (interval : JunctionInterval word.length short.length) (zero : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (small.columns k).map interval.gapEmbedding = blocks.columns i)
    (overlap : ∀ p q, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (available : ∀ j p, p ∈ blocks.columns i → GapIncident p j → j.val < short.length)
    (maximal : ∀ q ∈ small.columns k, (gapSegment order injective (interval.gap q)).IsTop →
      (gapSegment ord inj q).IsTop)
    (orders : small.HasCheckedComponentOrder ord inj k) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_from_prefix_with_outer_ports small suffix read interval zero
    letters image overlap levels _ _ maximal orders
  · intro j p pm port outside
    exact (outside.not_gt (available j p pm port)).elim
  · intro j l same crossJ crossL atJ atL
    have rightPort : GapIncident (rightTunnelColumn word j) j := by
      cases heading : goingRight word j.val <;> simp [rightTunnelColumn, GapIncident, heading]
    have leftPort : GapIncident (leftTunnelColumn word l) l := by
      cases heading : goingRight word l.val <;> simp [leftTunnelColumn, GapIncident, heading]
    exact ⟨available j _ (blocks.mem_columns.mpr atJ.symm) rightPort,
      available l _ (blocks.mem_columns.mpr atL.symm) leftPort⟩

/-- A retained component can inherit its local order when the final
ray is incident to its highest gap and has no exterior comparison
on the same folded side. -/
theorem Blocks.hasCheckedComponentOrder_of_clipped_final_ray_with_outer_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (maximal : (gapSegment order injective (Fin.last word.length)).IsTop)
    (retains : Fin.last word.length ∉ blocks.columns i)
    (outermost : ∀ q ∈ blocks.columns i, q.val + 1 = word.length →
      (gapSegment order injective q).IsTop)
    (sameSideBefore : ∀ j l : Fin word.length, j.val % 2 = l.val % 2 →
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index l.castSucc ≠ blocks.index l.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word l) = i →
      j.val + 1 < word.length ∧ l.val + 1 < word.length)
    (shorter : ∀ s : List Junction, word = s ++ [if m.2 = .north then .north else .south] →
      CheckedComponentOrders s) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases empty : ¬ (blocks.columns i).Nonempty
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
      (fun _ kept => empty ⟨_,kept.1⟩)
  obtain ⟨p, pm⟩ := not_not.mp empty
  have fullWord := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let long := RayDiagram.word (pre ++ [r])
  let last := Fin.last long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  let full (q : Gap long) := Segment.ofColumn whole q
  have castGap (q : Gap long) : cast (congrArg Segment drawn) (gapSegment order injective q) = full q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have carryTop {as bs : List Run} (eq : as = bs) (s : Segment as) :
      (cast (congrArg Segment eq) s).IsTop ↔ s.IsTop := by
    cases eq
    rfl
  have carryRoot {as bs : List Run} (eq : as = bs) (ok : check bs = true) (a b : Segment as) :
      topComponent (eq.symm ▸ ok) a = topComponent (eq.symm ▸ ok) b ↔
        topComponent ok (cast (congrArg Segment eq) a) =
          topComponent ok (cast (congrArg Segment eq) b) := by
    cases eq
    rfl
  have roofTop : (full last).IsTop := castGap last ▸ (carryTop drawn _).mpr maximal
  have fullTop (a b : Gap long) : blocks.index a = blocks.index b ↔
      topComponent whole (full a) = topComponent whole (full b) := by
    rw [top, ← castGap a, ← castGap b, ← carryRoot drawn whole]
  obtain ⟨runs,ok,embed,deleted,read,levels,overlaps,_,columns,atLast,_,preserves,_⟩ :=
    exists_scaled_top_final_ray_clip_preserving_components whole marks roofTop
  let short := RayDiagram.word runs
  have readPrefix : long = short ++ [if m.2 = .north then .north else .south] := read
  have length : long.length = short.length + 1 := by
    rw [readPrefix, List.length_append, List.length_singleton]
  obtain ⟨xs,hs,ord,inj,shortStations,drawing⟩ := exists_indexed_drawing_of_check ok
  have valid : check (drawWord xs hs) = true := drawing.symm ▸ ok
  let shortSeg (q : Gap short) := cast (congrArg Segment drawing) (gapSegment ord inj q)
  obtain ⟨small, shortTop⟩ := exists_blocks first ord inj shortStations valid
  let interval : JunctionInterval long.length short.length := ⟨0, by omega⟩
  have letters : interval.letters long.get = short.get := by
    funext j
    apply Option.some.inj
    have idx : (interval.junction j).val = j.val := Nat.zero_add _
    calc
      some (interval.letters long.get j) = long[(interval.junction j).val]? :=
        (List.getElem?_eq_getElem (interval.junction j).isLt).symm
      _ = short[j.val]? := by rw [idx, readPrefix, List.getElem?_append_left j.isLt]
      _ = some (short.get j) := List.getElem?_eq_getElem j.isLt
  have shortIndex (q : Gap long) (qm : q ∈ blocks.columns i) : q.val < short.length + 1 := by
    have ne : q.val ≠ long.length := by
      intro eq
      have same : q = last := Fin.ext eq
      apply retains
      change last ∈ blocks.columns i
      rwa [← same]
    have bound : q.val < long.length + 1 := q.isLt
    omega
  let rep : Gap short := ⟨p.val, shortIndex p pm⟩
  let index := small.index rep
  have atRep : interval.gap rep = p := Fin.ext (Nat.zero_add _)
  have project (q : Gap short) : embed (shortSeg q) = full (interval.gap q) := by
    unfold shortSeg
    rw [CeilingCut.cast_gapSegment_eq_ofColumn ord inj ok drawing q]
    exact columns _ _ (Nat.zero_add _).symm
  let roof := topComponent whole (full p)
  have rootSurvives : roof.val ≠ deleted := by
    intro gone
    have pBelow := within_topComponent whole (full p)
    change (full p).Within roof.val at pBelow
    rw [gone,atLast] at pBelow
    have same := topComponent_eq_of_within whole (b := ⟨full last,roofTop⟩) pBelow
    have lastTop := topComponent_eq_of_within whole (b := ⟨full last,roofTop⟩) (Within.refl _)
    have mem : last ∈ blocks.columns i := blocks.mem_columns.mpr
      ((blocks.mem_columns.mp pm).trans ((fullTop p last).mpr (same.trans lastTop.symm)))
    exact retains mem
  have forward {a b : Segment runs} (inside : a.Within b) : (embed a).Within (embed b) := by
    have step (s t : Segment runs) (next : s.OverlapsBelow b.height t) :
        (embed s).OverlapsBelow (embed b).height (embed t) := by
      simpa only [Segment.OverlapsBelow, levels, overlaps] using next
    exact ⟨by simpa only [levels] using inside.height_le, le_rfl,
      Relation.ReflTransGen.lift embed step a b inside.2.2⟩
  have repRoot : embed (topComponent ok (shortSeg rep)).val = roof.val := by
    apply preserves _ _ roof.property rootSurvives
    rw [project,atRep]
    exact within_topComponent whole (full p)
  have belongs (q : Gap short) : q ∈ small.columns index ↔ interval.gap q ∈ blocks.columns i := by
    rw [small.mem_columns, shortTop, carryRoot drawing ok, blocks.mem_columns, blocks.mem_columns.mp pm, fullTop]
    change topComponent ok (shortSeg rep) = topComponent ok (shortSeg q) ↔
      roof = topComponent whole (full (interval.gap q))
    constructor
    · intro eq
      have inside := forward (within_topComponent ok (shortSeg q))
      change (embed (shortSeg q)).Within (embed (topComponent ok (shortSeg q)).val) at inside
      rw [project, ← eq, repRoot] at inside
      exact (topComponent_eq_of_within whole (b := roof) inside).symm
    · intro eq
      have inside : (embed (shortSeg q)).Within roof.val := by
        rw [project,eq]
        exact within_topComponent whole _
      have same := preserves _ _ roof.property rootSurvives inside
      exact Subtype.ext (embed.injective (repRoot.trans same.symm))
  have image : (small.columns index).map interval.gapEmbedding = blocks.columns i := by
    ext q
    constructor
    · intro qm
      obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp qm
      exact (belongs u).mp um
    · intro qm
      let s : Gap short := ⟨q.val, shortIndex q qm⟩
      have eq : interval.gap s = q := Fin.ext (Nat.zero_add _)
      exact Finset.mem_map.mpr ⟨s, (belongs s).mpr (eq.symm ▸ qm), eq⟩
  have height_cast {as bs : List Run} (eq : as = bs) (a : Segment as) :
      (cast (congrArg Segment eq) a).height = a.height := by cases eq; rfl
  have overlap_cast {as bs : List Run} (eq : as = bs) (a b : Segment as) :
      (cast (congrArg Segment eq) a).Overlaps (cast (congrArg Segment eq) b) ↔ a.Overlaps b := by
    cases eq; rfl
  have within_cast {as bs : List Run} (eq : as = bs) (a b : Segment as) :
      (cast (congrArg Segment eq) a).Within (cast (congrArg Segment eq) b) ↔ a.Within b := by
    cases eq; rfl
  have level (q : Gap short) : height (gapRun long (interval.gap q)) = hs (gapRun short q) := by
    have same := levels (shortSeg q)
    rw [project, ← castGap] at same
    unfold shortSeg at same
    rw [height_cast drawn, height_cast drawing] at same
    simpa only [Segment.height, gapSegment_height] using same
  have intersect (q s : Gap short) : GapOverlap x (interval.gap q) (interval.gap s) → GapOverlap xs q s := by
    have same := overlaps (shortSeg q) (shortSeg s)
    rw [project, project, ← castGap, ← castGap] at same
    unfold shortSeg at same
    rw [overlap_cast drawn, overlap_cast drawing] at same
    exact same.mp
  have newRoot (j : Fin long.length) (q : Gap long) (qm : q ∈ blocks.columns i)
      (incident : GapIncident q j) (outside : short.length ≤ j.val) : (gapSegment order injective q).IsTop := by
    have bound : j.val < long.length := j.isLt
    have index : q.val = j.val ∨ q.val = j.val + 1 := incident.imp (congrArg Fin.val) (congrArg Fin.val)
    have before : q.val < short.length + 1 := shortIndex q qm
    have shrunk : j.val < short.length + 1 := by rwa [← length]
    have atEnd : j.val = short.length := le_antisymm (Nat.le_of_lt_succ shrunk) outside
    have qIndex : q.val = short.length := index.elim
      (fun eq => eq.trans atEnd)
      (fun eq => by
        have same := eq.trans (congrArg (· + 1) atEnd)
        exact (Nat.lt_irrefl _ (before.trans_eq same.symm)).elim)
    exact outermost q qm ((congrArg (· + 1) qIndex).trans length.symm)
  have portsRetained (j l : Fin long.length) (same : j.val % 2 = l.val % 2)
      (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (lCross : blocks.index l.castSucc ≠ blocks.index l.succ)
      (enter : blocks.index (rightTunnelColumn long j) = i)
      (exit : blocks.index (leftTunnelColumn long l) = i) : j.val < short.length ∧ l.val < short.length := by
    have ⟨lo,hi⟩ : j.val + 1 < long.length ∧ l.val + 1 < long.length :=
      sameSideBefore j l same jCross lCross enter exit
    have left : j.val + 1 < short.length + 1 := by rwa [← length]
    have right : l.val + 1 < short.length + 1 := by rwa [← length]
    exact ⟨Nat.lt_of_succ_lt_succ left, Nat.lt_of_succ_lt_succ right⟩
  have topAfter (q : Gap short) (_ : q ∈ small.columns index)
      (oldTop : (gapSegment order injective (interval.gap q)).IsTop) : (gapSegment ord inj q).IsTop := by
    have fullMax : (full (interval.gap q)).IsTop := castGap _ ▸ (carryTop drawn _).mpr oldTop
    intro t h
    have casted := (within_cast drawing (gapSegment ord inj q) t).mpr h
    have lifted := forward casted
    change (embed (shortSeg q)).Within (embed (cast (congrArg Segment drawing) t)) at lifted
    rw [project] at lifted
    have same : embed (shortSeg q) = embed (cast (congrArg Segment drawing) t) :=
      (project q).trans (fullMax _ lifted)
    have cancel {as bs : List Run} (eq : as = bs) : Function.Injective (cast (congrArg Segment eq)) := by
      cases eq
      exact fun _ _ h => h
    exact cancel drawing (embed.injective same)
  exact blocks.hasCheckedComponentOrder_from_prefix_with_outer_ports small _ readPrefix interval rfl letters image
    intersect level newRoot portsRetained topAfter (shorter short readPrefix first xs hs ord inj shortStations valid small shortTop index)

private theorem ports_before_last_of_away
    {word : List Junction} {x : WordPoint word → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (away : ∀ q ∈ blocks.columns i, q.val + 1 < word.length) :
    ∀ j l : Fin word.length, j.val % 2 = l.val % 2 →
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index l.castSucc ≠ blocks.index l.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word l) = i →
      j.val + 1 < word.length ∧ l.val + 1 < word.length := by
  intro j l _ _ _ enter exit
  have jMem := blocks.mem_columns.mpr enter.symm
  have lMem := blocks.mem_columns.mpr exit.symm
  have jIndex : (rightTunnelColumn word j).val = j.val ∨ (rightTunnelColumn word j).val = j.val + 1 := by
    cases heading : goingRight word j.val <;> simp [rightTunnelColumn, heading]
  have lIndex : (leftTunnelColumn word l).val = l.val ∨ (leftTunnelColumn word l).val = l.val + 1 := by
    cases heading : goingRight word l.val <;> simp [leftTunnelColumn, heading]
  have jBound := away _ jMem
  have lBound := away _ lMem
  omega

/-- A component away from the two gaps incident to a maximal terminal
ray inherits its order, including all exterior comparisons, after
clipping that ray. -/
theorem Blocks.hasCheckedComponentOrder_of_clipped_final_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (maximal : (gapSegment order injective (Fin.last word.length)).IsTop)
    (away : ∀ q ∈ blocks.columns i, q.val + 1 < word.length)
    (shorter : ∀ s : List Junction, word = s ++ [if m.2 = .north then .north else .south] →
      CheckedComponentOrders s) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_clipped_final_ray_with_outer_ports stations checked top
    drawn marks maximal _ _ _ shorter
  · intro member
    have impossible : word.length + 1 < word.length := away _ member
    omega
  · intro q qm eq
    exact ((away q qm).ne eq).elim
  · exact ports_before_last_of_away blocks away

/-- Data allowing a component to be read in the prefix obtained by
clipping a maximal final ray. -/
structure Blocks.RetainedByTerminalClip {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  maximal : (gapSegment order injective (Fin.last word.length)).IsTop
  retains : Fin.last word.length ∉ blocks.columns i
  outermost : ∀ q ∈ blocks.columns i, q.val + 1 = word.length →
    (gapSegment order injective q).IsTop
  sameSideBefore : ∀ j l : Fin word.length, j.val % 2 = l.val % 2 →
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index l.castSucc ≠ blocks.index l.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word l) = i →
    j.val + 1 < word.length ∧ l.val + 1 < word.length

/-- A component away from both incidences of the last ray can be
transported without introducing an exterior port. -/
def Blocks.RetainedByTerminalClip.of_away
    {word : List Junction} {x : WordPoint word → Nat} {first : Bool}
    {height : RunIndex word → Nat} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (maximal : (gapSegment order injective (Fin.last word.length)).IsTop)
    (away : ∀ q ∈ blocks.columns i, q.val + 1 < word.length) :
    blocks.RetainedByTerminalClip i order injective :=
  ⟨pre,r,keep,m,drawn,marks,maximal,
    (fun h => (Nat.not_lt_of_ge (Nat.le_succ word.length)) (away _ h)),
    (fun q qm eq => ((away q qm).ne eq).elim), ports_before_last_of_away blocks away⟩

/-- The component-order induction transports components that retain
compatible exterior ports after clipping the maximal terminal ray. -/
theorem checkedComponentOrders_of_remaining_after_terminal_clipping
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ blocks.HasCeilingOverSingleLowerRun height i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) →
        ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        ¬ Nonempty (blocks.CoveredFinalRayWithCeilingPorts (height := height) i) →
        ¬ Nonempty (blocks.CoveredTerminalRayCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredTerminalRayCeiling i order injective) →
        ¬ Nonempty (blocks.RetainedByTerminalClip i order injective) →
        (∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  apply checkedComponentOrders_of_remaining_after_terminal_ray
  intro word first x height order injective stations checked blocks top i
    turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal ceilingOnly covered uncovered smaller
  by_cases clip : Nonempty (blocks.RetainedByTerminalClip i order injective)
  · obtain ⟨shape⟩ := clip
    exact blocks.hasCheckedComponentOrder_of_clipped_final_ray_with_outer_ports stations checked top
      shape.drawing shape.marks shape.maximal shape.retains shape.outermost shape.sameSideBefore
      (fun s read => smaller s (by rw [read]; simp))
  · exact remaining word first x height order injective stations checked blocks top i
      turns single spanning aligned cutFree chain terminal finalRun coveredFinal nonterminal ceilingOnly covered uncovered clip smaller

end MapFolding.ComponentAssembly
