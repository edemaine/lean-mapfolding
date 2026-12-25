import MapFolding.CeilingCutInductionCases

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- Order a ceiling's child by transporting its order in
a shorter contiguous word. The attaching walls are exposed when the port
encloses the child or the child retains no links on its folded side. -/
theorem RayChainSections.exists_child_order_from_interval_with_coordinates
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first subFirst : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainSections first x columns count)
    {blocks : Blocks subFirst xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length)
    (startPhase : tunnelPhase first word.get (interval.gap 0) = subFirst)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, ∀ j : Fin word.length,
      GapIncident (interval.gap p) j →
      (j.val < interval.start ∨ interval.start + short.length ≤ j.val) →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ k : Fin word.length, RetainedCut (chain.part child) k → k.val % 2 ≠ j.val % 2)) :
    ∃ out : chain.ChildOrder height child, ∀ p ∈ blocks.columns idx,
      coordinateInterval out.order.coord (interval.gap p) =
        coordinateInterval localOrder.order.coord p := by
  let shifted : PartialWallOrder (tunnelPhase first word.get (interval.gap 0))
      (interval.letters word.get) (blocks.columns idx) := startPhase.symm ▸ letters.symm ▸ localOrder.order
  have shiftCoord : shifted.coord = localOrder.order.coord := by
    generalize tunnelPhase first word.get (interval.gap 0) = phase at startPhase shifted
    generalize interval.letters word.get = read at letters shifted
    subst phase
    subst read
    rfl
  obtain ⟨tilted, coord, expose⟩ := interval.exists_transferred_partial_wall_order shifted
  let walls : PartialWallOrder first word.get (chain.part child) := image ▸ tilted
  have wallCoord : walls.coord = tilted.coord := by
    generalize chain.part child = cols at image walls
    subst cols
    rfl
  have exposeWalls (s : Nat) (w : Wall word.length) : walls.Exposed s w ↔ tilted.Exposed s w := by
    generalize chain.part child = cols at image walls
    subst cols
    rfl
  have sameCoord (p : Gap short) (pm : p ∈ blocks.columns idx) :
      coordinateInterval walls.coord (interval.gap p) = coordinateInterval localOrder.order.coord p := by
    rw [wallCoord, ← shiftCoord]
    exact Prod.ext (coord (false, p) pm) (coord (true, p) pm)
  refine ⟨⟨walls, ?_, ?_⟩, sameCoord⟩
  · intro p q pm qm ov low
    obtain ⟨s, sm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ pm)
    obtain ⟨t, tm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ qm)
    change InsideTunnel (coordinateInterval walls.coord (interval.gap s))
      (coordinateInterval walls.coord (interval.gap t))
    rw [sameCoord s sm, sameCoord t tm]
    exact localOrder.contains sm tm (overlaps s t ov) (by
      change height (gapRun word (interval.gap s)) < height (gapRun word (interval.gap t)) at low
      rwa [← levels s, ← levels t])
  · intro j leaves p pm incident a
    obtain ⟨q, qm, eq⟩ := Finset.mem_map.mp (image.symm ▸ pm)
    change interval.gap q = p at eq
    subst p
    apply (exposeWalls _ _).mpr
    by_cases inside : interval.start ≤ j.val ∧ j.val < interval.start + short.length
    · let k : Fin short.length := ⟨j.val - interval.start, by omega⟩
      have atJ : interval.junction k = j := Fin.ext (Nat.add_sub_of_le inside.1)
      have atQ : GapIncident q k := by
        rcases incident with left | right
        · exact Or.inl (interval.gapEmbedding.injective (left.trans (atJ ▸ interval.gap_castSucc k).symm))
        · exact Or.inr (interval.gapEmbedding.injective (right.trans (atJ ▸ interval.gap_succ k).symm))
      have crosses : blocks.index k.castSucc ≠ blocks.index k.succ := by
        intro same
        have member : RetainedCut (blocks.columns idx) k := by
          rcases atQ with rfl | rfl
          · exact ⟨qm, blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same)⟩
          · exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp qm).trans same.symm), qm⟩
        apply leaves
        rw [← atJ, RetainedCut, ← interval.gap_castSucc, ← interval.gap_succ, ← image]
        exact ⟨Finset.mem_map.mpr ⟨_, member.1, rfl⟩, Finset.mem_map.mpr ⟨_, member.2, rfl⟩⟩
      have free := localOrder.exposed crosses atQ qm a
      have source : shifted.Exposed (k.val % 2) (a, q) := by
        generalize tunnelPhase first word.get (interval.gap 0) = phase at startPhase shifted
        generalize interval.letters word.get = read at letters shifted
        subst phase
        subst read
        exact free
      rw [← atJ]
      exact expose k (a, q) qm source
    · rcases attached q qm j incident (by omega) with enclosed | free
      · have extreme : ∀ p ∈ (blocks.columns idx).map interval.gapEmbedding, p ≠ interval.gap q →
            InsideTunnel (coordinateInterval tilted.coord p) (coordinateInterval tilted.coord (interval.gap q)) := by
          intro p pm ne
          obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp pm
          have same (p : Gap short) (pm : p ∈ blocks.columns idx) :
              coordinateInterval tilted.coord (interval.gap p) = coordinateInterval localOrder.order.coord p := by
            rw [← wallCoord]
            exact sameCoord p pm
          change InsideTunnel (coordinateInterval tilted.coord (interval.gap v))
            (coordinateInterval tilted.coord (interval.gap q))
          rw [same v vm, same q qm]
          exact enclosed v vm (fun eq => ne (congrArg interval.gap eq))
        exact tilted.exposed_of_enclosing (Finset.mem_map.mpr ⟨q, qm, rfl⟩) extreme _ a
      · intro k kept parity _
        exact (free k (image ▸ kept) parity).elim

theorem RayChainPartition.exists_child_order_from_interval
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first subFirst : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks subFirst xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length)
    (startPhase : tunnelPhase first word.get (interval.gap 0) = subFirst)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, ∀ j : Fin word.length,
      GapIncident (interval.gap p) j →
      (j.val < interval.start ∨ interval.start + short.length ≤ j.val) →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ k : Fin word.length, RetainedCut (chain.part child) k → k.val % 2 ≠ j.val % 2)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out, _⟩ := chain.sections.exists_child_order_from_interval_with_coordinates interval startPhase letters
    image overlaps levels localOrder attached
  exact ⟨⟨out.order,out.contains,out.exposed⟩⟩

/-- Order a ceiling's child by transporting its order in
the shorter prefix. The attaching walls are exposed when the port
encloses the child or the child retains no links on its folded side. -/
theorem RayChainSections.exists_child_order_from_prefix_with_coordinates
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainSections first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, p.val = short.length →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ j : Fin word.length, RetainedCut (chain.part child) j → j.val % 2 ≠ short.length % 2)) :
    ∃ out : chain.ChildOrder height child, ∀ p ∈ blocks.columns idx,
      coordinateInterval out.order.coord (interval.gap p) =
        coordinateInterval localOrder.order.coord p := by
  have startPhase : tunnelPhase first word.get (interval.gap 0) = first := by
    have zero : interval.gap 0 = 0 := Fin.ext (by simp [JunctionInterval.gap, start])
    rw [zero]
    rfl
  apply chain.exists_child_order_from_interval_with_coordinates interval startPhase letters image overlaps levels localOrder
  intro q qm j incident outside
  have ends : q.val = short.length ∧ j.val = short.length := by
    have idx := j.isLt
    have qBound := q.isLt
    rcases incident with left | right
    · have eq := congrArg Fin.val left
      change interval.start + q.val = j.val at eq
      omega
    · have eq := congrArg Fin.val right
      change interval.start + q.val = j.val + 1 at eq
      omega
  exact (attached q qm ends.1).imp id
    (fun free k kept same => free k kept (same.trans (congrArg (· % 2) ends.2)))

theorem RayChainPartition.exists_child_order_from_prefix
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (attached : ∀ p ∈ blocks.columns idx, p.val = short.length →
      (∀ q ∈ blocks.columns idx, q ≠ p →
        InsideTunnel (coordinateInterval localOrder.order.coord q)
          (coordinateInterval localOrder.order.coord p)) ∨
      (∀ j : Fin word.length, RetainedCut (chain.part child) j → j.val % 2 ≠ short.length % 2)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out, _⟩ := chain.sections.exists_child_order_from_prefix_with_coordinates interval start letters
    image overlaps levels localOrder attached
  exact ⟨⟨out.order,out.contains,out.exposed⟩⟩

/-- Order a terminal ceiling's child by transporting its order in
the shorter prefix. A terminal port that encloses the child already
exposes both its walls for reattachment. -/
theorem RayChainPartition.exists_child_order_from_terminal_prefix
    {word short : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {xs : WordPoint short → Nat} {hs : RunIndex short → Nat} {first : Bool}
    {columns : Finset (Gap word)} {count : Nat} (chain : RayChainPartition first x columns count)
    {blocks : Blocks first xs} {child : Fin (count + 1)} {idx : Fin (blocks.boundaries + 1)}
    (_length : short.length + 1 = word.length)
    (interval : JunctionInterval word.length short.length) (start : interval.start = 0)
    (letters : interval.letters word.get = short.get)
    (image : (blocks.columns idx).map interval.gapEmbedding = chain.part child)
    (overlaps : ∀ p q : Gap short, GapOverlap x (interval.gap p) (interval.gap q) → GapOverlap xs p q)
    (levels : ∀ p : Gap short, height (gapRun word (interval.gap p)) = hs (gapRun short p))
    (localOrder : blocks.LocalWallOrder hs idx)
    (enclosed : ∀ p ∈ blocks.columns idx, p.val = short.length → ∀ q ∈ blocks.columns idx, q ≠ p →
      InsideTunnel (coordinateInterval localOrder.order.coord q)
        (coordinateInterval localOrder.order.coord p)) :
    Nonempty (chain.ChildOrder height child) :=
  chain.exists_child_order_from_prefix interval start letters image overlaps levels localOrder
    (fun p pm last => Or.inl (enclosed p pm last))

/-- A lower component of a deleted final run inherits a child
order from the shorter checked word. The attaching port is exposed
when it is highest or the child retains no links on the attaching side. -/
theorem RayChainPartition.exists_child_order_of_maximal_final_run_with_enclosure
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part child, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part child) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    ∃ out : chain.ChildOrder height child,
      ∀ u ∈ chain.part child,
        (∀ q ∈ chain.part child, q ≠ u → height (gapRun _ q) < height (gapRun _ u)) →
        ∀ q ∈ chain.part child, q ≠ u →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord u) := by
  let long := RayDiagram.word (pre ++ [r])
  let short := RayDiagram.word pre
  obtain ⟨xs, hs, ord, inj, valid, drawing, related, stations, sameChild⟩ :=
    CeilingCut.exists_indexed_lower_components_of_maximal_final_run whole nonempty root run suffixTop
  have snoc := List.dropLast_append_getLast nonempty
  have wordRead := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [snoc] at wordRead
  have length : short.length < long.length := by
    change (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length
    rw [wordRead]
    simp [List.length_append]
  let interval : JunctionInterval long.length short.length := ⟨0, by omega⟩
  have start : interval.start = 0 := rfl
  have letters : interval.letters long.get = short.get := by
    funext j
    have before : j.val < short.length := j.isLt
    have index : (interval.junction j).val = j.val := Nat.zero_add _
    apply Option.some.inj
    calc
      some (interval.letters long.get j) = long[(interval.junction j).val]? :=
        (List.getElem?_eq_getElem (interval.junction j).isLt).symm
      _ = short[j.val]? := by
        rw [index]
        change (RayDiagram.word (pre ++ [r]))[j.val]? = (RayDiagram.word pre)[j.val]?
        rw [wordRead, List.append_assoc, List.getElem?_append_left before]
      _ = some (short.get j) := List.getElem?_eq_getElem before
  have rootPositive : 0 < root.height := Nat.zero_lt_of_lt nonroot
  have retained (q : Gap long) (qm : q ∈ chain.part child) : q.val ≤ short.length := by
    have below := ((component q).mp qm).2.1
    have survives : (Segment.ofColumn whole q).run ∈ pre := by
      rcases List.mem_append.mp (Segment.ofColumn whole q).runMem with keep | last
      · exact keep
      · have atR := List.mem_singleton.mp last
        have same : (Segment.ofColumn whole q).height = root.height := by
          change (Segment.ofColumn whole q).run.height = root.run.height
          rw [atR, run]
        omega
    exact Segment.column_index_le_of_run_mem_prefix (drawing ▸ valid) whole length.le q survives
  have pm : p ∈ chain.part child := (component p).mpr (ConnectedBelow.refl (by omega))
  let rep : Gap short := ⟨p.val, Nat.lt_succ_of_le (retained p pm)⟩
  obtain ⟨smallerBlocks, top⟩ := exists_blocks first ord inj stations valid
  let index := smallerBlocks.index rep
  have members (q : Gap short) :
      q ∈ smallerBlocks.columns index ↔ interval.gap q ∈ chain.part child := by
    rw [smallerBlocks.mem_columns, top, sameChild rep q p (interval.gap q) rfl (Nat.zero_add _).symm under]
    exact (component (interval.gap q)).symm
  have image : (smallerBlocks.columns index).map interval.gapEmbedding = chain.part child := by
    ext q
    constructor
    · intro mem
      obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp mem
      exact (members u).mp um
    · intro mem
      let u : Gap short := ⟨q.val, Nat.lt_succ_of_le (retained q mem)⟩
      have eq : interval.gap u = q := Fin.ext (Nat.zero_add _)
      exact Finset.mem_map.mpr ⟨u, (members u).mpr (eq.symm ▸ mem), eq⟩
  have box {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      let t := cast (congrArg Segment eq) s
      t.height = s.height ∧ t.left = s.left ∧ t.right = s.right := by
    cases eq
    exact ⟨rfl, rfl, rfl⟩
  have geometry (q : Gap short) :
      height (gapRun long (interval.gap q)) = hs (gapRun short q) ∧
      x (gapLeft long (interval.gap q)) = xs (gapLeft short q) ∧
      x (gapRight long (interval.gap q)) = xs (gapRight short q) := by
    have same := related q (interval.gap q) (Nat.zero_add _).symm
    have old := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn (interval.gap q)
    have castSmall := box drawing (gapSegment ord inj q)
    have castLarge := box drawn (gapSegment order injective (interval.gap q))
    have ht := (congrArg Segment.height (old.trans same.symm))
    have lt := (congrArg Segment.left (old.trans same.symm))
    have rt := (congrArg Segment.right (old.trans same.symm))
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).height at ht
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).left at lt
    change _ = (cast (congrArg Segment drawing) (gapSegment ord inj q)).right at rt
    refine ⟨?_, castLarge.2.1.symm.trans (lt.trans castSmall.2.1),
      castLarge.2.2.symm.trans (rt.trans castSmall.2.2)⟩
    have heights := castLarge.1.symm.trans (ht.trans castSmall.1)
    simpa only [Segment.height, gapSegment_height] using heights
  obtain ⟨result, outer, _⟩ := shorter first xs hs ord inj stations valid smallerBlocks top index
  have atHighest (u : Gap short) (um : u ∈ smallerBlocks.columns index)
      (highest : ∀ q ∈ chain.part child, q ≠ interval.gap u →
        height (gapRun long q) < height (gapRun long (interval.gap u))) :
      ∀ q ∈ smallerBlocks.columns index, q ≠ u →
        InsideTunnel (coordinateInterval result.order.coord q) (coordinateInterval result.order.coord u) := by
    intro v vm ne
    have greatest {q : Gap short} (qm : q ∈ smallerBlocks.columns index) (different : q ≠ u) :
        hs (gapRun short q) < hs (gapRun short u) := by
      rw [← (geometry q).1, ← (geometry u).1]
      exact highest (interval.gap q) ((members q).mp qm)
        (fun eq => different (interval.gapEmbedding.injective eq))
    have roof := smallerBlocks.highest_gap_eq_top_root valid top um greatest
    exact outer vm um ne (roof.symm ▸ (topComponent valid (gapSegment ord inj u)).property)
  have overlaps (p q : Gap short) (ov : GapOverlap x (interval.gap p) (interval.gap q)) :
      GapOverlap xs p q := by
    unfold GapOverlap at ov ⊢
    rw [← (geometry p).2.1, ← (geometry q).2.1, ← (geometry p).2.2, ← (geometry q).2.2]
    exact ov
  obtain ⟨out,coordinates⟩ := chain.sections.exists_child_order_from_prefix_with_coordinates
    interval start letters image overlaps (fun q => (geometry q).1) result (by
      intro u um ul
      have tail : (interval.gap u).val = short.length := by
        change 0 + u.val = short.length
        rw [Nat.zero_add, ul]
      exact (attached (interval.gap u) ((members u).mp um) tail).imp (atHighest u um) id)
  refine ⟨⟨out.order,out.contains,out.exposed⟩,?_⟩
  intro u um high q qm ne
  obtain ⟨p,pm,up⟩ := Finset.mem_map.mp (image.symm ▸ um)
  obtain ⟨r,rm,qr⟩ := Finset.mem_map.mp (image.symm ▸ qm)
  change interval.gap p = u at up
  change interval.gap r = q at qr
  subst u
  subst q
  change InsideTunnel (coordinateInterval out.order.coord (interval.gap r))
    (coordinateInterval out.order.coord (interval.gap p))
  rw [coordinates r rm,coordinates p pm]
  exact atHighest p pm high r rm (fun h => ne (congrArg interval.gap h))

/-- Transport a child order from the shorter prefix of a maximal final run. -/
theorem RayChainPartition.exists_child_order_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part child, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part child) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height child) := by
  obtain ⟨out,_⟩ := chain.exists_child_order_of_maximal_final_run_with_enclosure order injective
    drawn whole nonempty root run suffixTop p under nonroot component attached shorter
  exact ⟨out⟩

/-- A lower component of a deleted terminal ceiling inherits a child
order from the shorter checked word. The reattachment port can be
exposed when it is the highest gap of that child. -/
theorem RayChainPartition.exists_child_order_of_top_terminal_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {count : Nat}
    (chain : RayChainPartition first x columns count) {child : Fin (count + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (root : Segment (pre ++ [r])) (run : root.run = r) (maximal : root.IsTop)
    (_terminal : Segment.ofColumn whole (Fin.last (RayDiagram.word (pre ++ [r])).length) = root)
    (p : Gap (RayDiagram.word (pre ++ [r]))) (under : (Segment.ofColumn whole p).Within root)
    (nonroot : (Segment.ofColumn whole p).height < root.height)
    (component : ∀ q, q ∈ chain.part child ↔
      ConnectedBelow (root.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q))
    (attached : ∀ p ∈ chain.part child, p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q ∈ chain.part child, q ≠ p →
      height (gapRun _ q) < height (gapRun _ p))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height child) := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length + 1 = (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  exact chain.exists_child_order_of_maximal_final_run order injective drawn whole nonempty root run
    (CeilingCut.maximal_unmarked_final_run unmarked root run maximal) p under nonroot component
    (fun q qm last => Or.inl (attached q qm ((congrArg (· + 1) last).trans length))) shorter

/-- Identify a child below a ceiling by a column representative and
overlap connectivity at the ceiling's lower height cut. -/
theorem RayChainSections.lower_component_columns
    {runs : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word runs) → Nat}
    {height : RunIndex (RayDiagram.word runs) → Nat}
    {g : Gap (RayDiagram.word runs)}
    {columns : Finset (Gap (RayDiagram.word runs))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainSections first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = runs) (whole : check runs = true)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight) :
    ∃ p : Gap (RayDiagram.word runs),
      (Segment.ofColumn whole p).Within (Segment.ofColumn whole g) ∧
      (Segment.ofColumn whole p).height < (Segment.ofColumn whole g).height ∧
      ∀ q, q ∈ chain.part k ↔ ConnectedBelow ((Segment.ofColumn whole g).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
  let seg := gapSegment order injective
  let roof := Segment.ofColumn whole g
  have castGap (q : Gap (RayDiagram.word runs)) :
      cast (congrArg Segment drawn) (seg q) = Segment.ofColumn whole q := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn q]
    congr 1
  have carry {rs ts : List Run} (eq : rs = ts) (u v : Segment rs) :
      u.Within v ↔ (cast (congrArg Segment eq) u).Within (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have carryBelow {rs ts : List Run} (eq : rs = ts) (h : Nat) (u v : Segment rs) :
      u.ConnectedBelow h v ↔
        (cast (congrArg Segment eq) u).ConnectedBelow h (cast (congrArg Segment eq) v) := by
    cases eq
    rfl
  have heights (q : Gap (RayDiagram.word runs)) :
      (seg q).height = (Segment.ofColumn whole q).height := by
    have unchanged {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s).height = s.height := by cases eq; rfl
    exact (unchanged drawn (seg q)).symm.trans (congrArg Segment.height (castGap q))
  obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
  change seg p = lower.val.ofBelowHeight at atP
  have low : (seg p).height < (seg g).height := by
    rw [atP]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have underRoof : (Segment.ofColumn whole p).Within roof := by
    rw [← castGap p, show roof = _ from (castGap g).symm, ← carry drawn]
    exact atP ▸ under
  have component (q : Gap (RayDiagram.word runs)) :
      q ∈ chain.part k ↔
        ConnectedBelow (roof.height - 1) (Segment.ofColumn whole p) (Segment.ofColumn whole q) := by
    rw [owns, ← castGap p, ← castGap q, ← carryBelow drawn, ← heights g]
    change (seg q).Within lower.val.ofBelowHeight ↔
      (seg p).ConnectedBelow ((seg g).height - 1) (seg q)
    rw [atP]
    constructor
    · exact fun h => h.symm.mono (Nat.le_pred_of_lt ((mem_belowHeight.mp lower.val.runMem).2))
    · intro path
      have strict : (seg g).height - 1 < (seg g).height := by omega
      have lowered := path.toBelowHeight strict
      simpa only [within_ofBelowHeight_iff, ofBelowHeight_toBelowHeight, toBelowHeight_ofBelowHeight] using
        (within_ofBelowHeight_iff.mpr (lower.property.contains_connected lowered))
  exact ⟨p, underRoof, (heights p) ▸ (heights g ▸ low), component⟩

theorem RayChainPartition.lower_component_columns
    {runs : List Run} {first : Bool}
    {x : WordPoint (RayDiagram.word runs) → Nat}
    {height : RunIndex (RayDiagram.word runs) → Nat}
    {g : Gap (RayDiagram.word runs)}
    {columns : Finset (Gap (RayDiagram.word runs))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainPartition first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = runs) (whole : check runs = true)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight) :
    ∃ p : Gap (RayDiagram.word runs),
      (Segment.ofColumn whole p).Within (Segment.ofColumn whole g) ∧
      (Segment.ofColumn whole p).height < (Segment.ofColumn whole g).height ∧
      ∀ q, q ∈ chain.part k ↔ ConnectedBelow ((Segment.ofColumn whole g).height - 1)
        (Segment.ofColumn whole p) (Segment.ofColumn whole q) :=
  chain.sections.lower_component_columns k drawn whole lower under owns

/-- A lower component inherits its wall order from the shorter
prefix after deleting a maximal final run. -/
theorem RayChainPartition.exists_child_order_from_lower_component
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {columns : Finset (Gap (RayDiagram.word (pre ++ [r])))} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : RayChainPartition first x columns n) (k : Fin (n + 1))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (lower : LowerComponent (gapSegment order injective g))
    (under : lower.val.ofBelowHeight.Within (gapSegment order injective g))
    (owns : ∀ q, q ∈ chain.part k ↔ (gapSegment order injective q).Within lower.val.ofBelowHeight)
    (attached : ∀ p ∈ chain.part k, p.val = (RayDiagram.word pre).length →
      (∀ q ∈ chain.part k, q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, RetainedCut (chain.part k) j →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (chain.ChildOrder height k) := by
  obtain ⟨p, underRoof, low, component⟩ := chain.lower_component_columns k drawn whole lower under owns
  exact chain.exists_child_order_of_maximal_final_run order injective drawn whole nonempty
    (Segment.ofColumn whole g) run suffixTop p underRoof low component attached shorter

/-- The children of a maximal final run inherit their
orders from its shorter prefix when the attaching port is highest
or its child retains no links on the attaching side. -/
theorem CeilingSideChain.exists_child_orders_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {cut : CeilingCut x g} {b : Bool} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  suffices localOrders : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).lower
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) :
      q ∈ (chain.partition first phase stations checked alternates).part k ↔ chain.Owns k q :=
    chain.mem_partition_part first phase stations checked alternates
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, pAt⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.columns := chain.mem_columns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [pAt]
      exact Within.refl _⟩
    exact pAt ▸ ((chain.mem_columns_iff_within_side checked).mp pm).2.1
  refine (chain.partition first phase stations checked alternates).exists_child_order_from_lower_component k
    drawn whole nonempty run suffixTop lower under own ?_ shorter
  intro p pm last
  rcases attached k p ((own p).mp pm) last with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- The children of a covered maximal final run inherit their
orders from its shorter prefix when the attaching port is highest
or its child retains no links on the attaching side. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.exists_child_orders_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CoveredCeilingChain order injective g n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r) (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    (opposite : ∀ j k : Fin n, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first stations checked opposite).ChildOrder height k) := by
  suffices localOrders : ∀ k : Fin (n + 1),
      Nonempty ((chain.partition first stations checked opposite).ChildOrder height k) from
    ⟨fun k => Classical.choice (localOrders k)⟩
  intro k
  let lower := (chain.component k).val
  have own (q : Gap (RayDiagram.word (pre ++ [r]))) :
      q ∈ (chain.partition first stations checked opposite).part k ↔ chain.Owns k q :=
    chain.mem_partition_part stations checked opposite
  have under : lower.val.ofBelowHeight.Within (gapSegment order injective g) := by
    obtain ⟨p, pAt⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have pm : p ∈ chain.lowerColumns := chain.mem_lowerColumns.mpr ⟨k, by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [pAt]
      exact Within.refl _⟩
    exact pAt ▸ ((chain.mem_lowerColumns_iff_within checked).mp pm).2
  refine (chain.partition first stations checked opposite).exists_child_order_from_lower_component k
    drawn whole nonempty run suffixTop lower under own ?_ shorter
  intro p pm last
  rcases attached k p ((own p).mp pm) last with highest | free
  · exact Or.inl (fun q qm ne => highest q ((own q).mp qm) ne)
  · exact Or.inr (fun j kept => free j ((own _).mp kept.1) ((own _).mp kept.2))

/-- The children of an uncovered terminal ceiling inherit their
orders from its shorter prefix when the attaching port is highest
in its child. -/
theorem CeilingSideChain.exists_child_orders_of_terminal_prefix
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    {g : Gap (RayDiagram.word (pre ++ [r]))} (_terminal : g = Fin.last _)
    {cut : CeilingCut x g} {b : Bool} {n : Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (chain : CeilingSideChain order injective cut b n)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (run : (Segment.ofColumn whole g).run = r) (maximal : (Segment.ofColumn whole g).IsTop)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (attached : ∀ k p, chain.Owns k p → p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length + 1 = (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  exact chain.exists_child_orders_of_maximal_final_run stations checked drawn whole nonempty run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) phase alternates
    (fun k p pm last => Or.inl (attached k p pm ((congrArg (· + 1) last).trans length))) shorter

end MapFolding.ComponentAssembly
