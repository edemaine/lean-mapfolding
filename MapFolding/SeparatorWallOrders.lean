import MapFolding.ExcursionWallOrders

/-! Assemble exposed partial wall orders across a diagram separator. -/

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate StackAssembly TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {atX : Nat}

/-- The columns on the given side of a separator. -/
def sideColumns (x : WordPoint w → Nat) (atX : Nat) (side : Bool) : Finset (Gap w) :=
  Finset.univ.filter (fun p => rightBlock x atX p = side)

@[simp] theorem mem_sideColumns {side : Bool} {g : Gap w} :
    g ∈ sideColumns x atX side ↔ rightBlock x atX g = side := by
  simp [sideColumns]

/-- An order on one side of a separator, with its ray ports exposed. -/
structure SideWallOrder (x : WordPoint w → Nat) (atX : Nat)
    (height : RunIndex w → Nat) (first side : Bool) where
  order : PartialWallOrder first w.get (sideColumns x atX side)
  contains : ∀ {g k}, g ∈ sideColumns x atX side → k ∈ sideColumns x atX side →
    GapOverlap x g k → height (gapRun w g) < height (gapRun w k) →
    InsideTunnel (coordinateInterval order.coord g) (coordinateInterval order.coord k)
  exposed : ∀ {j : Fin w.length}, joinsBlocks (rightBlock x atX) j →
    ∀ {p : Gap w}, (p = j.castSucc ∨ p = j.succ) → p ∈ sideColumns x atX side →
      ∀ a, order.Exposed (j.val % 2) (a, p)

set_option maxHeartbeats 800000 in
/-- Two partial orders with exposed ray ports assemble into a compatible
wall order separated into the two sides. -/
theorem exists_joined_layout_of_side_wall_orders
    (separator : DiagramSeparator x atX) {height : RunIndex w → Nat} {first : Bool}
    (heightInjective : Function.Injective height)
    (sideOrder : ∀ side, SideWallOrder x atX height first side)
    (direction : ∀ j, joinsBlocks (rightBlock x atX) j → RayStationStack.leftBelow first w j = true) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x height ∧
      ∀ g k, rightBlock x atX g = false → rightBlock x atX k = true →
        BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) := by
  let side := rightBlock x atX
  let loc (b : Bool) := (sideOrder b).order
  let coord (p : Wall w.length) := toLex (side p.2, (loc (side p.2)).coord p)
  have mem (p : Gap w) : p ∈ sideColumns x atX (side p) := mem_sideColumns.mpr rfl
  have distinct : Function.Injective coord := by
    intro p q eq
    have same : side p.2 = side q.2 := congrArg Prod.fst (toLex.injective eq)
    have cmp := congrArg Prod.snd (toLex.injective eq)
    change (loc (side p.2)).coord p = (loc (side q.2)).coord q at cmp
    rw [← same] at cmp
    exact (loc (side p.2)).distinct (mem p.2) (same ▸ mem q.2) cmp
  obtain ⟨rank, _, compare⟩ :=
    exists_rank_of_coordinates (n := 2 * (w.length + 1)) (by simp [Fintype.card_prod]) distinct
  have within {p q : Wall w.length} {b : Bool} (hp : side p.2 = b) (hq : side q.2 = b) :
      rank p < rank q ↔ (loc b).coord p < (loc b).coord q := by
    have order := compare p q
    dsimp only [coord] at order
    rw [hp, hq, Prod.Lex.toLex_lt_toLex] at order
    simpa only [lt_self_iff_false, true_and, false_or] using order
  have nest {g k : Gap w} {b : Bool} (hg : side g = b) (hk : side k = b) :
      InsideTunnel (wallInterval rank g) (wallInterval rank k) ↔
        InsideTunnel (coordinateInterval (loc b).coord g) (coordinateInterval (loc b).coord k) := by
    simp only [InsideTunnel, wallInterval, coordinateInterval, ← Fin.lt_def,
      within (p := (false, k)) (q := (false, g)) hk hg, within (p := (true, g)) (q := (true, k)) hg hk]
  have below {g k : Gap w} {b : Bool} (hg : side g = b) (hk : side k = b) :
      BelowTunnel (wallInterval rank g) (wallInterval rank k) ↔
        BelowTunnel (coordinateInterval (loc b).coord g) (coordinateInterval (loc b).coord k) := by
    simp only [BelowTunnel, wallInterval, coordinateInterval, ← Fin.lt_def,
      within (p := (true, g)) (q := (false, k)) hg hk]
  have ordered (g : Gap w) : rank (false, g) < rank (true, g) :=
    (within (p := (false, g)) (q := (true, g)) rfl rfl).mpr ((loc (side g)).ordered g (mem g))
  have laminar {g k : Gap w} (ne : g ≠ k) (same : side g = side k) :
      LaminarTunnels (wallInterval rank g) (wallInterval rank k) := by
    simpa only [LaminarTunnels, nest rfl same.symm, nest same.symm rfl, below rfl same.symm, below same.symm rfl] using
      (loc (side g)).laminar (mem g) (mem_sideColumns.mpr same.symm) ne
  have contains {g k : Gap w} (lo : height (gapRun w g) < height (gapRun w k)) (ov : GapOverlap x g k) :
      InsideTunnel (wallInterval rank g) (wallInterval rank k) := by
    have same := separator.same_block_of_overlap ov
    exact (nest rfl same.symm).mpr ((sideOrder (side g)).contains (mem g) (mem_sideColumns.mpr same.symm) ov lo)
  have steps (j : Fin w.length) (stays : ¬ joinsBlocks side j) :
      TunnelStep (w.get j) (tunnelPhase first w.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ) := by
    have eq : side j.succ = side j.castSucc := (not_not.mp stays).symm
    have step := (loc (side j.castSucc)).step j ⟨mem j.castSucc, mem_sideColumns.mpr eq⟩
    cases kind : w.get j <;> cases phase : tunnelPhase first w.get j.castSucc <;>
      simpa only [kind, phase, TunnelStep, Bool.false_eq_true, ↓reduceIte, nest rfl eq, nest eq rfl,
        below rfl eq, below eq rfl] using step
  refine separator.exists_joined_layout heightInjective ordered laminar contains steps direction ?_ ?_
  · intro j k ne parity stayJ stayK same a b
    let s := side j.castSucc
    let u := link w.get j a
    let v := link w.get k b
    have j2 : side u.2.2 = s := (not_not.mp stayJ).symm
    have k1 : side v.1.2 = s := same.symm
    have k2 : side v.2.2 = s := (not_not.mp stayK).symm.trans k1
    let walls := {p : Wall w.length // side p.2 = s}
    have cmp (p q : walls) : (rank p.val).val < (rank q.val).val ↔
        (loc s).coord p.val < (loc s).coord q.val := within p.property q.property
    have noncross := (loc s).links j k
      ⟨mem_sideColumns.mpr rfl, mem_sideColumns.mpr j2⟩
      ⟨mem_sideColumns.mpr k1, mem_sideColumns.mpr k2⟩ ne parity a b
    exact fun crossing => noncross ((alternates_of_comparisons cmp ⟨u.1,rfl⟩ ⟨u.2,j2⟩ ⟨v.1,k1⟩ ⟨v.2,k2⟩).mp crossing)
  · intro j k parity crosses stays a b
    let e := link w.get j a
    let f := link w.get k b
    let s := side k.castSucc
    let port : Wall w.length := if side j.castSucc = s then e.1 else e.2
    have atPort : side port.2 = s := by
      by_cases eq : side j.castSucc = s
      · simpa only [port, ite_eq_left eq, e, link] using eq
      · have other : side j.succ = s := by
          change side j.castSucc ≠ side j.succ at crosses
          cases hs : s <;> cases hj : side j.castSucc <;> cases hk : side j.succ <;> simp_all
        simpa only [port, ite_eq_right eq, e, link] using other
    have portIncident : port.2 = j.castSucc ∨ port.2 = j.succ := by
      unfold port
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have atV : side f.2.2 = s := (not_not.mp stays).symm
    have belongs : (if s then (joiningEnds side e).2 else (joiningEnds side e).1) = port := by
      change side j.castSucc ≠ side j.succ at crosses
      unfold port joiningEnds
      change (if s then (if side j.castSucc then (e.2, e.1) else e).2
        else (if side j.castSucc then (e.2, e.1) else e).1) = _
      cases hs : s <;> cases hj : side j.castSucc <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    change ¬ TunnelWallOrder.BetweenWalls (rank f.1).val (rank f.2).val
      (rank (if s then (joiningEnds side e).2 else (joiningEnds side e).1)).val
    rw [belongs]
    have free := (sideOrder s).exposed crosses portIncident (mem_sideColumns.mpr atPort) port.1 k
      ⟨mem_sideColumns.mpr rfl, mem_sideColumns.mpr atV⟩ parity.symm b
    change ¬ TunnelWallOrder.BetweenWalls ((loc s).coord f.1) ((loc s).coord f.2)
      ((loc s).coord port) at free
    have atU : side f.1.2 = s := rfl
    simpa only [TunnelWallOrder.BetweenWalls, ← Fin.lt_def, within atU atPort, within atPort atU,
      within atV atPort, within atPort atV] using free

/-- An exposed interval containing all columns on a separator side
gives the local order for that side. -/
theorem side_wall_order_of_exposed_interval
    {w : List Junction} {x : WordPoint w → Nat} {atX : Nat} {height : RunIndex w → Nat}
    {first side : Bool} {length : Nat} (interval : JunctionInterval w.length length)
    (image : interval.columns = sideColumns x atX side)
    (layout : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) (interval.letters w.get))
    (initial : layout.InitialPageExposed) (terminal : layout.TerminalPageExposed)
    (nesting : ∀ p q, GapOverlap x (interval.gap p) (interval.gap q) →
      height (gapRun w (interval.gap p)) < height (gapRun w (interval.gap q)) →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)) :
    Nonempty (SideWallOrder x atX height first side) := by
  obtain ⟨retained, ranks, exposed⟩ := interval.exists_exposed_partial_wall_order layout initial terminal
  let result : PartialWallOrder first w.get (sideColumns x atX side) := image ▸ retained
  have coordinates : result.coord = retained.coord := by
    generalize sideColumns x atX side = columns at image result
    subst columns
    rfl
  have transport (page : Nat) (p : Wall w.length) : result.Exposed page p ↔ retained.Exposed page p := by
    generalize sideColumns x atX side = columns at image result
    subst columns
    rfl
  have atGap (p : Gap w) (mem : p ∈ sideColumns x atX side) : ∃ q, interval.gap q = p :=
    interval.mem_columns.mp (image.symm ▸ mem)
  have walls (p : Fin (length + 1)) :
      coordinateInterval result.coord (interval.gap p) = wallInterval layout.wallRank p := by
    rw [coordinates]
    exact Prod.ext (ranks (false, p)) (ranks (true, p))
  refine ⟨⟨result, ?_, ?_⟩⟩
  · intro p q pm qm overlap lower
    obtain ⟨u, rfl⟩ := atGap p pm
    obtain ⟨v, rfl⟩ := atGap q qm
    simpa only [walls u, walls v] using nesting u v overlap lower
  · intro j crosses p incident pMem a
    apply (transport _ _).mpr
    refine exposed j ?_ p (image.symm ▸ pMem) incident a
    rintro ⟨before, after⟩
    exact crosses ((mem_sideColumns.mp (image ▸ before)).trans (mem_sideColumns.mp (image ▸ after)).symm)

/-- Assemble a separator whose excursion side is a consecutive
interval and whose exterior side already has an exposed retained order. -/
theorem exists_joined_layout_of_exposed_interval
    {w : List Junction} {x : WordPoint w → Nat} {atX : Nat} {height : RunIndex w → Nat}
    {first side : Bool} {length : Nat} (separator : DiagramSeparator x atX)
    (heightInjective : Function.Injective height)
    (interval : JunctionInterval w.length length)
    (image : interval.columns = sideColumns x atX side)
    (layout : TunnelWallOrder (tunnelPhase first w.get (interval.gap 0)) (interval.letters w.get))
    (initial : layout.InitialPageExposed) (terminal : layout.TerminalPageExposed)
    (nesting : ∀ p q, GapOverlap x (interval.gap p) (interval.gap q) →
      height (gapRun w (interval.gap p)) < height (gapRun w (interval.gap q)) →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q))
    (outside : SideWallOrder x atX height first (!side))
    (direction : ∀ j, joinsBlocks (rightBlock x atX) j → RayStationStack.leftBelow first w j = true) :
    ∃ out : TunnelWallOrder first w.get, RespectsTunnelNesting out x height ∧
      ∀ g k, rightBlock x atX g = false → rightBlock x atX k = true →
        BelowTunnel (wallInterval out.wallRank g) (wallInterval out.wallRank k) := by
  obtain ⟨inside⟩ := side_wall_order_of_exposed_interval interval image layout initial terminal nesting
  apply separator.exists_joined_layout_of_side_wall_orders heightInjective _ direction
  intro b
  cases side <;> cases b
  · exact inside
  · exact outside
  · exact outside
  · exact inside

end MapFolding.DiagramSeparator

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayFaceAccounting

/-- The exposed interval of a rightward excursion is the right-hand
block of its two-ray separator. -/
theorem exists_right_excursion_side_wall_order_of_capped
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west])) (first : Bool) :
    Nonempty (DiagramSeparator.SideWallOrder x line height first true) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let w := word full
  let v := word (slice full line bound)
  obtain ⟨interval, ⟨before, after, enter, leave, enterRay, leaveRay, offset, read⟩,
    startAt, endAt, inside, layout, initial, terminal, nesting⟩ :=
    exists_exposed_interval_order_of_right_excursion checked bounded aCross bCross apart separate
      fresh goRight rise orders first
  change w = before ++ enter :: (v ++ leave :: after) at read
  let j : Fin w.length := ⟨before.length, by
    simp only [read, List.length_append, List.length_cons]; omega⟩
  let k : Fin w.length := ⟨before.length + 1 + v.length, by
    simp only [read, List.length_append, List.length_cons]; omega⟩
  have jBeforeK : j < k := by change before.length < before.length + 1 + v.length; omega
  have atJ : interval.gap 0 = j.succ := Fin.ext (by simp [JunctionInterval.gap, j, offset])
  have atK : interval.gap (Fin.last v.length) = k.castSucc := Fin.ext (by simp [JunctionInterval.gap, k, offset])
  have geometry (p : Gap w) :
      let s := Segment.ofColumn checked p
      s.height = height (gapRun w p) ∧ s.left = x (gapLeft w p) ∧
        s.right = x (gapRight w p) ∧ s.traversalEndpoints = (x p.castSucc, x p.succ) := by
    have eq := CeilingCut.cast_gapSegment_eq_ofColumn order injective checked drawn p
    have same : Fin.cast (congrArg (fun w => w.length + 1)
      ((word_drawWord_of_order order).symm.trans (congrArg word drawn))) p = p := Fin.ext rfl
    rw [same] at eq
    have castData {rs ts : List Run} (e : rs = ts) (s : Segment rs) :
        let t := cast (congrArg Segment e) s
        t.height = s.height ∧ t.left = s.left ∧ t.right = s.right ∧ t.traversalEndpoints = s.traversalEndpoints := by
      cases e
      exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨level, left, right, ends⟩ := eq ▸ castData drawn (gapSegment order injective p)
    have originalValid : check (drawWord x height) = true := drawn.symm ▸ checked
    exact ⟨level.trans (gapSegment_height order injective p),
      left, right,
      ends.trans (gapSegment_traversalEndpoints order injective originalValid p)⟩
  have atCoordJ : x (markerPoint j) = line := by
    have e := (congrArg Prod.fst (geometry (interval.gap 0)).2.2.2).symm.trans startAt
    simpa only [atJ, markerPoint] using e
  have atCoordK : x (markerPoint k) = line := by
    have e := (congrArg Prod.snd (geometry (interval.gap (Fin.last v.length))).2.2.2).symm.trans endAt
    have index : k.castSucc.succ = markerPoint k := Fin.ext rfl
    simpa only [atK, index] using e
  have labelJ : w.get j = enter := by
    have readJ := congrArg (fun xs : List Junction => xs[j.val]?) read
    rw [List.getElem?_append_right (show before.length ≤ j.val from le_rfl),
      show j.val - before.length = 0 from Nat.sub_self _, List.getElem?_cons_zero,
      List.getElem?_eq_getElem j.isLt] at readJ
    exact Option.some.inj readJ
  have labelK : w.get k = leave := by
    have readK := congrArg (fun xs : List Junction => xs[k.val]?) (show w = (before ++ enter :: v) ++ leave :: after by
      simpa only [List.append_assoc, List.cons_append] using read)
    have size : (before ++ enter :: v).length = k.val := by simp [k, Nat.add_assoc, Nat.add_comm]
    rw [List.getElem?_append_right size.le, size, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_getElem k.isLt] at readK
    exact Option.some.inj readK
  have rayJ : j ∈ raysAt x line := mem_raysAt.mpr ⟨labelJ ▸ enterRay, atCoordJ⟩
  have rayK : k ∈ raysAt x line := mem_raysAt.mpr ⟨labelK ▸ leaveRay, atCoordK⟩
  have rays : raysAt x line = {j, k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro l mem
      rcases Finset.mem_insert.mp mem with rfl | other
      · exact rayJ
      · obtain rfl := Finset.mem_singleton.mp other
        exact rayK
    · rw [two]
      simp [jBeforeK.ne]
  have sideJ : DiagramSeparator.rightBlock x line (interval.gap 0) = true :=
    decide_eq_true ((geometry (interval.gap 0)).2.1 ▸ inside 0)
  have travel : goingRight w j.val = true := by
    by_cases h : goingRight w j.val = true
    · exact h
    · have left := (separator.geometric_blocks (separator.joinsBlocks_iff.mpr (mem_raysAt.mp rayJ))).1
      rw [show leftTunnelColumn w j = j.succ by simp [leftTunnelColumn, h], ← atJ] at left
      exact (Bool.noConfusion (sideJ.symm.trans left))
  have image : interval.columns = DiagramSeparator.sideColumns x line true := by
    ext g
    rw [interval.mem_columns_iff_bounds, DiagramSeparator.mem_sideColumns, separator.excursion_of_two_rays jBeforeK rays, travel]
    change (_ ≤ g.val ∧ g.val ≤ _) ↔ (if j.val < g.val ∧ g.val ≤ k.val then true else !true) = true
    simp only [Bool.not_true, ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not,
      offset, j, k, v, full, Nat.succ_le_iff]
  apply DiagramSeparator.side_wall_order_of_exposed_interval interval image layout initial terminal
  intro p q overlap lower
  obtain ⟨hp, lp, rp, _⟩ := geometry (interval.gap p)
  obtain ⟨hq, lq, rq, _⟩ := geometry (interval.gap q)
  exact nesting p q (by rwa [hp, hq])
    ⟨by rw [lp, rq]; exact overlap.1, by rw [lq, rp]; exact overlap.2⟩

/-- Obtain the right block order by induction on the length of the capped word. -/
theorem exists_right_excursion_side_wall_order
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short) (first : Bool) :
    Nonempty (DiagramSeparator.SideWallOrder x line height first true) :=
  exists_right_excursion_side_wall_order_of_capped order injective drawn checked separator two bounded
    aCross bCross apart separate fresh goRight rise
    (smaller _ (capped_word_of_slice_inside_right_excursion_shorter checked bounded
      aCross bCross apart separate goRight exterior)) first

end MapFolding.RayDiagram
