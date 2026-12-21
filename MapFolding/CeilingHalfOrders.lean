import MapFolding.CeilingCutPorts
import MapFolding.CeilingCutRestriction
import MapFolding.WordIntervalOrders

/-! Folds of the prefix and suffix at an empty ceiling cut give wall
orders on the two sets of original columns, with the ceiling in both. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

namespace CeilingCut

variable (cut : CeilingCut x g)

omit cut in
/-- A cut through just one tunnel can reassemble compatible orders
of its two factors. Exposure is required on the page of the split
at the end of the prefix and on the opposite page in the suffix.
The resulting order preserves overlap nestings and the two piece
orders. An exposed outer endpoint remains exposed if its page is
protected by the other piece. -/
theorem exists_layout_of_exposed_doubled_sides
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (orders : DiagramCut.Orders first (fun p => 2 * x p) height (2 * cut.left + 1))
    (exposed : ∀ j : Fin word.length,
      (j.val < g.val ∧ j.val % 2 = g.val % 2) ∨
        (g.val ≤ j.val ∧ j.val % 2 = (g.val + 1) % 2) →
      ∀ a b : Bool,
        let rank := fun p => (orders.rank (DiagramCut.junctionSide (fun p => 2 * x p) (2 * cut.left + 1) j) p).val
        let e := link word.get j b
        ¬ TunnelWallOrder.BetweenWalls (rank e.1) (rank e.2) (rank (a, g))) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      (∀ s (p q : Wall word.length),
        DiagramCut.HasGap (fun p => 2 * x p) (2 * cut.left + 1) s p.2 →
        DiagramCut.HasGap (fun p => 2 * x p) (2 * cut.left + 1) s q.2 →
        (layout.wallRank p < layout.wallRank q ↔ orders.rank s p < orders.rank s q)) ∧
      (g.val % 2 = word.length % 2 →
        (∀ a, orders.PageExposedInPiece (goingRight word g.val) (word.length % 2) (a, Fin.last word.length)) →
        layout.TerminalPageExposed) ∧
      (g.val % 2 = 0 →
        (∀ a, orders.PageExposedInPiece (!goingRight word g.val) 1 (a, 0)) →
        layout.InitialPageExposed) := by
  let y : WordPoint word → Nat := fun q => 2 * x q
  let line := 2 * cut.left + 1
  let protect (page : Nat) := if page = g.val % 2 then !goingRight word g.val else goingRight word g.val
  have single (p : Gap word) : DiagramCut.Straddles y line p ↔ p = g := by
    refine ⟨?_, fun h => ?_⟩
    · intro hp
      by_contra ne
      have outside := cut.excludes p ne
      unfold DiagramCut.Straddles y line at hp
      omega
    · subst p
      have inside := cut.inside
      unfold DiagramCut.Straddles y line
      omega
  have clear : orders.LinksClearCommonWalls protect := by
    intro j same b
    change DiagramCut.junctionSide y line j = protect (j.val % 2) at same
    rw [cut.doubled_junction_side order] at same
    have atPage : (j.val < g.val ∧ j.val % 2 = g.val % 2) ∨
        (g.val ≤ j.val ∧ j.val % 2 = (g.val + 1) % 2) := by
      unfold protect at same
      cases heading : goingRight word g.val <;>
        by_cases before : j.val < g.val <;> by_cases parity : j.val % 2 = g.val % 2 <;>
        simp only [heading, Bool.not_false, Bool.not_true, before, parity, ite_true, ite_false,
          Bool.false_eq_true, Bool.true_eq_false] at same <;> omega
    have notLeft : j.castSucc ≠ g := by
      intro eq
      have num : j.val = g.val := congrArg Fin.val eq
      omega
    have notRight : j.succ ≠ g := by
      intro eq
      have num : j.val + 1 = g.val := congrArg Fin.val eq
      omega
    refine ⟨fun common => notLeft ((single _).mp common), fun common => notRight ((single _).mp common), ?_⟩
    rintro ⟨a, p⟩ shared
    have eq : p = g := (single p).mp shared
    subst p
    exact exposed j atPage a b
  have away (j : Fin word.length) : y (markerPoint j) ≠ line := by
    unfold y line
    omega
  obtain ⟨layout, nested, compare, keep⟩ := orders.exists_layout_of_links_clear_common_walls
    (doubled_drawing_order order).gaps injective away clear ((single g).mpr rfl)
    (fun {_} common ne => (ne ((single _).mp common).symm).elim)
  refine ⟨layout, ?_, compare, ?_, ?_⟩
  · intro p q low overlap
    apply nested p q low
    unfold GapOverlap at overlap ⊢
    dsimp only
    omega
  · intro even free j parity a b
    have heading : goingRight word g.val ≠ !goingRight word g.val := by
      cases goingRight word g.val <;> decide
    have last : DiagramCut.HasGap y line (goingRight word g.val) (Fin.last word.length) :=
      (cut.doubled_has_gap_iff order _ _).mpr (by simpa only [heading, ite_false, Fin.val_last]
        using (Nat.le_of_lt_succ g.isLt))
    exact keep last (by simp [protect, even]) (free a) j parity b
  · intro even free j parity a b
    have firstGap : DiagramCut.HasGap y line (!goingRight word g.val) (0 : Gap word) :=
      (cut.doubled_has_gap_iff order _ _).mpr (by simp)
    exact keep firstGap (by simp [protect, even]) (free a) j parity b

omit cut in
/-- Keep both interval wall orders when a single-ceiling cut is rejoined.
The factors may expose the split without enclosing it. If an outer
endpoint's page agrees with the protected page of the other factor, its
exposure is also retained. -/
theorem exists_layout_join_interval_orders (cut : CeilingCut x g) (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (pre : PartialWallOrder first word.get (JunctionInterval.beforeGap word g).columns)
    (post : PartialWallOrder first word.get (JunctionInterval.afterGap word g).columns)
    (preBound : ∀ p : Wall word.length, p.2.val ≤ g.val → pre.coord p < 2 * (word.length + 1))
    (postBound : ∀ p : Wall word.length, g.val ≤ p.2.val → post.coord p < 2 * (word.length + 1))
    (preNest : ∀ {p q : Gap word}, p.val ≤ g.val → q.val ≤ g.val →
      height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval pre.coord p) (coordinateInterval pre.coord q))
    (postNest : ∀ {p q : Gap word}, g.val ≤ p.val → g.val ≤ q.val →
      height (gapRun word p) < height (gapRun word q) → GapOverlap x p q →
      InsideTunnel (coordinateInterval post.coord p) (coordinateInterval post.coord q))
    (preFree : ∀ a, pre.Exposed (g.val % 2) (a, g))
    (postFree : ∀ a, post.Exposed ((g.val + 1) % 2) (a, g)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      SameComparisons (JunctionInterval.beforeGap word g).columns (fun p => (layout.wallRank p).val) pre.coord ∧
      SameComparisons (JunctionInterval.afterGap word g).columns (fun p => (layout.wallRank p).val) post.coord ∧
      (g.val % 2 = word.length % 2 →
        (∀ a, post.Exposed (word.length % 2) (a, Fin.last word.length)) → layout.TerminalPageExposed) ∧
      (g.val % 2 = 0 → (∀ a, pre.Exposed 1 (a, 0)) → layout.InitialPageExposed) := by
  let y : WordPoint word → Nat := fun p => 2 * x p
  let line := 2 * cut.left + 1
  let start := !goingRight word g.val
  let finish := goingRight word g.val
  have different : finish ≠ start := by unfold finish start; cases goingRight word g.val <;> decide
  have bounds (s : Bool) (p : Gap word) : DiagramCut.HasGap y line s p ↔
      if s = start then p.val ≤ g.val else g.val ≤ p.val := cut.doubled_has_gap_iff order s p
  let columns (s : Bool) := DiagramCut.pieceColumns (x := y) (cut := line) s
  have preCols (s : Bool) (hs : s = start) : columns s = (JunctionInterval.beforeGap word g).columns := by
    ext p
    rw [DiagramCut.mem_pieceColumns, bounds s p, JunctionInterval.beforeGap_mem, ite_eq_left hs]
  have postCols (s : Bool) (hs : s ≠ start) : columns s = (JunctionInterval.afterGap word g).columns := by
    ext p
    rw [DiagramCut.mem_pieceColumns, bounds s p, JunctionInterval.afterGap_mem, ite_eq_right hs]
  let halves (s : Bool) : PartialWallOrder first word.get (columns s) :=
    if hs : s = start then (preCols s hs).symm ▸ pre else (postCols s hs).symm ▸ post
  have castCoord {A B : Finset (Gap word)} (eq : A = B)
      (old : PartialWallOrder first word.get A) (p : Wall word.length) :
      (eq ▸ old : PartialWallOrder first word.get B).coord p = old.coord p := by
    cases eq
    rfl
  have castExposed {A B : Finset (Gap word)} (eq : A = B)
      (old : PartialWallOrder first word.get A) (p : Wall word.length) (page : Nat) :
      (eq ▸ old : PartialWallOrder first word.get B).Exposed page p ↔ old.Exposed page p := by
    cases eq
    rfl
  have coords (s : Bool) (p : Wall word.length) :
      (halves s).coord p = if s = start then pre.coord p else post.coord p := by
    by_cases hs : s = start
    · simp [halves, hs, castCoord]
    · simp [halves, hs, castCoord]
  have splitNest {p q : Gap word} (ov : GapOverlap y p q) : GapOverlap x p q := by
    unfold GapOverlap y at ov
    unfold GapOverlap
    omega
  have away (j : Fin word.length) : y (markerPoint j) ≠ line := by unfold y line; omega
  obtain ⟨orders, rankEq⟩ := DiagramCut.Orders.of_partial_wall_orders (doubled_drawing_order order).gaps away
    halves (height := height) (fun s p pm => by
      by_cases hs : s = start
      · rw [coords, ite_eq_left hs]
        exact preBound p (by simpa only [ite_eq_left hs] using (bounds s p.2).mp pm)
      · rw [coords, ite_eq_right hs]
        exact postBound p (by simpa only [ite_eq_right hs] using (bounds s p.2).mp pm)) (by
      intro s p q pm qm lt ov
      by_cases hs : s = start
      · have pn := (bounds s p).mp pm
        have qn := (bounds s q).mp qm
        rw [ite_eq_left hs] at pn qn
        simpa only [InsideTunnel, coordinateInterval, coords, ite_eq_left hs] using preNest pn qn lt (splitNest ov)
      · have pn := (bounds s p).mp pm
        have qn := (bounds s q).mp qm
        rw [ite_eq_right hs] at pn qn
        simpa only [InsideTunnel, coordinateInterval, coords, ite_eq_right hs] using postNest pn qn lt (splitNest ov))
  have transfer (s : Bool) (p : Wall word.length) (pm : DiagramCut.HasGap y line s p.2) (page : Nat)
      (seen : (halves s).Exposed page p) : orders.PageExposedInPiece s page p := by
    intro j side parity b
    obtain ⟨jm, km⟩ := DiagramCut.junction_gaps (away j) (doubled_drawing_order order).gaps
    change DiagramCut.HasGap y line (DiagramCut.junctionSide y line j) j.castSucc at jm
    change DiagramCut.HasGap y line (DiagramCut.junctionSide y line j) j.succ at km
    rw [side] at jm km
    have kept : RetainedCut (columns s) j := ⟨DiagramCut.mem_pieceColumns.mpr jm, DiagramCut.mem_pieceColumns.mpr km⟩
    change ¬ TunnelWallOrder.BetweenWalls (orders.rank s (link word.get j b).1).val
      (orders.rank s (link word.get j b).2).val (orders.rank s p).val
    rw [rankEq s p pm, rankEq s (link word.get j b).1 jm, rankEq s (link word.get j b).2 km]
    exact seen j kept parity b
  have freeStart (p : Wall word.length) {page : Nat} (hp : DiagramCut.HasGap y line start p.2)
      (seen : pre.Exposed page p) : orders.PageExposedInPiece start page p := by
    apply transfer start p hp page
    simp only [halves, dite_eq_left rfl]
    exact (castExposed (preCols start rfl).symm pre p page).mpr seen
  have freeFinish (p : Wall word.length) {page : Nat} (hp : DiagramCut.HasGap y line finish p.2)
      (seen : post.Exposed page p) : orders.PageExposedInPiece finish page p := by
    apply transfer finish p hp page
    simp only [halves, dite_eq_right different]
    exact (castExposed (postCols finish different).symm post p page).mpr seen
  have sharedStart : DiagramCut.HasGap y line start g := (bounds start g).mpr (by simp)
  have sharedFinish : DiagramCut.HasGap y line finish g := (bounds finish g).mpr (by simp [different])
  obtain ⟨layout, nesting, same, terminal, initial⟩ := cut.exists_layout_of_exposed_doubled_sides
    order injective orders (by
      intro j page a b
      have side := cut.doubled_junction_side order j
      change DiagramCut.junctionSide y line j = if j.val < g.val then start else finish at side
      rcases page with ⟨before, parity⟩ | ⟨after, parity⟩
      · rw [ite_eq_left before] at side
        change ¬ TunnelWallOrder.BetweenWalls
          (orders.rank (DiagramCut.junctionSide y line j) (link word.get j b).1).val
          (orders.rank (DiagramCut.junctionSide y line j) (link word.get j b).2).val
          (orders.rank (DiagramCut.junctionSide y line j) (a, g)).val
        rw [side]
        exact freeStart (a, g) sharedStart (preFree a) j side parity b
      · rw [ite_eq_right after.not_gt] at side
        change ¬ TunnelWallOrder.BetweenWalls
          (orders.rank (DiagramCut.junctionSide y line j) (link word.get j b).1).val
          (orders.rank (DiagramCut.junctionSide y line j) (link word.get j b).2).val
          (orders.rank (DiagramCut.junctionSide y line j) (a, g)).val
        rw [side]
        exact freeFinish (a, g) sharedFinish (postFree a) j side parity b)
  refine ⟨layout, nesting, ?_, ?_, ?_, ?_⟩
  · intro p q pm qm
    have hp : DiagramCut.HasGap y line start p.2 := by
      apply DiagramCut.mem_pieceColumns.mp
      change p.2 ∈ columns start
      rwa [preCols start rfl]
    have hq : DiagramCut.HasGap y line start q.2 := by
      apply DiagramCut.mem_pieceColumns.mp
      change q.2 ∈ columns start
      rwa [preCols start rfl]
    simpa only [Fin.lt_def, rankEq start p hp, rankEq start q hq, coords, ite_true] using same start p q hp hq
  · intro p q pm qm
    have hp : DiagramCut.HasGap y line finish p.2 := by
      apply DiagramCut.mem_pieceColumns.mp
      change p.2 ∈ columns finish
      rwa [postCols finish different]
    have hq : DiagramCut.HasGap y line finish q.2 := by
      apply DiagramCut.mem_pieceColumns.mp
      change q.2 ∈ columns finish
      rwa [postCols finish different]
    simpa only [Fin.lt_def, rankEq finish p hp, rankEq finish q hq, coords, ite_eq_right different] using same finish p q hp hq
  · intro even free
    apply terminal even
    intro a
    exact freeFinish (a, Fin.last word.length) ((bounds finish _).mpr (by simp [different]; exact Nat.le_of_lt_succ g.isLt)) (free a)
  · intro even free
    exact initial even (fun a => freeStart (a, 0) ((bounds start _).mpr (by simp)) (free a))

/-- The physical side determines whether a retained gap belongs to
the prefix or the suffix adjacent to the ceiling. -/
theorem side_columns_before_after (order : WordDrawingOrder x height)
    {b : Bool} {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b) :
    if b == goingRight word g.val then p.val < g.val else g.val < p.val := by
  have head := cut.word_point_le_iff order p.castSucc
  have tail := cut.word_point_le_iff order p.succ
  have zone := (cut.mem_sideColumns.mp pm).2
  have wide := order.gaps p
  change (x p.castSucc ≤ cut.left ↔ if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at head
  change (x p.succ ≤ cut.left ↔ if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at tail
  cases b <;> cases dir : goingRight word g.val <;>
    simp [dir] at head tail zone ⊢ <;>
    cases heading : goingRight word p.val <;>
    simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at wide zone <;> omega

/-- The corresponding subword's column interval contains the ceiling
and all lower columns on its side of the cut. -/
theorem side_with_ceiling_subset_interval (order : WordDrawingOrder x height) (b : Bool) :
    insert g (cut.sideColumns blocks i b) ⊆
      if b == goingRight word g.val then (JunctionInterval.beforeGap word g).columns
      else (JunctionInterval.afterGap word g).columns := by
  intro p pm
  rcases Finset.mem_insert.mp pm with rfl | lower
  · split
    · exact JunctionInterval.beforeGap_mem.mpr le_rfl
    · exact JunctionInterval.afterGap_mem.mpr le_rfl
  · have h := cut.side_columns_before_after order lower
    by_cases before : (b == goingRight word g.val) = true
    · simp only [before, ite_true] at h ⊢
      exact JunctionInterval.beforeGap_mem.mpr h.le
    · simp only [before] at h ⊢
      exact JunctionInterval.afterGap_mem.mpr h.le

/-- Static folds of the two shorter words give partial orders on
the original block columns, retaining the ceiling in each order. -/
theorem exists_half_wall_orders_of_flatFoldable (order : WordDrawingOrder x height)
    (prefixFold : FlatFoldable (Assignment.fromJunctions first (word.take g.val).get))
    (suffixFold : FlatFoldable (Assignment.fromJunctions first (word.drop g.val).get)) :
    Nonempty (∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b))) := by
  obtain ⟨pre⟩ := (JunctionInterval.beforeGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using prefixFold)
  obtain ⟨post⟩ := (JunctionInterval.afterGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using suffixFold)
  refine ⟨fun b => ?_⟩
  have included := cut.side_with_ceiling_subset_interval (blocks := blocks) (i := i) order b
  by_cases before : (b == goingRight word g.val) = true
  · exact pre.restrictTo (by simpa only [before, ite_true] using included)
  · exact post.restrictTo (by simpa only [before, Bool.false_eq_true, ite_false] using included)

/-- A lower gap at the left exterior interface belongs to the left half. -/
theorem entering_port_mem_left (gm : g ∈ blocks.columns i) {j : Fin word.length}
    (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (enters : blocks.index (rightTunnelColumn word j) = i) (ne : rightTunnelColumn word j ≠ g) :
    rightTunnelColumn word j ∈ cut.sideColumns blocks i true := by
  obtain ⟨ray, _, k, left, right, _⟩ := blocks.atBoundary j cross
  have before : blocks.index (leftTunnelColumn word j) < blocks.index g := by
    rw [← (blocks.mem_columns.mp gm), ← enters, left, right]
    exact Nat.lt_succ_self _
  have bound := blocks.geometricOrder before
  rw [(adjacent_ray_gaps j ray).1] at bound
  refine cut.mem_sideColumns.mpr ⟨blocks.mem_columns.mpr enters.symm, ne, ?_⟩
  have other := cut.excludes _ ne
  rw [(adjacent_ray_gaps j ray).2] at other
  exact other.resolve_right (fun beyond => beyond.not_ge (bound.trans cut.inside.1))

/-- A lower gap at the right exterior interface belongs to the right half. -/
theorem exiting_port_mem_right (gm : g ∈ blocks.columns i) {k : Fin word.length}
    (cross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (exits : blocks.index (leftTunnelColumn word k) = i) (ne : leftTunnelColumn word k ≠ g) :
    leftTunnelColumn word k ∈ cut.sideColumns blocks i false := by
  obtain ⟨ray, _, j, left, right, _⟩ := blocks.atBoundary k cross
  have before : blocks.index g < blocks.index (rightTunnelColumn word k) := by
    rw [← (blocks.mem_columns.mp gm), ← exits, left, right]
    exact Nat.lt_succ_self _
  have bound := blocks.geometricOrder before
  rw [(adjacent_ray_gaps k ray).2] at bound
  refine cut.mem_sideColumns.mpr ⟨blocks.mem_columns.mpr exits.symm, ne, ?_⟩
  have other := cut.excludes _ ne
  rw [(adjacent_ray_gaps k ray).1] at other
  exact other.resolve_left (fun beyond => cut.inside.2.not_ge (bound.trans beyond))

/-- The right interface fixes the lower-to-upper order for every ray
that leaves along that interface. -/
theorem exists_exit_direction (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)) :
    ∃ leftFirst : Bool, ∀ {k : Fin word.length},
      blocks.index k.castSucc ≠ blocks.index k.succ → blocks.index (leftTunnelColumn word k) = i →
      RayStationStack.leftBelow first word k = leftFirst := by
  by_cases exits : ∃ k : Fin word.length,
    blocks.index k.castSucc ≠ blocks.index k.succ ∧ blocks.index (leftTunnelColumn word k) = i
  · obtain ⟨k, kCross, kExit⟩ := exits
    obtain ⟨_, _, a, atA, _, dirA⟩ := blocks.atBoundary k kCross
    refine ⟨blocks.direction a, ?_⟩
    intro j jCross jExit
    obtain ⟨_, _, b, atB, _, dirB⟩ := blocks.atBoundary j jCross
    have same : b = a := Fin.castSucc_injective _
      (atB.symm.trans (jExit.trans (kExit.symm.trans atA)))
    exact dirB.symm.trans (congrArg blocks.direction same)
  · exact ⟨true, fun {_} cross exit => (exits ⟨_, cross, exit⟩).elim⟩

/-- A lower exterior port can share its folded side with a turn of
the ceiling if the two ports belong to the same clipped half. -/
def SameSideExteriorTurns (cut : CeilingCut x g) (blocks : Blocks first x)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∀ {j k : Fin word.length} {p : Gap word},
    IncidentCut (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) g j →
    blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k → p ∈ blocks.columns i → p ≠ g →
    j.val % 2 = k.val % 2 →
    ∃ b, p ∈ cut.sideColumns blocks i b ∧ portColumn g j ∈ cut.sideColumns blocks i b

/-- Aligned interfaces satisfy the same-half requirement. -/
theorem sameSideExteriorTurns_of_aligned_interfaces
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    cut.SameSideExteriorTurns blocks i := by
  have compatible : cut.PortsCompatible blocks i height :=
    cut.portsCompatible_of_aligned_interfaces order injective stations checked
    highest leftInterface rightInterface
  intro j k p turn cross incident pm ne same
  have port := port_mem turn
  rcases compatible turn cross incident pm ne same with eq | ⟨overlap, _⟩
  · subst p
    exact (Finset.mem_union.mp port).elim (fun p => ⟨true, p, p⟩) (fun p => ⟨false, p, p⟩)
  · rcases cut.excludes p ne with pl | pr <;> rcases Finset.mem_union.mp port with ql | qr
    · exact ⟨true, cut.mem_sideColumns.mpr ⟨pm, ne, pl⟩, ql⟩
    · exact (overlap.2.not_ge (pl.trans (cut.mem_sideColumns.mp qr).2.2.le)).elim
    · exact (overlap.1.not_ge ((cut.mem_sideColumns.mp ql).2.2.trans pr.le)).elim
    · exact ⟨false, cut.mem_sideColumns.mpr ⟨pm, ne, pr⟩, qr⟩

private theorem marker_side_of_port (order : WordDrawingOrder x height)
    {j : Fin word.length} {p : Gap word} {b : Bool}
    (onSide : p ∈ cut.sideColumns blocks i b) (incident : GapIncident p j) :
    if b then x (markerPoint j) ≤ cut.left else cut.left < x (markerPoint j) := by
  have ends := marker_at_end_of_incident_gap (x := x) incident
  have positive := order.gaps p
  have location := (cut.mem_sideColumns.mp onSide).2.2
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at location ⊢ <;> omega

/-- When the ceiling meets an exterior interface, a lower exterior
wall on the folded side of the ceiling's turn lies in that turn's
half, even if its abscissa differs from the turn's. -/
theorem sameSideExteriorTurns_of_exterior_ceiling
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i) {c : Fin word.length} (exterior : blocks.index c.castSucc ≠ blocks.index c.succ)
    (port : g = rightTunnelColumn word c ∨ g = leftTunnelColumn word c) :
    cut.SameSideExteriorTurns blocks i := by
  have ray := (blocks.atBoundary c exterior).1
  have attached : GapIncident g c := by
    cases dir : goingRight word c.val <;>
      simpa [GapIncident, rightTunnelColumn, leftTunnelColumn, dir, or_comm] using port
  intro j k p turn cross incident pm ne same
  have ceiling : GapIncident g j := (turn.imp And.left And.left).imp Eq.symm Eq.symm
  have qj : GapIncident (portColumn g j) j := by
    unfold portColumn
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have jm : portColumn g j ∈ cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false := port_mem turn
  have distinct : j ≠ c := by
    intro eq
    subst c
    have qm := (Finset.mem_union.mp jm).elim
      (fun h => (cut.mem_sideColumns.mp h).1) (fun h => (cut.mem_sideColumns.mp h).1)
    have eqIdx := (blocks.mem_columns.mp qm).symm.trans (blocks.mem_columns.mp gm)
    rcases turn with t | t
    · have read : portColumn g j = j.succ := ite_eq_left t.1
      exact exterior (by rw [t.1, ← read]; exact eqIdx.symm)
    · have unequal : j.castSucc ≠ g := by
        intro eq
        have impossible := congrArg (fun p : Gap word => p.val) (t.1.trans eq.symm)
        exact Nat.succ_ne_self j.val impossible
      have read : portColumn g j = j.castSucc := ite_eq_right unequal
      exact exterior (by rw [t.1, ← read]; exact eqIdx)
  have diffSide : j.val % 2 ≠ c.val % 2 := by
    have vals := Fin.val_injective.ne distinct
    rcases ceiling with a | a <;> rcases attached with b | b <;>
      have ha := congrArg Fin.val a <;> have hb := congrArg Fin.val b <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at ha hb <;> omega
  have pk : p = rightTunnelColumn word k ∨ p = leftTunnelColumn word k := by
    cases dir : goingRight word k.val <;>
      simpa [GapIncident, rightTunnelColumn, leftTunnelColumn, dir, or_comm] using incident
  have tied {a b : Fin word.length}
      (aCross : blocks.index a.castSucc ≠ blocks.index a.succ)
      (bCross : blocks.index b.castSucc ≠ blocks.index b.succ) :
      (blocks.index (rightTunnelColumn word a) = blocks.index (rightTunnelColumn word b) ∨
      blocks.index (leftTunnelColumn word a) = blocks.index (leftTunnelColumn word b)) →
      a.val % 2 = b.val % 2 := by
    obtain ⟨ar, _, d, al, aright, _⟩ := blocks.atBoundary a aCross
    obtain ⟨br, _, e, bl, bright, _⟩ := blocks.atBoundary b bCross
    intro shared
    rw [al, aright, bl, bright] at shared
    have eq : d = e := shared.elim (fun h => Fin.succ_injective _ h) (fun h => Fin.castSucc_injective _ h)
    subst e
    exact (RayStationStack.aligned_agree order injective stations checked ar br
      (blocks.eq_marker_of_same_interface aCross bCross (al.trans bl.symm) (aright.trans bright.symm))).2
  have pIndex := (blocks.mem_columns.mp pm).symm
  have gIndex := (blocks.mem_columns.mp gm).symm
  obtain left | right := port
  · have edge : x (gapLeft word g) = x (markerPoint c) := by rw [left, (adjacent_ray_gaps c ray).2]
    have qRight : portColumn g j ∈ cut.sideColumns blocks i false := by
      refine (Finset.mem_union.mp jm).resolve_left fun qLeft => ?_
      have locate : x (markerPoint j) ≤ cut.left := cut.marker_side_of_port order qLeft qj
      have atLeft := (marker_at_end_of_incident_gap (x := x) ceiling).resolve_right (fun atRight =>
        cut.inside.2.not_ge (atRight.symm.trans_le locate))
      have parity := RayStationStack.coincident_point_parity order injective stations checked (atLeft.trans edge)
      change (j.val+1)%2 = (c.val+1)%2 at parity
      omega
    rcases pk with enters | exits
    · have sameInterface : blocks.index (rightTunnelColumn word k) = blocks.index (rightTunnelColumn word c) := by
        rw [← enters, ← left, pIndex, gIndex]
      exact (diffSide (same.trans (tied cross exterior (Or.inl sameInterface)))).elim
    · subst p
      exact ⟨false, cut.exiting_port_mem_right gm cross pIndex ne, qRight⟩
  · have edge : x (gapRight word g) = x (markerPoint c) := by rw [right, (adjacent_ray_gaps c ray).1]
    have qLeft : portColumn g j ∈ cut.sideColumns blocks i true := by
      refine (Finset.mem_union.mp jm).resolve_right fun qRight => ?_
      have locate : cut.left < x (markerPoint j) := cut.marker_side_of_port order qRight qj
      have atRight := (marker_at_end_of_incident_gap (x := x) ceiling).resolve_left (fun atLeft =>
        (atLeft.trans_le cut.inside.1).not_gt locate)
      have parity := RayStationStack.coincident_point_parity order injective stations checked (atRight.trans edge)
      change (j.val+1)%2 = (c.val+1)%2 at parity
      omega
    rcases pk with enters | exits
    · subst p
      exact ⟨true, cut.entering_port_mem_left gm cross pIndex ne, qLeft⟩
    · have sameInterface : blocks.index (leftTunnelColumn word k) = blocks.index (leftTunnelColumn word c) := by
        rw [← exits, ← right, pIndex, gIndex]
      exact (diffSide (same.trans (tied cross exterior (Or.inr sameInterface)))).elim

/-- Assemble two half orders using the exterior wall exposure
already present in each half. -/
theorem assemble_halves_in_direction
    (order : WordDrawingOrder x height)
    (leftFirst : Bool) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (shareSide : cut.SameSideExteriorTurns blocks i) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (halves b).coord) ∧
      (∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      ∀ {p q : Wall word.length}, p.2 ∈ cut.sideColumns blocks i true → q.2 ∈ cut.sideColumns blocks i false →
        if leftFirst then result.order.coord p < result.order.coord q else result.order.coord q < result.order.coord p := by
  let lower (b : Bool) := (halves b).restrictTo (Finset.subset_insert g (cut.sideColumns blocks i b))
  have free (b : Bool) (j : Fin word.length) {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b)
      (port : GapIncident p j) (leaving : GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ)
      (a : Bool) : (lower b).Exposed (j.val % 2) (a, p) := by
    obtain ⟨_, ne, _⟩ := cut.mem_sideColumns.mp pm
    rcases leaving with atG | cross
    · have absent : g ∉ cut.sideColumns blocks i b := fun h => (cut.mem_sideColumns.mp h).2.1 rfl
      have incident : IncidentCut (cut.sideColumns blocks i b) g j := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · exact Or.inr ⟨r.symm, pm⟩
        · exact Or.inl ⟨l.symm, pm⟩
        · exact (ne r.symm).elim
      have position : portColumn g j = p := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · simp [portColumn, ne]
        · simp [portColumn, l.symm]
        · exact (ne r.symm).elim
      have turns := enclosing_turns_of_lower_gaps order absent
        (fun hp => highest _ (cut.mem_sideColumns.mp hp).1 (cut.mem_sideColumns.mp hp).2.1)
      have exposed := (outermost_extension_iff_exposed (lower b) absent turns).mp
        ⟨halves b, (fun _ _ => Iff.rfl), inside b⟩
      rw [← position]
      exact fun k kept parity v => exposed j k incident kept parity.symm a v
    · intro k kept parity v
      exact exterior b j pm port cross a k ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩ parity v
  have compatible {j k : Fin word.length} {p : Gap word}
      (turn : IncidentCut (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) g j)
      (cross : blocks.index k.castSucc ≠ blocks.index k.succ) (port : GapIncident p k)
      (pm : p ∈ blocks.columns i) (ne : p ≠ g) (same : j.val % 2 = k.val % 2) :
      p = portColumn g j ∨ ∃ b, p ∈ cut.sideColumns blocks i b ∧
        portColumn g j ∈ cut.sideColumns blocks i b ∧
        InsideTunnel (coordinateInterval (lower b).coord p)
          (coordinateInterval (lower b).coord (portColumn g j)) := by
    by_cases eq : p = portColumn g j
    · exact Or.inl eq
    obtain ⟨b, pb, qb⟩ := shareSide turn cross port pm ne same
    have kept : IncidentCut (cut.sideColumns blocks i b) g j := by
      rcases turn with ⟨atG, _⟩ | ⟨atG, _⟩
      · exact Or.inl ⟨atG, by simpa [portColumn, atG] using qb⟩
      · have different : j.castSucc ≠ g := atG ▸ j.castSucc_lt_succ.ne
        exact Or.inr ⟨atG, by simpa [portColumn, different] using qb⟩
    have absent : g ∉ cut.sideColumns blocks i b := fun h => (cut.mem_sideColumns.mp h).2.1 rfl
    have turns := enclosing_turns_of_lower_gaps order absent
      (fun hp => highest _ (cut.mem_sideColumns.mp hp).1 (cut.mem_sideColumns.mp hp).2.1)
    let ports : Set (Nat × Wall word.length) := {w | w.1 = k.val % 2 ∧ w.2.2 = p}
    have active {s : Nat} {w : Wall word.length} (mem : (s, w) ∈ ports) :
        w.2 ∈ insert g (cut.sideColumns blocks i b) :=
      Finset.mem_insert_of_mem (mem.2.symm ▸ pb)
    have exposure := (outermost_extension_with_exposure_iff (lower b) absent turns ports
      (fun {_ _} h => active h)).mp
      ⟨halves b, (fun _ _ => Iff.rfl), inside b, by
        rintro s ⟨a, q⟩ ⟨rfl, rfl⟩
        exact exterior b k pb port cross a⟩
    have low := (exposure.2 (k.val % 2) (false, p) ⟨rfl, rfl⟩ pb).2 j kept same
    have high := (exposure.2 (k.val % 2) (true, p) ⟨rfl, rfl⟩ pb).2 j kept same
    refine Or.inr ⟨b, pb, qb, lt_of_le_of_ne low.1 ?_, lt_of_le_of_ne high.2 ?_⟩
    · intro equal
      exact eq (congrArg Prod.snd ((lower b).distinct qb pb equal)).symm
    · intro equal
      exact eq (congrArg Prod.snd ((lower b).distinct pb qb equal))
  obtain ⟨result, compare, contained, across⟩ := cut.exists_local_wall_order_of_compatible_side_orders
    order gm highest leftFirst lower nested free (fun {_ _ _} => compatible)
  exact ⟨result, compare, contained, fun {_ _} => across⟩

/-- If the exterior interfaces have opposite folded sides, either
order of the two clipped halves can be used. -/
theorem assemble_halves_of_port_separation
    (order : WordDrawingOrder x height)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (halves b).coord) ∧
      (∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨result, compare, enclosed, _⟩ :=
    cut.assemble_halves_in_direction order true gm highest halves inside nested exterior shareSide
  exact ⟨result, compare, enclosed, ⟨result⟩, opposite⟩

/-- Alignment certifies the compatibility of the two half orders
with the exterior rays. -/
theorem assemble_halves_preserving_sides
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (halves b).coord) ∧
      (∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
  apply cut.assemble_halves_of_port_separation order gm highest halves inside nested exterior
  · exact cut.sameSideExteriorTurns_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface
  · intro j k jCross kCross enter exit
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
      (leftInterface jCross enter) (rightInterface kCross exit)

/-- Reassemble the halves when both clipped ceilings are outermost
and the exterior ports remain exposed. -/
theorem assemble_outermost_halves
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, _, result⟩ := cut.assemble_halves_preserving_sides order injective stations checked gm highest
    halves inside nested exterior leftInterface rightInterface
  exact result

/-- The segment of a half-order column in the actual clipped diagram. -/
noncomputable def halfSegment (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) {p : Gap word} (pm : p ∈ insert g (cut.sideColumns blocks i b)) :
    Segment (slice (drawWord (fun q => 2 * x q) height) (cut.doubledWindow bound b).1
      (cut.doubledWindow bound b).2) :=
  Segment.clip (RunConditions.of_check (doubled_drawing_checked checked))
    (cut.doubled_retained_gap order injective within b p
      ((Finset.mem_insert.mp pm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)))

theorem halfSegment_within_iff (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) {p q : Gap word} (pm : p ∈ insert g (cut.sideColumns blocks i b))
    (qm : q ∈ insert g (cut.sideColumns blocks i b)) :
    (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) ↔
      (gapSegment order injective p).Within (gapSegment order injective q) := by
  let pKeep := (Finset.mem_insert.mp pm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)
  let qKeep := (Finset.mem_insert.mp qm).imp id (fun h => (cut.mem_sideColumns.mp h).2.2)
  have h := cut.doubled_retained_gap_connectedBelow_iff order injective checked within b
    (gapSegment order injective q).height pKeep qKeep
  unfold halfSegment Segment.Within
  rw [Segment.clip_height]
  simpa only [CeilingCut.doubled_retained_gap, Segment.height, gapSegment_height, pKeep, qKeep] using h

/-- Beneath the ceiling, a containment connection cannot cross its
empty cut. A lower ancestor stays in the same half as its descendants. -/
theorem mem_same_side_of_within (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {p q : Gap word} (pm : p ∈ cut.sideColumns blocks i b)
    (qm : q ∈ blocks.columns i) (ne : q ≠ g)
    (connection : (gapSegment order injective p).Within (gapSegment order injective q)) :
    q ∈ cut.sideColumns blocks i b := by
  let segment := gapSegment order injective
  have lowQ : (segment q).height < (segment g).height := by
    simpa only [segment, Segment.height, gapSegment_height] using highest q qm ne
  have lowP := connection.height_le.trans_lt lowQ
  let a := (segment p).toBelowHeight lowP
  let c := (segment q).toBelowHeight lowQ
  have below : a.Within c := by
    apply Segment.within_ofBelowHeight_iff.mp
    simpa only [a, c, Segment.ofBelowHeight_toBelowHeight] using connection
  obtain ⟨A, hc⟩ := Segment.exists_top_belowHeight checked c
  have leftP := (Segment.span_bounds (below.trans hc)).1
  have rightP := (Segment.span_bounds (below.trans hc)).2
  have leftQ := (Segment.span_bounds hc).1
  have rightQ := (Segment.span_bounds hc).2
  have leftP' : A.val.spanLeft ≤ x (gapLeft word p) := leftP
  have rightP' : x (gapRight word p) ≤ A.val.spanRight := rightP
  have leftQ' : A.val.spanLeft ≤ x (gapLeft word q) := leftQ
  have rightQ' : x (gapRight word q) ≤ A.val.spanRight := rightQ
  have width := order.gaps p
  have side := (cut.mem_sideColumns.mp pm).2.2
  have one := cut.lower_span_on_one_side order injective A
  apply cut.mem_sideColumns.mpr
  refine ⟨qm, ne, ?_⟩
  cases b
  · exact (one.resolve_left (fun endAt => side.not_ge (width.le.trans (rightP'.trans endAt)))).trans_le leftQ'
  · exact rightQ'.trans (one.resolve_right (fun startAt => (startAt.trans_le leftP').not_ge (width.le.trans side)))

/-- A half-order that realizes strict containment in its clipped
component meets the nesting hypotheses for ceiling reassembly. -/
theorem assemble_halves_preserving_slice_containment
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (contains : ∀ b {p q}, ∀ (pm : p ∈ insert g (cut.sideColumns blocks i b))
      (qm : q ∈ insert g (cut.sideColumns blocks i b)), p ≠ q →
      (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
        (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
  have roof := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have insideCeiling (b : Bool) (p : Gap word) (pm : p ∈ cut.sideColumns blocks i b) :
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g) := by
    obtain ⟨member, ne, _⟩ := cut.mem_sideColumns.mp pm
    have eq := (top p g).mp ((blocks.mem_columns.mp member).symm.trans (blocks.mem_columns.mp gm))
    have inside : (gapSegment order injective p).Within (gapSegment order injective g) := by
      rw [roof, ← eq]
      exact Segment.within_topComponent checked _
    apply contains b (Finset.mem_insert_of_mem pm) (Finset.mem_insert_self _ _) ne
    exact (cut.halfSegment_within_iff order injective checked within b _ _).mpr inside
  have nested (b : Bool) {p q : Gap word} (pm : p ∈ cut.sideColumns blocks i b) (qm : q ∈ cut.sideColumns blocks i b)
      (overlap : GapOverlap x p q) (low : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q) := by
    have ne : p ≠ q := by
      intro eq
      subst q
      exact (Nat.lt_irrefl _) low
    have inside : (gapSegment order injective p).Within (gapSegment order injective q) := by
      have ov : (gapSegment order injective p).Overlaps (gapSegment order injective q) := overlap
      apply Segment.Within.of_overlap _ ov
      simpa only [Segment.height, gapSegment_height] using low.le
    apply contains b (Finset.mem_insert_of_mem pm) (Finset.mem_insert_of_mem qm) ne
    exact (cut.halfSegment_within_iff order injective checked within b _ _).mpr inside

  obtain ⟨result, compare, contained, ports⟩ := cut.assemble_halves_preserving_sides order injective stations checked
    gm highest halves insideCeiling nested exterior leftInterface rightInterface
  refine ⟨result, ?_, ports⟩
  intro p q pm qm ne relation
  by_cases atCeiling : q = g
  · subst q
    exact contained p pm ne
  have below : p ≠ g := by
    intro eq
    subst p
    have low := highest q qm atCeiling
    have le := relation.height_le
    simp only [Segment.height, gapSegment_height] at le
    exact low.not_ge le
  have sameSide (b : Bool) (pb : p ∈ cut.sideColumns blocks i b) :
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q) := by
    have qb := cut.mem_same_side_of_within order injective checked highest pb qm atCeiling relation
    have h := contains b (Finset.mem_insert_of_mem pb) (Finset.mem_insert_of_mem qb) ne
      ((cut.halfSegment_within_iff order injective checked within b _ _).mpr relation)
    exact ⟨(compare b qb pb).mpr h.1, (compare b pb qb).mpr h.2⟩
  rcases cut.excludes p below with left | right
  · exact sameSide true (cut.mem_sideColumns.mpr ⟨pm, below, left⟩)
  · exact sameSide false (cut.mem_sideColumns.mpr ⟨pm, below, right⟩)

/-- Containment and exposure in the clipped halves give a local
component order with opposite exterior interfaces. -/
theorem assemble_halves_respecting_slice_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      Segment.topComponent checked (gapSegment order injective a) =
        Segment.topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound)
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (contains : ∀ b {p q}, ∀ (pm : p ∈ insert g (cut.sideColumns blocks i b))
      (qm : q ∈ insert g (cut.sideColumns blocks i b)), p ≠ q →
      (cut.halfSegment order injective checked within b pm).Within
        (cut.halfSegment order injective checked within b qm) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨_, _, result⟩ := cut.assemble_halves_preserving_slice_containment order injective stations checked top gm
    highest within halves contains exterior leftInterface rightInterface
  exact result

end CeilingCut
end MapFolding.ComponentAssembly
