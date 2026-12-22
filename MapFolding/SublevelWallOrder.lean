import MapFolding.TurnSweepAssembly

namespace MapFolding.ComponentAssembly
open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool}

noncomputable def sublevelColumns (root : Segment (drawWord x height)) : Finset (Gap word) := by
  classical
  exact Finset.univ.filter fun p => (gapSegment order injective p).Within root

@[simp] theorem mem_sublevelColumns {root : Segment (drawWord x height)} {p : Gap word} :
    p ∈ sublevelColumns (order := order) (injective := injective) root ↔
      (gapSegment order injective p).Within root := by
  classical
  simp [sublevelColumns]

/-- A page is used if it carries a retained link. -/
def UsesPage (cols : Finset (Gap word)) (page : Nat) : Prop :=
  ∃ j, RetainedCut cols j ∧ j.val % 2 = page

theorem UsesPage.of_subset {cols larger : Finset (Gap word)} {page : Nat}
    (used : UsesPage cols page) (subset : cols ⊆ larger) : UsesPage larger page := by
  obtain ⟨j, kept, side⟩ := used
  exact ⟨j, ⟨subset kept.1, subset kept.2⟩, side⟩

theorem _root_.MapFolding.TunnelInsertion.PartialWallOrder.exposed_of_unused_page
    {cols : Finset (Gap word)} (walls : PartialWallOrder first word.get cols)
    {page : Nat} (unused : ¬ UsesPage cols page) (p : Wall word.length) : walls.Exposed page p :=
  fun j kept side _ => (unused ⟨j, kept, side⟩).elim

/-- A partial wall order on an overlap component, retaining the
nesting in the drawing and exposing all incident exterior ports. -/
structure SublevelWallOrder (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (first : Bool) (root : Segment (drawWord x height)) where
  walls : PartialWallOrder first word.get (sublevelColumns (order := order) (injective := injective) root)
  nested : ∀ {p q},
    (gapSegment order injective p).Within root → (gapSegment order injective q).Within root →
    GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
    InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q)
  exposed : ∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) root) j →
    GapIncident p j → (gapSegment order injective p).Within root →
    ∀ a, walls.Exposed (j.val % 2) (a, p)

/-- Rising overlaps force containment even when the endpoints of the
path are horizontally disjoint. -/
theorem SublevelWallOrder.nested_of_rising {root : Segment (drawWord x height)}
    (out : SublevelWallOrder order injective first root) {p q : Gap word}
    (path : Rising x height p q) (owns : (gapSegment order injective q).Within root) :
    InsideTunnel (coordinateInterval out.walls.coord p) (coordinateInterval out.walls.coord q) :=
  path.inside_of_closed
    (fun edge own => ((Rising.within order injective (.single edge)).trans own))
    (fun a b edge => out.nested a b edge.1 edge.2) owns

/-- The root walls enclose all the other gaps in this sublevel component. -/
def SublevelWallOrder.RootEnclosed {root : Segment (drawWord x height)}
    (out : SublevelWallOrder order injective first root) : Prop :=
  ∀ {q p : Gap word}, gapSegment order injective q = root →
    (gapSegment order injective p).Within root → p ≠ q →
    InsideTunnel (coordinateInterval out.walls.coord p) (coordinateInterval out.walls.coord q)

private theorem parity_at_sublevel_gap_ends (p : Gap word) :
    (gapLeft word p).val % 2 = rightEndParity word p ∧
    (gapRight word p).val % 2 ≠ rightEndParity word p ∧ rightEndParity word p < 2 := by
  cases dir : goingRight word p.val <;> simp [rightEndParity, gapLeft, gapRight, dir] <;> omega

/-- A turn-only sublevel component with span-end ports has a wall
order without needing an enumeration of its parent's children. -/
theorem SublevelWallOrder.exists_of_internal_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {root : Segment (drawWord x height)}
    (sides : root.SpanSidesOpposite)
    (onlyTurns : ∀ j, RetainedCut (sublevelColumns (order := order) (injective := injective) root) j →
      (word.get j).switchWalls = false)
    (ports : ∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) root) j →
      GapIncident p j → (gapSegment order injective p).Within root →
      x (markerPoint j) = root.spanLeft ∨ x (markerPoint j) = root.spanRight) :
    Nonempty (SublevelWallOrder order injective first root) := by
  classical
  let columns := sublevelColumns (order := order) (injective := injective) root
  have member {p : Gap word} : p ∈ columns ↔ (gapSegment order injective p).Within root :=
    mem_sublevelColumns
  obtain ⟨s, below, right⟩ := root.spanRight_attained
  obtain ⟨r, rfl⟩ := (gapSegment_bijective order injective).2 s
  change x (gapRight word r) = root.spanRight at right
  let phase := rightEndParity word r
  have ends {j p} (leaves : ¬ RetainedCut columns j) (inc : GapIncident p j) (mem : p ∈ columns) :
      (gapLeft word p = markerPoint j → x (gapLeft word p) = root.spanLeft) ∧
      (gapRight word p = markerPoint j → x (gapRight word p) = root.spanRight) := by
    have ⟨lo, hi⟩ := span_bounds (member.mp mem)
    have wide := order.gaps p
    change root.spanLeft ≤ x (gapLeft word p) at lo
    change x (gapRight word p) ≤ root.spanRight at hi
    rcases ports leaves inc (member.mp mem) with atLeft | atRight
    · exact ⟨fun atP => (congrArg x atP).trans atLeft, fun atP => by have := congrArg x atP; omega⟩
    · exact ⟨fun atP => by have := congrArg x atP; omega, fun atP => (congrArg x atP).trans atRight⟩
  have atPort {j p} (leaves : ¬ RetainedCut columns j) (inc : GapIncident p j) (mem : p ∈ columns) :
      rightEndParity word p = phase := by
    have edge := ends leaves inc mem
    have pp := parity_at_sublevel_gap_ends p
    have rp := parity_at_sublevel_gap_ends r
    rcases incident_end inc with left | rightP
    · have distinguish := sides _ _ (edge.1 left) right
      dsimp [phase]
      omega
    · have same := RayStationStack.coincident_point_parity order injective stations checked
        ((edge.2 rightP).trans right.symm)
      dsimp [phase]
      omega
  let state (p : Gap word) := if p ∈ columns then rightEndParity word p else phase
  have step (j : Fin word.length) : state j.castSucc = state j.succ := by
    by_cases h1 : j.castSucc ∈ columns <;> by_cases h2 : j.succ ∈ columns
    · simpa only [state, ite_eq_left h1, ite_eq_left h2] using rightEndParity_eq_of_turn (onlyTurns j ⟨h1, h2⟩)
    · simpa only [state, ite_eq_left h1, ite_eq_right h2] using
        atPort (fun kept => h2 kept.2) (Or.inl rfl) h1
    · simpa only [state, ite_eq_right h1, ite_eq_left h2] using
        (atPort (fun kept => h1 kept.1) (Or.inr rfl) h2).symm
    · simp [state, h1, h2]
  have same (p : Gap word) : state 0 = state p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  have uniform p (pm : p ∈ columns) : rightEndParity word p = phase := by
    simpa [state, pm, member.mpr below, phase] using (same p).symm.trans (same r)
  obtain ⟨_, forest⟩ := exists_turn_forest_of_ports_at_span_ends
    (leaves := fun j => ¬ RetainedCut columns j)
    order injective stations checked onlyTurns (fun _ h => h) uniform (by
      intro j p leaves mem inc
      have edge := ends leaves inc mem
      exact ⟨fun left q qm => (congrArg x left).symm.trans_le
        ((edge.1 left).trans_le (span_bounds (member.mp qm)).1),
        fun rightP q qm => (span_bounds (member.mp qm)).2.trans
          ((edge.2 rightP).symm.trans_le (congrArg x rightP).le)⟩)
  obtain ⟨walls, nested, exposed⟩ := forest.exists_wall_order (first := first) onlyTurns (fun _ h => h)
  exact ⟨⟨walls, fun p q overlap low => nested (member.mpr p) (member.mpr q) overlap low,
    fun {j p} leaves inc below a => exposed j leaves inc (member.mpr below) a⟩⟩

/-- Any listing of a sublevel component inherits its wall order. -/
theorem SublevelWallOrder.toChildOrder
    {root : Segment (drawWord x height)} (out : SublevelWallOrder order injective first root)
    {columns : Finset (Gap word)} {m : Nat}
    (partition : RayChainPartition first x columns m) (t : Fin (m + 1))
    (mem_iff : ∀ p : Gap word, p ∈ partition.part t ↔ (gapSegment order injective p).Within root) :
    ∃ child : partition.ChildOrder height t, child.order.coord = out.walls.coord := by
  let retained := sublevelColumns (order := order) (injective := injective) root
  let walls : PartialWallOrder first word.get retained := out.walls
  have same : retained = partition.part t :=
    Finset.ext fun p => mem_sublevelColumns.trans (mem_iff p).symm
  have nested {p q : Gap word} (pm : p ∈ retained) (qm : q ∈ retained) :
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q) :=
    out.nested (mem_sublevelColumns.mp pm) (mem_sublevelColumns.mp qm)
  have exposed {j p} (leaves : ¬ RetainedCut retained j) (pm : p ∈ retained) (inc : GapIncident p j) :
      ∀ a, walls.Exposed (j.val % 2) (a, p) :=
    out.exposed leaves inc (mem_sublevelColumns.mp pm)
  have transport {cols : Finset (Gap word)} (eq : cols = partition.part t)
      (lay : PartialWallOrder first word.get cols)
      (nest : ∀ {p q}, p ∈ cols → q ∈ cols → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval lay.coord p) (coordinateInterval lay.coord q))
      (free : ∀ {j p}, ¬ RetainedCut cols j → p ∈ cols → GapIncident p j → ∀ a, lay.Exposed (j.val % 2) (a, p)) :
      ∃ child : partition.ChildOrder height t, child.order.coord = lay.coord := by
    subst cols
    exact ⟨⟨lay, nest, fun j leaves {_} pm inc a => free leaves pm inc a⟩, rfl⟩
  exact transport same walls nested exposed

theorem SublevelWallOrder.of_columns_eq {root : Segment (drawWord x height)}
    {cols : Finset (Gap word)} (same : cols = sublevelColumns (order := order) (injective := injective) root)
    (layout : PartialWallOrder first word.get cols)
    (nested : ∀ {p q}, p ∈ cols → q ∈ cols → GapOverlap x p q →
      height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q))
    (exposed : ∀ {j p}, ¬ RetainedCut cols j → GapIncident p j → p ∈ cols →
      ∀ a, layout.Exposed (j.val % 2) (a, p)) :
    ∃ out : SublevelWallOrder order injective first root, out.walls.coord = layout.coord := by
  subst cols
  exact ⟨⟨layout, fun p q ov low => nested (mem_sublevelColumns.mpr p) (mem_sublevelColumns.mpr q) ov low,
    fun leaves inc own => exposed leaves inc (mem_sublevelColumns.mpr own)⟩, rfl⟩

/-- With no retained cuts the component forest supplies its whole
containment order, and all ports are exposed. -/
theorem SublevelWallOrder.exists_of_no_retained_cuts
    (checked : check (drawWord x height) = true) {root : Segment (drawWord x height)}
    (noCut : ∀ j, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) root) j) :
    ∃ out : SublevelWallOrder order injective first root, out.RootEnclosed := by
  obtain ⟨wall, injectWalls, ordered, nest, apart, _⟩ :=
    Segment.exists_ordered_component_walls checked (fun _ => false)
  let seg := gapSegment order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  let cols := sublevelColumns (order := order) (injective := injective) root
  have inj := gapSegment_injective order injective
  have distinct : Function.Injective coord := by
    intro p q eq
    obtain ⟨side, column⟩ := Prod.mk.inj (injectWalls eq)
    exact Prod.ext side (inj column)
  have laminar {p q : Gap word} (different : p ≠ q) :
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q) := by
    by_cases pq : (seg p).Within (seg q)
    · exact Or.inr (Or.inr (Or.inl (nest pq (inj.ne different))))
    by_cases qp : (seg q).Within (seg p)
    · exact Or.inr (Or.inr (Or.inr (nest qp (inj.ne different.symm))))
    exact (apart pq qp).elim Or.inl (fun h => Or.inr (Or.inl h))
  let layout : PartialWallOrder first word.get cols :=
    ⟨coord, distinct.injOn, fun p _ => ordered (seg p), fun _ _ ne => laminar ne,
      fun j kept => (noCut j kept).elim, fun j _ kept => (noCut j kept).elim⟩
  refine ⟨⟨layout, ?_, fun _ _ _ _ k kept => (noCut k kept).elim⟩, ?_⟩
  · intro p q _ _ overlap low
    have h : (seg p).height < (seg q).height := by simpa only [seg, Segment.height, gapSegment_height] using low
    exact nest (Within.of_overlap h.le overlap) (fun eq => h.ne (congrArg Segment.height eq))
  · intro q p eq within ne
    have inside : (seg p).Within (seg q) := by
      rw [show seg q = root from eq]
      exact within
    exact nest inside (inj.ne ne)

end MapFolding.ComponentAssembly
