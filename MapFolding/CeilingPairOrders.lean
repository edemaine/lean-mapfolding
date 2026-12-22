import MapFolding.UncoveredStripOrders
import MapFolding.CoveredRunCeiling

/-! Assemble ceilings above lower wall orders, preserving the exterior
ports when they fit the new attaching tunnels. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool}

/-- The indicated gap provides the enclosing tunnel of a sublevel
order. Its abscissa and height need not identify the geometric root. -/
structure SublevelWallOrder.Encloses {root : Segment (drawWord x height)}
    (out : SublevelWallOrder order injective first root) (c : Gap word) : Prop where
  owned : (gapSegment order injective c).Within root
  inside : ∀ {p}, (gapSegment order injective p).Within root → p ≠ c →
    InsideTunnel (coordinateInterval out.walls.coord p) (coordinateInterval out.walls.coord c)

theorem SublevelWallOrder.RootEnclosed.encloses {g : Gap word}
    {out : SublevelWallOrder order injective first (gapSegment order injective g)}
    (root : out.RootEnclosed) : out.Encloses g :=
  ⟨Within.refl _, fun own ne => root rfl own ne⟩

theorem wall_inside_closed_tunnel {cols : Finset (Gap word)}
    (wall : PartialWallOrder first word.get cols) {p q : Gap word} (pm : p ∈ cols)
    (inside : p = q ∨ InsideTunnel (coordinateInterval wall.coord p) (coordinateInterval wall.coord q))
    (a : Bool) :
    wall.coord (false, q) ≤ wall.coord (a, p) ∧ wall.coord (a, p) ≤ wall.coord (true, q) := by
  have width := wall.ordered p pm
  rcases inside with rfl | ⟨low, high⟩ <;> cases a
  · exact ⟨le_rfl, width.le⟩
  · exact ⟨width.le, le_rfl⟩
  · exact ⟨low.le, (width.trans high).le⟩
  · exact ⟨(low.trans width).le, high.le⟩

private theorem insert_outermost_with_exterior_ports
    {cols : Finset (Gap word)} {g : Gap word}
    (old : PartialWallOrder first word.get cols)
    (absent : g ∉ cols) (turns : EnclosingTurns cols g word.get)
    (free : ∀ {k p}, ¬ RetainedCut cols k → GapIncident p k → p ∈ cols →
      ∀ a, old.Exposed (k.val % 2) (a, p))
    (fits : ∀ {j k p}, IncidentCut cols g j → ¬ RetainedCut (insert g cols) k →
      GapIncident p k → p ∈ cols → j.val % 2 = k.val % 2 →
      p = portColumn g j ∨ InsideTunnel (coordinateInterval old.coord p)
        (coordinateInterval old.coord (portColumn g j))) :
    ∃ out : PartialWallOrder first word.get (insert g cols),
      SameComparisons cols out.coord old.coord ∧
      (∀ p ∈ cols, InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord g)) ∧
      ∀ {k p}, ¬ RetainedCut (insert g cols) k → GapIncident p k → p ∈ insert g cols →
        ∀ a, out.Exposed (k.val % 2) (a, p) := by
  let ports : Set (Nat × Wall word.length) := {tag | ∃ k : Fin word.length,
    ¬ RetainedCut (insert g cols) k ∧ GapIncident tag.2.2 k ∧ tag.2.2 ∈ insert g cols ∧ k.val % 2 = tag.1}
  have active {side p} (tag : (side, p) ∈ ports) : p.2 ∈ insert g cols := tag.choose_spec.2.2.1
  have ready : OutermostExposure old g ports := by
    constructor
    · intro j turn
      have leaves : ¬ RetainedCut cols j := fun kept =>
        absent (turn.elim (fun h => h.1 ▸ kept.1) (fun h => h.1 ▸ kept.2))
      have inc : GapIncident (portColumn g j) j := by
        unfold portColumn
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      exact free leaves inc (port_mem turn)
    · intro side p tag mem
      obtain ⟨k, leaves, inc, _, rfl⟩ := tag
      exact ⟨free (fun kept => leaves ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩)
        inc mem p.1, fun j turn same => wall_inside_closed_tunnel old mem (fits turn leaves inc mem same) p.1⟩
  obtain ⟨layout, keep, enclosed, exposed⟩ :=
    (outermost_extension_with_exposure_iff old absent turns ports (fun {_ _} => active)).mpr ready
  exact ⟨layout, keep, enclosed, fun {k p} leaves inc mem a => exposed _ _ ⟨k, leaves, inc, mem, rfl⟩⟩

/-- Each exterior port on a new turn's page fits in the turn's
attaching tunnel according to the given containment relation. -/
def ExteriorPortsFit (cols : Finset (Gap word)) (g : Gap word)
    (inside : Gap word → Gap word → Prop) : Prop :=
  ∀ {j k p}, IncidentCut cols g j → ¬ RetainedCut (insert g cols) k →
    GapIncident p k → p ∈ cols → j.val % 2 = k.val % 2 →
    p = portColumn g j ∨ inside p (portColumn g j)

/-- Enclose an assembled order by a ceiling. Gaps above the ceiling
in the drawing may be enclosed when they do not overlap it. -/
theorem SublevelWallOrder.enclose_ceiling
    {g : Gap word} {root : Segment (drawWord x height)} {cols : Finset (Gap word)}
    (wall : PartialWallOrder first word.get cols)
    (absent : g ∉ cols) (turns : EnclosingTurns cols g word.get)
    (overlapsBelow : ∀ {p}, p ∈ cols → GapOverlap x g p →
      height (gapRun word p) ≤ height (gapRun word g))
    (columns : insert g cols =
      sublevelColumns (order := order) (injective := injective) root)
    (nested : ∀ {p q}, p ∈ cols → q ∈ cols → GapOverlap x p q →
      height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval wall.coord p) (coordinateInterval wall.coord q))
    (exposed : ∀ {j p}, ¬ RetainedCut cols j → GapIncident p j → p ∈ cols →
      ∀ a, wall.Exposed (j.val % 2) (a, p))
    (fits : ExteriorPortsFit cols g (fun p q =>
      InsideTunnel (coordinateInterval wall.coord p) (coordinateInterval wall.coord q))) :
    ∃ out : SublevelWallOrder order injective first root, out.Encloses g := by
  obtain ⟨layout, compare, encloses, expose⟩ :=
    insert_outermost_with_exterior_ports wall absent turns (fun {_ _} => exposed) (fun {_ _ _} => fits)
  obtain ⟨out, coords⟩ := SublevelWallOrder.of_columns_eq columns layout (by
    intro p q pm qm overlaps less
    rcases Finset.mem_insert.mp pm with rfl | pb <;> rcases Finset.mem_insert.mp qm with rfl | qb
    · exact ((lt_irrefl _) less).elim
    · exact ((overlapsBelow qb overlaps).not_gt less).elim
    · exact encloses p pb
    · have inside := nested pb qb overlaps less
      exact ⟨(compare qb pb).mpr inside.1, (compare pb qb).mpr inside.2⟩) (fun {_ _} => expose)
  refine ⟨out, ⟨mem_sublevelColumns.mp (columns ▸ Finset.mem_insert_self g cols), ?_⟩⟩
  intro p own ne
  rw [coords]
  exact encloses p ((Finset.mem_insert.mp (columns.symm ▸ mem_sublevelColumns.mpr own)).resolve_left ne)

/-- The base order supplies a requested containment by a rising
chain of overlaps or by its distinguished enclosing tunnel. -/
def FitsInBase (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (base : Gap word) (enclosing : Gap word) (p q : Gap word) : Prop :=
  (gapSegment order injective p).Within (gapSegment order injective base) ∧
    (Rising x height p q ∨ enclosing = q)

theorem FitsInBase.inside {base enclosing p q : Gap word}
    (fit : FitsInBase order injective base enclosing p q)
    (lower : SublevelWallOrder order injective first (gapSegment order injective base))
    (anchor : lower.Encloses enclosing)
    (owned : (gapSegment order injective q).Within (gapSegment order injective base))
    (different : p ≠ q) :
    InsideTunnel (coordinateInterval lower.walls.coord p) (coordinateInterval lower.walls.coord q) := by
  rcases fit.2 with path | eq
  · exact lower.nested_of_rising path owned
  · exact (eq ▸ anchor).inside fit.1 different

/-- The sublevel at `g` consists of a lower component and two
horizontally disjoint ceilings. The wall order can place `c`
outside `g` while preserving all actual overlap nestings. -/
structure CeilingsWithCommonBase (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (g c base : Gap word) (enclosing : Gap word) : Prop where
  lowerCeiling : height (gapRun word c) < height (gapRun word g)
  disjoint : ¬ GapOverlap x c g
  lowerBase : ∀ p, (gapSegment order injective p).Within (gapSegment order injective base) →
    height (gapRun word p) < height (gapRun word c)
  columns : insert c (insert g (sublevelColumns (order := order) (injective := injective)
    (gapSegment order injective base))) =
    sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)
  basePorts : ∀ {j p}, ¬ RetainedCut (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective base)) j →
    GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective base) →
    UsesPage (sublevelColumns (order := order) (injective := injective) (gapSegment order injective base)) (j.val % 2) →
    (x (markerPoint j) = (gapSegment order injective base).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective base).spanRight) ∨ enclosing = p
  innerFits : ExteriorPortsFit (sublevelColumns (order := order) (injective := injective)
    (gapSegment order injective base)) g (FitsInBase order injective base enclosing)
  outerFits : ExteriorPortsFit (insert g (sublevelColumns (order := order) (injective := injective)
    (gapSegment order injective base))) c (FitsInBase order injective base enclosing)

/-- First enclose the base by `g`, then put `c` around both.
The two placements preserve the base comparisons and exterior ports. -/
theorem CeilingsWithCommonBase.assemble {g c base : Gap word} {enclosing : Gap word}
    (shape : CeilingsWithCommonBase order injective g c base enclosing)
    (lower : SublevelWallOrder order injective first (gapSegment order injective base))
    (anchor : lower.Encloses enclosing) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses c := by
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective base)
  let mid := insert g cols
  have low {p} (pm : p ∈ cols) := shape.lowerBase p (mem_sublevelColumns.mp pm)
  have absentG : g ∉ cols := fun gm => (shape.lowerCeiling.trans (low gm)).false
  have apartGC : g ≠ c := fun eq => (lt_irrefl _) (eq ▸ shape.lowerCeiling)
  have absentC : c ∉ mid := fun cm =>
    (Finset.mem_insert.mp cm).elim apartGC.symm (fun bm => (lt_irrefl _) (low bm))
  have oldC {j} (turn : IncidentCut mid c j) : IncidentCut cols c j := by
    have noShared : ¬ IncidentCut ({c} : Finset (Gap word)) g j := by
      intro link
      have absent : g ∉ ({c} : Finset (Gap word)) := by simpa only [Finset.mem_singleton] using apartGC
      have kind := enclosing_turns_of_lower_gaps order absent (fun {p} pm => by
        rw [Finset.mem_singleton.mp pm]
        exact shape.lowerCeiling) j link
      have isTurn : (word.get j).switchWalls = false := by
        split at kind <;> rw [kind] <;> rfl
      have ov := RayStationStack.incident_gaps_overlap_of_turn order isTurn
      apply shape.disjoint
      rcases link with ⟨one, two⟩ | ⟨one, two⟩
      · rw [← one, ← Finset.mem_singleton.mp two]
        exact ov.symm
      · rw [← one, ← Finset.mem_singleton.mp two]
        exact ov
    rcases turn with ⟨left, right⟩ | ⟨right, left⟩
    · exact Or.inl ⟨left, (Finset.mem_insert.mp right).resolve_left (fun atG =>
        noShared (Or.inr ⟨atG, Finset.mem_singleton.mpr left⟩))⟩
    · exact Or.inr ⟨right, (Finset.mem_insert.mp left).resolve_left (fun atG =>
        noShared (Or.inl ⟨atG, Finset.mem_singleton.mpr right⟩))⟩
  have firstFit {j k p} (turn : IncidentCut cols g j) (leaves : ¬ RetainedCut mid k)
      (atP : GapIncident p k) (pm : p ∈ cols) (side : j.val % 2 = k.val % 2) :
      p = portColumn g j ∨ InsideTunnel (coordinateInterval lower.walls.coord p)
        (coordinateInterval lower.walls.coord (portColumn g j)) := by
    by_cases eq : p = portColumn g j
    · exact Or.inl eq
    · have fit := (shape.innerFits turn leaves atP pm side).resolve_left eq
      exact Or.inr (fit.inside lower anchor (mem_sublevelColumns.mp (port_mem turn)) eq)
  obtain ⟨inner, compare, wrapInner, freeInner⟩ := insert_outermost_with_exterior_ports lower.walls absentG
    (enclosing_turns_of_lower_gaps order absentG (fun {_} pm => (low pm).trans shape.lowerCeiling))
    (fun {_ _} leaves inc pm => lower.exposed leaves inc (mem_sublevelColumns.mp pm))
    (fun {_ _ _} => firstFit)
  have secondFit {j k p} (turn : IncidentCut mid c j) (leaves : ¬ RetainedCut (insert c mid) k)
      (atP : GapIncident p k) (pm : p ∈ mid) (side : j.val % 2 = k.val % 2) :
      p = portColumn c j ∨ InsideTunnel (coordinateInterval inner.coord p)
        (coordinateInterval inner.coord (portColumn c j)) := by
    by_cases eq : p = portColumn c j
    · exact Or.inl eq
    · have fit := (shape.outerFits turn leaves atP pm side).resolve_left eq
      have oldP := mem_sublevelColumns.mpr fit.1
      have oldPort := port_mem (oldC turn)
      have nest := fit.inside lower anchor (mem_sublevelColumns.mp oldPort) eq
      exact Or.inr ⟨(compare oldPort oldP).mpr nest.1, (compare oldP oldPort).mpr nest.2⟩
  have cTurns : EnclosingTurns mid c word.get :=
    fun j turn => enclosing_turns_of_lower_gaps order (fun h => absentC (Finset.mem_insert_of_mem h))
      (fun {_} => low) j (oldC turn)
  have nestInner {p q} (pm : p ∈ mid) (qm : q ∈ mid) (ov : GapOverlap x p q)
      (below : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval inner.coord p) (coordinateInterval inner.coord q) := by
    rcases Finset.mem_insert.mp pm with rfl | pb <;> rcases Finset.mem_insert.mp qm with rfl | qb
    · exact ((lt_irrefl _) below).elim
    · exact (((low qb).trans shape.lowerCeiling).not_gt below).elim
    · exact wrapInner p pb
    · have inside := lower.nested (mem_sublevelColumns.mp pb) (mem_sublevelColumns.mp qb) ov below
      exact ⟨(compare qb pb).mpr inside.1, (compare pb qb).mpr inside.2⟩
  refine SublevelWallOrder.enclose_ceiling inner absentC cTurns ?_ shape.columns
    (fun {_ _} => nestInner) (fun {_ _} => freeInner) (fun {_ _ _} => secondFit)
  intro p pm ov
  rcases Finset.mem_insert.mp pm with rfl | pb
  · exact (shape.disjoint ov).elim
  · exact (low pb).le

/-- Add the highest gap to an assembled lower wall order. Every exterior
port must avoid crossing the new turn links on its page. -/
private theorem SublevelWallOrder.enclose_lower
    {g : Gap word} {cols : Finset (Gap word)}
    (wall : PartialWallOrder first word.get cols)
    (lower : ∀ {p}, p ∈ cols → height (gapRun word p) < height (gapRun word g))
    (columns : insert g cols =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (nested : ∀ {p q}, p ∈ cols → q ∈ cols → GapOverlap x p q →
      height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval wall.coord p) (coordinateInterval wall.coord q))
    (exposed : ∀ {j p}, ¬ RetainedCut cols j → GapIncident p j → p ∈ cols →
      ∀ a, wall.Exposed (j.val % 2) (a, p))
    (fits : ExteriorPortsFit cols g (fun p q =>
      InsideTunnel (coordinateInterval wall.coord p) (coordinateInterval wall.coord q))) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  have absent : g ∉ cols := fun gm => (lt_irrefl _) (lower gm)
  exact SublevelWallOrder.enclose_ceiling wall absent
    (enclosing_turns_of_lower_gaps order absent (fun {_} => lower))
    (fun pm _ => (lower pm).le) columns (fun {_ _} => nested) (fun {_ _} => exposed) fits

/-- With one lower component, every exterior port already exposed by
the child stays exposed if it fits in the tunnel of each new turn
on its page. Port abscissas inside the child's span are allowed. -/
theorem SublevelWallOrder.enclose_single_child
    {g base enclosing : Gap word}
    (lower : SublevelWallOrder order injective first (gapSegment order injective base))
    (anchor : lower.Encloses enclosing)
    (below : (gapSegment order injective base).height < (gapSegment order injective g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective base)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g))
    (portsFit : ExteriorPortsFit (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective base)) g (FitsInBase order injective base enclosing)) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  let cols := sublevelColumns (order := order) (injective := injective) (gapSegment order injective base)
  have low {p : Gap word} (pm : p ∈ cols) : height (gapRun word p) < height (gapRun word g) := by
    have less := (mem_sublevelColumns.mp pm).height_le.trans_lt below
    simpa only [Segment.height, gapSegment_height] using less
  apply SublevelWallOrder.enclose_lower lower.walls (fun {_} => low) columns
    (fun {_ _} pm qm => lower.nested (mem_sublevelColumns.mp pm) (mem_sublevelColumns.mp qm))
    (fun {_ _} leaves inc pm => lower.exposed leaves inc (mem_sublevelColumns.mp pm))
  intro j k p cut leaves inc pm side
  by_cases atPort : p = portColumn g j
  · exact Or.inl atPort
  · have fit := (portsFit cut leaves inc pm side).resolve_left atPort
    exact Or.inr (fit.inside lower anchor (mem_sublevelColumns.mp (port_mem cut)) atPort)

theorem sublevelColumns_eq_insert_strictLowerColumns {g : Gap word}
    (checked : check (drawWord x height) = true) :
    insert g (strictLowerColumns order injective g) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective g) := by
  ext p
  rw [Finset.mem_insert, mem_strictLowerColumns, mem_sublevelColumns]
  refine ⟨?_, fun within => ?_⟩
  · rintro (rfl | ⟨_, h⟩)
    · exact Within.refl _
    · exact h
  · rcases lt_or_eq_of_le within.height_le with low | eq
    · exact Or.inr ⟨low, within⟩
    · exact Or.inl (gapSegment_injective order injective (within.eq_of_height_eq checked eq))

/-- Assemble distinct strips under an uncovered ceiling. An exterior
port needs a strip-end exposure only when its page joins children of the strip. -/
theorem SublevelWallOrder.enclose_uncovered_strips
    {g : Gap word} {n : Nat}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (strips : SeparatedCeilingStrips order injective g n)
    (parity : ∀ A : CeilingContact (gapSegment order injective g), A.val.val.ofBelowHeight.SpanSidesOpposite)
    (children : ∀ A : CeilingContact (gapSegment order injective g),
      SublevelWallOrder order injective first A.val.val.ofBelowHeight)
    (portSide : ∀ i {j p t}, ¬ RetainedCut (strictLowerColumns order injective g) j →
      GapIncident p j → (strips.chain i).Owns t p →
      (∃ k : Fin (strips.contacts i), ((strips.chain i).ray k).val.val % 2 = j.val % 2) →
      ((strips.chain i).NeedsStart ∧ t = 0 ∧ j.val % 2 = ((strips.chain i).phase + 1) % 2) ∨
      ((strips.chain i).NeedsFinish ∧ t = Fin.last (strips.contacts i) ∧
        j.val % 2 = ((strips.chain i).phase + strips.contacts i) % 2))
    (fits : ExteriorPortsFit (strictLowerColumns order injective g) g (fun p q =>
      (GapOverlap x p q ∧ height (gapRun word p) < height (gapRun word q)) ∨
      ∃ A, (gapSegment order injective p).Within A.val.val.ofBelowHeight ∧
        (gapSegment order injective q).Within A.val.val.ofBelowHeight ∧
        InsideTunnel (coordinateInterval (children A).walls.coord p)
          (coordinateInterval (children A).walls.coord q))) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  obtain ⟨wall, nested, exposed, compare⟩ :=
    exists_lower_order_of_uncovered_strips stations checked uncovered strips parity children portSide
  apply SublevelWallOrder.enclose_lower wall (columns := sublevelColumns_eq_insert_strictLowerColumns checked)
  · intro p pm
    simpa only [Segment.height, gapSegment_height] using (mem_strictLowerColumns.mp pm).1
  · exact nested
  · exact exposed
  · intro j k p turn leaves inc pm side
    rcases fits turn leaves inc pm side with same | ⟨ov, low⟩ | ⟨A, ownsP, ownsQ, inside⟩
    · exact Or.inl same
    · exact Or.inr (nested pm (port_mem turn) ov low)
    · have inP := mem_sublevelColumns.mpr ownsP
      have inQ := mem_sublevelColumns.mpr ownsQ
      exact Or.inr ⟨(compare A inQ inP).mpr inside.1, (compare A inP inQ).mpr inside.2⟩

/-- Assemble a touching chain with a specified order of its children.
A port can be anywhere in the chain if its walls clear the joining
links and fit any new turn on their page. -/
theorem SublevelWallOrder.enclose_touching_children
    {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    {needStart needFinish : Prop}
    (ranks : RayChain.EndOrder m (chain.advance first) needStart needFinish)
    (children : ∀ i, SublevelWallOrder order injective first ((chain.component i).val.val.ofBelowHeight))
    (clear : ∀ i {j p}, ¬ RetainedCut chain.lowerColumns j → GapIncident p j →
      chain.Owns i p → ∀ a,
      (chain.partition first stations checked opposite).sections.PortClearance
        (fun t => (children t).walls.coord) ranks.rank i (a, p) (j.val % 2))
    (fits : ExteriorPortsFit chain.lowerColumns g (fun p q =>
      (GapOverlap x p q ∧ height (gapRun word p) < height (gapRun word q)) ∨
      ∃ i, chain.Owns i p ∧ chain.Owns i q ∧
        InsideTunnel (coordinateInterval (children i).walls.coord p)
          (coordinateInterval (children i).walls.coord q))) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  let part := chain.partition first stations checked opposite
  have member {i p} : p ∈ part.part i ↔ chain.Owns i p :=
    chain.mem_partition_part stations checked opposite
  have localOrders (i) : ∃ localOrder : part.ChildOrder height i,
      localOrder.order.coord = (children i).walls.coord :=
    (children i).toChildOrder part i (fun _ => member)
  choose child coord using localOrders
  obtain ⟨wall, nested, compare, _, _, _, exposure⟩ :=
    part.assemble_with_rank_comparisons order injective child ranks
  have columns : chain.lowerColumns = strictLowerColumns order injective g :=
    Finset.ext fun p => (chain.mem_lowerColumns_iff_within checked (p := p)).trans mem_strictLowerColumns.symm
  apply SublevelWallOrder.enclose_lower wall (columns := columns.symm ▸ sublevelColumns_eq_insert_strictLowerColumns checked)
  · intro p pm
    simpa only [Segment.height, gapSegment_height] using (chain.mem_lowerColumns_iff_within checked |>.mp pm).1
  · exact nested
  · intro j p leaves inc pm a
    obtain ⟨i, own⟩ := chain.mem_lowerColumns.mp pm
    have partMem := member.mpr own
    apply exposure i (p := (a, p)) partMem (j.val % 2)
    · exact (child i).exposed j
        (fun kept => leaves ⟨(part.mem_part.mp kept.1).1, (part.mem_part.mp kept.2).1⟩)
        partMem inc a
    · simpa only [coord] using clear i leaves inc own a
  · intro j k p turn leaves inc pm side
    rcases fits turn leaves inc pm side with same | ⟨ov, low⟩ | ⟨i, ownsP, ownsQ, inside⟩
    · exact Or.inl same
    · exact Or.inr (nested pm (port_mem turn) ov low)
    · have inP := member.mpr ownsP
      have inQ := member.mpr ownsQ
      rw [← coord i] at inside
      exact Or.inr ⟨(compare i inQ inP).mpr inside.1, (compare i inP inQ).mpr inside.2⟩

end MapFolding.ComponentAssembly
