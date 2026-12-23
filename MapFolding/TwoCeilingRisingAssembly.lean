import MapFolding.TwoCeilingOuterExposure
import MapFolding.TwoCeilingInteriorExposure
import MapFolding.RisingOverlap
import MapFolding.TwoCeilingRayExterior

/-! Assembly at a two-ceiling cut with a rising interior excursion. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram DiagramSeparator TunnelInsertion StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- The junctions on the exterior of the two ports are all turns. -/
def ExteriorTurnsOnly (g q : Gap w) : Prop :=
  ∀ j : Fin w.length, j.val < min g.val q.val ∨ max g.val q.val ≤ j.val →
    (w.get j).switchWalls = false

/-- Rising paths or a turn sweep can enclose the terminal exterior
within the lower ceiling. -/
def HasExteriorUnderLowerCeiling (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat)
    (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)) : Prop :=
  (∀ p : Gap w, DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!e.entering.forward) p →
    p ≠ g → p ≠ q → Rising x h p q) ∨
    (check (drawWord x h) = true ∧ (ExteriorTurnsOnly g q ∨ ExteriorSingleSeparatingRay x g q))

/-- An exterior order preserves the diagram's nesting and places every
private gap within the lower ceiling. -/
def HasEnclosedExteriorWallOrder (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat)
    (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)) : Prop :=
  let exterior := DiagramCut.pieceColumns (x := fun p => 2 * x p)
    (cut := 2 * cut.left + 1) (!e.entering.forward)
  ∀ first : Bool, ∃ out : PartialWallOrder first w.get exterior,
    (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
    (∀ p s, p ∈ exterior → s ∈ exterior → h (gapRun w p) < h (gapRun w s) →
      GapOverlap x p s → InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord s)) ∧
    ∀ p ∈ exterior, p ≠ g → p ≠ q →
      InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q)

/-- The uncapped order uses paths to the lower ceiling for exposure.
With one cap, the order only needs paths to the upper ceiling. -/
def HasInteriorAssembly (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat)
    (e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)) : Prop :=
  ∃ caps : ReturnCaps,
    InteriorCapsFit e caps ∧
    (caps ≠ .both → ∀ p : Gap w,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) e.entering.forward p →
      p ≠ g → p ≠ q → Rising x h p (if caps = .none then q else g))

/-- The rising excursion provides compatible orders on both sides of
the cut. Every exterior private gap reaches the upper ceiling by rising overlaps. -/
def HasRisingCoveringShortcut (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  ∃ e : TwoRayExcursion (drawWord y h) line, ∃ short : List Junction,
    HasExteriorWallOrder e x h g q short ∧
    e.entering.height < e.leaving.height ∧
    cut.HasInteriorAssembly h e ∧
    ∀ p : Gap w, DiagramCut.HasGap y line (!e.entering.forward) p → p ≠ g → p ≠ q → Rising x h p g

private theorem coord_transport {first : Bool} {left right : Finset (Gap w)}
    (eq : left = right) (wall : PartialWallOrder first w.get left) (p : Wall w.length) :
    (eq ▸ wall : PartialWallOrder first w.get right).coord p = wall.coord p := by
  cases eq
  rfl

private theorem exposed_transport {first : Bool} {left right : Finset (Gap w)}
    (eq : left = right) (wall : PartialWallOrder first w.get left)
    (p : Wall w.length) (page : Nat) (clear : wall.Exposed page p) :
    (eq ▸ wall : PartialWallOrder first w.get right).Exposed page p := by
  cases eq
  exact clear

/-- Rising overlaps remain in the cut piece and force nested tunnels. -/
theorem nested_of_rising_in_piece (cut : TwoCeilingCut x g q) {side : Bool}
    {root : Gap w} (highest : h (gapRun w root) ≤ h (gapRun w g)) {interval : Gap w → Nat × Nat}
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (nested : ∀ p r : Gap w,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) side p →
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) side r →
      h (gapRun w p) < h (gapRun w r) → GapOverlap x p r →
      InsideTunnel (interval p) (interval r))
    {a : Gap w} (path : Rising x h a root)
    (am : DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) side a) :
    InsideTunnel (interval a) (interval root) := by
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let exterior := DiagramCut.HasGap y line side
  have next {p r : Gap w} (pm : exterior p) (height : h (gapRun w p) < h (gapRun w g))
      (edge : RisingOverlap x h p r) : exterior r := by
    by_cases atCap : p = q
    · have atRoof : r = g := by
        by_contra privateRoof
        have privateCap : r ≠ q := fun same => edge.2.ne (congrArg (h ∘ gapRun w) (atCap.trans same.symm))
        exact ((atCap ▸ edge.2).trans (below r privateRoof privateCap)).false
      subst r
      have roof := (cut.doubled_straddles_iff g).mpr (Or.inl rfl)
      cases side
      · exact roof.1
      · exact roof.2
    have privateGap : ¬ DiagramCut.Straddles y line p := by
      intro cross
      rcases (cut.doubled_straddles_iff p).mp cross with rfl | rfl
      · exact (lt_irrefl _) height
      · exact atCap rfl
    cases side
    · have ends : y (gapRight w p) ≤ line := Nat.le_of_not_gt (fun cross => privateGap ⟨pm, cross⟩)
      exact (Nat.mul_lt_mul_of_pos_left edge.1.2 (by decide)).trans_le ends
    · have start : line ≤ y (gapLeft w p) := Nat.le_of_not_gt (fun cross => privateGap ⟨cross, pm⟩)
      exact start.trans_lt (Nat.mul_lt_mul_of_pos_left edge.1.1 (by decide))
  have stays {p r : Gap w} (walk : Rising x h p r) (pm : exterior p)
      (height : h (gapRun w r) ≤ h (gapRun w g)) : exterior r := by
    induction walk with
    | single edge => exact next pm (edge.2.trans_le height) edge
    | tail _ edge ih =>
      have lower := edge.2.trans_le height
      exact next (ih lower.le) lower edge
  have join {p r : Gap w} (walk : Rising x h p r) (pm : exterior p)
      (height : h (gapRun w r) ≤ h (gapRun w g)) : InsideTunnel (interval p) (interval r) := by
    induction walk with
    | single edge => exact nested _ _ pm (next pm (edge.2.trans_le height) edge) edge.2 edge.1
    | tail walk edge ih =>
      have lower := edge.2.trans_le height
      have mid := stays walk pm lower.le
      have inner := ih lower.le
      have outer := nested _ _ mid (next mid lower edge) edge.2 edge.1
      exact ⟨outer.1.trans inner.1, inner.2.trans outer.2⟩
  exact join path am highest

set_option maxHeartbeats 550000 in
private theorem exists_layout_of_rising_cut_orders (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (fits : HasExteriorWallOrder e x h g q short) (rise : e.entering.height < e.leaving.height)
    {caps : ReturnCaps} (enough : InteriorCapsFit e caps)
    (joins : let inside (p : Gap w) := DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) e.entering.forward p
      let outside (p : Gap w) := DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!e.entering.forward) p
      ((caps ≠ .both → ∀ p : Gap w, inside p → p ≠ g → p ≠ q → Rising x h p (if caps = .none then q else g)) ∧
        (∀ p : Gap w, outside p → p ≠ g → p ≠ q → Rising x h p g)) ∨
        (caps = .initial ∧ (g.val = 0 ∨ g.val = w.length) ∧
          (cut.HasExteriorUnderLowerCeiling h e ∨ cut.HasEnclosedExteriorWallOrder h e)))
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨words, _, _, _, long, _, ports, opposite, leftHeight, rightHeight, heading, exterior, interior, _, outOrders, inOrders⟩ := fits
  obtain ⟨inside, inBound, inNested, exposed⟩ := inOrders rise caps enough first
  have before : words.leftPort < words.rightPort := by
    change words.before.length < words.before.length + words.excursion.length
    have odd := words.oddLength
    omega
  have pair : (q = words.leftPort ∧ g = words.rightPort) ∨
      (q = words.rightPort ∧ g = words.leftPort) := by
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · exact Or.inr ⟨right.symm, left.symm⟩
    · exact Or.inl ⟨left.symm, right.symm⟩
  have diff : words.leftPort.val % 2 ≠ words.rightPort.val % 2 := by
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · simpa only [left, right] using opposite
    · simpa only [left, right] using opposite.symm
  obtain ⟨oriented, sameLine⟩ : ∃ oriented : TwoCeilingCut x words.leftPort words.rightPort,
      oriented.left = cut.left := by
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · rw [left, right]
      exact ⟨cut, rfl⟩
    · rw [left, right]
      exact ⟨cut.swap, rfl⟩
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * oriented.left + 1
  have lineEq : line = 2 * cut.left + 1 := by unfold line; rw [sameLine]
  let inward := e.entering.forward
  let piece (s : Bool) := DiagramCut.pieceColumns (x := y) (cut := line) s
  have outCols : words.exteriorColumns = piece (!inward) := by
    change words.exteriorColumns = DiagramCut.pieceColumns (x := y) (cut := line) (!inward)
    rw [lineEq]
    exact exterior
  have inCols : words.interiorInterval.columns = piece inward := by
    change words.interiorInterval.columns = DiagramCut.pieceColumns (x := y) (cut := line) inward
    rw [lineEq]
    exact interior
  have outMem {p : Gap w} (mem : DiagramCut.HasGap y line (!inward) p) : words.IsExteriorColumn p :=
    words.mem_exteriorColumns.mp (outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr mem)
  obtain ⟨out, outBound, outNested, join⟩ :
      ∃ out : PartialWallOrder first w.get words.exteriorColumns,
        (∀ p : Wall w.length, out.coord p < 2 * (w.length + 1)) ∧
        (∀ p r : Gap w, words.IsExteriorColumn p → words.IsExteriorColumn r →
          h (gapRun w p) < h (gapRun w r) → GapOverlap x p r →
          InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord r)) ∧
        ((words.ClearsPortLinks out ∧
          (caps ≠ .both → ∀ p : Gap w, DiagramCut.HasGap y (2 * cut.left + 1) inward p →
            p ≠ g → p ≠ q → Rising x h p (if caps = .none then q else g)) ∧
          (∀ p : Gap w, DiagramCut.HasGap y (2 * cut.left + 1) (!inward) p → p ≠ g → p ≠ q → Rising x h p g)) ∨
          (caps = .initial ∧ (g.val = 0 ∨ g.val = w.length) ∧
            ∀ p ∈ words.exteriorColumns, p ≠ g → p ≠ q →
              InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord q))) := by
    rcases joins with ⟨interiorPaths, covers⟩ | ⟨initial, terminal, cover⟩
    · obtain ⟨out, clear, bounded, nested⟩ := outOrders first
      exact ⟨out, bounded, nested, Or.inl ⟨clear, interiorPaths, covers⟩⟩
    · rcases cover with (paths | ⟨checked, shape⟩) | constructed
      · obtain ⟨out, _, bounded, nested⟩ := outOrders first
        refine ⟨out, bounded, nested, Or.inr ⟨initial, terminal, ?_⟩⟩
        intro p pm pg pq
        have oldMember := DiagramCut.mem_pieceColumns.mp (outCols ▸ pm)
        rw [lineEq] at oldMember
        exact nested_of_rising_in_piece cut low.le below
          (fun p r pm rm lt ov => nested p r (outMem (lineEq.symm ▸ pm)) (outMem (lineEq.symm ▸ rm)) lt ov)
          (paths p oldMember pg pq) oldMember
      · have separated : words.leftPort.val + 1 < words.rightPort.val := by
          change words.before.length + 1 < words.before.length + words.excursion.length
          omega
        have localOrder := shape.elim
          (fun turns => oriented.enclosed_exterior_order_of_turns order inj checked separated pair terminal low below
            (by
              have leftPort : words.leftPort.val = min g.val q.val ∧ words.rightPort.val = max g.val q.val := by
                rcases ports with ⟨left, right⟩ | ⟨left, right⟩
                · have ordered : g.val ≤ q.val := by rw [← left, ← right]; exact before.le
                  simp [left, right, min_eq_left ordered, max_eq_right ordered]
                · have ordered : q.val ≤ g.val := by rw [← left, ← right]; exact before.le
                  simp [left, right, min_eq_right ordered, max_eq_left ordered]
              intro j kept
              apply turns
              rw [← leftPort.1, ← leftPort.2]
              rw [heading] at kept
              exact words.retainedCut_outside long (outCols.symm ▸ kept)) first)
          (fun ray => oriented.enclosed_exterior_order_of_one_ray order inj checked separated pair terminal low below ray first)
        obtain ⟨walls, bounded, nested, enclosed⟩ := localOrder
        have sideEq : piece (!goingRight w words.leftPort.val) = piece (!inward) :=
          congrArg piece (congrArg Bool.not heading)
        let native : PartialWallOrder first w.get (piece (!inward)) := sideEq ▸ walls
        let out : PartialWallOrder first w.get words.exteriorColumns := outCols.symm ▸ native
        have reads (p : Wall w.length) : out.coord p = walls.coord p :=
          (coord_transport outCols.symm native p).trans (coord_transport sideEq walls p)
        have membership {p : Gap w} (mem : p ∈ words.exteriorColumns) :
            p ∈ piece (!goingRight w words.leftPort.val) := by
          rw [heading]
          exact outCols ▸ mem
        refine ⟨out, fun p => by rw [reads]; exact bounded p, ?_, Or.inr ⟨initial, terminal, ?_⟩⟩
        · intro p r pm rm lt ov
          simpa only [coordinateInterval, reads] using
            nested p r (membership (words.mem_exteriorColumns.mpr pm)) (membership (words.mem_exteriorColumns.mpr rm)) lt ov
        · intro p pm pg pq
          simpa only [coordinateInterval, reads] using enclosed p (membership pm) pg pq
      · obtain ⟨walls, bounded, nested, enclosed⟩ := constructed first
        let out : PartialWallOrder first w.get words.exteriorColumns := exterior.symm ▸ walls
        have reads (p : Wall w.length) : out.coord p = walls.coord p := coord_transport exterior.symm walls p
        refine ⟨out, fun p => (reads p).symm ▸ bounded p, ?_, Or.inr ⟨initial, terminal, ?_⟩⟩
        · intro p s pm sm lt ov
          simpa only [coordinateInterval, reads] using nested p s
            (exterior ▸ words.mem_exteriorColumns.mpr pm) (exterior ▸ words.mem_exteriorColumns.mpr sm) lt ov
        · intro p pm pg pq
          simpa only [coordinateInterval, reads] using enclosed p (exterior ▸ pm) pg pq
  let halves (s : Bool) : PartialWallOrder first w.get (piece s) :=
    if eq : s = inward then
      (inCols.trans (congrArg piece eq.symm)) ▸ inside
    else
      (outCols.trans (congrArg piece (Bool.eq_not_iff.mpr eq).symm)) ▸ out
  have atOutside : halves (!inward) = (outCols ▸ out : PartialWallOrder first w.get (piece (!inward))) := by
    simp [halves]
  have atInside : halves inward = (inCols ▸ inside : PartialWallOrder first w.get (piece inward)) := by
    simp [halves]
  have inMem {p : Gap w} (mem : DiagramCut.HasGap y line inward p) : p ∈ words.interiorInterval.columns :=
    inCols.symm ▸ DiagramCut.mem_pieceColumns.mpr mem
  have outCoord (p : Wall w.length) : (halves (!inward)).coord p = out.coord p := by
    rw [atOutside]
    exact coord_transport outCols out p
  have inCoord (p : Wall w.length) : (halves inward).coord p = inside.coord p := by
    rw [atInside]
    exact coord_transport inCols inside p
  have bounded (side : Bool) (p : Wall w.length) (member : DiagramCut.HasGap y line side p.2) :
      (halves side).coord p < 2 * (w.length + 1) := by
    by_cases eq : side = inward
    · subst side
      rw [inCoord]
      exact inBound p (inMem member)
    · rw [Bool.eq_not_iff.mpr eq] at member ⊢
      rw [outCoord]
      exact outBound p
  have nested (side : Bool) {p r : Gap w}
      (pm : DiagramCut.HasGap y line side p) (rm : DiagramCut.HasGap y line side r)
      (lt : h (gapRun w p) < h (gapRun w r)) (ov : GapOverlap x p r) :
      InsideTunnel (coordinateInterval (halves side).coord p) (coordinateInterval (halves side).coord r) := by
    by_cases eq : side = inward
    · subst side
      simpa only [coordinateInterval, inCoord] using inNested p r (inMem pm) (inMem rm) lt ov
    · rw [Bool.eq_not_iff.mpr eq] at pm rm ⊢
      simpa only [coordinateInterval, outCoord] using outNested p r (outMem pm) (outMem rm) lt ov
  rcases join with ⟨clear, interiorPaths, covers⟩ | ⟨initial, terminal, enclosed⟩
  · apply oriented.exists_layout_of_exposed_cut_orders order inj before diff pair low halves bounded nested
    · apply Or.inr
      have insideRoof (p : Gap w) (member : p ∈ words.exteriorColumns)
          (pl : p ≠ words.leftPort) (pr : p ≠ words.rightPort) :
          InsideTunnel (coordinateInterval out.coord p) (coordinateInterval out.coord g) := by
        have pg : p ≠ g := fun eq => pair.elim (fun links => pr (eq.trans links.2))
          (fun links => pl (eq.trans links.2))
        have pq : p ≠ q := fun eq => pair.elim (fun links => pl (eq.trans links.1))
          (fun links => pr (eq.trans links.1))
        have oldMember := DiagramCut.mem_pieceColumns.mp (outCols ▸ member)
        rw [lineEq] at oldMember
        exact nested_of_rising_in_piece cut le_rfl below
          (fun p r pm rm lt ov => outNested p r (outMem (lineEq.symm ▸ pm)) (outMem (lineEq.symm ▸ rm)) lt ov)
          (covers p oldMember pg pq) oldMember
      have exteriorPorts := words.exposes_ports_of_inside_outer long out clear
        (pair.elim (fun eq => Or.inr eq.2) (fun eq => Or.inl eq.2)) insideRoof
      rw [heading, atOutside]
      intro p common
      exact exposed_transport outCols out p _ (exteriorPorts p common)
    · rw [heading, atInside]
      intro p common
      have retained (r : Gap w) (which : r = g ∨ r = q) : r ∈ words.interiorInterval.columns := by
        apply inMem
        have straddles := (cut.doubled_straddles_iff r).mpr which
        rw [lineEq]
        cases inward
        · exact straddles.1
        · exact straddles.2
      have enclosure {root : Gap w} (highest : h (gapRun w root) ≤ h (gapRun w g))
          (paths : ∀ p : Gap w, DiagramCut.HasGap y (2 * cut.left + 1) inward p →
            p ≠ g → p ≠ q → Rising x h p root)
          (r : Gap w) (member : r ∈ words.interiorInterval.columns)
          (rl : r ≠ words.leftPort) (rr : r ≠ words.rightPort) :
          InsideTunnel (coordinateInterval inside.coord r) (coordinateInterval inside.coord root) := by
        have rg : r ≠ g := fun eq => pair.elim (fun links => rr (eq.trans links.2))
          (fun links => rl (eq.trans links.2))
        have rq : r ≠ q := fun eq => pair.elim (fun links => rl (eq.trans links.1))
          (fun links => rr (eq.trans links.1))
        have oldMember := DiagramCut.mem_pieceColumns.mp (inCols ▸ member)
        rw [lineEq] at oldMember
        exact nested_of_rising_in_piece cut highest below
          (fun p r pm rm lt ov => inNested p r (inMem (lineEq.symm ▸ pm)) (inMem (lineEq.symm ▸ rm)) lt ov)
          (paths r oldMember rg rq) oldMember
      have exposure : inside.Exposed ((words.leftPort.val + 1) % 2) p := by
        cases mode : caps
        · have nestCaps := inNested q g (retained q (Or.inr rfl)) (retained g (Or.inl rfl)) low cut.overlap.symm
          have paths := interiorPaths (by rw [mode]; decide)
          have insideLower := enclosure low.le (by simpa only [mode, ite_true] using paths)
          exact words.exposes_interior_ports_of_inside_lower inside pair nestCaps insideLower p common
        · have atRight : words.rightPort = g := by
            rcases ports with ⟨atLeft, atRight⟩ | ⟨_, atRight⟩
            · rw [atLeft] at leftHeight
              rw [atRight] at rightHeight
              exact ((leftHeight.trans_lt rise).trans_eq rightHeight.symm |>.trans low).false.elim
            · exact atRight
          have paths := interiorPaths (by rw [mode]; decide)
          have insideUpper := enclosure le_rfl (by simpa only [mode, ite_eq_right (by decide : ReturnCaps.initial ≠ .none)] using paths)
          obtain ⟨tag, r⟩ := p
          rcases common with rfl | rfl
          · exact (exposed tag).1 (by rw [mode]; decide)
          · exact words.exposes_interior_port_of_enclosure inside (atRight.symm ▸ insideUpper) tag
        · obtain ⟨tag, r⟩ := p
          rcases common with rfl | rfl
          · exact (exposed tag).1 (by rw [mode]; decide)
          · exact (exposed tag).2 mode
      exact exposed_transport inCols inside p _ exposure
  · apply oriented.exists_layout_of_enclosed_exterior order inj before diff pair terminal low halves bounded nested
    · rw [heading]
      intro p pm pl pr
      have pg : p ≠ g := fun eq => pair.elim (fun links => pr (eq.trans links.2))
        (fun links => pl (eq.trans links.2))
      have pq : p ≠ q := fun eq => pair.elim (fun links => pl (eq.trans links.1))
        (fun links => pr (eq.trans links.1))
      have member : p ∈ words.exteriorColumns := outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr pm
      change InsideTunnel (coordinateInterval (halves (!inward)).coord p)
        (coordinateInterval (halves (!inward)).coord q)
      simpa only [coordinateInterval, outCoord] using enclosed p member pg pq
    · rw [heading, atInside]
      intro tag
      have left : words.leftPort = q := by
        rcases ports with ⟨atLeft, atRight⟩ | ⟨atLeft, _⟩
        · rw [atLeft] at leftHeight
          rw [atRight] at rightHeight
          exact ((leftHeight.trans_lt rise).trans_eq rightHeight.symm |>.trans low).false.elim
        · exact atLeft
      exact exposed_transport inCols inside (tag, q) _
        (left ▸ (exposed tag).1 (by rw [initial]; decide))

/-- Join the two clipped orders when the exterior private gaps reach
the upper ceiling and the interior order exposes the common ports. -/
theorem exists_layout_of_rising_covering_shortcut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (fits : cut.HasRisingCoveringShortcut h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, exterior, rise, ⟨caps, enough, interiorPaths⟩, covers⟩ := fits
  exact cut.exists_layout_of_rising_cut_orders order inj low below exterior rise enough
    (Or.inl ⟨interiorPaths, covers⟩) first

/-- One cap suffices for a rising excursion when the highest
gap is terminal and the exterior lies inside the lower gap. -/
theorem exists_layout_of_rising_enclosed_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (exterior : HasExteriorWallOrder e x h g q short)
    (rise : e.entering.height < e.leaving.height)
    (enough : InteriorCapsFit e .initial)
    (terminal : g.val = 0 ∨ g.val = w.length)
    (covers : cut.HasExteriorUnderLowerCeiling h e) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  cut.exists_layout_of_rising_cut_orders order inj low below exterior rise enough
    (Or.inr ⟨rfl, terminal, Or.inl covers⟩) first

/-- Assemble the one-cap rising excursion from an exterior wall order
already enclosed by the lower ceiling. -/
theorem exists_layout_of_rising_exterior_order (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (exterior : HasExteriorWallOrder e x h g q short)
    (rise : e.entering.height < e.leaving.height)
    (enough : InteriorCapsFit e .initial)
    (terminal : g.val = 0 ∨ g.val = w.length)
    (covers : cut.HasEnclosedExteriorWallOrder h e) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  cut.exists_layout_of_rising_cut_orders order inj low below exterior rise enough
    (Or.inr ⟨rfl, terminal, Or.inr covers⟩) first

end MapFolding.ComponentAssembly.TwoCeilingCut
