import MapFolding.TwoCeilingShortcuts
import MapFolding.RisingOverlap

/-! Assembly at a two-ceiling cut with a rising, rightward interior excursion. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram DiagramSeparator TunnelInsertion StackAssembly

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- The rightward excursion provides compatible orders on both sides of
the cut. Every exterior private gap reaches the lower ceiling by rising overlaps. -/
def HasRisingCoveringShortcut (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  ∃ e : TwoRayExcursion (drawWord y h) line, ∃ short : List Junction,
    HasExteriorWallOrder e x h g q short ∧
    e.entering.forward = true ∧ e.entering.height < e.leaving.height ∧
    (let exterior := e.pre ++ e.post
     2 < exterior.length + 4 * (exterior.map (fun r => r.marks.length)).sum) ∧
    ∀ p : Gap w, DiagramCut.HasGap y line false p → p ≠ g → p ≠ q → Rising x h p q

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

private theorem exterior_nested_of_rising (cut : TwoCeilingCut x g q)
    (low : h (gapRun w q) < h (gapRun w g)) {interval : Gap w → Nat × Nat}
    (nested : ∀ p r : Gap w,
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) false p →
      DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) false r →
      h (gapRun w p) < h (gapRun w r) → GapOverlap x p r →
      InsideTunnel (interval p) (interval r))
    {a : Gap w} (path : Rising x h a q)
    (am : DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) false a) :
    InsideTunnel (interval a) (interval q) := by
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  let exterior := DiagramCut.HasGap y line false
  have next {p r : Gap w} (pm : exterior p) (height : h (gapRun w p) < h (gapRun w q))
      (edge : RisingOverlap x h p r) : exterior r := by
    have ends : y (gapRight w p) ≤ line := by
      apply Nat.le_of_not_gt
      intro cross
      rcases (cut.doubled_straddles_iff p).mp ⟨pm, cross⟩ with rfl | rfl
      · exact (low.trans height).false
      · exact (lt_irrefl _) height
    change y (gapLeft w r) < line
    exact (Nat.mul_lt_mul_of_pos_left edge.1.2 (by decide)).trans_le ends
  have stays {p r : Gap w} (walk : Rising x h p r) (pm : exterior p)
      (height : h (gapRun w r) ≤ h (gapRun w q)) : exterior r := by
    induction walk with
    | single edge => exact next pm (edge.2.trans_le height) edge
    | tail _ edge ih =>
      have lower := edge.2.trans_le height
      exact next (ih lower.le) lower edge
  have join {p r : Gap w} (walk : Rising x h p r) (pm : exterior p)
      (height : h (gapRun w r) ≤ h (gapRun w q)) : InsideTunnel (interval p) (interval r) := by
    induction walk with
    | single edge => exact nested _ _ pm (next pm (edge.2.trans_le height) edge) edge.2 edge.1
    | tail walk edge ih =>
      have lower := edge.2.trans_le height
      have mid := stays walk pm lower.le
      have inner := ih lower.le
      have outer := nested _ _ mid (next mid lower edge) edge.2 edge.1
      exact ⟨outer.1.trans inner.1, inner.2.trans outer.2⟩
  exact join path am le_rfl

/-- Join the two clipped orders when the lower exterior ceiling encloses
the rising paths of all exterior private gaps and the interior order exposes the common ports. -/
theorem exists_layout_of_rising_covering_shortcut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h)
    (low : h (gapRun w q) < h (gapRun w g))
    (fits : cut.HasRisingCoveringShortcut h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, ⟨words, _, _, _, ports, opposite, heading, exterior, interior, outOrders, inOrders⟩,
    right, rise, enough, covers⟩ := fits
  obtain ⟨out, _, outBound, outNested⟩ := outOrders first
  obtain ⟨inside, inBound, inNested, exposed⟩ := inOrders right rise enough first
  have direction := heading.trans right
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
  have outCols : words.exteriorColumns = DiagramCut.pieceColumns (x := y) (cut := line) false := by
    rw [lineEq]
    simpa only [right, Bool.not_true] using exterior
  have inCols : words.interiorInterval.columns = DiagramCut.pieceColumns (x := y) (cut := line) true := by
    rw [lineEq]
    simpa only [right] using interior
  let halves : ∀ s, PartialWallOrder first w.get (DiagramCut.pieceColumns (x := y) (cut := line) s)
    | false => outCols ▸ out
    | true => inCols ▸ inside
  have outMem {p : Gap w} (mem : DiagramCut.HasGap y line false p) : words.IsExteriorColumn p :=
    words.mem_exteriorColumns.mp (outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr mem)
  have inMem {p : Gap w} (mem : DiagramCut.HasGap y line true p) : p ∈ words.interiorInterval.columns :=
    inCols.symm ▸ DiagramCut.mem_pieceColumns.mpr mem
  have outCoord (p : Wall w.length) : (halves false).coord p = out.coord p :=
    coord_transport outCols out p
  have inCoord (p : Wall w.length) : (halves true).coord p = inside.coord p :=
    coord_transport inCols inside p
  apply oriented.exists_layout_of_exposed_partial_orders order inj before diff pair low halves
  · intro side p member
    cases side
    · rw [outCoord]
      exact outBound p
    · rw [inCoord]
      exact inBound p (inMem member)
  · intro side p r pm rm lt ov
    cases side
    · simpa only [coordinateInterval, outCoord] using outNested p r (outMem pm) (outMem rm) lt ov
    · simpa only [coordinateInterval, inCoord] using inNested p r (inMem pm) (inMem rm) lt ov
  · rw [direction]
    intro p member pl pr
    have pg : p ≠ g := fun eq => pair.elim (fun links => pr (eq.trans links.2))
      (fun links => pl (eq.trans links.2))
    have pq : p ≠ q := fun eq => pair.elim (fun links => pl (eq.trans links.1))
      (fun links => pr (eq.trans links.1))
    have oldMember : DiagramCut.HasGap y (2 * cut.left + 1) false p := lineEq ▸ member
    have nested := exterior_nested_of_rising cut low
      (fun p r pm rm lt ov => outNested p r (outMem (lineEq.symm ▸ pm)) (outMem (lineEq.symm ▸ rm)) lt ov)
      (covers p oldMember pg pq) oldMember
    change InsideTunnel (coordinateInterval (halves false).coord p) (coordinateInterval (halves false).coord q)
    simpa only [coordinateInterval, outCoord] using nested
  · rw [direction]
    rintro ⟨tag, p⟩ (rfl | rfl)
    · exact exposed_transport inCols inside _ _ (exposed tag).1
    · exact exposed_transport inCols inside _ _ (exposed tag).2

end MapFolding.ComponentAssembly.TwoCeilingCut
