import MapFolding.TerminalRayCeiling
import MapFolding.TurnContraction
import MapFolding.NestedTerminalCeilings
import MapFolding.HighestGapOrders

/-! A checked drawing can force component containments that no stack
can realize simultaneously. Direct overlap nesting and enclosure by
the maximal gap do not impose these extra containments. -/

namespace MapFolding.CeilingContainmentExample

open MapFolding MapFolding.GluingCandidate MapFolding.RayDiagram
  MapFolding.RayDiagram.Segment MapFolding.RayFaceAccounting MapFolding.StackAssembly
  MapFolding.TunnelWallOrder

private abbrev w : List Junction := [.south, .east, .south, .east, .south, .west, .west]
private def x : WordPoint w → Nat := ([5,8,12,11,9,11,17,13,16] : List Nat).get
private def h : RunIndex w → Nat := ([4,2,0,1,3] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
theorem checked : check (drawWord x h) = true := by decide

private theorem insideFirst : (seg 6).Within (seg 2) := by
  have h6 : (seg 6).height ≤ (seg 2).height := by
    simp only [seg, Segment.height, gapSegment_height]
    decide
  have h5 : (seg 5).height ≤ (seg 2).height := by
    simp only [seg, Segment.height, gapSegment_height]
    decide
  have toBridge : ConnectedBelow (seg 2).height (seg 6) (seg 5) :=
    ConnectedBelow.of_overlap h6 h5 (by change GapOverlap x 6 5; unfold GapOverlap; decide)
  have fromBridge : ConnectedBelow (seg 2).height (seg 5) (seg 2) :=
    ConnectedBelow.of_overlap h5 le_rfl (by change GapOverlap x 5 2; unfold GapOverlap; decide)
  exact toBridge.trans fromBridge

private theorem insideSecond : (seg 2).Within (seg 7) := by
  have h2 : (seg 2).height ≤ (seg 7).height := by
    simp only [seg, Segment.height, gapSegment_height]
    decide
  have h5 : (seg 5).height ≤ (seg 7).height := by
    simp only [seg, Segment.height, gapSegment_height]
    decide
  have toBridge : ConnectedBelow (seg 7).height (seg 2) (seg 5) :=
    ConnectedBelow.of_overlap h2 h5 (by change GapOverlap x 2 5; unfold GapOverlap; decide)
  have fromBridge : ConnectedBelow (seg 7).height (seg 5) (seg 7) :=
    ConnectedBelow.of_overlap h5 le_rfl (by change GapOverlap x 5 7; unfold GapOverlap; decide)
  exact toBridge.trans fromBridge

/-- The two geometric containments would make the ray at junction 2
cross the turn at junction 6 on their common folded side. -/
theorem no_order_realizes_all_containments (layout : TunnelWallOrder false w.get)
    (contains : ∀ p q : Fin (w.length + 1), p ≠ q → (seg p).Within (seg q) →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)) : False := by
  have a := contains 6 2 (by decide) insideFirst
  have b := contains 2 7 (by decide) insideSecond
  have ray := layout.step (2 : Fin w.length)
  have upper := layout.ordered (3 : Fin (w.length + 1))
  have lower := layout.ordered (6 : Fin (w.length + 1))
  have noncrossing := layout.links (2 : Fin w.length) (6 : Fin w.length) (by decide) (by decide) false false
  change BelowTunnel (wallInterval layout.wallRank (2 : Fin (w.length + 1))) (wallInterval layout.wallRank (3 : Fin (w.length + 1))) at ray
  unfold InsideTunnel wallInterval at a b
  unfold BelowTunnel wallInterval at ray
  apply noncrossing
  change Alternates (layout.wallRank (false, 2)).val (layout.wallRank (true, 3)).val
    (layout.wallRank (false, 6)).val (layout.wallRank (false, 7)).val
  unfold Alternates
  omega

private def ranks (p : Wall w.length) : Fin (2 * (w.length + 1)) :=
  ([14, 15, 0, 13, 1, 8, 9, 12, 10, 11, 4, 5, 3, 6, 2, 7] : List (Fin 16)).get
    ⟨2 * p.2.val + if p.1 then 1 else 0, by
      have bound := p.2.isLt
      change p.2.val < 8 at bound
      change 2 * p.2.val + (if p.1 then 1 else 0) < 16
      split <;> omega⟩

private def layout : TunnelWallOrder false w.get := by
  have injective : Function.Injective ranks := by unfold Function.Injective; decide
  refine ⟨ranks, injective, by decide, by unfold BelowTunnel InsideTunnel; decide, ?_, by decide⟩
  intro j
  fin_cases j <;> first
    | change (_ : Nat) < _; decide
    | change (_ : Nat) < _ ∧ (_ : Nat) < _; decide

theorem folded : FlatFoldable (Assignment.fromJunctions false w.get) :=
  (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩

/-- The counterexample still admits a stack that nests overlapping
gaps by height and encloses its lower component inside gap 1. -/
theorem overlap_order :
    (∀ p q : Fin (w.length + 1), GapOverlap x p q → h (gapRun w p) < h (gapRun w q) →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q)) ∧
    (∀ p : Fin (w.length + 1), 1 < p.val →
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank 1)) := by
  unfold GapOverlap InsideTunnel
  decide

end MapFolding.CeilingContainmentExample

namespace MapFolding.CeilingPairExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .south, .north, .west, .west]
private def x : WordPoint w → Nat := ([3, 13, 2, 6, 11, 15, 14, 17] : List Nat).get
private def h : RunIndex w → Nat := ([1, 3, 0, 2, 4] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
private theorem checked : check (drawWord x h) = true := by decide
private theorem stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
  drawWord_stations_separate_of_check order checked
private theorem heights (p : Gap w) : (seg p).height = h (gapRun w p) := gapSegment_height order inj p

private theorem compared {p q : Gap w} (low : h (gapRun w p) ≤ h (gapRun w q))
    (ov : GapOverlap x p q) : (seg p).Within (seg q) :=
  Within.of_overlap (by simpa only [heights] using low) ov

private theorem own0 (p : Gap w) (le : h (gapRun w p) ≤ 1) : (seg p).Within (seg 0) := by
  have classify : ∀ p : Gap w, h (gapRun w p) ≤ 1 → p = 0 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  rcases classify p le with rfl | rfl | rfl | rfl
  · exact Within.refl _
  all_goals exact compared (by decide) (by unfold GapOverlap; decide)

private theorem within01 : (seg 0).Within (seg 1) := compared (by decide) (by unfold GapOverlap; decide)

private theorem own1 (p : Gap w) (le : h (gapRun w p) ≤ 3) : (seg p).Within (seg 1) := by
  have classify : ∀ p : Gap w, h (gapRun w p) ≤ 3 → p = 1 ∨ p = 5 ∨ h (gapRun w p) ≤ 1 := by decide
  rcases classify p le with rfl | rfl | low
  · exact Within.refl _
  · have p4 := (own0 4 (by decide)).trans within01
    exact (ConnectedBelow.of_overlap (show (seg 5).height ≤ (seg 1).height by simp only [heights]; decide)
      p4.height_le (by change GapOverlap x 5 4; unfold GapOverlap; decide)).trans p4
  · exact (own0 p low).trans within01

private theorem own6 (p : Gap w) : (seg p).Within (seg 6) := by
  have classify : ∀ p : Gap w, p = 6 ∨ h (gapRun w p) ≤ 3 := by decide
  rcases classify p with rfl | low
  · exact Within.refl _
  · have from5 : (seg 5).Within (seg 6) := compared (by decide) (by unfold GapOverlap; decide)
    have from1 : ConnectedBelow (seg 6).height (seg 1) (seg 5) :=
      (own1 5 (by decide)).symm.mono (by simp only [heights]; decide)
    exact (own1 p low).trans (from1.trans from5)

private noncomputable abbrev sub (g : Gap w) := sublevelColumns (order := order) (injective := inj) (seg g)
private abbrev baseCols : Finset (Gap w) := {0, 2, 3, 4}

private theorem sub0 : sub 0 = baseCols := by
  have mid : ∀ p : Gap w, h (gapRun w p) ≤ 1 ↔ p ∈ baseCols := by decide
  ext p
  rw [mem_sublevelColumns, ← mid p]
  exact ⟨fun own => by simpa only [heights, show h (gapRun w 0) = 1 by decide] using own.height_le, own0 p⟩

private theorem sub1 : sub 1 = insert 5 (insert 1 baseCols) := by
  have mid : ∀ p : Gap w, h (gapRun w p) ≤ 3 ↔ p ∈ insert 5 (insert 1 baseCols) := by decide
  ext p
  rw [mem_sublevelColumns, ← mid p]
  exact ⟨fun own => by simpa only [heights, show h (gapRun w 1) = 3 by decide] using own.height_le, own1 p⟩

private theorem edges0 : (seg 0).spanLeft = 2 ∧ (seg 0).spanRight = 15 := by
  have leL : (seg 0).spanLeft ≤ 2 := (span_bounds (own0 2 (by decide))).1
  have leR : 15 ≤ (seg 0).spanRight := (span_bounds (own0 4 (by decide))).2
  have allL : ∀ p : Gap w, 2 ≤ x (gapLeft w p) := by decide
  have allR : ∀ p : Gap w, h (gapRun w p) ≤ 1 → x (gapRight w p) ≤ 15 := by decide
  obtain ⟨l, _, lo⟩ := (seg 0).spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 l
  obtain ⟨r, within, hi⟩ := (seg 0).spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order inj).2 r
  exact ⟨le_antisymm leL ((allL p).trans_eq lo),
    le_antisymm (hi.symm.trans_le (allR q (by simpa only [heights, show h (gapRun w 0) = 1 by decide] using within.height_le))) leR⟩

private theorem base_shape : CeilingDecomposition order inj (0 : Gap w) 0 := by
  apply CeilingDecomposition.of_compatible_attaching_turns stations checked
  intro p own j turn
  have le : h (gapRun w p) ≤ 1 := by simpa only [heights, show h (gapRun w 0) = 1 by decide] using own.height_le
  have low {q : Gap w} (mem : q ∈ strictLowerColumns order inj p) : h (gapRun w q) < h (gapRun w p) := by
    simpa only [heights] using (mem_strictLowerColumns.mp mem).1
  have no : ∀ (p : Gap w) (j : Fin w.length), h (gapRun w p) ≤ 1 →
      (j.castSucc = p ∧ h (gapRun w j.succ) < h (gapRun w p)) ∨
        (j.succ = p ∧ h (gapRun w j.castSucc) < h (gapRun w p)) → False := by decide
  exact (no p j le (turn.imp (fun cut => ⟨cut.1, low cut.2⟩) (fun cut => ⟨cut.1, low cut.2⟩))).elim

private theorem pair_shape : CeilingsWithCommonBase order inj (1 : Gap w) 5 0 0 := by
  constructor
  · decide
  · unfold GapOverlap
    decide
  · intro p own
    have mem : p ∈ baseCols := sub0 ▸ mem_sublevelColumns.mpr own
    exact (show ∀ p ∈ baseCols, h (gapRun w p) < h (gapRun w 5) by decide) p mem
  · change insert 5 (insert 1 (sub 0)) = sub 1
    rw [sub0, sub1]
  · intro j p leaves inc own _
    have mem : p ∈ baseCols := sub0 ▸ mem_sublevelColumns.mpr own
    have notKept : ¬ RetainedCut baseCols j := sub0 ▸ leaves
    have classify : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → p = 0 ∨ x (markerPoint j) = 2 ∨ x (markerPoint j) = 15 := by
      unfold RetainedCut GapIncident
      decide
    rcases classify j p notKept inc mem with rfl | lo | hi
    · exact Or.inr rfl
    · exact Or.inl (Or.inl (lo.trans edges0.1.symm))
    · exact Or.inl (Or.inr (hi.trans edges0.2.symm))
  · intro j k p turn leaves inc mem side
    have turn' : IncidentCut baseCols 1 j := sub0 ▸ turn
    have leaves' : ¬ RetainedCut (insert 1 baseCols) k := sub0 ▸ leaves
    have pm : p ∈ baseCols := sub0 ▸ mem
    have atPort : ∀ (j k : Fin w.length) (p : Gap w),
        IncidentCut baseCols 1 j → ¬ RetainedCut (insert 1 baseCols) k →
        GapIncident p k → p ∈ baseCols → j.val % 2 = k.val % 2 →
        portColumn (1 : Gap w) j = 0 := by
      unfold IncidentCut RetainedCut GapIncident portColumn
      decide
    exact Or.inr ⟨own0 p ((show ∀ p ∈ baseCols, h (gapRun w p) ≤ 1 by decide) p pm),
      Or.inr (atPort j k p turn' leaves' inc pm side).symm⟩
  · intro j k p turn leaves inc mem side
    have leaves' : ¬ RetainedCut (insert 5 (insert 1 baseCols)) k := sub0 ▸ leaves
    have pm : p ∈ insert 1 baseCols := sub0 ▸ mem
    have impossible : ∀ (k : Fin w.length) (p : Gap w),
        ¬ RetainedCut (insert 5 (insert 1 baseCols)) k → GapIncident p k → p ∈ insert 1 baseCols → False := by
      unfold RetainedCut GapIncident
      decide
    exact (impossible k p leaves' inc pm).elim

/-- The first turn attaches at an interior gap. Its page already
carries a ray in the sole lower component, so an unused page cannot
supply the attachment. -/
theorem root_attachment_fails :
    ¬ AttachingPortsCompatible order inj (1 : Gap w) (strictLowerColumns order inj 1)
      (fun _ : Unit => seg 5) (fun _ => 5) := by
  intro compatible
  have port0 : (0 : Gap w) ∈ strictLowerColumns order inj 1 :=
    mem_strictLowerColumns.mpr ⟨by simp only [heights]; decide, within01⟩
  have atZero : IncidentCut (strictLowerColumns order inj 1) 1 (0 : Fin w.length) :=
    Or.inr ⟨rfl, port0⟩
  have toward4 : ConnectedBelow (seg 5).height (seg 0) (seg 4) :=
    (own0 4 (by decide)).symm.mono (by simp only [heights]; decide)
  have below5 : (seg 0).Within (seg 5) :=
    toward4.trans (compared (by decide) (by unfold GapOverlap; decide))
  have page : UsesPage (sub 5) 0 :=
    ⟨2, ⟨mem_sublevelColumns.mpr ((own0 2 (by decide)).trans below5),
      mem_sublevelColumns.mpr ((own0 3 (by decide)).trans below5)⟩, rfl⟩
  rcases compatible atZero with (atLeft | atRight) | ⟨_, atRoot, _⟩ | ⟨_, _, unused, _⟩
  · have le : (seg 1).spanLeft ≤ 2 := (span_bounds (own1 2 (by decide))).1
    exact (by decide : ¬ 13 ≤ 2) (atLeft.trans_le le)
  · have le : 15 ≤ (seg 1).spanRight := (span_bounds (own1 4 (by decide))).2
    exact (by decide : ¬ 15 ≤ 13) (le.trans_eq atRight.symm)
  · exact (by decide : (5 : Gap w) ≠ portColumn (1 : Gap w) (0 : Fin w.length)) atRoot
  · exact unused page

/-- This sublevel contains internal rays and uses gap 5 to enclose
the wall order, although gap 1 is the highest gap in the drawing. -/
theorem paired_sublevel : CeilingDecomposition order inj (1 : Gap w) 5 :=
  .pair pair_shape base_shape

/-- The next ceiling uses the enclosing tunnel at gap 5 as its port. -/
theorem top_shape : CeilingDecomposition order inj (6 : Gap w) 6 := by
  refine CeilingDecomposition.of_single_lower_component (q := 1) (enclosing := 5) checked
    (by simp only [heights]; decide) (own6 1) ?_ ?_ paired_sublevel
  · intro p _ low
    have le : h (gapRun w p) < h (gapRun w 6) := by simpa only [heights] using low
    exact own1 p (Nat.le_of_lt_succ le)
  · intro j inc own
    have atAll : ∀ j : Fin w.length, GapIncident (6 : Gap w) j → j = 5 := by
      unfold GapIncident
      decide
    obtain rfl := atAll j inc
    exact Or.inr (by decide)

theorem wall_order :
    ∃ blocks : Blocks false x, blocks.HasCheckedComponentOrder order inj (blocks.index 6) := by
  obtain ⟨blocks, top⟩ := exists_blocks false order inj stations checked
  have highest : ∀ p : Gap w, p ≠ 6 → h (gapRun w p) < h (gapRun w 6) := by decide
  exact ⟨blocks, top_shape.assemble stations checked top (blocks.mem_columns.mpr rfl)
    (fun {p} _ ne => highest p ne)⟩

end MapFolding.CeilingPairExample

namespace MapFolding.OverlappingCeilingExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.south, .north, .west, .east, .west]
private def x : WordPoint w → Nat := ([6, 10, 11, 16, 9, 14, 12] : List Nat).get
private def h : RunIndex w → Nat := ([0, 3, 1, 2] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
private theorem checked : check (drawWord x h) = true := by decide
private theorem stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
  drawWord_stations_separate_of_check order checked
private theorem heights (p : Gap w) : (seg p).height = h (gapRun w p) := gapSegment_height order inj p

private theorem compared {p q : Gap w} (low : h (gapRun w p) ≤ h (gapRun w q))
    (ov : GapOverlap x p q) : (seg p).Within (seg q) :=
  Within.of_overlap (by simpa only [heights] using low) ov

private theorem own4 (p : Gap w) (low : h (gapRun w p) ≤ h (gapRun w 4)) : (seg p).Within (seg 4) := by
  have classify : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 4) → p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 4 := by decide
  rcases classify p low with rfl | rfl | rfl | rfl
  all_goals first | exact Within.refl _ | exact compared (by decide) (by unfold GapOverlap; decide)

private theorem own5 (p : Gap w) (low : h (gapRun w p) ≤ h (gapRun w 5)) : (seg p).Within (seg 5) := by
  have classify : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 5) → p = 5 ∨ h (gapRun w p) ≤ h (gapRun w 4) := by decide
  rcases classify p low with rfl | before
  · exact Within.refl _
  · exact (own4 p before).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem own3 (p : Gap w) : (seg p).Within (seg 3) := by
  have classify : ∀ p : Gap w, p = 3 ∨ h (gapRun w p) ≤ h (gapRun w 5) := by decide
  rcases classify p with rfl | low
  · exact Within.refl _
  · exact (own5 p low).trans (compared (by decide) (by unfold GapOverlap; decide))

private noncomputable abbrev sub (g : Gap w) := sublevelColumns (order := order) (injective := inj) (seg g)
private abbrev baseCols : Finset (Gap w) := {0, 1, 2, 4}

private theorem cols4 : sub 4 = baseCols := by
  have mid : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 4) ↔ p ∈ baseCols := by decide
  ext p
  rw [mem_sublevelColumns, ← mid p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, own4 p⟩

private theorem cols5 : sub 5 = insert 5 baseCols := by
  have mid : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 5) ↔ p ∈ insert 5 baseCols := by decide
  ext p
  rw [mem_sublevelColumns, ← mid p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, own5 p⟩

private theorem cols3 : sub 3 = insert 3 (insert 5 baseCols) := by
  have mid : ∀ p : Gap w, p ∈ insert 3 (insert 5 baseCols) := by decide
  ext p
  rw [mem_sublevelColumns]
  exact ⟨fun _ => mid p, fun _ => own3 p⟩

private theorem base_shape : CeilingDecomposition order inj (4 : Gap w) 4 := by
  apply CeilingDecomposition.of_compatible_attaching_turns stations checked
  intro p own j turn
  have le : h (gapRun w p) ≤ h (gapRun w 4) := by simpa only [heights] using own.height_le
  have low {q : Gap w} (mem : q ∈ strictLowerColumns order inj p) : h (gapRun w q) < h (gapRun w p) := by
    simpa only [heights] using (mem_strictLowerColumns.mp mem).1
  have no : ∀ (p : Gap w) (j : Fin w.length), h (gapRun w p) ≤ h (gapRun w 4) →
      (j.castSucc = p ∧ h (gapRun w j.succ) < h (gapRun w p)) ∨
        (j.succ = p ∧ h (gapRun w j.castSucc) < h (gapRun w p)) → False := by decide
  exact (no p j le (turn.imp (fun cut => ⟨cut.1, low cut.2⟩) (fun cut => ⟨cut.1, low cut.2⟩))).elim

private theorem base_ports {j : Fin w.length} {p : Gap w}
    (leaves : ¬ RetainedCut (sub 4) j) (inc : GapIncident p j) (own : (seg p).Within (seg 4))
    (_ : UsesPage (sub 4) (j.val % 2)) :
    (x (markerPoint j) = (seg 4).spanLeft ∨ x (markerPoint j) = (seg 4).spanRight) ∨ (4 : Gap w) = p := by
  have at4 : ∀ (j : Fin w.length) (p : Gap w),
      ¬ RetainedCut baseCols j → GapIncident p j → p ∈ baseCols → p = 4 ∨ x (markerPoint j) = 16 := by
    unfold RetainedCut GapIncident
    decide
  rcases at4 j p (cols4 ▸ leaves) inc (cols4 ▸ mem_sublevelColumns.mpr own) with rfl | atRight
  · exact Or.inr rfl
  · have reached : 16 ≤ (seg 4).spanRight := (span_bounds (own4 2 (by decide))).2
    obtain ⟨r, _, far⟩ := (seg 4).spanRight_attained
    obtain ⟨q, rfl⟩ := (gapSegment_bijective order inj).2 r
    have upper : ∀ q : Gap w, x (gapRight w q) ≤ 16 := by decide
    exact Or.inl (Or.inr (atRight.trans (le_antisymm (far.symm.trans_le (upper q)) reached).symm))

private theorem lower_insertion : CeilingOverSingleBase order inj (5 : Gap w) 4 4 := by
  refine ⟨by simp only [heights]; decide, ?_, ?_⟩
  · change insert 5 (sub 4) = sub 5
    rw [cols4, cols5]
  · change ExteriorPortsFit (sub 4) 5 (FitsInBase order inj 4 4)
    rw [cols4]
    intro j k p turn leaves inc pm same
    have classify : ∀ (j k : Fin w.length) (p : Gap w), IncidentCut baseCols 5 j →
        ¬ RetainedCut (insert 5 baseCols) k → GapIncident p k → p ∈ baseCols → j.val % 2 = k.val % 2 →
        j = 4 ∧ p = 2 := by
      unfold IncidentCut RetainedCut GapIncident
      decide
    obtain ⟨rfl, rfl⟩ := classify j k p turn leaves inc pm same
    exact Or.inr ⟨own4 2 (by decide), Or.inl (.single ⟨by unfold GapOverlap; decide, by decide⟩)⟩

/-- The higher ceiling attaches inside the lower component's span
and on a page used by a retained ray. The attaching gap is below
the enclosing tunnel of that component. -/
theorem interior_port_on_used_page :
    (seg 5).spanLeft < x (markerPoint (3 : Fin w.length)) ∧
    x (markerPoint (3 : Fin w.length)) < (seg 5).spanRight ∧
    UsesPage (sub 5) (3 % 2) ∧ portColumn (3 : Gap w) (3 : Fin w.length) ≠ 5 := by
  exact ⟨(span_bounds (own5 0 (by decide))).1.trans_lt (by decide : x (gapLeft w 0) < x (markerPoint (3 : Fin w.length))),
    (by decide : x (markerPoint (3 : Fin w.length)) < x (gapRight w 2)).trans_le
      (span_bounds (own5 2 (by decide))).2,
    ⟨1, ⟨mem_sublevelColumns.mpr (own5 1 (by decide)), mem_sublevelColumns.mpr (own5 2 (by decide))⟩, rfl⟩,
    by decide⟩

private theorem upper_insertion : CeilingOverSingleBase order inj (3 : Gap w) 5 5 := by
  refine ⟨by simp only [heights]; decide, ?_, ?_⟩
  · change insert 3 (sub 5) = sub 3
    rw [cols5, cols3]
  · change ExteriorPortsFit (sub 5) 3 (FitsInBase order inj 5 5)
    rw [cols5]
    have allCuts : ∀ k : Fin w.length, RetainedCut (insert 3 (insert 5 baseCols)) k := by
      unfold RetainedCut
      decide
    exact fun {_ k _} _ leaves => (leaves (allCuts k)).elim

/-- The port at junction 3 remains exposed below the higher ceiling
although the lower ceiling overlaps it and its page has a retained ray. -/
theorem overlapping_ceiling_decomposition : CeilingDecomposition order inj (3 : Gap w) 3 :=
  .singleBase (.extend upper_insertion (.single lower_insertion)) (fun {_ _} => base_ports) base_shape

theorem overlapping_ceilings (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 3), out.Encloses 3 := by
  refine CeilingDecomposition.sublevelOrder stations checked 3 overlapping_ceiling_decomposition ?_
  intro j _ leaves _ _ _
  have kept : ∀ k : Fin w.length, RetainedCut (insert 3 (insert 5 baseCols)) k := by
    unfold RetainedCut
    decide
  exfalso
  apply leaves
  change RetainedCut (sub 3) j
  rw [cols3]
  exact kept j

theorem flatFoldable : FlatFoldable (Assignment.fromJunctions false w.get) := by
  apply flatFoldable_of_maximal_sublevel_orders order inj stations checked
  intro g maximal
  have eq : g = 3 := gapSegment_injective order inj (maximal _ (own3 g))
  subst g
  obtain ⟨out, _⟩ := overlapping_ceilings false
  exact ⟨out⟩

end MapFolding.OverlappingCeilingExample

namespace MapFolding.UnusedStripPageExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .west, .east, .east, .east, .south]
private def x : WordPoint w → Nat := ([4, 8, 5, 13, 7, 16, 14, 12] : List Nat).get
private def h : RunIndex w → Nat := ([0, 1, 5, 4, 3, 2] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
private theorem checked : check (drawWord x h) = true := by decide
private theorem stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
  drawWord_stations_separate_of_check order checked
private theorem heights (p : Gap w) : (seg p).height = h (gapRun w p) := gapSegment_height order inj p

private theorem compared {p q : Gap w} (low : h (gapRun w p) ≤ h (gapRun w q))
    (ov : GapOverlap x p q) : (seg p).Within (seg q) :=
  Within.of_overlap (by simpa only [heights] using low) ov

private theorem own4 (p : Gap w) (low : h (gapRun w p) ≤ h (gapRun w 4)) : (seg p).Within (seg 4) := by
  have which : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 4) → p = 4 ∨ p = 0 ∨ p = 1 ∨ p = 5 ∨ p = 6 := by decide
  rcases which p low with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact Within.refl _ | exact compared (by decide) (by unfold GapOverlap; decide)

private theorem own3 (p : Gap w) (low : h (gapRun w p) ≤ h (gapRun w 3)) : (seg p).Within (seg 3) := by
  have which : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 3) → p = 3 ∨ h (gapRun w p) ≤ h (gapRun w 4) := by decide
  rcases which p low with rfl | before
  · exact Within.refl _
  · exact (own4 p before).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem own2 (p : Gap w) : (seg p).Within (seg 2) := by
  have which : ∀ p : Gap w, p = 2 ∨ h (gapRun w p) ≤ h (gapRun w 3) := by decide
  rcases which p with rfl | before
  · exact Within.refl _
  · exact (own3 p before).trans (compared (by decide) (by unfold GapOverlap; decide))

private abbrev lower : Finset (Gap w) := {0, 1, 5, 6}
private noncomputable abbrev sub (g : Gap w) := sublevelColumns (order := order) (injective := inj) (seg g)

private theorem lower4 : strictLowerColumns order inj 4 = lower := by
  have which : ∀ p : Gap w, h (gapRun w p) < h (gapRun w 4) ↔ p ∈ lower := by decide
  ext p
  rw [mem_strictLowerColumns, heights, heights, ← which p]
  exact ⟨And.left, fun low => ⟨low, own4 p low.le⟩⟩

private theorem cols4 : sub 4 = insert 4 lower := by
  exact (congrArg (insert (4 : Gap w)) lower4.symm).trans
    (sublevelColumns_eq_insert_strictLowerColumns checked) |>.symm

private theorem cols3 : sub 3 = insert 3 (insert 4 lower) := by
  have which : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 3) ↔ p ∈ insert 3 (insert 4 lower) := by decide
  ext p
  rw [mem_sublevelColumns, ← which p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, own3 p⟩

private theorem allCols2 : sub 2 = insert 2 (insert 3 (insert 4 lower)) := by
  have all : ∀ p : Gap w, p ∈ insert 2 (insert 3 (insert 4 lower)) := by decide
  ext p
  rw [mem_sublevelColumns]
  exact ⟨fun _ => all p, fun _ => own2 p⟩

private theorem cols1 : sub 1 = ({0, 1} : Finset (Gap w)) := by
  have which : ∀ p : Gap w, h (gapRun w p) ≤ h (gapRun w 1) ↔ p ∈ ({0, 1} : Finset (Gap w)) := by decide
  ext p
  rw [mem_sublevelColumns, ← which p]
  refine ⟨fun own => by simpa only [heights] using own.height_le, ?_⟩
  intro low
  rcases (show ∀ t : Gap w, h (gapRun w t) ≤ h (gapRun w 1) → t = 0 ∨ t = 1 from by decide) p low with rfl | rfl
  · exact compared (by decide) (by unfold GapOverlap; decide)
  · exact Within.refl _

private theorem small_order {first : Bool} {g : Gap w}
    (onlyTurns : ∀ j, RetainedCut (sub g) j → (w.get j).switchWalls = false)
    (noOtherPort : ∀ j p, ¬ RetainedCut (sub g) j → GapIncident p j → p ∈ sub g → p ≠ g → False) :
    Nonempty (SublevelWallOrder order inj first (seg g)) := by
  obtain ⟨out, _⟩ := SublevelWallOrder.exists_of_internal_turns_enclosing_root stations checked onlyTurns
    (fun {j p} leaves inc own ne _ => (noOtherPort j p leaves inc (mem_sublevelColumns.mpr own) ne).elim)
  exact ⟨out⟩

private theorem child1 (first : Bool) : Nonempty (SublevelWallOrder order inj first (seg 1)) := by
  apply small_order <;> rw [cols1]
  · unfold RetainedCut
    decide
  · unfold RetainedCut GapIncident
    decide

private theorem right_singleton {q p : Gap w} (right : q = 5 ∨ q = 6) (owns : (seg p).Within (seg q)) : p = q := by
  have hq : (seg q).height = 2 := by
    rw [heights]
    rcases right with rfl | rfl <;> decide
  have low : h (gapRun w p) ≤ 2 := by rw [← heights, ← hq]; exact owns.height_le
  have atHeight : ∀ t : Gap w, h (gapRun w t) ≤ 2 → h (gapRun w t) = 2 ∨ x (gapRight w t) ≤ 10 := by decide
  rcases atHeight p low with same | left
  · exact gapSegment_injective order inj (owns.eq_of_height_eq checked ((heights p).trans (same.trans hq.symm)))
  · have empty : ∀ t : Gap w, h (gapRun w t) ≤ 2 → ¬ (x (gapLeft w t) < 10 ∧ 10 < x (gapRight w t)) := by decide
    have impossible := owns.stays_left_of (x := 10) left (fun s before => by
      obtain ⟨t, rfl⟩ := (gapSegment_bijective order inj).2 s
      rw [heights, hq] at before
      exact empty t before)
    have far : ¬ x (gapRight w q) ≤ 10 := by rcases right with rfl | rfl <;> decide
    exact (far impossible).elim

private theorem rightChild (first : Bool) {q : Gap w} (right : q = 5 ∨ q = 6) :
    Nonempty (SublevelWallOrder order inj first (seg q)) := by
  have cols : sub q = {q} := by
    ext p
    rw [mem_sublevelColumns, Finset.mem_singleton]
    exact ⟨right_singleton right, fun eq => eq ▸ Within.refl _⟩
  apply small_order <;> rw [cols]
  · intro j kept
    have left := Finset.mem_singleton.mp kept.1
    have right := Finset.mem_singleton.mp kept.2
    exact ((Fin.castSucc_lt_succ (i := j)).ne (left.trans right.symm)).elim
  · exact fun _ _ _ _ pm ne => ne (Finset.mem_singleton.mp pm)

private theorem childOrder (first : Bool) (A : CeilingContact (seg 4)) :
    Nonempty (SublevelWallOrder order inj first A.val.val.ofBelowHeight) := by
  obtain ⟨q, eq⟩ := (gapSegment_bijective order inj).2 A.val.val.ofBelowHeight
  rw [← eq]
  have low : (seg q).height < (seg 4).height := by
    change (gapSegment order inj q).height < _
    rw [eq]
    exact (mem_belowHeight.mp A.val.val.runMem).2
  have owns : (seg q).Within (seg 4) := by
    change (gapSegment order inj q).Within _
    rw [eq]
    exact contact_within_ceiling checked A
  have pm : q ∈ lower := lower4 ▸ mem_strictLowerColumns.mpr ⟨low, owns⟩
  have which : ∀ p : Gap w, p ∈ lower → p = 0 ∨ p = 1 ∨ p = 5 ∨ p = 6 := by decide
  rcases which q pm with rfl | rfl | rfl | rfl
  · have low1 : (seg 1).height < (seg 4).height := by rw [heights, heights]; decide
    let s := (seg 1).toBelowHeight low1
    have eq1 : s.ofBelowHeight = seg 1 := ofBelowHeight_toBelowHeight _ low1
    have under : A.val.val.Within s := within_ofBelowHeight_iff.mp
      (eq ▸ (eq1.symm ▸ compared (p := 0) (q := 1) (by decide) (by unfold GapOverlap; decide)))
    exact ((by decide : (0 : Gap w) ≠ 1)
      (gapSegment_injective order inj (eq.trans ((congrArg ofBelowHeight (A.val.property s under)).trans eq1)))).elim
  · exact child1 first
  · exact rightChild first (Or.inl rfl)
  · exact rightChild first (Or.inr rfl)

private theorem stripOrder (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 4), out.Encloses 4 := by
  have uncovered : ¬ GapCovered x h (4 : Gap w) := by decide
  have lower0 : (0 : Gap w) ∈ strictLowerColumns order inj 4 := lower4.symm ▸ (by decide : (0 : Gap w) ∈ lower)
  obtain ⟨A, _⟩ := exists_contact_of_mem_strictLowerColumns checked lower0
  obtain ⟨n, ⟨strips⟩⟩ := exists_separated_ceiling_strips stations checked ⟨A⟩
  have parity (B : CeilingContact (seg 4)) : B.val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q, eq⟩ := (gapSegment_bijective order inj).2 B.val.val.ofBelowHeight
    exact eq ▸ spanSidesOpposite_of_check order inj checked q
  classical
  let children (B : CeilingContact (seg 4)) := Classical.choice (childOrder first B)
  obtain ⟨index, member, _, _⟩ := strips.partition checked
  have belongs {i p} (pm : p ∈ (strips.chain i).lowerColumns) : p ∈ lower :=
    lower4 ▸ ((member i p).mp pm).1
  have outside : ∀ (j : Fin w.length) (p : Gap w),
      ¬ RetainedCut lower j → GapIncident p j → p ∈ lower → (j = 1 ∧ p = 1) ∨ (j = 4 ∧ p = 5) := by
    unfold RetainedCut GapIncident
    decide
  refine SublevelWallOrder.enclose_uncovered_strips stations checked uncovered strips parity children ?_ ?_
  · intro i j p t leaves inc owns used
    have inStrip := (strips.chain i).mem_lowerColumns.mpr ⟨t, owns⟩
    obtain ⟨ray, side⟩ := used
    let k := ((strips.chain i).ray ray).val
    have kept : RetainedCut (strips.chain i).lowerColumns k := (strips.chain i).retained_contact ray
    change k.val % 2 = j.val % 2 at side
    have active : k = 0 ∨ k = 5 :=
      (show ∀ k : Fin w.length, RetainedCut lower k → k = 0 ∨ k = 5 by unfold RetainedCut; decide)
        k ⟨belongs kept.1, belongs kept.2⟩
    have empty : ∀ q ∈ (strips.chain i).lowerColumns,
        ¬ (x (gapLeft w q) ≤ 10 ∧ 10 < x (gapRight w q)) :=
      fun q pm => (show ∀ q ∈ lower, ¬ (x (gapLeft w q) ≤ 10 ∧ 10 < x (gapRight w q)) by decide) q (belongs pm)
    have sideOfCut := (strips.chain i).one_side_of_empty_unit checked empty
    rcases outside j p (lower4 ▸ leaves) inc (belongs inStrip) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have atK : k = 5 := active.resolve_left (fun eq => by rw [eq] at side; exact (by decide : ¬ (0 % 2 = 1 % 2)) side)
      rw [atK] at kept
      exact sideOfCut.elim
        (fun all => (by decide : ¬ x (gapRight w (5 : Fin w.length).castSucc) ≤ 10) (all _ kept.1) |>.elim)
        (fun all => (by decide : ¬ 10 ≤ x (gapLeft w 1)) (all _ inStrip) |>.elim)
    · have atK : k = 0 := active.resolve_right (fun eq => by rw [eq] at side; exact (by decide : ¬ (5 % 2 = 4 % 2)) side)
      rw [atK] at kept
      exact sideOfCut.elim
        (fun all => (by decide : ¬ x (gapRight w 5) ≤ 10) (all _ inStrip) |>.elim)
        (fun all => (by decide : ¬ 10 ≤ x (gapLeft w (0 : Fin w.length).castSucc)) (all _ kept.1) |>.elim)
  · intro j k p turn leaves inc pm side
    have no : ∀ (j k : Fin w.length) (p : Gap w), IncidentCut lower 4 j →
        ¬ RetainedCut (insert 4 lower) k → GapIncident p k → p ∈ lower → j.val % 2 = k.val % 2 → False := by
      unfold IncidentCut RetainedCut GapIncident
      decide
    exact (no j k p (lower4 ▸ turn) (lower4 ▸ leaves) inc (lower4 ▸ pm) side).elim

private theorem overStripOrder (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 3), out.Encloses 3 := by
  obtain ⟨old, anchor⟩ := stripOrder first
  refine old.enclose_single_child anchor (by simp only [heights]; decide) ?_ ?_
  · change insert 3 (sub 4) = sub 3
    rw [cols4, cols3]
  · change ExteriorPortsFit (sub 4) 3 (FitsInBase order inj 4 4)
    rw [cols4]
    intro j k p turn leaves inc pm side
    have which : ∀ (j k : Fin w.length) (p : Gap w), IncidentCut (insert 4 lower) 3 j →
        ¬ RetainedCut (insert 3 (insert 4 lower)) k → GapIncident p k → p ∈ insert 4 lower →
        j.val % 2 = k.val % 2 → j = 3 ∧ p = 1 := by
      unfold IncidentCut RetainedCut GapIncident
      decide
    obtain ⟨rfl, rfl⟩ := which j k p turn leaves inc pm side
    exact Or.inr ⟨own4 1 (by decide), Or.inr (by decide)⟩

/-- The exterior port at junction 1 is interior to the sublevel span, and
its page carries a retained ray in the other strip. -/
theorem interior_port : (seg 4).spanLeft < x (markerPoint (1 : Fin w.length)) ∧
    x (markerPoint (1 : Fin w.length)) < (seg 4).spanRight ∧
    UsesPage (strictLowerColumns order inj 4) (1 % 2) := by
  refine ⟨(span_bounds (own4 0 (by decide))).1.trans_lt (by decide : x (gapLeft w 0) < x (markerPoint (1 : Fin w.length))),
    (by decide : x (markerPoint (1 : Fin w.length)) < x (gapRight w 5)).trans_le
      (span_bounds (own4 5 (by decide))).2, ?_⟩
  rw [lower4]
  exact ⟨5, by unfold RetainedCut; decide, by decide⟩

theorem flatFoldable : FlatFoldable (Assignment.fromJunctions false w.get) := by
  apply flatFoldable_of_maximal_sublevel_orders order inj stations checked
  intro g maximal
  have eq : g = 2 := gapSegment_injective order inj (maximal _ (own2 g))
  subst g
  obtain ⟨old, anchor⟩ := overStripOrder false
  obtain ⟨out, _⟩ := old.enclose_single_child (g := 2) anchor (by simp only [heights]; decide)
    (show insert 2 (sub 3) = sub 2 by rw [cols3, allCols2]) (by
      change ExteriorPortsFit (sub 3) 2 (FitsInBase order inj 3 3)
      rw [cols3]
      have kept : ∀ k : Fin w.length, RetainedCut (insert 2 (insert 3 (insert 4 lower))) k := by
        unfold RetainedCut
        decide
      exact fun {_ k _} _ leaves => (leaves (kept k)).elim)
  exact ⟨out⟩

end MapFolding.UnusedStripPageExample

namespace MapFolding.BlockedSublevelExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly StackAssembly TunnelInsertion TunnelWallOrder

private abbrev w : List Junction := [.east, .east, .west, .west]
private def x : WordPoint w → Nat := ([0, 6, 5, 10, 8, 12] : List Nat).get
private def h : RunIndex w → Nat := ([5, 3, 2, 4, 6] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem injective : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev segment := gapSegment order injective

private theorem own2 : (segment 2).Within (segment 3) :=
  Within.of_overlap (by simp only [segment, Segment.height, gapSegment_height]; decide)
    (show GapOverlap x 2 3 by unfold GapOverlap; decide)

private theorem own1 : (segment 1).Within (segment 3) := by
  have low : (segment 1).height ≤ (segment 3).height := by
    simp only [segment, Segment.height, gapSegment_height]
    decide
  have step : ConnectedBelow (segment 3).height (segment 1) (segment 2) :=
    ConnectedBelow.of_overlap low own2.1 (show GapOverlap x 1 2 by unfold GapOverlap; decide)
  exact step.trans own2

private theorem excluded {p : Gap w}
    (high : h (gapRun w 3) < h (gapRun w p)) : ¬ (segment p).Within (segment 3) := by
  intro owns
  exact high.not_ge (by simpa only [segment, Segment.height, gapSegment_height] using owns.height_le)

/-- In this checked EEWW drawing the two exterior turns of the
sublevel at gap 3 cannot both have exposed ports. -/
theorem checked_and_no_sublevel_order (first : Bool) :
    check (drawWord x h) = true ∧
      ¬ Nonempty (SublevelWallOrder order injective first (segment 3)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨out⟩
  have own3 : (segment 3).Within (segment 3) := Within.refl _
  have m1 := mem_sublevelColumns.mpr own1
  have m2 := mem_sublevelColumns.mpr own2
  have m3 := mem_sublevelColumns.mpr own3
  have not0 : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (segment 3)) (0 : Fin w.length) :=
    fun kept => excluded (by decide : h (gapRun w 3) < h (gapRun w 0)) (mem_sublevelColumns.mp kept.1)
  have not3 : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) (segment 3)) (3 : Fin w.length) :=
    fun kept => excluded (by decide : h (gapRun w 3) < h (gapRun w 4)) (mem_sublevelColumns.mp kept.2)
  have turn1 : RetainedCut _ (1 : Fin w.length) := ⟨m1, m2⟩
  have turn2 : RetainedCut _ (2 : Fin w.length) := ⟨m2, m3⟩
  have in1 : InsideTunnel (coordinateInterval out.walls.coord 2) (coordinateInterval out.walls.coord 1) :=
    out.walls.step 1 turn1
  have in3 : InsideTunnel (coordinateInterval out.walls.coord 2) (coordinateInterval out.walls.coord 3) :=
    out.walls.step 2 turn2
  have laminar := out.walls.laminar m1 m3 (by decide : (1 : Gap w) ≠ 3)
  have width := out.walls.ordered 2 m2
  have free1 := out.exposed not0 (Or.inr rfl) own1 false 2 turn2 rfl false
  have free3 := out.exposed not3 (Or.inl rfl) own3 false 1 turn1 rfl false
  change ¬ BetweenWalls (out.walls.coord (false, 2)) (out.walls.coord (false, 3))
    (out.walls.coord (false, 1)) at free1
  change ¬ BetweenWalls (out.walls.coord (false, 1)) (out.walls.coord (false, 2))
    (out.walls.coord (false, 3)) at free3
  rcases laminar with apart | apart | nest | nest <;>
    unfold BelowTunnel InsideTunnel coordinateInterval BetweenWalls at * <;> omega

theorem sublevel_not_maximal : ¬ (segment 3).IsTop := by
  intro maximal
  have beneath : (segment 3).Within (segment 4) :=
    Within.of_overlap (by simp only [segment, Segment.height, gapSegment_height]; decide)
      (show GapOverlap x 3 4 by unfold GapOverlap; decide)
  exact (by decide : (3 : Gap w) ≠ 4)
    (gapSegment_injective order injective (maximal _ beneath))

private abbrev core : Finset (Gap w) := {1, 2, 3}

private def coreOrder (first : Bool) : PartialWallOrder first w.get core where
  coord := fun (high, q) =>
    if high then ([0, 5, 3, 4, 0] : List Nat).get q else ([0, 0, 2, 1, 0] : List Nat).get q
  distinct := by
    unfold Set.InjOn
    decide
  ordered := by decide
  laminar := by unfold LaminarTunnels BelowTunnel InsideTunnel; decide
  step := by
    intro j
    fin_cases j <;> unfold TunnelStep RetainedCut <;> dsimp [BelowTunnel, InsideTunnel] <;> decide
  links := by unfold RetainedCut linkCrosses Alternates; decide

/-- Both exterior turns can be inserted around their own attaching
tunnels. The second insertion works inside links covering its port. -/
theorem flatFoldable_by_tight_insertion (first : Bool) :
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  let old := coreOrder first
  have absent0 : (0 : Gap w) ∉ core := by decide
  have turn0 : EnclosingTurns core 0 w.get := by unfold EnclosingTurns IncidentCut; decide
  have port0 : ∀ j, IncidentCut core 0 j → portColumn 0 j = 1 := by
    unfold IncidentCut portColumn
    decide
  have coreSubset : ({1, 2} : Finset (Gap w)) ⊆ core := by decide
  have fit0 : ∀ p ∈ ({1, 2} : Finset (Gap w)), p = 1 ∨
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord 1) := by
    unfold InsideTunnel
    cases first <;> decide
  obtain ⟨left, compare, _⟩ := (exists_extension_iff_slots old absent0 turn0 coreSubset).mpr
    ⟨_, _, InsertionSlots.tightAround old absent0 (by decide : (1 : Gap w) ∈ core) port0 fit0⟩

  have absent4 : (4 : Gap w) ∉ insert 0 core := by decide
  have turn4 : EnclosingTurns (insert 0 core) 4 w.get := by unfold EnclosingTurns IncidentCut; decide
  have port4 : ∀ j, IncidentCut (insert 0 core) 4 j → portColumn 4 j = 3 := by
    unfold IncidentCut portColumn
    decide
  have m2 : (2 : Gap w) ∈ core := by decide
  have m3 : (3 : Gap w) ∈ core := by decide
  have inside : InsideTunnel (coordinateInterval old.coord 2) (coordinateInterval old.coord 3) := by
    unfold InsideTunnel
    cases first <;> decide
  have fit4 : ∀ p ∈ ({2, 3} : Finset (Gap w)), p = 3 ∨
      InsideTunnel (coordinateInterval left.coord p) (coordinateInterval left.coord 3) := by
    intro p pm
    rcases (show ∀ p : Gap w, p ∈ ({2, 3} : Finset (Gap w)) → p = 2 ∨ p = 3 from by decide) p pm with rfl | rfl
    · exact Or.inr ⟨(compare m3 m2).mpr inside.1, (compare m2 m3).mpr inside.2⟩
    · exact Or.inl rfl
  have leftSubset : ({2, 3} : Finset (Gap w)) ⊆ insert 0 core := by decide
  obtain ⟨all, _, _⟩ := (exists_extension_iff_slots left absent4 turn4 leftSubset).mpr
    ⟨_, _, InsertionSlots.tightAround left absent4 (Finset.mem_insert_of_mem m3) port4 fit4⟩
  obtain ⟨layout, _⟩ := all.complete (show ∀ p : Gap w, p ∈ insert 4 (insert 0 core) by decide)
  exact (flatFoldable_iff_tunnelWallOrder first w.get).mpr ⟨layout⟩

end MapFolding.BlockedSublevelExample

namespace MapFolding.ReducedReversedCeilingExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly StackAssembly TunnelInsertion TunnelWallOrder

private abbrev w : List Junction := [.west, .east, .south, .north, .west, .east]
private def x : WordPoint w → Nat := ([3, 7, 0, 1, 2, 16, 8, 10] : List Nat).get
private def h : RunIndex w → Nat := ([1, 3, 0, 4, 2] : List Nat).get
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem injective : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev segment := gapSegment order injective
private noncomputable abbrev retained := sublevelColumns (order := order) (injective := injective) (segment 1)

private theorem compared {p q : Gap w} (low : h (gapRun w p) ≤ h (gapRun w q))
    (ov : GapOverlap x p q) : (segment p).Within (segment q) :=
  Within.of_overlap (by simpa only [segment, Segment.height, gapSegment_height] using low) ov

/-- Even after contracting equal turn pairs, a sublevel can have an
exterior port that prevents the highest gap from enclosing the order. -/
theorem checked_and_no_root_enclosure :
    check (drawWord x h) = true ∧ TurnContraction.NoEqualTurnPair w ∧
      ¬ (∃ out : SublevelWallOrder order injective false (segment 1), out.Encloses 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro ⟨left, right, east, eq⟩
    have absent : ∀ i : Fin 5, w[i.val]? ≠ w[i.val+1]? := by decide
    have atLeft : left.length < 5 := by
      have := congrArg List.length eq
      simp [w] at this
      omega
    apply absent ⟨left.length, atLeft⟩
    have same := congrArg (fun l : List Junction => (l[left.length]?, l[left.length + 1]?)) eq
    simp at same
    exact same.1.trans same.2.symm
  · rintro ⟨out, root⟩
    have own2 : (segment 2).Within (segment 1) := compared (by decide) (by unfold GapOverlap; decide)
    have own3 : (segment 3).Within (segment 1) := compared (by decide) (by unfold GapOverlap; decide)
    have own4 : (segment 4).Within (segment 1) := compared (by decide) (by unfold GapOverlap; decide)
    have ov46 : GapOverlap x 4 6 := by unfold GapOverlap; decide
    have own46 : (segment 4).Within (segment 6) := compared (by decide) ov46
    have own6 : (segment 6).Within (segment 1) :=
      (own46.symm.mono (by simp only [segment, Segment.height, gapSegment_height]; decide)).trans own4
    have m1 : (1 : Gap w) ∈ retained := mem_sublevelColumns.mpr (Within.refl _)
    have m2 : (2 : Gap w) ∈ retained := mem_sublevelColumns.mpr own2
    have m3 : (3 : Gap w) ∈ retained := mem_sublevelColumns.mpr own3
    have m4 : (4 : Gap w) ∈ retained := mem_sublevelColumns.mpr own4
    have turn : InsideTunnel (coordinateInterval out.walls.coord 2) (coordinateInterval out.walls.coord 1) :=
      out.walls.step 1 ⟨m1, m2⟩
    have outside : ¬ RetainedCut retained (5 : Fin w.length) := by
      intro kept
      have below := (mem_sublevelColumns.mp kept.1).height_le
      simp only [segment, Segment.height, gapSegment_height] at below
      exact (by decide : ¬ h (gapRun w 5) ≤ h (gapRun w 1)) below
    have inside := root.inside own6 (by decide)
    have nested := out.nested own4 own6 ov46 (by decide)
    have freeLow := out.exposed outside (Or.inr rfl) own6 false 1 ⟨m1, m2⟩ rfl false
    have freeHigh := out.exposed outside (Or.inr rfl) own6 true 1 ⟨m1, m2⟩ rfl true
    change ¬ BetweenWalls (out.walls.coord (false, 1)) (out.walls.coord (false, 2))
      (out.walls.coord (false, 6)) at freeLow
    change ¬ BetweenWalls (out.walls.coord (true, 1)) (out.walls.coord (true, 2))
      (out.walls.coord (true, 6)) at freeHigh
    have ray2 := out.walls.step 2 ⟨m2, m3⟩
    have ray3 := out.walls.step 3 ⟨m3, m4⟩
    have width3 := out.walls.ordered 3 m3
    have width4 := out.walls.ordered 4 m4
    change BelowTunnel (coordinateInterval out.walls.coord 3) (coordinateInterval out.walls.coord 2) at ray2
    change BelowTunnel (coordinateInterval out.walls.coord 4) (coordinateInterval out.walls.coord 3) at ray3
    unfold InsideTunnel BelowTunnel coordinateInterval BetweenWalls at *
    omega

end MapFolding.ReducedReversedCeilingExample

namespace MapFolding.RemoteCeilingLinkExample

open GluingCandidate RayDiagram RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .west, .east, .east, .west]
private def x : WordPoint w → Nat := ![2, 4, 0, 7, 5, 6, 1, 3]
private def h : RunIndex w → Nat := ![3, 6, 0, 4, 2, 1, 5]
private def roof : Gap w := 1
private def turn : Fin w.length := 5

/-- A link on the attaching page can have a gap with no rising path
into the roof. -/
theorem remote_gap : ¬ ReachesRetainedCeiling x h roof turn.succ 3 := by
  rintro (touch | ⟨p, pg, pq, touch, rise⟩)
  · exact (by unfold GapOverlap; decide : ¬ GapOverlap x 3 roof) touch
  · have higher : ∀ p : Gap w, p ≠ roof → p ≠ turn.succ →
        GapOverlap x p roof → ¬ (h (gapRun w 3) < h (gapRun w p)) := by
      unfold GapOverlap
      decide +kernel
    exact higher p pg pq touch rise.height_lt

private theorem fits : NestedCeilingSlots x h roof turn := by
  have samePage : ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      k = 1 ∨ k = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro p pg pq contact
    apply Or.inl
    rcases contact with rfl | overlap
    · unfold GapOverlap
      decide
    · have touches : ∀ p : Gap w, p ≠ roof → p ≠ turn.succ →
          GapOverlap x p turn.succ → GapOverlap x p roof := by
        unfold GapOverlap
        decide +kernel
      exact touches p pg pq overlap
  · intro k old same
    rcases samePage k old same with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, .single ⟨by unfold GapOverlap; decide, by decide⟩⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inr (Or.inl (by unfold InGap; decide))⟩)
  · intro k old same away _
    rcases samePage k old same with rfl | rfl
    · exact (away rfl).elim
    · exact Or.inr ⟨1, by decide, Or.inl rfl, by decide, Or.inr (Or.inl (by unfold InGap; decide))⟩

theorem layout (first : Bool)
    (smaller : ∀ v : List Junction, drawingSize v < drawingSize w → CompatibleDrawingOrders v) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have ord : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
  have inj : Function.Injective h := by unfold Function.Injective; decide
  have checked : check (drawWord x h) = true := by decide +kernel
  have high : h (gapRun w turn.succ) < h (gapRun w roof) := by decide
  have lower : ∀ i : Gap w, i ≠ roof → i ≠ turn.succ →
      h (gapRun w i) < h (gapRun w turn.succ) := by decide
  have shape : TerminalBeneathCeiling x h roof turn.succ :=
    .of_interior_highest_of_slots ord inj (drawWord_stations_separate_of_check ord checked) checked
      ⟨by decide, by decide⟩ rfl (by decide) high lower fits
  exact shape.exists_layout ord inj checked high lower smaller first

end MapFolding.RemoteCeilingLinkExample

namespace MapFolding.CeilingAroundPortExample

open GluingCandidate RayDiagram RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .west, .west, .west]
private def x : WordPoint w → Nat := ![5, 6, 0, 4, 1, 3, 2]
private def h : RunIndex w → Nat := ![3, 5, 0, 1, 2, 4]

/-- The roof turn's other gap is higher than the terminal port, so the
slots directly inside the roof have no turn-band certificate. -/
theorem inner_roof_slots_unavailable : ¬ NestedCeilingSlots x h 1 4 := by
  intro fits
  have band := fits.bands 0 (by decide) (by decide)
  rcases band with ⟨same, _, _⟩ | ⟨_, _, path⟩ | ⟨_, away, _⟩
  · exact (by decide : (0 : Fin w.length).castSucc ≠ (1 : Gap w)) same
  · exact (by decide : ¬ (h (gapRun w 0) < h (gapRun w 4))) path.height_lt
  · exact away rfl

theorem shape : TerminalBeneathCeiling x h 1 5 := by
  have ord : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
  have inj : Function.Injective h := by unfold Function.Injective; decide
  have checked : check (drawWord x h) = true := by decide +kernel
  apply TerminalBeneathCeiling.of_interior_highest_of_placement (turn := 4)
    ord inj (drawWord_stations_separate_of_check ord checked) checked
    ⟨by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
  refine Or.inr (Or.inl ⟨Or.inl (by unfold GapOverlap; decide), ?_⟩)
  intro i ig iq ip ov
  have rises : ∀ i : Gap w, i ≠ 1 → i ≠ 5 → i ≠ 4 → GapOverlap x i 5 →
      RisingOverlap x h i 4 := by
    unfold RisingOverlap GapOverlap
    decide +kernel
  exact .single (rises i ig iq ip ov)

end MapFolding.CeilingAroundPortExample

namespace MapFolding.IsolatedRoofPortExample

open GluingCandidate RayDiagram RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .north, .west, .north, .west]
private def x : WordPoint w → Nat := ![5, 7, 0, 12, 13, 12, 3, 6]
private def h : RunIndex w → Nat := ![2, 4, 0, 1, 3]

private theorem separated (p : Gap w) (near : p = 5 ∨ Rising x h p 5) :
    PortSeparatedFromLink x h p 3 :=
  ⟨4, true, by decide, near, Or.inr (.single ⟨by unfold GapOverlap; decide, by decide⟩), Or.inl rfl⟩

theorem remote_gap : ¬ ReachesRetainedCeiling x h 1 6 4 := by
  have noStep : ∀ i : Gap w, ¬ RisingOverlap x h 4 i := by
    unfold RisingOverlap GapOverlap
    decide +kernel
  have noRise (i : Gap w) (path : Rising x h 4 i) : False := by
    induction path with
    | single edge => exact noStep _ edge
    | tail _ _ ih => exact ih
  rintro (overlap | ⟨i, _, _, _, path⟩)
  · exact (by unfold GapOverlap; decide : ¬ GapOverlap x 4 1) overlap
  · exact noRise i path

/-- Ray 4 separates the roof's port from turn 3. The direct geometric
exposure certificate does not apply. -/
theorem not_geometrically_exposed : ¬ GapExposesLink x h 2 3 := by
  rintro (through | ⟨l, _⟩ | ⟨l, _⟩ | ⟨_, _, _, ray, _⟩)
  · exact (by unfold InGap; decide : ¬ InGap x (markerPoint 3) 2) through
  · exact (by decide : ¬ (h (gapRun w 3) < h (gapRun w 2))) l.height_lt
  · exact (by decide : ¬ (h (gapRun w 2) < h (gapRun w 3))) l.height_lt
  · cases ray

theorem shape : TerminalBeneathCeiling x h 1 6 := by
  have ord : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
  have inj : Function.Injective h := by unfold Function.Injective; decide
  have checked : check (drawWord x h) = true := by decide +kernel
  apply TerminalBeneathCeiling.of_interior_highest_of_slots (turn := 5)
    ord inj (drawWord_stations_separate_of_check ord checked) checked
    ⟨by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
  have kinds : ∀ k : Fin w.length, k ≠ 5 → k.val % 2 = 1 → k = 1 ∨ k = 3 := by decide
  have path : Rising x h 2 5 := .single ⟨by unfold GapOverlap; decide, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i ig iq contact
    have overlap : ∀ i : Gap w, i ≠ 1 → i ≠ 6 →
        (i = 5 ∨ GapOverlap x i 6) → GapOverlap x i 1 := by
      unfold GapOverlap
      decide +kernel
    exact Or.inl (overlap i ig iq contact)
  · intro k old page
    rcases kinds k old page with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, path⟩
    · exact Or.inr (Or.inr ⟨by decide, by decide, Or.inl (separated 5 (Or.inl rfl))⟩)
  · intro k old page away _
    rcases kinds k old page with rfl | rfl
    · exact (away rfl).elim
    · exact Or.inr ⟨1, by decide, Or.inl rfl, by decide, Or.inl (separated 2 (Or.inr path))⟩

end MapFolding.IsolatedRoofPortExample

namespace MapFolding.RisingPortExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .west, .east, .west, .east, .north, .east]
private def x : WordPoint w → Nat := ![20, 21, 15, 23, 7, 24, 4, 14, 19, 18]
private def h : RunIndex w → Nat := ![4, 5, 3, 6, 2, 7, 1, 0]
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private theorem checked : check (drawWord x h) = true := by decide
private theorem stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
  drawWord_stations_separate_of_check order checked

private noncomputable abbrev seg := gapSegment order inj
private noncomputable abbrev sub (g : Gap w) :=
  sublevelColumns (order := order) (injective := inj) (seg g)
private abbrev level (p : Gap w) := h (gapRun w p)
private abbrev levels (g : Gap w) : Finset (Gap w) := Finset.univ.filter fun p => level p ≤ level g
private abbrev Reaches (g : Gap w) := ∀ p ∈ levels g, (seg p).Within (seg g)

private theorem heights (p : Gap w) : (seg p).height = level p := gapSegment_height order inj p

private theorem own4 : Reaches 4 := by
  intro p mem
  have which : ∀ p ∈ levels 4, p = 4 ∨ RisingOverlap x h p 4 := by
    unfold RisingOverlap GapOverlap
    decide
  rcases which p mem with rfl | rises
  · exact Within.refl _
  · exact Rising.within order inj (.single rises)

private theorem extend_reaches {g b : Gap w} (reach : Reaches b)
    (edge : RisingOverlap x h b g) (levelsEq : insert g (levels b) = levels g) : Reaches g := by
  intro p mem
  rcases Finset.mem_insert.mp (levelsEq.symm ▸ mem) with rfl | lower
  · exact Within.refl _
  · exact (reach p lower).trans (Rising.within order inj (.single edge))

private theorem own2 : Reaches 2 :=
  extend_reaches own4 ⟨by unfold GapOverlap; decide, by decide⟩ (by decide)
private theorem own0 : Reaches 0 :=
  extend_reaches own2 ⟨by unfold GapOverlap; decide, by decide⟩ (by decide)
private theorem own1 : Reaches 1 :=
  extend_reaches own0 ⟨by unfold GapOverlap; decide, by decide⟩ (by decide)
private theorem own3 : Reaches 3 :=
  extend_reaches own1 ⟨by unfold GapOverlap; decide, by decide⟩ (by decide)
private theorem own5 : Reaches 5 :=
  extend_reaches own3 ⟨by unfold GapOverlap; decide, by decide⟩ (by decide)

private theorem columns {g : Gap w} (reach : Reaches g) : sub g = levels g := by
  ext p
  rw [mem_sublevelColumns]
  exact ⟨fun own => by simpa only [levels, Finset.mem_filter, Finset.mem_univ, true_and, heights]
    using own.height_le, fun mem => reach p mem⟩

private theorem base_shape : CeilingDecomposition order inj (4 : Gap w) 4 := by
  apply CeilingDecomposition.of_forced_enclosures stations checked
  intro A
  obtain ⟨q, root⟩ := (gapSegment_bijective order inj).2 A.val.val.ofBelowHeight
  change seg q = A.val.val.ofBelowHeight at root
  have low : (seg q).height < (seg 4).height := by
    rw [root]
    exact (mem_belowHeight.mp A.val.val.runMem).2
  refine ⟨q, ?_, ?_⟩
  · intro r eq
    have same : r = q := gapSegment_injective order inj (eq.trans root.symm)
    subst r
    apply CeilingDecomposition.turns
    intro j left right
    apply Bool.eq_false_iff.mpr
    intro ray
    have unique : ∀ j : Fin w.length, (w.get j).switchWalls = true → j = 6 := by decide
    obtain rfl := unique j ray
    have h6 : (seg (6 : Gap w)).height = 1 := by simp only [heights]; decide
    have h7 : (seg (7 : Gap w)).height = 1 := by simp only [heights]; decide
    have h4 : (seg (4 : Gap w)).height = 2 := by simp only [heights]; decide
    have ge := left.height_le
    change (seg (6 : Gap w)).height ≤ (seg q).height at ge
    rw [h6] at ge
    have level : (seg q).height = 1 := by omega
    have same := gapSegment_injective order inj
      ((left.eq_of_height_eq checked (h6.trans level.symm)).trans
        (right.eq_of_height_eq checked (h7.trans level.symm)).symm)
    exact (by decide : (6 : Gap w) ≠ 7) same
  · intro j forced
    have cut := forced.1
    have noCut : ∀ j : Fin w.length,
        ¬ ((j.castSucc = 4 ∧ level j.succ < level 4) ∨
          (j.succ = 4 ∧ level j.castSucc < level 4)) := by decide
    have lowGap {p : Gap w} (mem : p ∈ strictLowerColumns order inj 4) : level p < level 4 := by
      simpa only [heights] using (mem_strictLowerColumns.mp mem).1
    exact (noCut j (cut.imp (fun m => ⟨m.1, lowGap m.2⟩) (fun m => ⟨m.1, lowGap m.2⟩))).elim

private theorem base_ports {j : Fin w.length} {p : Gap w}
    (leaves : ¬ RetainedCut (sub 4) j) (inc : GapIncident p j) (own : (seg p).Within (seg 4))
    (_ : UsesPage (sub 4) (j.val % 2)) :
    (x (markerPoint j) = (seg 4).spanLeft ∨ x (markerPoint j) = (seg 4).spanRight) ∨ (4 : Gap w) = p := by
  have which : ∀ (j : Fin w.length) (p : Gap w),
      ¬ RetainedCut (levels 4) j → GapIncident p j → p ∈ levels 4 → p = 4 ∨ j = 5 := by
    unfold RetainedCut GapIncident
    decide
  rcases which j p (columns own4 ▸ leaves) inc (columns own4 ▸ mem_sublevelColumns.mpr own) with rfl | rfl
  · exact Or.inr rfl
  · have reaches : (seg 4).spanLeft ≤ 4 := (span_bounds (own4 6 (by decide))).1
    obtain ⟨s, _, left⟩ := (seg 4).spanLeft_attained
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 s
    have lower : ∀ p : Gap w, 4 ≤ x (gapLeft w p) := by decide
    exact Or.inl (Or.inl (le_antisymm reaches (left ▸ lower p)).symm)


private theorem insertion {g b : Gap w} (base : Reaches b) (roof : Reaches g)
    (below : level b < level g) (next : insert g (levels b) = levels g)
    (fit : ExteriorPortsFit (levels b) g (FitsInBase order inj b b)) :
    CeilingOverSingleBase order inj g b b := by
  refine ⟨by simpa only [heights] using below, ?_, ?_⟩
  · change insert g (sub b) = sub g
    rw [columns base, columns roof, next]
  · change ExteriorPortsFit (sub b) g (FitsInBase order inj b b)
    rw [columns base]
    exact fit

private theorem insert2 : CeilingOverSingleBase order inj (2 : Gap w) 4 4 := by
  apply insertion own4 own2 (by decide) (by decide)
  intro j _ _ cut
  exact ((show ∀ j, ¬ IncidentCut (levels 4) 2 j by unfold IncidentCut; decide) j cut).elim

private theorem insert0 : CeilingOverSingleBase order inj (0 : Gap w) 2 2 := by
  apply insertion own2 own0 (by decide) (by decide)
  intro j _ _ cut
  exact ((show ∀ j, ¬ IncidentCut (levels 2) 0 j by unfold IncidentCut; decide) j cut).elim

/-- Gap 6 and the attaching gap 2 are disjoint, but gap 4
transmits the required containment comparison. -/
theorem rising_without_direct_overlap : Rising x h (6 : Gap w) 2 ∧ ¬ GapOverlap x 6 2 := by
  have first : RisingOverlap x h (6 : Gap w) 4 := ⟨by unfold GapOverlap; decide, by decide⟩
  have second : RisingOverlap x h (4 : Gap w) 2 := ⟨by unfold GapOverlap; decide, by decide⟩
  exact ⟨.tail (.single first) second, by unfold GapOverlap; decide⟩

private theorem phase1 : (seg (1 : Gap w)).VisibleGapsHaveSpanPhase order inj := by
  have bounds : ∀ p : Gap w, x (gapRight w p) ≤ 24 := by decide
  have span : (seg (1 : Gap w)).spanRight = 24 := by
    obtain ⟨s, _, right⟩ := (seg (1 : Gap w)).spanRight_attained
    obtain ⟨q, rfl⟩ := (gapSegment_bijective order inj).2 s
    exact le_antisymm (right.symm.trans_le (bounds q)) (span_bounds (own1 4 (by decide))).2
  have visibleSide : ∀ (z : Fin 25) (p : Gap w), p ∈ levels 1 →
      x (gapLeft w p) ≤ z.val → z.val ≤ x (gapRight w p) →
      (∀ q ∈ levels 1, x (gapLeft w q) ≤ z.val → z.val ≤ x (gapRight w q) → level q ≤ level p) →
      rightEndParity w p = 0 := by decide
  have spanSide : ∀ s : WordPoint w, x s = 24 → (s.val + 1) % 2 = 0 := by decide
  intro p own z lo hi visible s sr
  have pointBound := hi.trans (bounds p)
  have phase := visibleSide ⟨z, Nat.lt_succ_of_le pointBound⟩ p (columns own1 ▸ mem_sublevelColumns.mpr own)
    lo hi (fun q mem left right => visible q (own1 q mem) left right)
  exact (spanSide s (sr.trans span)).trans phase.symm

private theorem insert1 : CeilingOverSingleBase order inj (1 : Gap w) 0 0 := by
  apply CeilingOverSingleBase.of_visible_rising_turns stations checked (by simp only [heights]; decide)
    (by change insert 1 (sub 0) = sub 1; rw [columns own0, columns own1]; decide) phase1
  intro k p leaves inc own
  have which : ∀ (k : Fin w.length) (p : Gap w), ¬ RetainedCut (levels 1) k →
      GapIncident p k → p ∈ levels 0 →
      (w.get k).switchWalls = false ∧ (p = 2 ∨ p = 4 ∨ p = 6) := by
    unfold RetainedCut GapIncident
    decide
  obtain ⟨turn, atPort⟩ := which k p (columns own1 ▸ leaves) inc
    (columns own0 ▸ mem_sublevelColumns.mpr own)
  have next : RisingOverlap x h (2 : Gap w) 1 := ⟨by unfold GapOverlap; decide, by decide⟩
  refine ⟨turn, ?_⟩
  rcases atPort with rfl | rfl | rfl
  · exact .single next
  · exact .tail (.single ⟨by unfold GapOverlap; decide, by decide⟩) next
  · exact .tail rising_without_direct_overlap.1 next

private theorem insert3 : CeilingOverSingleBase order inj (3 : Gap w) 1 1 := by
  apply insertion own1 own3 (by decide) (by decide)
  intro j k p cut leaves inc mem side
  have which : ∀ (j k : Fin w.length) (p : Gap w),
      IncidentCut (levels 1) 3 j → ¬ RetainedCut (insert 3 (levels 1)) k →
      GapIncident p k → p ∈ levels 1 → j.val % 2 = k.val % 2 →
      (j = 2 ∧ p = 4) ∨ (j = 3 ∧ p = 6) := by
    unfold IncidentCut RetainedCut GapIncident
    decide
  rcases which j k p cut leaves inc mem side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨own1 4 mem, Or.inl (.single ⟨by unfold GapOverlap; decide, by decide⟩)⟩
  · exact Or.inr ⟨own1 6 mem, Or.inl (.single ⟨by unfold GapOverlap; decide, by decide⟩)⟩

private theorem allKept : ∀ k : Fin w.length, RetainedCut (levels 5) k := by
  unfold RetainedCut
  decide

private theorem insert5 : CeilingOverSingleBase order inj (5 : Gap w) 3 3 := by
  apply insertion own3 own5 (by decide) (by decide)
  intro _ k _ _ leaves _ _ _
  have all : insert 5 (levels 3) = levels 5 := by decide
  exact (leaves (all.symm ▸ allKept k)).elim

/-- The overlapping interior ceilings of WEWEWENE assemble over
one base while preserving the exterior port below gap 2. -/
theorem decomposition : CeilingDecomposition order inj (5 : Gap w) 5 :=
  .singleBase (.extend insert5 (.extend insert3 (.extend insert1 (.extend insert0 (.single insert2)))))
    (fun {_ _} => base_ports) base_shape

theorem flatFoldable : FlatFoldable (Assignment.fromJunctions false w.get) := by
  apply flatFoldable_of_maximal_sublevel_orders order inj stations checked
  intro g maximal
  have every : ∀ p : Gap w, p ∈ levels 5 := by decide
  have eq : g = 5 := gapSegment_injective order inj (maximal _ (own5 g (every g)))
  subst g
  obtain ⟨out, _⟩ := CeilingDecomposition.sublevelOrder stations checked 5 decomposition (by
    intro j _ leaves _ _ _
    exfalso
    apply leaves
    change RetainedCut (sub 5) j
    rw [columns own5]
    exact allKept j)
  exact ⟨out⟩

end MapFolding.RisingPortExample

namespace MapFolding.SecondCeilingPortExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.north, .west, .east, .east, .west]
private def x : WordPoint w → Nat := ![3, 12, 17, 11, 16, 2, 8]
private def h : RunIndex w → Nat := ![0, 4, 3, 1, 2]
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private theorem checked : check (drawWord x h) = true := by decide
private theorem stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
  drawWord_stations_separate_of_check order checked
private noncomputable abbrev seg := gapSegment order inj
private noncomputable abbrev sub (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
private abbrev level (p : Gap w) := h (gapRun w p)
private abbrev baseCols : Finset (Gap w) := {0, 1, 4, 5}

private theorem heights (p : Gap w) : (seg p).height = level p := gapSegment_height order inj p

private theorem compared {p q : Gap w} (low : level p ≤ level q) (overlap : GapOverlap x p q) :
    (seg p).Within (seg q) := Within.of_overlap (by simpa only [heights] using low) overlap

private theorem own4 (p : Gap w) (low : level p ≤ level 4) : (seg p).Within (seg 4) := by
  have which : ∀ p : Gap w, level p ≤ level 4 → p = 4 ∨ p = 0 ∨ p = 1 := by decide
  rcases which p low with rfl | rfl | rfl
  · exact Within.refl _
  all_goals exact compared (by decide) (by unfold GapOverlap; decide)

private theorem own5 (p : Gap w) (low : level p ≤ level 5) : (seg p).Within (seg 5) := by
  have which : ∀ p : Gap w, level p ≤ level 5 → p = 5 ∨ level p ≤ level 4 := by decide
  rcases which p low with rfl | old
  · exact Within.refl _
  · exact (own4 p old).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem own3 (p : Gap w) (notHighest : p ≠ 2) : (seg p).Within (seg 3) := by
  have which : ∀ p : Gap w, p ≠ 2 → p = 3 ∨ level p ≤ level 5 := by decide
  rcases which p notHighest with rfl | low
  · exact Within.refl _
  · have at4 : (seg 4).Within (seg 3) := compared (by decide) (by unfold GapOverlap; decide)
    have path : ConnectedBelow (seg 3).height (seg 5) (seg 4) :=
      (own5 4 (by decide)).symm.mono (by simp only [heights]; decide)
    exact (own5 p low).trans (path.trans at4)

private theorem own2 (p : Gap w) : (seg p).Within (seg 2) := by
  by_cases atTop : p = 2
  · exact atTop ▸ Within.refl _
  · exact (own3 p atTop).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem cols5 : sub 5 = baseCols := by
  have iffLow : ∀ p : Gap w, p ∈ baseCols ↔ level p ≤ level 5 := by decide
  ext p
  rw [mem_sublevelColumns, iffLow p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, own5 p⟩

private theorem cols3 : sub 3 = insert 3 baseCols := by
  have iffMem : ∀ p : Gap w, p ∈ insert 3 baseCols ↔ p ≠ 2 := by decide
  ext p
  rw [mem_sublevelColumns, iffMem p]
  refine ⟨fun own eq => ?_, own3 p⟩
  have low := own.height_le
  rw [eq, heights, heights] at low
  exact (by decide : ¬ level 2 ≤ level 3) low

private theorem spans5 : (seg (5 : Gap w)).spanLeft = 2 ∧ (seg (5 : Gap w)).spanRight = 17 := by
  have left : (seg (5 : Gap w)).spanLeft ≤ 2 := (span_bounds (Within.refl (seg 5))).1
  have right : 17 ≤ (seg (5 : Gap w)).spanRight := (span_bounds (own5 1 (by decide))).2
  obtain ⟨l, _, atL⟩ := (seg (5 : Gap w)).spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 l
  obtain ⟨r, _, atR⟩ := (seg (5 : Gap w)).spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order inj).2 r
  exact ⟨le_antisymm left ((show ∀ p : Gap w, 2 ≤ x (gapLeft w p) by decide) p |>.trans_eq atL),
    le_antisymm (atR.symm.trans_le ((show ∀ q : Gap w, x (gapRight w q) ≤ 17 by decide) q)) right⟩

private theorem base : CeilingDecomposition order inj (5 : Gap w) 5 := by
  apply CeilingDecomposition.of_compatible_attaching_turns stations checked
  intro p own j cut
  have pLow : level p ≤ level 5 := by simpa only [heights] using own.height_le
  have lower {q : Gap w} (qm : q ∈ strictLowerColumns order inj p) : level q < level p := by
    simpa only [heights] using (mem_strictLowerColumns.mp qm).1
  have endCut : ∀ (p : Gap w) (j : Fin w.length), level p ≤ level 5 →
      ((j.castSucc = p ∧ level j.succ < level p) ∨
        (j.succ = p ∧ level j.castSucc < level p)) → p = 5 ∧ j = 4 := by decide
  obtain ⟨rfl, rfl⟩ := endCut p j pLow
    (cut.imp (fun vm => ⟨vm.1, lower vm.2⟩) (fun vm => ⟨vm.1, lower vm.2⟩))
  exact Or.inl (Or.inl (spans5.1.symm))

/-- Gap 5 is locally highest below both ceilings, but it is disjoint
from the second ceiling, gap 3. -/
theorem no_common_maximum_rule :
    ¬ ∀ r, RetainedGapLocalMaximum x h 2 3 r → GapOverlap x r 3 := by
  intro maxima
  have localTop : RetainedGapLocalMaximum x h (2 : Gap w) 3 5 := by
    unfold RetainedGapLocalMaximum GapOverlap
    decide
  exact (show ¬ GapOverlap x (5 : Gap w) 3 by unfold GapOverlap; decide) (maxima _ localTop)

/-- The only relevant lower port of the top ceiling is gap 1, which
overlaps gap 3 directly. The base supplies the phase at its exterior
turns without a phase certificate for the entire second sublevel. -/
theorem decomposition : CeilingDecomposition order inj (2 : Gap w) 2 := by
  apply HasSecondCeilingWithRisingPorts.decomposition (q := 3) ?_ stations checked own2 (by decide) own3
  refine ⟨?_, 5, 5, by simp only [heights]; decide, ?_, base, Or.inl ⟨?_, Or.inr ⟨?_, 1, ?_⟩⟩⟩
  · intro j cut ne
    change IncidentCut (sub 3) 2 j at cut
    rw [cols3] at cut
    have which : ∀ j : Fin w.length, IncidentCut (insert 3 baseCols) 2 j → j = 1 ∨ j = 2 := by
      unfold IncidentCut
      decide
    rcases which j cut with rfl | rfl
    · exact .single ⟨by unfold GapOverlap; decide, by decide⟩
    · exact (ne (by decide)).elim
  · change insert 3 (sub 5) = sub 3
    rw [cols5, cols3]
  · intro j p leaves inc own page
    have which : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → UsesPage baseCols (j.val % 2) → j = 1 := by
      unfold UsesPage RetainedCut GapIncident
      decide
    obtain rfl := which j p (cols5 ▸ leaves) inc (cols5 ▸ mem_sublevelColumns.mpr own) (cols5 ▸ page)
    exact Or.inl (Or.inr spans5.2.symm)
  · unfold AdjacentHighestCeilings
    decide
  · intro j p leaves inc own _
    have which : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → rightEndParity w p = 1 := by
      unfold RetainedCut GapIncident
      decide
    exact which j p (cols5 ▸ leaves) inc (cols5 ▸ mem_sublevelColumns.mpr own)

end MapFolding.SecondCeilingPortExample

namespace MapFolding.SecondCeilingSeparatePageExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.east, .west, .west, .west]
private def x : WordPoint w → Nat := ![13, 14, 10, 12, 2, 18]
private def h : RunIndex w → Nat := ![3, 0, 1, 2, 4]
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private theorem checked : check (drawWord x h) = true := by decide
private noncomputable abbrev seg := gapSegment order inj
private noncomputable abbrev sub (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
private abbrev level (p : Gap w) := h (gapRun w p)
private abbrev baseCols : Finset (Gap w) := {1, 2, 3}

private theorem heights (p : Gap w) : (seg p).height = level p := gapSegment_height order inj p

private theorem compared {p q : Gap w} (low : level p ≤ level q) (overlap : GapOverlap x p q) :
    (seg p).Within (seg q) := Within.of_overlap (by simpa only [heights] using low) overlap

private theorem baseOwns (p : Gap w) (low : level p ≤ level 3) : (seg p).Within (seg 3) := by
  have which : ∀ p : Gap w, level p ≤ level 3 → p = 1 ∨ p = 2 ∨ p = 3 := by decide
  rcases which p low with rfl | rfl | rfl
  · exact compared (by decide) (by unfold GapOverlap; decide)
  · exact compared (by decide) (by unfold GapOverlap; decide)
  · exact Within.refl _

private theorem secondOwns (p : Gap w) (ne : p ≠ 4) : (seg p).Within (seg 0) := by
  have which : ∀ p : Gap w, p ≠ 4 → p = 0 ∨ level p ≤ level 3 := by decide
  rcases which p ne with rfl | low
  · exact Within.refl _
  have reaches : ConnectedBelow (seg 0).height (seg 3) (seg 1) :=
    (baseOwns 1 (by decide)).symm.mono (by simp only [heights]; decide)
  exact (baseOwns p low).trans (reaches.trans (compared (by decide) (by unfold GapOverlap; decide)))

private theorem highestOwns (p : Gap w) : (seg p).Within (seg 4) := by
  by_cases eq : p = 4
  · exact eq ▸ Within.refl _
  · exact (secondOwns p eq).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem columnsBase : sub 3 = baseCols := by
  have iffLow : ∀ p : Gap w, p ∈ baseCols ↔ level p ≤ level 3 := by decide
  ext p
  rw [mem_sublevelColumns, iffLow p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, baseOwns p⟩

private theorem columnsSecond : sub 0 = insert 0 baseCols := by
  have iffMem : ∀ p : Gap w, p ∈ insert 0 baseCols ↔ p ≠ 4 := by decide
  ext p
  rw [mem_sublevelColumns, iffMem p]
  refine ⟨fun own eq => ?_, secondOwns p⟩
  have low := own.height_le
  rw [eq, heights, heights] at low
  exact (by decide : ¬ level 4 ≤ level 0) low

private theorem baseSpan : (seg (3 : Gap w)).spanLeft = 2 ∧ (seg (3 : Gap w)).spanRight = 14 := by
  have left : (seg (3 : Gap w)).spanLeft ≤ 2 := (span_bounds (Within.refl (seg 3))).1
  have right : 14 ≤ (seg (3 : Gap w)).spanRight := (span_bounds (baseOwns 1 (by decide))).2
  obtain ⟨l, _, atL⟩ := (seg (3 : Gap w)).spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 l
  obtain ⟨r, own, atR⟩ := (seg (3 : Gap w)).spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order inj).2 r
  have qLow : level q ≤ level 3 := by simpa only [heights] using own.height_le
  exact ⟨le_antisymm left ((show ∀ p : Gap w, 2 ≤ x (gapLeft w p) by decide) p |>.trans_eq atL),
    le_antisymm (atR.symm.trans_le ((show ∀ q : Gap w, level q ≤ level 3 →
      x (gapRight w q) ≤ 14 by decide) q qLow)) right⟩

/-- The port below the highest ceiling has no rising path to the second. -/
theorem no_rising_path : ¬ Rising x h (3 : Gap w) 0 := by
  intro path
  rcases path with edge | ⟨path, edge⟩
  · exact (by unfold GapOverlap; decide : ¬ GapOverlap x (3 : Gap w) 0) edge.1
  · have earlier := Rising.height_lt path
    have later := edge.2
    have absent : ∀ p : Gap w, ¬ (level 3 < level p ∧ level p < level 0) := by decide
    exact absent _ ⟨earlier, later⟩

/-- The two terminal ceilings attach to the base on opposite pages. -/
theorem decomposition : CeilingDecomposition order inj (4 : Gap w) 4 := by
  apply HasSecondCeilingWithSeparatePages.decomposition (q := 0) ?_ highestOwns (by decide) secondOwns
  refine ⟨3, 3, by simp only [heights]; decide, ?_, .turns (fun j _ _ => ?_), ?_, ?_⟩
  · change insert 0 (sub 3) = sub 0
    rw [columnsBase, columnsSecond]
  · exact (show ∀ j : Fin w.length, (w.get j).switchWalls = false by decide) j
  · intro j p leaves inc own _
    have which : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → j = 0 ∨ j = 3 := by
      unfold RetainedCut GapIncident
      decide
    rcases which j p (columnsBase ▸ leaves) inc (columnsBase ▸ mem_sublevelColumns.mpr own) with rfl | rfl
    · exact Or.inl (Or.inr baseSpan.2.symm)
    · exact Or.inl (Or.inl baseSpan.1.symm)
  · change ∀ j k, IncidentCut (sub 3) 0 j → IncidentCut (sub 0) 4 k → j.val % 2 ≠ k.val % 2
    rw [columnsBase, columnsSecond]
    unfold IncidentCut
    decide

end MapFolding.SecondCeilingSeparatePageExample

namespace MapFolding.SecondCeilingEnclosingPortExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.west, .east, .east, .east, .east, .west]
private def x : WordPoint w → Nat := ![6, 8, 1, 4, 3, 7, 0, 5]
private def h : RunIndex w → Nat := ![3, 6, 5, 4, 2, 0, 1]
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
private noncomputable abbrev sub (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
private abbrev level (p : Gap w) := h (gapRun w p)
private abbrev baseCols : Finset (Gap w) := {0, 3, 4, 5, 6}

theorem checked : check (drawWord x h) = true := by decide

private theorem heights (p : Gap w) : (seg p).height = level p := gapSegment_height order inj p

private theorem compared {p q : Gap w} (lo : level p ≤ level q) (ov : GapOverlap x p q) :
    (seg p).Within (seg q) := Within.of_overlap (by simpa only [heights] using lo) ov

private theorem baseOwns (p : Gap w) (lo : level p ≤ level 3) : (seg p).Within (seg 3) := by
  have cases : ∀ p : Gap w, level p ≤ level 3 → p = 0 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by decide
  rcases cases p lo with rfl | rfl | rfl | rfl | rfl
  · have join : (seg 4).Within (seg 0) := compared (by decide) (by unfold GapOverlap; decide)
    have path : ConnectedBelow (seg 3).height (seg 0) (seg 4) :=
      join.symm.mono (by simp only [heights]; decide)
    exact path.trans (compared (by decide) (by unfold GapOverlap; decide))
  · exact Within.refl _
  all_goals exact compared (by decide) (by unfold GapOverlap; decide)

private theorem secondOwns (p : Gap w) (ne : p ≠ 1) : (seg p).Within (seg 2) := by
  have cases : ∀ p : Gap w, p ≠ 1 → p = 2 ∨ level p ≤ level 3 := by decide
  rcases cases p ne with rfl | lo
  · exact Within.refl _
  · exact (baseOwns p lo).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem highestOwns (p : Gap w) : (seg p).Within (seg 1) := by
  by_cases eq : p = 1
  · exact eq ▸ Within.refl _
  · exact (secondOwns p eq).trans (compared (by decide) (by unfold GapOverlap; decide))

private theorem columnsBase : sub 3 = baseCols := by
  have iffLow : ∀ p : Gap w, p ∈ baseCols ↔ level p ≤ level 3 := by decide
  ext p
  rw [mem_sublevelColumns, iffLow p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, baseOwns p⟩

private theorem columnsSecond : sub 2 = insert 2 baseCols := by
  have iffMem : ∀ p : Gap w, p ∈ insert 2 baseCols ↔ p ≠ 1 := by decide
  ext p
  rw [mem_sublevelColumns, iffMem p]
  refine ⟨fun own eq => ?_, secondOwns p⟩
  have lo := own.height_le
  rw [eq, heights, heights] at lo
  exact (by decide : ¬ level 1 ≤ level 2) lo

private theorem rightSpan : (seg (3 : Gap w)).spanRight = 8 := by
  have lower : 8 ≤ (seg (3 : Gap w)).spanRight := (span_bounds (baseOwns 0 (by decide))).2
  obtain ⟨edge, _, atRight⟩ := (seg (3 : Gap w)).spanRight_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 edge
  exact le_antisymm (atRight.symm.trans_le ((show ∀ p : Gap w, x (gapRight w p) ≤ 8 by decide) p)) lower

/-- The highest ceiling's port at gap 0 does not rise to the second ceiling. -/
theorem no_rising_path : ¬ Rising x h (0 : Gap w) 2 := by
  intro path
  obtain ⟨p, step, rest⟩ := Relation.TransGen.head'_iff.mp path
  have bound : level p ≤ level 2 :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp rest).elim
      (fun eq => eq ▸ le_rfl) (fun path => (Rising.height_lt path).le)
  have noStep : ∀ p : Gap w, level p ≤ level 2 → ¬ RisingOverlap x h 0 p := by
    unfold RisingOverlap GapOverlap
    decide
  exact noStep p bound step

/-- Both turns use page zero. The second ceiling attaches to gap 3,
which is the base's enclosing tunnel. -/
theorem decomposition : CeilingDecomposition order inj (1 : Gap w) 1 := by
  apply HasSecondCeilingWithFittingPorts.decomposition (q := 2) ?_ highestOwns (by decide) secondOwns
  refine ⟨3, 3, by simp only [heights]; decide, ?_, .turns (fun j _ _ => ?_), ?_, ?_⟩
  · change insert 2 (sub 3) = sub 2
    rw [columnsBase, columnsSecond]
  · exact (show ∀ j : Fin w.length, (w.get j).switchWalls = false by decide) j
  · intro j p leaves inc own _
    have which : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → j = 0 ∨ p = 3 := by
      unfold RetainedCut GapIncident
      decide
    rcases which j p (columnsBase ▸ leaves) inc (columnsBase ▸ mem_sublevelColumns.mpr own) with rfl | rfl
    · exact Or.inl (Or.inr rightSpan.symm)
    · exact Or.inr rfl
  · intro j k cut _ _ _
    have anchor : ∀ j : Fin w.length, IncidentCut baseCols 2 j → portColumn 2 j = 3 := by
      unfold IncidentCut portColumn
      decide
    exact Or.inr (Or.inr (anchor j (columnsBase ▸ cut)).symm)

end MapFolding.SecondCeilingEnclosingPortExample

namespace MapFolding.DisjointCeilingOrderExample

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting ComponentAssembly TunnelInsertion

private abbrev w : List Junction := [.east, .west, .east, .east, .east, .east]
private def x : WordPoint w → Nat := ![6, 9, 0, 3, 1, 7, 5, 8]
private def h : RunIndex w → Nat := ![5, 0, 6, 4, 3, 2, 1]
private theorem order : WordDrawingOrder x h := ⟨by decide, by decide, by decide⟩
private theorem inj : Function.Injective h := by unfold Function.Injective; decide
private noncomputable abbrev seg := gapSegment order inj
private noncomputable abbrev sub (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
private abbrev level (p : Gap w) := h (gapRun w p)
private abbrev baseCols : Finset (Gap w) := {1, 3, 4, 5, 6}

theorem checked : check (drawWord x h) = true := by decide

private theorem heights (p : Gap w) : (seg p).height = level p := gapSegment_height order inj p

private theorem compared {p q : Gap w} (lo : level p ≤ level q) (ov : GapOverlap x p q) :
    (seg p).Within (seg q) := Within.of_overlap (by simpa only [heights] using lo) ov

private theorem baseOwns (p : Gap w) (lo : level p ≤ level 3) : (seg p).Within (seg 3) := by
  have cases : ∀ p : Gap w, level p ≤ level 3 → p = 1 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by decide
  have from4 : (seg 4).Within (seg 3) := compared (by decide) (by unfold GapOverlap; decide)
  rcases cases p lo with rfl | rfl | rfl | rfl | rfl
  · exact compared (by decide) (by unfold GapOverlap; decide)
  · exact Within.refl _
  · exact from4
  all_goals exact (compared (q := 4) (by decide) (by unfold GapOverlap; decide)).trans from4

private theorem secondOwns (p : Gap w) (ne : p ≠ 2) : (seg p).Within (seg 0) := by
  have cases : ∀ p : Gap w, p ≠ 2 → p = 0 ∨ level p ≤ level 3 := by decide
  rcases cases p ne with rfl | lo
  · exact Within.refl _
  have path : ConnectedBelow (seg 0).height (seg 3) (seg 1) :=
    (baseOwns 1 (by decide)).symm.mono (by simp only [heights]; decide)
  exact (baseOwns p lo).trans (path.trans (compared (by decide) (by unfold GapOverlap; decide)))

private theorem highestOwns (p : Gap w) : (seg p).Within (seg 2) := by
  by_cases near : p = 2
  · exact near ▸ Within.refl _
  have path : ConnectedBelow (seg 2).height (seg 0) (seg 1) :=
    (secondOwns 1 (by decide)).symm.mono (by simp only [heights]; decide)
  exact (secondOwns p near).trans (path.trans (compared (by decide) (by unfold GapOverlap; decide)))

private theorem columnsBase : sub 3 = baseCols := by
  have iffLow : ∀ p : Gap w, p ∈ baseCols ↔ level p ≤ level 3 := by decide
  ext p
  rw [mem_sublevelColumns, iffLow p]
  exact ⟨fun own => by simpa only [heights] using own.height_le, baseOwns p⟩

private theorem columnsSecond : sub 0 = insert 0 baseCols := by
  have iffMem : ∀ p : Gap w, p ∈ insert 0 baseCols ↔ p ≠ 2 := by decide
  ext p
  rw [mem_sublevelColumns, iffMem p]
  refine ⟨fun own eq => ?_, secondOwns p⟩
  have lo := own.height_le
  rw [eq, heights, heights] at lo
  exact (by decide : ¬ level 2 ≤ level 0) lo

private theorem baseSpan : (seg (3 : Gap w)).spanLeft = 0 ∧ (seg (3 : Gap w)).spanRight = 9 := by
  have bounds := span_bounds (baseOwns 1 (by decide))
  have left : (seg (3 : Gap w)).spanLeft = 0 := Nat.eq_zero_of_le_zero bounds.1
  obtain ⟨edge, _, atRight⟩ := (seg (3 : Gap w)).spanRight_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order inj).2 edge
  exact ⟨left, le_antisymm (atRight.symm.trans_le ((show ∀ p : Gap w, x (gapRight w p) ≤ 9 by decide) p))
    bounds.2⟩

/-- The page-zero port of the highest ceiling is the base enclosure.
Its walls cannot rise from that enclosure to the second ceiling's port. -/
theorem forward_ports_fail :
    portColumn (2 : Gap w) (2 : Fin w.length) = 3 ∧
    portColumn (0 : Gap w) (0 : Fin w.length) = 1 ∧
    ¬ Rising x h (3 : Gap w) 1 := by
  refine ⟨by decide, by decide, fun path => ?_⟩
  exact (by decide : ¬ level 3 < level 1) (Rising.height_lt path)

/-- The disjoint ceilings admit an assembly with the base enclosure
serving the same-page turns in the reverse insertion order. -/
theorem decomposition : ∃ a, CeilingDecomposition order inj (2 : Gap w) a := by
  apply disjoint_ceilings_decompose_over_exposed_base (q := 0) (b := 3) (a := 3)
    checked (by decide) (by unfold GapOverlap; decide) highestOwns (by decide) secondOwns
    (by simp only [heights]; decide)
  · change insert 0 (sub 3) = sub 0
    rw [columnsBase, columnsSecond]
  · exact .turns (fun j _ _ => (show ∀ j : Fin w.length, (w.get j).switchWalls = false by decide) j)
  · intro j p leaves inc own _
    have cases : ∀ (j : Fin w.length) (p : Gap w), ¬ RetainedCut baseCols j →
        GapIncident p j → p ∈ baseCols → j = 0 ∨ j = 1 ∨ p = 3 := by
      unfold RetainedCut GapIncident
      decide
    rcases cases j p (columnsBase ▸ leaves) inc (columnsBase ▸ mem_sublevelColumns.mpr own) with
      rfl | rfl | rfl
    · exact Or.inl (Or.inr baseSpan.2.symm)
    · exact Or.inl (Or.inl baseSpan.1.symm)
    · exact Or.inr rfl

end MapFolding.DisjointCeilingOrderExample
