import MapFolding.TerminalRayCeiling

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

private theorem base_order (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 4), out.Encloses 4 := by
  refine CeilingDecomposition.sublevelOrder stations checked 4 base_shape ?_
  intro j p leaves inc own _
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

private theorem lower_ceiling_order (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 5), out.Encloses 5 := by
  obtain ⟨base, anchor⟩ := base_order first
  refine base.enclose_single_child anchor (by simp only [heights]; decide) ?_ ?_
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
    exact Or.inr ⟨own4 2 (by decide), Or.inl ⟨by unfold GapOverlap; decide, by decide⟩⟩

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

/-- The port at junction 3 remains exposed below the higher ceiling
although the lower ceiling overlaps it and its page has a retained ray. -/
theorem overlapping_ceilings (first : Bool) :
    ∃ out : SublevelWallOrder order inj first (seg 3), out.Encloses 3 := by
  obtain ⟨lower, anchor⟩ := lower_ceiling_order first
  refine lower.enclose_single_child anchor (by simp only [heights]; decide) ?_ ?_
  · change insert 3 (sub 5) = sub 3
    rw [cols5, cols3]
  · change ExteriorPortsFit (sub 5) 3 (FitsInBase order inj 5 5)
    rw [cols5]
    have allCuts : ∀ k : Fin w.length, RetainedCut (insert 3 (insert 5 baseCols)) k := by
      unfold RetainedCut
      decide
    exact fun {_ k _} _ leaves => (leaves (allCuts k)).elim

theorem flatFoldable : FlatFoldable (Assignment.fromJunctions false w.get) := by
  apply flatFoldable_of_maximal_sublevel_orders order inj stations checked
  intro g maximal
  have eq : g = 3 := gapSegment_injective order inj (maximal _ (own3 g))
  subst g
  obtain ⟨out, _⟩ := overlapping_ceilings false
  exact ⟨out⟩

end MapFolding.OverlappingCeilingExample
