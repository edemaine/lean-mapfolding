import MapFolding.RayFaceAccounting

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
