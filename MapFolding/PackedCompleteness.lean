import MapFolding.PackedClear
import MapFolding.PackedBalance

/-! Completeness of the gluing algorithm for fully labelled two-row
maps. Start from any static folding, minimize splits and containments,
and read a checked drawing from the resulting stack. -/

namespace MapFolding.RayDiagram.Sweep.Packed

open GluingCandidate List

variable {w : List Junction} {s : TunnelWallOrder false w.get}

/-- On the reduced words, every stack with the fewest splits and an
inclusion-minimal containment relation realizes the five span conditions
with its own leaf counts. No further change of stack is necessary. -/
theorem spans_of_minimum (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true) (noEW : ¬ [.east,.west] <:+: w)
    (minim : FewestSplits s) (small : MinimalContainments s) : Spans s (walk s) :=
  small.reduced.spans (forkFree_of_minimum head tail minim small)
    (supported_of_no_EW s head tail noEW)

/-- Refining the leaf walk to separate stations gives fixed horizontal
coordinates. The diagram can respect the nesting of this very stack. -/
theorem drawing_of_minimum (head : w.head?.any Junction.switchWalls = true)
    (tail : w.getLast?.any Junction.switchWalls = true) (noEW : ¬ [.east,.west] <:+: w)
    (minim : FewestSplits s) (small : MinimalContainments s) :
    let x := refineX s (walk s)
    ∃ h : RunIndex w → Nat, WordDrawingOrder x h ∧ Function.Injective h ∧
      RespectsTunnelNesting s x h ∧ check (drawWord x h) = true := by
  have placed := (spans_of_minimum head tail noEW minim small).placement
  exact placed.realize placed.acyclic

end MapFolding.RayDiagram.Sweep.Packed

namespace MapFolding.GluingCandidate

open RayDiagram.Sweep.Packed

/-- Each static flat folding gives acceptance by the cached gluing algorithm. -/
theorem solveAssignment_complete {n : Nat} (mv : Assignment (n + 1))
    (folded : FlatFoldable mv) : solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_EW ?_ mv folded
  intro w head tail noEW flat
  obtain ⟨old⟩ := (flatFoldable_iff_tunnelWallOrder false w.get).mp flat
  obtain ⟨s, minim, small⟩ := minimum_exists old
  exact (spans_of_minimum (by rw [head]; rfl) tail noEW minim small).solve

/-- The corresponding statement for words, with either initial seam. -/
theorem solveWordCached_complete (first : Bool) (w : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  simpa [solveAssignment, List.map_get_finRange] using
    solveAssignment_complete (Assignment.fromJunctions first w.get) folded

/-- A geometrically valid stack always admits a checked ray diagram. -/
theorem diagram_of_flatFoldable (first : Bool) (w : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    ∃ runs, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  (AcceptedGap.solveWordCached_iff_diagram w).mp (solveWordCached_complete first w folded)

end MapFolding.GluingCandidate
