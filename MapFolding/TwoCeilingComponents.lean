import MapFolding.TwoCeilingCuts
import MapFolding.CeilingCutRestriction
import MapFolding.WindowConnectivity

/-! Each side of a two-ceiling cut keeps the two original component roots. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- The two clipped ceilings retain the original nested overlap components. -/
def SliceRoots (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat)
    (bound : Nat) (onLeft : Bool) : Prop :=
    let runs := drawWord (fun p => 2 * x p) h
    let line := 2 * cut.left + 1
    let lo := if onLeft then 0 else line
    let hi := if onLeft then line else 2 * bound
    ∃ roof cap : Segment (slice runs lo hi),
      roof.height = h (gapRun w g) ∧ cap.height = h (gapRun w q) ∧
      (∀ s : Segment (slice runs lo hi), s.Within roof) ∧ (∀ s, s ≠ roof → s.Within cap)

/-- If all gaps other than the roof are in the second ceiling's
component, each clipped drawing keeps that enclosure. -/
theorem exists_slice_roots (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (withinRoof : ∀ p : Gap w, (gapSegment order inj p).Within (gapSegment order inj g))
    (withinCap : ∀ p : Gap w, p ≠ g → (gapSegment order inj p).Within (gapSegment order inj q))
    {bound : Nat} (within : ∀ p, x p ≤ bound) (onLeft : Bool) : cut.SliceRoots h bound onLeft := by
  unfold SliceRoots
  let y (p : WordPoint w) := 2 * x p
  let runs := drawWord y h
  let line := 2 * cut.left + 1
  let lo := if onLeft then 0 else line
  let hi := if onLeft then line else 2 * bound
  let doubled : WordDrawingOrder y h := doubled_drawing_order order
  let valid : RunConditions runs := RunConditions.of_check (doubled_drawing_checked checked)
  let old (p : Gap w) := gapSegment order inj p
  let new (p : Gap w) := gapSegment doubled inj p
  have height (p : Gap w) : (new p).height = (old p).height := by
    simp only [new, old, Segment.height, gapSegment_height]
  have inWindow (p : Gap w) (cross : x (gapLeft w p) ≤ cut.left ∧ cut.left < x (gapRight w p)) :
      max lo (new p).left < min hi (new p).right := by
    have right := within (gapRight w p)
    change max lo (2 * x (gapLeft w p)) < min hi (2 * x (gapRight w p))
    cases direction : onLeft <;> simp [lo, hi, line, direction] <;> omega
  let roof : InWindow runs lo hi := ⟨new g, inWindow g cut.insideFirst⟩
  let cap : InWindow runs lo hi := ⟨new q, inWindow q cut.insideSecond⟩
  have transport (p k : Gap w) : (new p).Within (new k) ↔ (old p).Within (old k) := by
    unfold Within
    rw [height]
    exact doubled_connectedBelow_iff order inj p k _
  refine ⟨clip valid roof, clip valid cap, ?_, ?_, ?_, ?_⟩
  · rw [clip_height]
    exact gapSegment_height doubled inj g
  · rw [clip_height]
    exact gapSegment_height doubled inj q
  · intro s
    obtain ⟨a, rfl⟩ := clip_surjective valid s
    obtain ⟨p, read⟩ := (gapSegment_bijective doubled inj).surjective a.val
    exact (within_clip_iff_of_window valid a roof).mpr (read ▸ (transport p g).mpr (withinRoof p))
  · intro s ne
    obtain ⟨a, rfl⟩ := clip_surjective valid s
    obtain ⟨p, read⟩ := (gapSegment_bijective doubled inj).surjective a.val
    have pg : p ≠ g := by
      intro eq
      subst p
      exact ne (congrArg (clip valid) (Subtype.ext read.symm))
    exact (within_clip_iff_of_window valid a cap).mpr (read ▸ (transport p q).mpr (withinCap p pg))

end MapFolding.ComponentAssembly.TwoCeilingCut
