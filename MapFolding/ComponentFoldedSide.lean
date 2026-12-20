import MapFolding.ComponentTurnForest

/-! The connection between diagram direction and folded side is constant
within a component whose internal junctions are all turns. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x)

/-- The folded side of the right endpoint of a gap, encoded by cut parity.
The left endpoint has the other parity. -/
def rightEndParity (word : List Junction) (g : Gap word) : Nat :=
  if goingRight word g.val then g.val % 2 else (g.val + 1) % 2

theorem rightEndParity_eq_of_turn {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    rightEndParity word j.castSucc = rightEndParity word j.succ := by
  have flip := travel_reverses_at_turn turn
  unfold rightEndParity
  rw [flip]
  cases goingRight word j.castSucc.val <;> simp
  omega

theorem rightEndParity_of_ray {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
    rightEndParity word (leftTunnelColumn word j) = j.val % 2 ∧
    rightEndParity word (rightTunnelColumn word j) = (j.val + 1) % 2 := by
  have dir := congrArg (fun r : RunIndex word => r.val % 2 == 0) (ray_same_run j ray).symm
  change goingRight word (j.val + 1) = goingRight word j.val at dir
  cases h : goingRight word j.val <;>
    simp [leftTunnelColumn, rightTunnelColumn, rightEndParity, h, dir]
  omega

/-- Among the two endpoints of an incident gap, the right one has
the parity encoded by `rightEndParity`. -/
theorem right_end_iff_parity {j : Fin word.length} {g : Gap word} (incident : GapIncident g j) :
    gapRight word g = markerPoint j ↔ rightEndParity word g = j.val % 2 := by
  rcases incident with rfl | rfl
  · cases dir : goingRight word j.val <;>
      simp [gapRight, rightEndParity, dir, markerPoint, Fin.ext_iff]
    omega
  · cases dir : goingRight word (j.val + 1) <;>
      simp [gapRight, rightEndParity, dir, markerPoint, Fin.ext_iff]
    all_goals omega

/-- A cut incident to a gap is at one of its two geometric endpoints. -/
theorem incident_end {j : Fin word.length} {g : Gap word} (incident : GapIncident g j) :
    gapLeft word g = markerPoint j ∨ gapRight word g = markerPoint j := by
  rcases incident with rfl | rfl
  · cases dir : goingRight word j.val <;>
      simp [gapLeft, gapRight, dir, markerPoint, Fin.ext_iff]
  · cases dir : goingRight word (j.val + 1) <;>
      simp [gapLeft, gapRight, dir, markerPoint, Fin.ext_iff]

namespace Blocks

variable {i : Fin (blocks.boundaries + 1)}

private theorem exists_common_value {α : Type*} {p : α → Prop} (f : α → Nat)
    (same : ∀ a b, p a → p b → f a = f b) : ∃ v, ∀ a, p a → f a = v := by
  by_cases hit : ∃ a, p a
  · obtain ⟨a, ha⟩ := hit
    exact ⟨f a, fun b hb => same b a hb ha⟩
  · exact ⟨0, fun a ha => (hit ⟨a, ha⟩).elim⟩

/-- Extend a component's right-end parity across the word and record
its constant values to the left and right. -/
theorem exists_right_end_state_with_boundary_phases
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ state : Gap word → Nat,
      (∀ g ∈ blocks.columns i, state g = rightEndParity word g) ∧
      (∀ j, ¬ RetainedCut (blocks.columns i) j → state j.castSucc = state j.succ) ∧
      (∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
        blocks.index (rightTunnelColumn word j) = i → ∀ g, blocks.index g < i →
        state g = (j.val + 1) % 2) ∧
      (∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
        blocks.index (leftTunnelColumn word j) = i → ∀ g, i < blocks.index g →
        state g = j.val % 2) := by
  have aligned {j k : Fin word.length} (hj : blocks.index j.castSucc ≠ blocks.index j.succ)
      (hk : blocks.index k.castSucc ≠ blocks.index k.succ)
      (same : blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∨
        blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)) :
      j.val % 2 = k.val % 2 := by
    obtain ⟨rayJ, _, a, jl, jr, _⟩ := blocks.atBoundary j hj
    obtain ⟨rayK, _, b, kl, kr, _⟩ := blocks.atBoundary k hk
    rw [jl, jr, kl, kr] at same
    have eq : a = b := by
      rcases same with h | h
      · exact Fin.castSucc_injective _ h
      · exact Fin.succ_injective _ h
    subst b
    exact (RayStationStack.aligned_agree order injective stations checked rayJ rayK
      (blocks.eq_marker_of_same_interface hj hk (jl.trans kl.symm) (jr.trans kr.symm))).2
  obtain ⟨left, atLeft⟩ := exists_common_value (fun j : Fin word.length => (j.val + 1) % 2)
    (p := fun j => blocks.index j.castSucc ≠ blocks.index j.succ ∧
      blocks.index (rightTunnelColumn word j) = i) (by
        intro j k hj hk
        have parity := aligned hj.1 hk.1 (Or.inr (hj.2.trans hk.2.symm))
        omega)
  obtain ⟨right, atRight⟩ := exists_common_value (fun j : Fin word.length => j.val % 2)
    (p := fun j => blocks.index j.castSucc ≠ blocks.index j.succ ∧
      blocks.index (leftTunnelColumn word j) = i)
    (fun _ _ hj hk => aligned hj.1 hk.1 (Or.inl (hj.2.trans hk.2.symm)))
  let parity (g : Gap word) :=
    if blocks.index g < i then left else if i < blocks.index g then right else rightEndParity word g
  refine ⟨parity, fun g hg => ?_, (fun j leaves => ?_), ?_, ?_⟩
  · simp [parity, ← blocks.mem_columns.mp hg]
  · by_cases same : blocks.index j.castSucc = blocks.index j.succ
    · by_cases here : blocks.index j.castSucc = i
      · have there := same.symm.trans here
        exact (leaves ⟨blocks.mem_columns.mpr here.symm, blocks.mem_columns.mpr there.symm⟩).elim
      · rcases lt_or_gt_of_ne here with lt | gt
        · simp [parity, lt, ← same]
        · simp [parity, gt, gt.not_gt, ← same]
    · obtain ⟨ray, _, b, indexLeft, indexRight, _⟩ := blocks.atBoundary j same
      have ends := rightEndParity_of_ray ray
      have ordered : b.castSucc < b.succ := Nat.lt_succ_self _
      have eqEnds : parity (leftTunnelColumn word j) = parity (rightTunnelColumn word j) := by
        by_cases l : b.castSucc = i
        · have ir : i < b.succ := l ▸ ordered
          have value := atRight j ⟨same, indexLeft.trans l⟩
          simp [parity, indexLeft, indexRight, l, ir, ir.not_gt, ends.1, value]
        · by_cases r : b.succ = i
          · have li : b.castSucc < i := r ▸ ordered
            have value := atLeft j ⟨same, indexRight.trans r⟩
            simp [parity, indexLeft, indexRight, r, li, ends.2, value]
          · by_cases before : b.succ < i
            · have lb := ordered.trans before
              simp [parity, indexLeft, indexRight, before, lb]
            · have il : i < b.castSucc := by
                simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at l r before ⊢
                omega
              have ir := il.trans ordered
              simp [parity, indexLeft, indexRight, il, ir, il.not_gt, ir.not_gt]
      cases h : goingRight word j.val
      · simpa [leftTunnelColumn, rightTunnelColumn, h] using eqEnds.symm
      · simpa [leftTunnelColumn, rightTunnelColumn, h] using eqEnds
  · intro j crosses enters p before
    exact (ite_eq_left before).trans (atLeft j ⟨crosses,enters⟩).symm
  · intro j crosses exits p after
    have eq : parity p = right := by simp [parity,after,after.not_gt]
    exact eq.trans (atRight j ⟨crosses,exits⟩).symm

/-- Extend the right-end parity of a component over the whole word.
Only cuts retained by that component can change the extended state. -/
theorem exists_right_end_state
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ state : Gap word → Nat,
      (∀ g ∈ blocks.columns i, state g = rightEndParity word g) ∧
      (∀ j, ¬ RetainedCut (blocks.columns i) j → state j.castSucc = state j.succ) := by
  obtain ⟨state,inside,unchanged,_,_⟩ :=
    blocks.exists_right_end_state_with_boundary_phases (i := i) order injective stations checked
  exact ⟨state,inside,unchanged⟩

/-- On a consecutive portion of the word, a component whose retained
cuts are turns has a constant right-end parity. Rays crossing the same
interface agree across separate visits to the component. -/
theorem exists_right_end_parity_on_interval (lo hi : Gap word)
    (turns : ∀ j, lo ≤ j.castSucc → j.succ ≤ hi →
      RetainedCut (blocks.columns i) j → (word.get j).switchWalls = false)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ v, ∀ g, lo ≤ g → g ≤ hi → g ∈ blocks.columns i → rightEndParity word g = v := by
  obtain ⟨parity, inside, outside⟩ := blocks.exists_right_end_state (i := i) order injective stations checked
  have step (j : Fin word.length) (lower : lo ≤ j.castSucc) (upper : j.succ ≤ hi) :
      parity j.castSucc = parity j.succ := by
    by_cases kept : RetainedCut (blocks.columns i) j
    · rw [inside _ kept.1, inside _ kept.2]
      exact rightEndParity_eq_of_turn (turns j lower upper kept)
    · exact outside j kept
  have constant (g : Gap word) : lo ≤ g → g ≤ hi → parity lo = parity g := by
    induction g using Fin.induction with
    | zero =>
      intro lower _
      rw [le_antisymm lower (Fin.zero_le lo)]
    | succ j ih =>
      intro lower upper
      by_cases eq : lo = j.succ
      · rw [eq]
      · have different := Fin.val_injective.ne eq
        have prev : lo ≤ j.castSucc := by
          change lo.val ≤ j.val + 1 at lower
          change lo.val ≠ j.val + 1 at different
          exact show lo.val ≤ j.val by omega
        exact (ih prev ((Fin.castSucc_le_succ j).trans upper)).trans (step j prev upper)
  refine ⟨parity lo, fun g lower upper hg => ?_⟩
  exact (inside g hg).symm.trans (constant g lower upper).symm

/-- The right endpoints of all gaps in a turn-only component have the
same folded side. -/
theorem exists_right_end_parity (turns : blocks.InternalTurns i)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) :
    ∃ v, ∀ g ∈ blocks.columns i, rightEndParity word g = v := by
  obtain ⟨v, phase⟩ := blocks.exists_right_end_parity_on_interval 0 (Fin.last word.length)
    (fun j _ _ => turns j) order injective stations checked
  exact ⟨v, fun g => phase g (Fin.zero_le g) (Fin.le_last g)⟩

end Blocks

/-- Equal-parity cuts incident to gaps with equal right-end parity
use the same geometric ends of the gaps. -/
theorem same_end_of_equal_right_end_parity
    {j k : Fin word.length} {a b : Gap word} (ja : GapIncident a j) (kb : GapIncident b k)
    (side : j.val % 2 = k.val % 2) (phase : rightEndParity word a = rightEndParity word b) :
    (gapLeft word a = markerPoint j ∧ gapLeft word b = markerPoint k) ∨
      (gapRight word a = markerPoint j ∧ gapRight word b = markerPoint k) := by
  have same : gapRight word a = markerPoint j ↔ gapRight word b = markerPoint k := by
    rw [right_end_iff_parity ja, right_end_iff_parity kb, phase, side]
  rcases incident_end ja with left | right
  · rcases incident_end kb with leftB | rightB
    · exact Or.inl ⟨left, leftB⟩
    · exact Or.inr ⟨same.mpr rightB, rightB⟩
  · exact Or.inr ⟨right, same.mp right⟩

namespace Blocks

variable {i : Fin (blocks.boundaries + 1)}

/-- Incident gaps in a turn-only component see equal-parity cuts at
the same geometric end. This applies to both turns and joining rays. -/
theorem same_end_of_same_folded_side
    {v : Nat} (phase : ∀ g ∈ blocks.columns i, rightEndParity word g = v)
    {j k : Fin word.length} {a b : Gap word} (ha : a ∈ blocks.columns i) (hb : b ∈ blocks.columns i)
    (ja : GapIncident a j) (kb : GapIncident b k) (side : j.val % 2 = k.val % 2) :
    (gapLeft word a = markerPoint j ∧ gapLeft word b = markerPoint k) ∨
      (gapRight word a = markerPoint j ∧ gapRight word b = markerPoint k) :=
  same_end_of_equal_right_end_parity ja kb side ((phase a ha).trans (phase b hb).symm)

end Blocks
end MapFolding.ComponentAssembly
