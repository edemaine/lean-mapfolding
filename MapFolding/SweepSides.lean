import MapFolding.SweepEvents

/-! Page and side normalization algebra for the sweep's final book.

Given an outgoing-page assignment `p : Column w → Bool` satisfying `PageSteps p`
(staying fixed at turns and flipping at rays), the geometric page of junction `j`
alternates with `j.val % 2`, agrees with `p (leftTunnelColumn w j)` at every ray,
agrees with the ending-vs-starting orientation at every junction, and relates
`highSide` directly to `RayStationStack.leftBelow false`. -/

namespace MapFolding.RayDiagram.Sweep

open GluingCandidate RayFaceAccounting RayMatching RayParity

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

/-- Outgoing pages flip across rays and stay unchanged across turns. -/
def PageSteps (p : Column w → Bool) : Prop :=
  ∀ j : Fin w.length, p j.succ = (p j.castSucc ^^ (w.get j).switchWalls)

/-- The page used by junction `j` in the sweep's geometric orientation. -/
def geometricPage (w : List Junction) (p : Column w → Bool) (j : Fin w.length) : Bool :=
  if goingRight w j.val then p j.castSucc else !p j.castSucc

private theorem page_eq_tunnelPhase {p : Column w → Bool} (step : PageSteps p) (c : Column w) :
    p c = tunnelPhase (p 0) w.get c := by
  induction c using Fin.induction with
  | zero => rfl
  | succ j ih => rw [step j, ih, tunnelPhase_succ]

private theorem decide_mod_one_eq_not_zero (n : Nat) :
    decide (n % 2 = 1) = !decide (n % 2 = 0) := by
  by_cases h0 : n % 2 = 0
  · simp [h0]
  · simp [show n % 2 = 1 by omega]

/-- The geometric page of junction `j` alternates with `j.val % 2`, shifted by
the initial outgoing page `p 0`. -/
theorem page_index {p : Column w → Bool} (step : PageSteps p) (j : Fin w.length) :
    geometricPage w p j = (p 0 ^^ decide (j.val % 2 = 1)) := by
  unfold geometricPage
  rw [page_eq_tunnelPhase step j.castSucc, tunnelPhase_eq_ray_direction, decide_mod_one_eq_not_zero]
  simp only [Fin.val_castSucc]
  generalize p 0 = p0
  generalize decide (j.val % 2 = 0) = even
  generalize goingRight w j.val = right
  cases p0 <;> cases even <;> cases right <;> rfl

/-- At a ray `j`, the geometric page equals the outgoing page of its left
neighboring column. -/
theorem ray_page {p : Column w → Bool} (step : PageSteps p) (j : Fin w.length)
    (ray : (w.get j).switchWalls = true) :
    geometricPage w p j = p (leftTunnelColumn w j) := by
  unfold geometricPage leftTunnelColumn
  cases dir : goingRight w j.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [step j, ray]
    simp
  · rfl

/-- At any junction `j` in a valid scene, `geometricPage w p j` equals
`p j.castSucc` if `j.castSucc` ends at `j` and `!p j.castSucc` otherwise. -/
theorem turn_page (D : Scene x h) (p : Column w → Bool) {j : Fin w.length} :
    geometricPage w p j =
      if x (gapRight w j.castSucc) = x (markerPoint j) then p j.castSucc else !p j.castSucc := by
  have hsucc : j.castSucc.succ = markerPoint j :=
    Fin.ext (by simp [markerPoint])
  unfold geometricPage
  cases dir : goingRight w j.val
  · have hleft : gapLeft w j.castSucc = markerPoint j := by
      simp [gapLeft, dir, hsucc]
    have hlt : x (markerPoint j) < x (gapRight w j.castSucc) :=
      hleft ▸ D.order.gaps j.castSucc
    simp [Nat.ne_of_gt hlt]
  · have hright : gapRight w j.castSucc = markerPoint j := by
      simp [gapRight, dir, hsucc]
    simp [hright]

/-- The sweep's ray placement side `highSide` agrees with
`RayStationStack.leftBelow false` up to the global reflection bit `p 0`. -/
theorem ray_side {p : Column w → Bool} (step : PageSteps p) {j : Fin w.length} {r : Ray}
    (hr : toRay (w.get j) = some r) :
    highSide (p (leftTunnelColumn w j)) r = (p 0 ^^ RayStationStack.leftBelow false w j) := by
  have hray : (w.get j).switchWalls = true := by
    cases eq : w.get j <;> rw [eq] at hr <;> first | rfl | contradiction
  rw [← ray_page step j hray, page_index step j]
  unfold highSide RayStationStack.leftBelow
  have hdir : (r == .north) = !(w.get j == .south) := by
    cases eq : w.get j <;> rw [eq] at hr <;> simp [toRay] at hr
    · subst hr; rfl
    · subst hr; rfl
  rw [decide_mod_one_eq_not_zero, hdir]
  generalize p 0 = p0
  generalize decide (j.val % 2 = 0) = even
  generalize (w.get j == .south) = south
  cases p0 <;> cases even <;> cases south <;> rfl

end MapFolding.RayDiagram.Sweep
