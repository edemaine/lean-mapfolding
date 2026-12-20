import MapFolding.RayStationStack
import Mathlib.Data.ZMod.Basic

/-! At a ray abscissa, a crossing of the cut immediately on its left
comes from a through gap or from the left gap of a ray. -/

namespace MapFolding.RayDiagram

open GluingCandidate RayParity

private abbrev Gap (word : List Junction) := Fin (word.length + 1)

variable {word : List Junction} {x : WordPoint word → Nat} {atX : Nat}

/-- The side of a vertical cut, recorded as a bit. -/
def leftBit (x : WordPoint word → Nat) (atX : Nat) (p : WordPoint word) : ZMod 2 :=
  if x p < atX then 1 else 0

/-- Gaps crossing the cut immediately to the left of the abscissa. -/
def crossingsToLeft (x : WordPoint word → Nat) (atX : Nat) : Finset (Gap word) :=
  Finset.univ.filter fun p => x (gapLeft word p) < atX ∧ atX ≤ x (gapRight word p)

/-- Gaps whose interiors contain the abscissa. -/
def throughAt (x : WordPoint word → Nat) (atX : Nat) : Finset (Gap word) :=
  Finset.univ.filter fun p => x (gapLeft word p) < atX ∧ atX < x (gapRight word p)

/-- Ray junctions at an abscissa, indexed by their word positions. -/
def raysAt (x : WordPoint word → Nat) (atX : Nat) : Finset (Fin word.length) :=
  Finset.univ.filter fun j => (word.get j).switchWalls = true ∧ x (markerPoint j) = atX

@[simp] theorem mem_raysAt {j : Fin word.length} :
    j ∈ raysAt x atX ↔ (word.get j).switchWalls = true ∧ x (markerPoint j) = atX := by
  simp [raysAt]

@[simp] theorem mem_throughAt {p : Gap word} :
    p ∈ throughAt x atX ↔ x (gapLeft word p) < atX ∧ atX < x (gapRight word p) := by
  simp [throughAt]

open scoped BigOperators in
/-- The signed differences along a finite word telescope, including
the gaps before its first and after its last junction. -/
theorem sum_point_differences {R : Type*} [AddCommGroup R] {n : Nat} (state : Fin (n + 1) → R) :
    ∑ p : Fin n, (state p.succ - state p.castSucc) = state (Fin.last n) - state 0 := by
  rw [Finset.sum_sub_distrib]
  have eq := (Fin.sum_univ_succ state).symm.trans (Fin.sum_univ_castSucc state)
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm] using eq

open scoped BigOperators in
/-- The parity of the crossings to the left of a cut records whether
the two word endpoints lie on different sides. -/
theorem crossingsToLeft_parity
    (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p)) :
    ((crossingsToLeft x atX).card : ZMod 2) =
      leftBit x atX (Fin.last (word.length + 1)) - leftBit x atX 0 := by
  have perGap (p : Gap word) : (if p ∈ crossingsToLeft x atX then (1 : ZMod 2) else 0) =
      leftBit x atX p.succ - leftBit x atX p.castSucc := by
    have range := ordered p
    simp only [crossingsToLeft, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold leftBit
    cases walk : goingRight word p.val <;>
      simp only [gapLeft, gapRight, walk, Bool.false_eq_true, ↓reduceIte] at range ⊢ <;>
      by_cases a : x p.castSucc < atX <;> by_cases b : x p.succ < atX <;>
      simp only [a, b, ← not_lt, not_true_eq_false, not_false_eq_true, true_and, false_and, ↓reduceIte] <;>
      first | decide | omega
  calc
    ((crossingsToLeft x atX).card : ZMod 2) =
        ∑ p : Gap word, (if p ∈ crossingsToLeft x atX then (1 : ZMod 2) else 0) := by simp
    _ = ∑ p : Gap word, (leftBit x atX p.succ - leftBit x atX p.castSucc) :=
      Finset.sum_congr rfl (fun p _ => perGap p)
    _ = _ := sum_point_differences _

private theorem marker_at_equal_abscissa (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    {j : Fin word.length} (jMem : j ∈ raysAt x atX) {p : WordPoint word} (atP : x p = atX) :
    ∃ k : Fin word.length, k ∈ raysAt x atX ∧ markerPoint k = p := by
  obtain ⟨ray, atJ⟩ := mem_raysAt.mp jMem
  have notStation : ¬ IsStation word p := fun st =>
    markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
      (stations st (atP.trans atJ.symm) ▸ st)
  obtain ⟨k, rfl, kRay⟩ := exists_ray_of_not_station notStation
  exact ⟨k, mem_raysAt.mpr ⟨kRay, atP⟩, rfl⟩

private theorem leftEndingGaps_eq_image
    (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p))
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (atRay : (raysAt x atX).Nonempty) :
    (Finset.univ.filter fun p : Gap word => x (gapRight word p) = atX) =
      (raysAt x atX).image (leftTunnelColumn word) := by
  obtain ⟨j, mem⟩ := atRay
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro edge
    obtain ⟨k, kMem, atK⟩ := marker_at_equal_abscissa stations mem edge
    obtain ⟨left, right⟩ := adjacent_ray_gaps k (mem_raysAt.mp kMem).1
    have rightPoint : gapRight word p = p.castSucc ∨ gapRight word p = p.succ := by
      cases travel : goingRight word p.val <;> simp [gapRight, travel]
    have incident : p = k.castSucc ∨ p = k.succ := by
      rcases rightPoint with fromStart | fromEnd
      · exact Or.inr (Fin.ext (congrArg Fin.val (atK.trans fromStart)).symm)
      · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val (atK.trans fromEnd))).symm)
    have which : p = leftTunnelColumn word k ∨ p = rightTunnelColumn word k := by
      cases travel : goingRight word k.val <;>
        simpa [leftTunnelColumn, rightTunnelColumn, travel, or_comm] using incident
    refine ⟨k, kMem, ((which.resolve_right ?_).symm)⟩
    intro eq
    have width := ordered p
    rw [eq, right, (mem_raysAt.mp kMem).2] at width
    rw [eq] at edge
    exact width.ne edge.symm
  · rintro ⟨k, kMem, rfl⟩
    obtain ⟨ray, atK⟩ := mem_raysAt.mp kMem
    exact (congrArg x (adjacent_ray_gaps k ray).1).trans atK

/-- At a ray abscissa the crossing count is the number of through gaps
plus the number of aligned rays. -/
theorem card_crossingsToLeft_eq_card_through_add_rays
    (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p))
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (atRay : (raysAt x atX).Nonempty) :
    (crossingsToLeft x atX).card = (throughAt x atX).card + (raysAt x atX).card := by
  let ending : Finset (Gap word) := Finset.univ.filter fun p => x (gapRight word p) = atX
  have split : crossingsToLeft x atX = throughAt x atX ∪ ending := by
    ext p
    have width := ordered p
    simp only [crossingsToLeft, throughAt, ending, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have disjoint : Disjoint (throughAt x atX) ending := by
    rw [Finset.disjoint_left]
    intro p through ends
    have right := (mem_throughAt.mp through).2
    have eq := (Finset.mem_filter.mp ends).2
    omega
  have inj : Set.InjOn (leftTunnelColumn word) (raysAt x atX : Set (Fin word.length)) := by
    intro j jm k km eq
    have atJ := (adjacent_ray_gaps j (mem_raysAt.mp jm).1).1
    have atK := (adjacent_ray_gaps k (mem_raysAt.mp km).1).1
    exact markerPoint_injective (atJ.symm.trans ((congrArg (gapRight word) eq).trans atK))
  rw [split, Finset.card_union_of_disjoint disjoint]
  have image : ending = (raysAt x atX).image (leftTunnelColumn word) :=
    leftEndingGaps_eq_image ordered stations atRay
  rw [image, Finset.card_image_of_injOn inj]

/-- At a visible ray under a highest gap, that gap alone passes
through its abscissa. Another through gap would overlap the highest
gap and prevent the ray from seeing it. -/
theorem throughAt_eq_singleton_of_visible_highest
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {j : Fin word.length} {g : Gap word} (visible : RayFaceAccounting.VisibleToGap x height j g)
    (highest : ∀ {p}, GapOverlap x p g → p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    throughAt x (x (markerPoint j)) = {g} := by
  ext p
  rw [mem_throughAt, Finset.mem_singleton]
  constructor
  · intro pass
    by_contra ne
    have overlap : GapOverlap x p g :=
      ⟨pass.1.trans visible.2.1.2, visible.2.1.1.trans pass.2⟩
    have above := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 visible.1 pass
    have inside := Horizontal.gap_in_run_span_of_gaps order.gaps p
    exact visible.2.2.2 ⟨p, above, highest overlap ne,
      inside.1.trans pass.1.le, pass.2.le.trans inside.2⟩
  · rintro rfl
    exact visible.2.1

/-- When both word endpoints lie on the same side, the ray count and
the number of gaps passing through the ray abscissa have equal parity. -/
theorem raysAt_parity_eq_throughAt_of_same_side
    (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p))
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (atRay : (raysAt x atX).Nonempty)
    (sameSide : x 0 < atX ↔ x (Fin.last (word.length + 1)) < atX) :
    ((raysAt x atX).card : ZMod 2) = ((throughAt x atX).card : ZMod 2) := by
  have parity := crossingsToLeft_parity (atX := atX) ordered
  rw [card_crossingsToLeft_eq_card_through_add_rays ordered stations atRay, Nat.cast_add] at parity
  have same : leftBit x atX (Fin.last (word.length + 1)) = leftBit x atX 0 := by
    by_cases start : x 0 < atX
    · simp [leftBit, start, sameSide.mp start]
    · have finish := mt sameSide.mpr start
      simp only [leftBit, start, finish, ↓reduceIte]
  rw [same, sub_self] at parity
  calc
    _ = ((throughAt x atX).card : ZMod 2) + (raysAt x atX).card - (throughAt x atX).card := by abel
    _ = _ := by rw [parity, zero_sub, ZMod.neg_eq_self_mod_two]

/-- A ray abscissa with one through gap has an odd number of rays
when the two word endpoints lie on the same side. -/
theorem odd_raysAt_of_single_through (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p))
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (atRay : (raysAt x atX).Nonempty) (through : (throughAt x atX).card = 1)
    (sameSide : x 0 < atX ↔ x (Fin.last (word.length + 1)) < atX) :
    Odd (raysAt x atX).card := by
  apply ZMod.natCast_eq_one_iff_odd.mp
  rw [raysAt_parity_eq_throughAt_of_same_side ordered stations atRay sameSide, through, Nat.cast_one]

end MapFolding.RayDiagram
