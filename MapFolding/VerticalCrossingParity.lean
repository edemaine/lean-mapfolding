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


/-- The crossings at or below a specified gap's height. -/
def ceilingCrossings (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Gap word) (t : Nat) : Finset (Gap word) :=
  (crossingsToLeft x t).filter (fun p => height (gapRun word p) ≤ height (gapRun word g))

@[simp] theorem mem_ceilingCrossings {height : RunIndex word → Nat} {g p : Gap word} {t : Nat} :
    p ∈ ceilingCrossings x height g t ↔ height (gapRun word p) ≤ height (gapRun word g) ∧
      x (gapLeft word p) < t ∧ t ≤ x (gapRight word p) := by
  simp only [ceilingCrossings,crossingsToLeft,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

open scoped BigOperators in
private theorem ceilingCrossings_count
    {height : RunIndex word → Nat} {g : Gap word} {t : Nat}
    (ordered : ∀ p : Gap word, x (gapLeft word p) < x (gapRight word p)) :
    ((ceilingCrossings x height g t).card : ZMod 2) =
      ∑ p : Gap word, if height (gapRun word p) ≤ height (gapRun word g) then
        leftBit x t p.succ - leftBit x t p.castSucc else 0 := by
  have perGap (p : Gap word) :
      (if p ∈ ceilingCrossings x height g t then (1 : ZMod 2) else 0) =
        if height (gapRun word p) ≤ height (gapRun word g) then
          leftBit x t p.succ - leftBit x t p.castSucc else 0 := by
    by_cases low : height (gapRun word p) ≤ height (gapRun word g)
    · have range := ordered p
      simp only [mem_ceilingCrossings,low,true_and]
      unfold leftBit
      cases walk : goingRight word p.val <;>
        simp only [gapLeft,gapRight,walk,Bool.false_eq_true,↓reduceIte] at range ⊢ <;>
        by_cases a : x p.castSucc < t <;> by_cases b : x p.succ < t <;>
        simp only [a,b,← not_lt,not_true_eq_false,not_false_eq_true,true_and,false_and,↓reduceIte] <;>
        first | decide | omega
    · simp [mem_ceilingCrossings,low]
  calc
    _ = ∑ p : Gap word, (if p ∈ ceilingCrossings x height g t then (1 : ZMod 2) else 0) := by
      simp [-mem_ceilingCrossings]
    _ = _ := Finset.sum_congr rfl fun p _ => perGap p

open scoped BigOperators in
/-- The parity of the lower crossing count can change between two cuts
inside a ceiling only at an endpoint of the word that lies at or below
the ceiling height. Connectors cannot cross that height inside the ceiling. -/
theorem ceilingCrossings_parity_sub
    {height : RunIndex word → Nat} {g : Gap word} {u v : Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (left : x (gapLeft word g) < u ∧ u ≤ x (gapRight word g))
    (right : x (gapLeft word g) < v ∧ v ≤ x (gapRight word g))
    : ((ceilingCrossings x height g u).card : ZMod 2) - ((ceilingCrossings x height g v).card : ZMod 2) =
      (if height (gapRun word (Fin.last word.length)) ≤ height (gapRun word g) then
        leftBit x u (Fin.last (word.length + 1)) - leftBit x v (Fin.last (word.length + 1)) else 0) -
      (if height (gapRun word (0 : Gap word)) ≤ height (gapRun word g) then
        leftBit x u (0 : WordPoint word) - leftBit x v (0 : WordPoint word) else 0) := by
  let low (p : Gap word) := height (gapRun word p) ≤ height (gapRun word g)
  let delta (p : WordPoint word) := leftBit x u p - leftBit x v p
  have inside {p : WordPoint word} (nonzero : delta p ≠ 0) : InGap x p g := by
    change x (gapLeft word g) < x p ∧ x p < x (gapRight word g)
    unfold delta leftBit at nonzero
    by_cases beforeU : x p < u <;> by_cases beforeV : x p < v <;>
      simp only [beforeU,beforeV,ite_true,ite_false,sub_self,ne_eq,not_true_eq_false] at nonzero <;> omega
  have turnState (j : Fin word.length) (nz : delta (markerPoint j) ≠ 0) :
      low j.castSucc ↔ low j.succ := by
    by_cases ray : (word.get j).switchWalls = true
    · simp only [low,ray_same_run j ray]
    · have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
        (geometryValid_of_check checked).1
      have sides := height_outside_turn_of_through order injective stations clear
        (Bool.eq_false_iff.mpr ray) (inside nz)
      dsimp [low]
      omega
  rw [ceilingCrossings_count order.gaps,ceilingCrossings_count order.gaps,← Finset.sum_sub_distrib]
  have step (p : Gap word) :
      (if low p then leftBit x u p.succ - leftBit x u p.castSucc else 0) -
        (if low p then leftBit x v p.succ - leftBit x v p.castSucc else 0) =
      (if low p then delta p.succ else 0) - (if low p then delta p.castSucc else 0) := by
    by_cases h : low p <;> simp only [h,ite_true,ite_false,delta]
    abel
  change (∑ p : Gap word,
    ((if low p then leftBit x u p.succ - leftBit x u p.castSucc else 0) -
      (if low p then leftBit x v p.succ - leftBit x v p.castSucc else 0))) =
    (if low (Fin.last word.length) then delta (Fin.last word.length).succ else 0) -
    (if low 0 then delta (0 : Gap word).castSucc else 0)
  simp only [step,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun p : Gap word => if low p then delta p.succ else 0),
    Fin.sum_univ_succ (fun p : Gap word => if low p then delta p.castSucc else 0)]
  have sums :
      (∑ j : Fin word.length, if low j.castSucc then delta (markerPoint j) else 0) =
      ∑ j : Fin word.length, if low j.succ then delta (markerPoint j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : delta (markerPoint j) = 0
    · simp [eq]
    · exact if_congr (turnState j eq) rfl rfl
  change
    ((∑ j : Fin word.length, if low j.castSucc then delta (markerPoint j) else 0) +
      (if low (Fin.last word.length) then delta (Fin.last word.length).succ else 0)) -
    ((if low 0 then delta (0 : Gap word).castSucc else 0) +
      (∑ j : Fin word.length, if low j.succ then delta (markerPoint j) else 0)) = _
  rw [sums]
  abel

open scoped BigOperators in
/-- At two cuts inside the ceiling, the lower crossing count has the
same parity if no endpoint of the word belongs to the ceiling's
overlap component. A turn through the ceiling's height would violate
connector clearance, so the height filter cannot change there. -/
theorem ceilingCrossings_parity_eq_of_no_word_ends
    {height : RunIndex word → Nat} {g : Gap word} {u v : Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (left : x (gapLeft word g) < u ∧ u ≤ x (gapRight word g))
    (right : x (gapLeft word g) < v ∧ v ≤ x (gapRight word g))
    (start : ¬ (RayFaceAccounting.gapSegment order injective (0 : Gap word)).Within
      (RayFaceAccounting.gapSegment order injective g))
    (finish : ¬ (RayFaceAccounting.gapSegment order injective (Fin.last word.length)).Within
      (RayFaceAccounting.gapSegment order injective g)) :
    ((ceilingCrossings x height g u).card : ZMod 2) = ((ceilingCrossings x height g v).card : ZMod 2) := by
  apply sub_eq_zero.mp
  rw [ceilingCrossings_parity_sub order injective stations checked left right]
  let low (p : Gap word) := height (gapRun word p) ≤ height (gapRun word g)
  let delta (p : WordPoint word) := leftBit x u p - leftBit x v p
  have inside {p : WordPoint word} (nonzero : delta p ≠ 0) : InGap x p g := by
    change x (gapLeft word g) < x p ∧ x p < x (gapRight word g)
    unfold delta leftBit at nonzero
    by_cases beforeU : x p < u <;> by_cases beforeV : x p < v <;>
      simp only [beforeU,beforeV,ite_true,ite_false,sub_self,ne_eq,not_true_eq_false] at nonzero <;> omega
  have zeroAtEnds (p : Gap word) {s : WordPoint word} (point : s = p.castSucc ∨ s = p.succ)
      (outside : ¬ (RayFaceAccounting.gapSegment order injective p).Within
        (RayFaceAccounting.gapSegment order injective g)) :
      low p → delta s = 0 := by
    intro lowP
    by_contra nonzero
    have overlap := gap_overlap_at_end (inside nonzero) (order.gaps p) point
    have below : (RayFaceAccounting.gapSegment order injective p).height ≤
        (RayFaceAccounting.gapSegment order injective g).height := by
      simpa only [RayFaceAccounting.gapSegment_height,Segment.height] using lowP
    exact outside (Segment.Within.of_overlap below overlap.symm)
  have atStart : low 0 → delta (0 : WordPoint word) = 0 :=
    zeroAtEnds 0 (Or.inl rfl) start
  have atFinish : low (Fin.last word.length) → delta (Fin.last (word.length + 1)) = 0 :=
    zeroAtEnds (Fin.last word.length) (Or.inr rfl) finish
  change
    (if low (Fin.last word.length) then delta (Fin.last (word.length + 1)) else 0) -
    (if low 0 then delta (0 : WordPoint word) else 0) = 0
  have zeroFinish : (if low (Fin.last word.length) then delta (Fin.last (word.length + 1)) else 0) = 0 := by
    split
    · exact atFinish ‹_›
    · rfl
  have zeroStart : (if low 0 then delta (0 : WordPoint word) else 0) = 0 := by
    split
    · exact atStart ‹_›
    · rfl
  rw [zeroFinish,zeroStart,sub_self]

/-- At a visible contact the lower crossings consist of the ceiling
and one ending gap for every ray aligned with that contact. -/
theorem ceilingCrossings_card_of_visible
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} {j : Fin word.length} (visible : RayFaceAccounting.VisibleToGap x height j g) :
    (ceilingCrossings x height g (x (markerPoint j))).card =
      (raysAt x (x (markerPoint j))).card + 1 := by
  let t := x (markerPoint j)
  let rays := raysAt x t
  let ending := rays.image (leftTunnelColumn word)
  have rayMem : rays.Nonempty := ⟨j,mem_raysAt.mpr ⟨visible.1,rfl⟩⟩
  have image := leftEndingGaps_eq_image order.gaps stations rayMem
  have endIff (p : Gap word) : p ∈ ending ↔ x (gapRight word p) = t := by
    change p ∈ (raysAt x t).image (leftTunnelColumn word) ↔ _
    rw [← image]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have inj : Set.InjOn (leftTunnelColumn word) (rays : Set (Fin word.length)) := by
    intro a am b bm eq
    have atA := (adjacent_ray_gaps a (mem_raysAt.mp am).1).1
    have atB := (adjacent_ray_gaps b (mem_raysAt.mp bm).1).1
    exact markerPoint_injective (atA.symm.trans ((congrArg (gapRight word) eq).trans atB))
  have split : ceilingCrossings x height g t = insert g ending := by
    ext p
    rw [mem_ceilingCrossings,Finset.mem_insert]
    constructor
    · rintro ⟨low,lo,hi⟩
      by_cases atEnd : x (gapRight word p) = t
      · exact Or.inr ((endIff p).mpr atEnd)
      have pass : InGap x (markerPoint j) p := ⟨lo,lt_of_le_of_ne hi (Ne.symm atEnd)⟩
      have hiRay := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 visible.1 pass
      have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps p
      have same : height (gapRun word p) = height (gapRun word g) := by
        apply le_antisymm low
        by_contra! below
        exact visible.2.2.2 ⟨p,hiRay,below,bounds.1.trans pass.1.le,pass.2.le.trans bounds.2⟩
      have overlap : GapOverlap x p g := ⟨pass.1.trans visible.2.1.2,visible.2.1.1.trans pass.2⟩
      have eqHeight : (RayFaceAccounting.gapSegment order injective p).height =
          (RayFaceAccounting.gapSegment order injective g).height := by
        simpa only [Segment.height,RayFaceAccounting.gapSegment_height] using same
      have under := Segment.Within.of_overlap eqHeight.le overlap
      exact Or.inl (RayFaceAccounting.gapSegment_injective order injective (under.eq_of_height_eq checked eqHeight))
    · rintro (rfl | mem)
      · exact ⟨le_rfl,visible.2.1.1,visible.2.1.2.le⟩
      · obtain ⟨k,km,rfl⟩ := Finset.mem_image.mp mem
        obtain ⟨ray,atK⟩ := mem_raysAt.mp km
        have through : InGap x (markerPoint k) g := by
          unfold InGap
          rw [atK]
          exact visible.2.1
        have low := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 ray through
        have atEnd := congrArg x (adjacent_ray_gaps k ray).1
        exact ⟨(show height (gapRun word (leftTunnelColumn word k)) < height (gapRun word g) by
          simpa only [(adjacent_ray_runs k ray).1] using low).le,
          (order.gaps _).trans_eq (atEnd.trans atK), (atEnd.trans atK).symm.le⟩
  have absent : g ∉ ending := fun h => visible.2.1.2.ne ((endIff g).mp h).symm
  rw [split,Finset.card_insert_of_notMem absent,Finset.card_image_of_injOn inj]

/-- At an uncovered unit of the ceiling, the only crossing at or
below the ceiling's height is the ceiling itself. -/
theorem ceilingCrossings_card_of_uncovered_unit
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {g : Gap word} {t : Nat}
    (lo : x (gapLeft word g) ≤ t) (hi : t < x (gapRight word g))
    (uncovered : ¬ ∃ p : Gap word, height (gapRun word p) < height (gapRun word g) ∧
      x (runLeftPoint p).val ≤ t ∧ t < x (runRightPoint p).val) :
    (ceilingCrossings x height g (t+1)).card = 1 := by
  have eq : ceilingCrossings x height g (t+1) = {g} := by
    ext p
    rw [mem_ceilingCrossings,Finset.mem_singleton]
    constructor
    · rintro ⟨low,a,b⟩
      have same : height (gapRun word p) = height (gapRun word g) := by
        apply le_antisymm low
        by_contra! strict
        have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps p
        exact uncovered ⟨p,strict,bounds.1.trans (Nat.le_of_lt_succ a),
          (Nat.lt_of_succ_le b).trans_le bounds.2⟩
      have overlap : GapOverlap x p g :=
        ⟨(Nat.le_of_lt_succ a).trans_lt hi,lo.trans_lt (Nat.lt_of_succ_le b)⟩
      have level : (RayFaceAccounting.gapSegment order injective p).height =
          (RayFaceAccounting.gapSegment order injective g).height := by
        simpa only [Segment.height,RayFaceAccounting.gapSegment_height] using same
      have inside := Segment.Within.of_overlap level.le overlap
      exact RayFaceAccounting.gapSegment_injective order injective (inside.eq_of_height_eq checked level)
    · rintro rfl
      exact ⟨le_rfl,Nat.lt_succ_of_le lo,Nat.succ_le_of_lt hi⟩
  rw [eq,Finset.card_singleton]

/-- Visible ray counts have a common parity at any ceiling with no
word endpoint in its overlap component. -/
theorem raysAt_parity_eq_of_visible_of_no_word_ends
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} {j k : Fin word.length}
    (visibleJ : RayFaceAccounting.VisibleToGap x height j g)
    (visibleK : RayFaceAccounting.VisibleToGap x height k g)
    (start : ¬ (RayFaceAccounting.gapSegment order injective (0 : Gap word)).Within
      (RayFaceAccounting.gapSegment order injective g))
    (finish : ¬ (RayFaceAccounting.gapSegment order injective (Fin.last word.length)).Within
      (RayFaceAccounting.gapSegment order injective g)) :
    ((raysAt x (x (markerPoint j))).card : ZMod 2) = ((raysAt x (x (markerPoint k))).card : ZMod 2) := by
  have parity := ceilingCrossings_parity_eq_of_no_word_ends order injective stations checked
    ⟨visibleJ.2.1.1,visibleJ.2.1.2.le⟩ ⟨visibleK.2.1.1,visibleK.2.1.2.le⟩ start finish
  rw [ceilingCrossings_card_of_visible order injective stations checked visibleJ,
    ceilingCrossings_card_of_visible order injective stations checked visibleK,
    Nat.cast_add,Nat.cast_add,add_left_inj] at parity
  exact parity

/-- A visible contact of an uncovered ceiling with neither word endpoint
under it has an even number of aligned rays. -/
theorem raysAt_even_of_visible_of_uncovered_of_no_word_ends
    {height : RunIndex word → Nat} (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {g : Gap word} {j : Fin word.length} (visible : RayFaceAccounting.VisibleToGap x height j g)
    (uncovered : ¬ RayFaceAccounting.GapCovered x height g)
    (start : ¬ (RayFaceAccounting.gapSegment order injective (0 : Gap word)).Within
      (RayFaceAccounting.gapSegment order injective g))
    (finish : ¬ (RayFaceAccounting.gapSegment order injective (Fin.last word.length)).Within
      (RayFaceAccounting.gapSegment order injective g)) :
    Even (raysAt x (x (markerPoint j))).card := by
  obtain ⟨p,lo,hi,empty⟩ : ∃ p : WordPoint word, x (gapLeft word g) ≤ x p ∧
      x p < x (gapRight word g) ∧ ¬ ∃ k : Gap word, height (gapRun word k) < height (gapRun word g) ∧
        x (runLeftPoint k).val ≤ x p ∧ x p < x (runRightPoint k).val := by
    unfold RayFaceAccounting.GapCovered at uncovered
    push Not at uncovered
    obtain ⟨p,left,right,cannot⟩ := uncovered
    exact ⟨p,left,right,fun ⟨k,low,lo,hi⟩ => hi.not_ge (cannot k low lo)⟩
  have parity := ceilingCrossings_parity_eq_of_no_word_ends order injective stations checked
    ⟨visible.2.1.1,visible.2.1.2.le⟩ ⟨lo.trans_lt (Nat.lt_succ_self _),Nat.succ_le_of_lt hi⟩ start finish
  rw [ceilingCrossings_card_of_visible order injective stations checked visible,
    ceilingCrossings_card_of_uncovered_unit order injective checked lo hi empty,Nat.cast_add,Nat.cast_one] at parity
  have eq : ((raysAt x (x (markerPoint j))).card : ZMod 2) + 1 = 0 + 1 := by
    simpa only [zero_add] using parity
  exact ZMod.natCast_eq_zero_iff_even.mp (add_right_cancel eq)

end MapFolding.RayDiagram
