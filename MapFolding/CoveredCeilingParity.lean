import MapFolding.CoveredCeilingAssembly
import MapFolding.ComponentFoldedSide
import MapFolding.VerticalCrossingParity

/-! Crossing counts and interval ownership give the folded sides
of neighboring contacts in a covered ceiling. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion
open scoped BigOperators

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

private noncomputable def raysBetween (owns : Gap word → Prop) : Finset (Fin word.length) := by
  classical
  exact Finset.univ.filter fun j => (owns j.castSucc ∧ owns j.succ) ∧ (word.get j).switchWalls = true

private theorem mem_raysBetween {owns : Gap word → Prop} {j : Fin word.length} :
    j ∈ raysBetween owns ↔ (owns j.castSucc ∧ owns j.succ) ∧ (word.get j).switchWalls = true := by
  classical
  simp [raysBetween]

private noncomputable def Blocks.retainedRays : Finset (Fin word.length) :=
  raysBetween (· ∈ blocks.columns i)

private theorem Blocks.mem_retainedRays {j : Fin word.length} :
    j ∈ blocks.retainedRays (i := i) ↔ RetainedCut (blocks.columns i) j ∧ (word.get j).switchWalls = true :=
  mem_raysBetween

private theorem ray_step_mod_two {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
    (rightEndParity word j.succ : ZMod 2) - (rightEndParity word j.castSucc : ZMod 2) = 1 := by
  have ends := rightEndParity_of_ray ray
  have forward : (((j.val + 1) % 2 : Nat) : ZMod 2) - ((j.val % 2 : Nat) : ZMod 2) = 1 := by
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    abel
  have backward : ((j.val % 2 : Nat) : ZMod 2) - (((j.val + 1) % 2 : Nat) : ZMod 2) = 1 := by
    have same := congrArg Neg.neg forward
    rw [neg_sub] at same
    exact same.trans (by decide)
  cases dir : goingRight word j.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] at ends
  · exact ends.1.symm ▸ ends.2.symm ▸ backward
  · exact ends.1.symm ▸ ends.2.symm ▸ forward

/-- If both word endpoints are in a maximal overlap component, the
parity of its retained rays gives the difference of their right-end sides. -/
private theorem retainedRayCount_parity (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) (checked : check (drawWord x height) = true)
    (start : (0 : Gap word) ∈ blocks.columns i) (finish : Fin.last word.length ∈ blocks.columns i) :
    ((blocks.retainedRays (i := i)).card : ZMod 2) =
      (rightEndParity word (Fin.last word.length) : ZMod 2) - (rightEndParity word 0 : ZMod 2) := by
  classical
  obtain ⟨state, inside, outside⟩ := blocks.exists_right_end_state (i := i) order injective stations checked
  have step (j : Fin word.length) : (if j ∈ blocks.retainedRays (i := i) then (1 : ZMod 2) else 0) =
      (state j.succ : ZMod 2) - (state j.castSucc : ZMod 2) := by
    by_cases kept : RetainedCut (blocks.columns i) j
    · rw [inside _ kept.1, inside _ kept.2]
      by_cases ray : (word.get j).switchWalls = true
      · rw [ite_eq_left ((blocks.mem_retainedRays).mpr ⟨kept, ray⟩), ray_step_mod_two ray]
      · have turn := Bool.eq_false_iff.mpr ray
        rw [ite_eq_right (fun h => ray ((blocks.mem_retainedRays).mp h).2), rightEndParity_eq_of_turn turn, sub_self]
    · rw [ite_eq_right (fun h => kept ((blocks.mem_retainedRays).mp h).1), outside j kept, sub_self]
  calc
    ((blocks.retainedRays (i := i)).card : ZMod 2) =
        ∑ j : Fin word.length, (if j ∈ blocks.retainedRays (i := i) then (1 : ZMod 2) else 0) := by simp
    _ = ∑ j : Fin word.length, ((state j.succ : ZMod 2) - (state j.castSucc : ZMod 2)) :=
      Finset.sum_congr rfl (fun j _ => step j)
    _ = _ := by rw [sum_point_differences (fun p => (state p : ZMod 2)), inside _ start, inside _ finish]

variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat}

private theorem endpoint_reaches_child
    (chain : CoveredCeilingChain order injective g m)
    {t : Fin (m + 1)} {p : Gap word} {s : WordPoint word}
    (own : chain.Owns t p) (endpoint : s = p.castSucc ∨ s = p.succ) :
    (chain.component t).val.val.spanLeft ≤ x s ∧ x s ≤ (chain.component t).val.val.spanRight := by
  have bounds := span_bounds own
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  change (chain.component t).val.val.spanLeft ≤ x (gapLeft word p) ∧
    x (gapRight word p) ≤ (chain.component t).val.val.spanRight at bounds
  have width := order.gaps p
  rcases endpoint with rfl | rfl <;> cases dir : goingRight word p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at bounds width <;> omega

private theorem word_ends_same_side_of_contact
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} (start : chain.Owns t 0) (finish : chain.Owns t (Fin.last word.length))
    (k : Fin m) :
    x 0 < x (markerPoint (chain.ray k).val) ↔
      x (Fin.last (word.length + 1)) < x (markerPoint (chain.ray k).val) := by
  let atX := x (markerPoint (chain.ray k).val)
  have atStart := endpoint_reaches_child chain start (Or.inl rfl)
  have atFinish := endpoint_reaches_child chain finish (Or.inr rfl)
  change _ ≤ x 0 ∧ x 0 ≤ _ at atStart
  change _ ≤ x (Fin.last (word.length + 1)) ∧ x (Fin.last (word.length + 1)) ≤ _ at atFinish
  have noStation {p : WordPoint word} (st : IsStation word p) : x p ≠ atX := fun eq =>
    markerPoint_not_station ((switchWalls_eq_isRay _).symm.trans (chain.ray k).property.1)
      (stations st eq ▸ st)
  have nStart := noStation (p := 0) (Or.inl rfl)
  have nFinish := noStation (p := Fin.last (word.length + 1)) (Or.inr (Or.inl rfl))
  by_cases before : t ≤ k.castSucc
  · have right : (chain.component t).val.val.spanRight ≤ atX := by
      by_cases eq : t = k.castSucc
      · exact (eq.symm ▸ chain.leftEnd k).le
      · have next := chain.ordered (lt_of_le_of_ne before eq)
        have different : (chain.component t).val ≠ (chain.component k.castSucc).val :=
          fun h => eq (chain.component.injective (Subtype.ext h))
        have apart := below_top_spans_separated checked different
        have pos := (chain.component k.castSucc).val.val.ofBelowHeight.span_nonempty checked
        rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at pos
        have finish := chain.leftEnd k
        change (chain.component t).val.val.spanLeft < (chain.component k.castSucc).val.val.spanLeft at next
        change (chain.component t).val.val.spanRight ≤ x (markerPoint (chain.ray k).val)
        change (chain.component k.castSucc).val.val.spanLeft < (chain.component k.castSucc).val.val.spanRight at pos
        change (chain.component t).val.val.spanRight ≤ (chain.component k.castSucc).val.val.spanLeft ∨
          (chain.component k.castSucc).val.val.spanRight ≤ (chain.component t).val.val.spanLeft at apart
        omega
    exact ⟨fun _ => lt_of_le_of_ne (atFinish.2.trans right) nFinish,
      fun _ => lt_of_le_of_ne (atStart.2.trans right) nStart⟩
  · have after : k.succ ≤ t := Nat.succ_le_of_lt (lt_of_not_ge before)
    have left : atX ≤ (chain.component t).val.val.spanLeft :=
      (chain.rightStart k).symm.le.trans (chain.ordered.monotone after)
    exact ⟨fun h => ((left.trans atStart.1).not_gt h).elim,
      fun h => ((left.trans atFinish.1).not_gt h).elim⟩

private theorem Blocks.odd_rays_at_contact
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns) (k : Fin m)
    (sameSide : x 0 < x (markerPoint (chain.ray k).val) ↔
      x (Fin.last (word.length + 1)) < x (markerPoint (chain.ray k).val)) :
    Odd (raysAt x (x (markerPoint (chain.ray k).val))).card := by
  have gm : g ∈ blocks.columns i := by simp [columns]
  have highest {p : Gap word} (ov : GapOverlap x p g) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps ov).symm)
    have low := (Finset.mem_insert.mp (columns ▸ pm)).resolve_left ne
    have lower := ((chain.mem_lowerColumns_iff_within checked).mp low).1
    simpa only [Segment.height, gapSegment_height] using lower
  have visible := (chain.ray k).property
  have only := throughAt_eq_singleton_of_visible_highest order injective checked visible (fun ov ne => highest ov ne)
  exact odd_raysAt_of_single_through order.gaps stations
    ⟨(chain.ray k).val, mem_raysAt.mpr ⟨visible.1, rfl⟩⟩
    (by rw [only, Finset.card_singleton]) sameSide

/-- At a left contact, each aligned ray enters the same child on its
geometric right. -/
private theorem ports_at_left_contact
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (k : Fin m)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (aligned : x (markerPoint j) = x (markerPoint (chain.ray k).val)) :
    ¬ chain.Owns k.succ (leftTunnelColumn word j) ∧
      chain.Owns k.succ (rightTunnelColumn word j) := by
  have pass : InGap x (markerPoint j) g := by
    unfold InGap
    rw [aligned]
    exact (chain.ray k).property.2.1
  have low := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 ray pass
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  obtain ⟨_, run⟩ := adjacent_ray_runs j ray
  have start := chain.rightStart k
  have wide := (chain.component k.succ).val.val.ofBelowHeight.span_nonempty checked
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at wide
  have width := order.gaps (rightTunnelColumn word j)
  rw [right] at width
  constructor
  · intro own
    have over := ((chain.owns_iff_span_overlap checked).mp own).2.1
    rw [left, start, aligned] at over
    exact lt_irrefl _ over
  · apply (chain.owns_iff_span_overlap checked).mpr
    refine ⟨?_, ?_, ?_⟩
    · rwa [run]
    · rwa [start, ← aligned]
    · rw [right, aligned, ← start]
      exact wide

/-- Ray cuts whose two incident gaps belong to this child. -/
noncomputable def _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childRays
    (chain : CoveredCeilingChain order injective g m) (t : Fin (m + 1)) : Finset (Fin word.length) :=
  raysBetween (chain.Owns t)

theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.mem_childRays
    (chain : CoveredCeilingChain order injective g m) {t : Fin (m + 1)} {j : Fin word.length} :
    j ∈ chain.childRays t ↔ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) ∧
      (word.get j).switchWalls = true :=
  mem_raysBetween

/-- Right-end parity relative to the right contact's folded side.
The state is zero outside the child. -/
noncomputable def _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childEndState
    (chain : CoveredCeilingChain order injective g m)
    (t : Fin (m + 1)) (base : ZMod 2) (p : Gap word) : ZMod 2 := by
  classical
  exact if chain.Owns t p then (rightEndParity word p : ZMod 2) - base else 0

/-- The difference of the folded sides seen from inside the child.
The geometric right gap of the left contact has the opposite parity
from that contact, while the left gap of the right contact has its parity. -/
def _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childContactOffset
    (chain : CoveredCeilingChain order injective g m) (l r : Fin m) : ZMod 2 :=
  (chain.ray l).val.val + 1 - ((chain.ray r).val.val : ZMod 2)

open RayFaceAccounting.CoveredCeilingChain (childEndState)

/-- The child's state changes at retained rays and at its left
contact. Crossing its right contact preserves the normalized state. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childEndState_step
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.succ = r.castSucc) (j : Fin word.length) :
    let state := chain.childEndState l.succ ((chain.ray r).val.val : ZMod 2)
    (if j ∈ chain.childRays l.succ then (1 : ZMod 2) else 0) +
      (if j ∈ raysAt x (x (markerPoint (chain.ray l).val)) then chain.childContactOffset l r else 0) =
        state j.succ - state j.castSucc := by
  classical
  let t := l.succ
  let leftX := x (markerPoint (chain.ray l).val)
  let base : ZMod 2 := (chain.ray r).val.val
  let group := raysAt x leftX
  let state := chain.childEndState t base
  let offset := chain.childContactOffset l r
  change (if j ∈ chain.childRays t then (1 : ZMod 2) else 0) +
    (if j ∈ group then offset else 0) = state j.succ - state j.castSucc
  have after : 0 < t.val := Nat.zero_lt_succ _
  have before : t.val < m := by change l.succ.val < m; rw [next]; exact r.isLt
  have cast_eq {a b : Nat} (h : a % 2 = b % 2) : (a : ZMod 2) = (b : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' a b 2).mpr h
  have memIff : j ∈ group ↔ (word.get j).switchWalls = true ∧ x (markerPoint j) = leftX := mem_raysAt
  by_cases atLeft : j ∈ group
  · obtain ⟨ray, aligned⟩ := memIff.mp atLeft
    obtain ⟨out, own⟩ := ports_at_left_contact chain checked l ray aligned
    change ¬ chain.Owns t (leftTunnelColumn word j) at out
    change chain.Owns t (rightTunnelColumn word j) at own
    have bits := (RayStationStack.aligned_agree order injective stations checked ray
      (chain.ray l).property.1 aligned).2
    have inside : (rightEndParity word (rightTunnelColumn word j) : ZMod 2) - base = offset := by
      rw [(rightEndParity_of_ray ray).2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, cast_eq bits]
      rfl
    cases direction : goingRight word j.val <;>
      simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ↓reduceIte] at out own inside
    all_goals
      have notRetained : j ∉ chain.childRays t := fun h => out (by
        obtain ⟨⟨a, b⟩, _⟩ := (chain.mem_childRays).mp h
        first | exact a | exact b)
      simp [ite_eq_right notRetained, ite_eq_left atLeft, state, childEndState, out, own, inside,
        ZMod.neg_eq_self_mod_two]
  · rw [ite_eq_right atLeft, add_zero]
    have exitZero (exits : chain.Leaves t j) : state j.succ - state j.castSucc = 0 := by
      obtain ⟨k, ray, aligned, side⟩ := chain.interior_exit_at_contact stations checked after before exits
      rcases side with ⟨eq, _⟩ | ⟨eq, own⟩
      · have sameContact : k = l := Fin.succ_injective _ eq
        exact (atLeft (memIff.mpr ⟨ray, by simpa only [sameContact] using aligned⟩)).elim
      · have sameContact : k = r := Fin.castSucc_injective _ (eq.trans next)
        subst k
        have rightBoundary : (chain.component t).val.val.spanRight = x (markerPoint j) :=
          (congrArg (fun b => (chain.component b).val.val.spanRight) next).trans
            ((chain.leftEnd r).trans aligned.symm)
        have out : ¬ chain.Owns t (rightTunnelColumn word j) := by
          intro h
          have overlap := ((chain.owns_iff_span_overlap checked).mp h).2.2
          rw [(adjacent_ray_gaps _ ray).2, rightBoundary] at overlap
          exact lt_irrefl _ overlap
        have bits := (RayStationStack.aligned_agree order injective stations checked ray
          (chain.ray r).property.1 aligned).2
        have inside : (rightEndParity word (leftTunnelColumn word j) : ZMod 2) - base = 0 := by
          rw [(rightEndParity_of_ray ray).1, ZMod.natCast_mod, cast_eq bits, sub_self]
        cases direction : goingRight word j.val <;>
          simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ↓reduceIte] at out own inside
        all_goals simp [state, childEndState, own, out, inside]
    by_cases start : chain.Owns t j.castSucc <;> by_cases finish : chain.Owns t j.succ
    · by_cases ray : (word.get j).switchWalls = true
      · rw [ite_eq_left ((chain.mem_childRays).mpr ⟨⟨start, finish⟩, ray⟩)]
        simp only [state, childEndState, ite_eq_left start, ite_eq_left finish]
        rw [sub_sub_sub_cancel_right]
        exact (ray_step_mod_two ray).symm
      · rw [ite_eq_right (fun h => ray ((chain.mem_childRays).mp h).2)]
        simp [state, childEndState, start, finish, rightEndParity_eq_of_turn (Bool.eq_false_iff.mpr ray)]
    · rw [ite_eq_right (fun h => finish ((chain.mem_childRays).mp h).1.2)]
      exact (exitZero (Or.inl ⟨start, finish⟩)).symm
    · rw [ite_eq_right (fun h => start ((chain.mem_childRays).mp h).1.1)]
      exact (exitZero (Or.inr ⟨finish, start⟩)).symm
    · rw [ite_eq_right (fun h => start ((chain.mem_childRays).mp h).1.1)]
      simp [state, childEndState, start, finish]

/-- The parity of the retained rays plus the contribution of the
left contact gives the net change of the child's endpoint state. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childRayCount_parity
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.succ = r.castSucc) :
    let state := chain.childEndState l.succ ((chain.ray r).val.val : ZMod 2)
    ((chain.childRays l.succ).card : ZMod 2) +
      ((raysAt x (x (markerPoint (chain.ray l).val))).card : ZMod 2) * chain.childContactOffset l r =
        state (Fin.last word.length) - state 0 := by
  let state := chain.childEndState l.succ ((chain.ray r).val.val : ZMod 2)
  let group := raysAt x (x (markerPoint (chain.ray l).val))
  let offset := chain.childContactOffset l r
  have count : (group.card : ZMod 2) * offset =
      ∑ j : Fin word.length, if j ∈ group then offset else 0 := by
    rw [show (group.card : ZMod 2) = ∑ j : Fin word.length, if j ∈ group then 1 else 0 by simp, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  change ((chain.childRays l.succ).card : ZMod 2) + (group.card : ZMod 2) * offset =
    state (Fin.last word.length) - state 0
  calc
    _ = ∑ j : Fin word.length, ((if j ∈ chain.childRays l.succ then (1 : ZMod 2) else 0) +
        (if j ∈ group then offset else 0)) := by
          rw [Finset.sum_add_distrib, ← count]
          simp
    _ = ∑ j : Fin word.length, (state j.succ - state j.castSucc) :=
      Finset.sum_congr rfl (fun j _ => chain.childEndState_step stations checked l r next j)
    _ = _ := sum_point_differences state

/-- The two contact sides are opposite exactly when the offset vanishes. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childContactOffset_eq_zero_iff
    (chain : CoveredCeilingChain order injective g m) (l r : Fin m) :
    chain.childContactOffset l r = 0 ↔ (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
  rw [CoveredCeilingChain.childContactOffset, sub_eq_zero, ← Nat.cast_one, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  omega

theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.childRays_eq_empty_of_internal_turns
    (chain : CoveredCeilingChain order injective g m) (t : Fin (m + 1))
    (turns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) : chain.childRays t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
    obtain ⟨⟨a, b⟩, ray⟩ := (chain.mem_childRays).mp hj
    exact Bool.noConfusion (ray.symm.trans (turns j a b))

private theorem left_contact_parity_of_equal_sides_and_even_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.succ = r.castSucc)
    (even : Even (chain.childRays l.succ).card)
    (same : (chain.ray l).val.val % 2 = (chain.ray r).val.val % 2) :
    let state := chain.childEndState l.succ ((chain.ray r).val.val : ZMod 2)
    ((raysAt x (x (markerPoint (chain.ray l).val))).card : ZMod 2) =
      state (Fin.last word.length) - state 0 := by
  have one : chain.childContactOffset l r = 1 := by
    unfold CoveredCeilingChain.childContactOffset
    rw [(ZMod.natCast_eq_natCast_iff' _ _ 2).mpr same]
    abel
  simpa only [even.natCast_zmod_two, one, mul_one, zero_add] using
    chain.childRayCount_parity stations checked l r next

/-- The ceiling keeps just the rays retained by each child and the
rays at contacts between the children. -/
private theorem retained_rays_card_eq_child_and_contact_counts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (owns : Gap word → Prop) (columns : ∀ p, owns p ↔ p ∈ insert g chain.lowerColumns) :
    (raysBetween owns).card = (∑ t : Fin (m + 1), (chain.childRays t).card) +
      ∑ k : Fin m, (raysAt x (x (markerPoint (chain.ray k).val))).card := by
  classical
  let position (k : Fin m) := x (markerPoint (chain.ray k).val)
  let groups (k : Fin m) := raysAt x (position k)
  let internal := Finset.univ.biUnion chain.childRays
  let joining := Finset.univ.biUnion groups
  have grouped : raysBetween owns = internal ∪ joining := by
    ext j
    rw [mem_raysBetween, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨mem, ray⟩
      have lower {p q : Gap word} (pm : owns p) (qm : owns q)
          (eq : gapRun word p = gapRun word q) (different : p ≠ q) :
          p ∈ chain.lowerColumns := by
        apply (Finset.mem_insert.mp ((columns _).mp pm)).resolve_left
        intro atG
        have qLow := (Finset.mem_insert.mp ((columns _).mp qm)).resolve_left (fun atQ => different (atG.trans atQ.symm))
        have low := ((chain.mem_lowerColumns_iff_within checked).mp qLow).1
        simp only [Segment.height, gapSegment_height] at low
        exact (lt_irrefl _) (by rwa [← atG, ← eq] at low)
      have diff : j.castSucc ≠ j.succ :=
        fun eq => (Nat.ne_of_lt (Nat.lt_succ_self j.val)) (congrArg Fin.val eq)
      have eq := ray_same_run j ray
      rcases chain.retained_cut_in_child_or_at_contact stations checked
        ⟨lower mem.1 mem.2 eq diff, lower mem.2 mem.1 eq.symm diff.symm⟩ with ⟨t, a, b⟩ | ⟨k, aligned⟩
      · exact Or.inl ⟨t, chain.mem_childRays.mpr ⟨⟨a, b⟩, ray⟩⟩
      · exact Or.inr ⟨k, mem_raysAt.mpr ⟨ray, aligned⟩⟩
    · rintro (⟨t, mem⟩ | ⟨k, aligned⟩)
      · obtain ⟨⟨a, b⟩, ray⟩ := chain.mem_childRays.mp mem
        have inside {p : Gap word} (own : chain.Owns t p) : owns p :=
          (columns _).mpr (Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, own⟩))
        exact ⟨⟨inside a, inside b⟩, ray⟩
      · obtain ⟨ray, atJ⟩ := mem_raysAt.mp aligned
        have pass : InGap x (markerPoint j) g := by
          unfold InGap
          rw [atJ]
          exact (chain.ray k).property.2.1
        have hi := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 ray pass
        have inside {p : Gap word} (overlap : GapOverlap x p g)
            (low : height (gapRun word p) < height (gapRun word g)) : owns p := by
          have segLow : (gapSegment order injective p).height < (gapSegment order injective g).height := by
            simpa only [Segment.height, gapSegment_height] using low
          apply (columns p).mpr
          exact Finset.mem_insert_of_mem ((chain.mem_lowerColumns_iff_within checked).mpr
            ⟨segLow, Within.of_overlap segLow.le overlap⟩)
        exact ⟨⟨inside (gap_overlap_at_end pass (order.gaps j.castSucc) (Or.inr rfl)).symm hi,
          inside (gap_overlap_at_end pass (order.gaps j.succ) (Or.inl rfl)).symm
            (by rwa [← ray_same_run j ray])⟩, ray⟩
  have positionInj : Function.Injective position := by
    apply StrictMono.injective
    intro a b lt
    have inc := chain.ordered (show a.succ < b.succ from Nat.succ_lt_succ lt)
    change (chain.component a.succ).val.val.spanLeft < (chain.component b.succ).val.val.spanLeft at inc
    simpa only [position, chain.rightStart] using inc
  have joiningDisjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint groups := by
    intro a _ b _ ne
    change Disjoint (groups a) (groups b)
    rw [Finset.disjoint_left]
    intro j ja jb
    exact ne (positionInj ((mem_raysAt.mp ja).2.symm.trans (mem_raysAt.mp jb).2))
  have internalDisjoint : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
      chain.childRays := by
    intro a _ b _ ne
    change Disjoint (chain.childRays a) (chain.childRays b)
    rw [Finset.disjoint_left]
    intro j ja jb
    exact ne (chain.owns_unique checked (chain.mem_childRays.mp ja).1.1 (chain.mem_childRays.mp jb).1.1)
  have apart : Disjoint internal joining := by
    rw [Finset.disjoint_left]
    intro j internalMem joiningMem
    obtain ⟨t, _, atChild⟩ := Finset.mem_biUnion.mp internalMem
    obtain ⟨k, _, atContact⟩ := Finset.mem_biUnion.mp joiningMem
    obtain ⟨⟨startOwn, finishOwn⟩, ray⟩ := chain.mem_childRays.mp atChild
    obtain ⟨out, input⟩ := ports_at_left_contact chain checked k ray (mem_raysAt.mp atContact).2
    have incidentOwn : chain.Owns t (leftTunnelColumn word j) ∧ chain.Owns t (rightTunnelColumn word j) := by
      cases dir : goingRight word j.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir, startOwn, finishOwn]
    exact out (chain.owns_unique checked incidentOwn.2 input ▸ incidentOwn.1)
  rw [grouped, Finset.card_union_of_disjoint apart]
  change (Finset.univ.biUnion chain.childRays).card + (Finset.univ.biUnion groups).card = _
  rw [Finset.card_biUnion internalDisjoint, Finset.card_biUnion joiningDisjoint]

private theorem even_retained_rays_of_even_children
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (evenChildren : ∀ t, Even (chain.childRays t).card)
    {t : Fin (m + 1)} (start : chain.Owns t 0) (finish : chain.Owns t (Fin.last word.length)) :
    Even (blocks.retainedRays (i := i)).card := by
  classical
  have count := retained_rays_card_eq_child_and_contact_counts chain stations checked
    (· ∈ blocks.columns i) (by simp [columns])
  apply ZMod.natCast_eq_zero_iff_even.mp
  change ((raysBetween (· ∈ blocks.columns i)).card : ZMod 2) = 0
  rw [count, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp only [(evenChildren _).natCast_zmod_two, Finset.sum_const_zero, zero_add]
  calc
    _ = ∑ _k : Fin m, (1 : ZMod 2) := Finset.sum_congr rfl (fun k _ =>
      (blocks.odd_rays_at_contact chain stations checked columns k
        (word_ends_same_side_of_contact chain stations checked start finish k)).natCast_zmod_two)
    _ = (m : ZMod 2) := by simp
    _ = 0 := (Nat.even_iff.mpr (chain.even_contacts checked covered)).natCast_zmod_two

/-- A fixed set of higher gaps passes through every interior word
point of this ceiling that is in the ceiling's horizontal interval. -/
def CeilingUpperGaps (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Gap word) (higher : Finset (Gap word)) : Prop :=
  (∀ p ∈ higher, height (gapRun word g) < height (gapRun word p)) ∧
  ∀ {s : WordPoint word}, InGap x s g → ∀ p, height (gapRun word g) < height (gapRun word p) →
    (InGap x s p ↔ p ∈ higher)

/-- Both terminal word points are on one side of the entire gap. -/
def WordEndsToOneSide (x : WordPoint word → Nat) (g : Gap word) : Prop :=
  (x 0 ≤ x (gapLeft word g) ∧ x (Fin.last (word.length + 1)) ≤ x (gapLeft word g)) ∨
    (x (gapRight word g) ≤ x 0 ∧ x (gapRight word g) ≤ x (Fin.last (word.length + 1)))

theorem WordEndsToOneSide.of_inside {q : Gap word} (ends : WordEndsToOneSide x g)
    (inside : x (gapLeft word g) ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ x (gapRight word g)) :
    WordEndsToOneSide x q :=
  ends.imp (fun h => ⟨h.1.trans inside.1, h.2.trans inside.1⟩)
    (fun h => ⟨inside.2.trans h.1, inside.2.trans h.2⟩)

theorem WordEndsToOneSide.same_side (ends : WordEndsToOneSide x g)
    {s : WordPoint word} (inside : InGap x s g) :
    x 0 < x s ↔ x (Fin.last (word.length + 1)) < x s := by
  rcases ends with ⟨start, finish⟩ | ⟨start, finish⟩
  · exact ⟨fun _ => finish.trans_lt inside.1, fun _ => start.trans_lt inside.1⟩
  · exact ⟨fun h => ((inside.2.trans_le start).not_gt h).elim,
      fun h => ((inside.2.trans_le finish).not_gt h).elim⟩

/-- No higher gap passes over the root of a maximal component. -/
theorem Blocks.ceilingUpperGaps_empty
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns) :
    CeilingUpperGaps x height g ∅ := by
  refine ⟨fun p mem => (Finset.notMem_empty p mem).elim, fun {s} pass p high => ?_⟩
  constructor
  · intro also
    have gm : g ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
    have overlap : GapOverlap x p g := ⟨also.1.trans pass.2, pass.1.trans also.2⟩
    have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap).symm)
    have different : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ high)
    have low := (Finset.mem_insert.mp (columns ▸ pm)).resolve_left different
    have below := ((chain.mem_lowerColumns_iff_within checked).mp low).1
    exact (high.not_gt (by simpa only [Segment.height, gapSegment_height] using below)).elim
  · exact fun h => (Finset.notMem_empty _ h).elim

/-- An interior child's ceiling inherits all the parent's higher gaps,
and the parent ceiling itself becomes one more through gap. -/
theorem ceilingUpperGaps_of_interior_child
    (parent : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    {higher : Finset (Gap word)} (above : CeilingUpperGaps x height g higher) :
    CeilingUpperGaps x height q (insert g higher) := by
  have mem := parent.owns_iff_insert_lowerColumns child checked root
  have qOwn : parent.Owns t q := (mem _).mpr (Finset.mem_insert_self _ _)
  have qLow := ((parent.owns_iff_span_overlap checked).mp qOwn).1
  have inside := parent.gap_strictly_inside_ceiling checked after before qOwn
  have bounds := span_bounds qOwn
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  change (parent.component t).val.val.spanLeft ≤ x (gapLeft word q) ∧
    x (gapRight word q) ≤ (parent.component t).val.val.spanRight at bounds
  refine ⟨fun p hp => ?_, fun {s} pass p high => ?_⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact qLow
    · exact qLow.trans (above.1 _ hp)
  · have throughParent : InGap x s g := ⟨inside.1.trans pass.1, pass.2.trans inside.2⟩
    rw [Finset.mem_insert]
    constructor
    · intro passes
      by_cases equal : p = g
      · exact Or.inl equal
      · right
        have overlap : GapOverlap x p g := ⟨passes.1.trans throughParent.2, throughParent.1.trans passes.2⟩
        apply (above.2 throughParent p ?_).mp passes
        rcases lt_trichotomy (height (gapRun word p)) (height (gapRun word g)) with below | eq | higher
        · have own := (parent.owns_iff_span_overlap checked).mpr
            ⟨below, bounds.1.trans_lt (pass.1.trans passes.2),
              (passes.1.trans pass.2).trans_le bounds.2⟩
          rcases Finset.mem_insert.mp ((mem _).mp own) with rfl | lower
          · exact (lt_irrefl _ high).elim
          · have low := ((child.mem_lowerColumns_iff_within checked).mp lower).1
            exact (high.not_gt (by simpa only [Segment.height, gapSegment_height] using low)).elim
        · exact (DiagramCut.gap_run_ne_of_overlap order.gaps equal overlap (injective eq)).elim
        · exact higher
    · rintro (rfl | h)
      · exact throughParent
      · exact (above.2 throughParent p (above.1 p h)).mpr h

include order injective in
/-- At a visible ray the only through gaps are its ceiling and the
higher gaps. -/
theorem throughAt_eq_ceiling_and_upper_gaps
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    (visible : VisibleToGap x height j g) {higher : Finset (Gap word)}
    (above : CeilingUpperGaps x height g higher) :
    throughAt x (x (markerPoint j)) = insert g higher := by
  ext p
  rw [mem_throughAt, Finset.mem_insert]
  constructor
  · intro pass
    by_cases equal : p = g
    · exact Or.inl equal
    · right
      have overlap : GapOverlap x p g := ⟨pass.1.trans visible.2.1.2, visible.2.1.1.trans pass.2⟩
      apply (above.2 visible.2.1 p ?_).mp pass
      rcases lt_trichotomy (height (gapRun word p)) (height (gapRun word g)) with below | eq | high
      · have aboveRay := RayStationStack.through_higher order injective (geometryValid_of_check checked).2 visible.1 pass
        have spans := Horizontal.gap_in_run_span_of_gaps order.gaps p
        exact (visible.2.2.2 ⟨p, aboveRay, below, spans.1.trans pass.1.le, pass.2.le.trans spans.2⟩).elim
      · exact (DiagramCut.gap_run_ne_of_overlap order.gaps equal overlap (injective eq)).elim
      · exact high
  · rintro (rfl | mem)
    · exact visible.2.1
    · exact (above.2 visible.2.1 p (above.1 p mem)).mpr mem

/-- When both word endpoints belong to a different child, they are on
the same side of any gap owned by this child. -/
theorem wordEndsToOneSide_of_distinct_children
    (chain : CoveredCeilingChain order injective g m) (checked : check (drawWord x height) = true)
    {t u : Fin (m + 1)} (apart : t ≠ u)
    (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    {q : Gap word} (own : chain.Owns t q) : WordEndsToOneSide x q := by
  have distinct : (chain.component t).val ≠ (chain.component u).val :=
    fun eq => apart (chain.component.injective (Subtype.ext eq))
  have separated := below_top_spans_separated checked distinct
  have fromStart := endpoint_reaches_child chain start (Or.inl rfl)
  have fromFinish := endpoint_reaches_child chain finish (Or.inr rfl)
  have reach := span_bounds own
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at reach
  exact separated.elim
    (fun side => Or.inr ⟨reach.2.trans (side.trans fromStart.1), reach.2.trans (side.trans fromFinish.1)⟩)
    (fun side => Or.inl ⟨fromStart.2.trans (side.trans reach.1), fromFinish.2.trans (side.trans reach.1)⟩)

include order injective in
/-- All visible contacts have the same crossing parity if the word
ends lie to one side and the set of higher gaps is constant. -/
theorem raysAt_parity_of_ceiling_upper_gaps
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    (visible : VisibleToGap x height j g) {higher : Finset (Gap word)}
    (above : CeilingUpperGaps x height g higher) (ends : WordEndsToOneSide x g) :
    ((raysAt x (x (markerPoint j))).card : ZMod 2) = ((higher.card + 1 : Nat) : ZMod 2) := by
  have parity := raysAt_parity_eq_throughAt_of_same_side order.gaps stations
    ⟨j, mem_raysAt.mpr ⟨visible.1, rfl⟩⟩ (ends.same_side visible.2.1)
  rw [throughAt_eq_ceiling_and_upper_gaps (order := order) (injective := injective) checked visible above,
    Finset.card_insert_of_notMem (fun h => (lt_irrefl _) (above.1 _ h))] at parity
  exact parity

private theorem even_child_rays_of_contact_sum
    (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)}
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (evenChildren : ∀ v, Even (child.childRays v).card)
    (sum : ∑ k : Fin n, ((raysAt x (x (markerPoint (child.ray k).val))).card : ZMod 2) = 0) :
    Even (parent.childRays t).card := by
  have count := retained_rays_card_eq_child_and_contact_counts child stations checked (parent.Owns t)
    (parent.owns_iff_insert_lowerColumns child checked root)
  apply ZMod.natCast_eq_zero_iff_even.mp
  change ((raysBetween (parent.Owns t)).card : ZMod 2) = 0
  rw [count, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  simp only [(evenChildren _).natCast_zmod_two, Finset.sum_const_zero, zero_add, sum]

/-- At arbitrary depth, uniform parity and the even number of contacts
of a covered ceiling give an even total across the contacts. -/
theorem even_child_rays_of_covered_ceiling
    (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)}
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (covered : GapCovered x height q) {higher : Finset (Gap word)}
    (above : CeilingUpperGaps x height q higher) (ends : WordEndsToOneSide x q)
    (evenChildren : ∀ v, Even (child.childRays v).card) :
    Even (parent.childRays t).card := by
  apply even_child_rays_of_contact_sum parent stations checked child root evenChildren
  let parity : ZMod 2 := (higher.card + 1 : Nat)
  have lengthEven : (n : ZMod 2) = 0 :=
    (Nat.even_iff.mpr (child.even_contacts checked covered)).natCast_zmod_two
  calc
    _ = ∑ _k : Fin n, parity := Finset.sum_congr rfl fun k _ =>
      raysAt_parity_of_ceiling_upper_gaps (order := order) (injective := injective)
        stations checked (child.ray k).property above ends
    _ = (n : ZMod 2) * parity := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = 0 := by rw [lengthEven, zero_mul]

/-- If both endpoints belong to another child, a ray under the
interior child's own ceiling sees exactly two through gaps. With
cut-free grandchildren this makes the child's retained ray count even. -/
theorem Blocks.even_child_rays_of_nested_covered_ceiling
    (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (columns : blocks.columns i = insert g parent.lowerColumns)
    {t u : Fin (m + 1)} (after : 0 < t.val) (before : t.val < m) (different : t ≠ u)
    (start : parent.Owns u 0) (finish : parent.Owns u (Fin.last word.length))
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (noCut : ∀ v (j : Fin word.length), ¬ (child.Owns v j.castSucc ∧ child.Owns v j.succ)) :
    Even (parent.childRays t).card := by
  have above := ceilingUpperGaps_of_interior_child parent checked after before child root
    (blocks.ceilingUpperGaps_empty parent checked columns)
  have qOwn := (parent.owns_iff_insert_lowerColumns child checked root q).mpr (Finset.mem_insert_self _ _)
  have ends := wordEndsToOneSide_of_distinct_children parent checked different start finish qOwn
  have evenChildren (v : Fin (n + 1)) : Even (child.childRays v).card := by
    rw [child.childRays_eq_empty_of_internal_turns v (fun j a b => (noCut v j ⟨a, b⟩).elim), Finset.card_empty]
    exact Even.zero
  apply even_child_rays_of_contact_sum parent stations checked child root evenChildren
  apply Finset.sum_eq_zero
  intro k _
  have parity := raysAt_parity_of_ceiling_upper_gaps (order := order) (injective := injective)
    stations checked (child.ray k).property above ends
  simpa using parity.trans (by decide : ((1 + 1 : Nat) : ZMod 2) = 0)

/-- When the left contact has odd ray count and neither word endpoint
belongs to the child, opposite contacts are equivalent to an even
number of retained rays in that child. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.opposite_contacts_iff_even_child_rays
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.val + 1 = r.val)
    (start : ¬ chain.Owns l.succ 0) (finish : ¬ chain.Owns l.succ (Fin.last word.length))
    (odd : Odd (raysAt x (x (markerPoint (chain.ray l).val))).card) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 ↔ Even (chain.childRays l.succ).card := by
  have count := chain.childRayCount_parity stations checked l r (Fin.ext next)
  simp only [childEndState, ite_eq_right start, ite_eq_right finish, odd.natCast_zmod_two,
    one_mul, sub_self] at count
  have equal : ((chain.childRays l.succ).card : ZMod 2) = chain.childContactOffset l r := by
    calc
      _ = ((chain.childRays l.succ).card : ZMod 2) + chain.childContactOffset l r -
            chain.childContactOffset l r := by abel
      _ = _ := by rw [count, zero_sub, ZMod.neg_eq_self_mod_two]
  rw [← chain.childContactOffset_eq_zero_iff, ← equal, ZMod.natCast_eq_zero_iff_even]

theorem Blocks.opposite_contacts_iff_even_child_rays
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (l r : Fin m) (next : l.val + 1 = r.val)
    (start : ¬ chain.Owns l.succ 0) (finish : ¬ chain.Owns l.succ (Fin.last word.length))
    (sameSide : x 0 < x (markerPoint (chain.ray l).val) ↔
      x (Fin.last (word.length + 1)) < x (markerPoint (chain.ray l).val)) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 ↔ Even (chain.childRays l.succ).card :=
  chain.opposite_contacts_iff_even_child_rays stations checked l r next start finish
    (blocks.odd_rays_at_contact chain stations checked columns l sameSide)

/-- An interior child retaining only turns and owning neither word
endpoint has opposite facing contacts if both endpoints lie on the
same side of its left contact. -/
theorem Blocks.opposite_contacts_of_turn_only_interior_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (l r : Fin m) (next : l.val + 1 = r.val)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns l.succ j.castSucc → chain.Owns l.succ j.succ →
      (word.get j).switchWalls = false)
    (start : ¬ chain.Owns l.succ 0) (finish : ¬ chain.Owns l.succ (Fin.last word.length))
    (sameSide : x 0 < x (markerPoint (chain.ray l).val) ↔
      x (Fin.last (word.length + 1)) < x (markerPoint (chain.ray l).val)) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
  apply (blocks.opposite_contacts_iff_even_child_rays chain stations checked columns l r next start finish
    sameSide).mpr
  rw [chain.childRays_eq_empty_of_internal_turns _ onlyTurns, Finset.card_empty]
  exact Even.zero

/-- If all children retain an even number of rays and one child
owns both word ends, every interior child has opposite facing contacts. -/
theorem Blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (evenChildren : ∀ t, Even (chain.childRays t).card)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (l r : Fin m) (next : l.val + 1 = r.val) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
  have sameSide := word_ends_same_side_of_contact chain stations checked start finish l
  by_cases child : l.succ = u
  · intro same
    have count := left_contact_parity_of_equal_sides_and_even_child chain stations checked l r (Fin.ext next)
      (evenChildren _) same
    have odd := blocks.odd_rays_at_contact chain stations checked columns l sameSide
    have even := even_retained_rays_of_even_children blocks chain stations checked covered
      columns evenChildren start finish
    have inside {p : Gap word} (own : chain.Owns u p) : p ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨_, own⟩)
    have ends := retainedRayCount_parity blocks order injective stations checked (inside start) (inside finish)
    rw [even.natCast_zmod_two] at ends
    have stateEq := sub_eq_zero.mp ends.symm
    have startHere : chain.Owns l.succ 0 := child.symm ▸ start
    have finishHere : chain.Owns l.succ (Fin.last word.length) := child.symm ▸ finish
    simp only [childEndState, ite_eq_left startHere, ite_eq_left finishHere,
      stateEq, sub_self, odd.natCast_zmod_two] at count
    exact one_ne_zero count
  · exact (blocks.opposite_contacts_iff_even_child_rays chain stations checked columns l r next
      (fun own => child (chain.owns_unique checked own start))
      (fun own => child (chain.owns_unique checked own finish)) sameSide).mpr (evenChildren _)

/-- If all children retain only turns and a single child owns both
word ends, every interior child has opposite facing contacts. -/
theorem Blocks.opposite_contacts_of_turn_only_children_with_word_ends_in_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (l r : Fin m) (next : l.val + 1 = r.val) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 :=
  blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child chain stations checked covered columns
    (fun t => by rw [chain.childRays_eq_empty_of_internal_turns t (onlyTurns t), Finset.card_empty]; exact Even.zero)
    start finish l r next

/-- With opposite facing contacts, every gap of a turn-only interior
child has the same folded side at its right endpoint. -/
theorem CoveredCeilingChain.right_end_parity_of_turn_only_interior_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.succ = r.castSucc)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns l.succ j.castSucc → chain.Owns l.succ j.succ →
      (word.get j).switchWalls = false)
    (opposite : (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2) :
    ∀ p, chain.Owns l.succ p → rightEndParity word p = (chain.ray r).val.val % 2 := by
  let base : ZMod 2 := (chain.ray r).val.val
  let state := chain.childEndState l.succ base
  have offset := (chain.childContactOffset_eq_zero_iff l r).mpr opposite
  have empty := chain.childRays_eq_empty_of_internal_turns _ onlyTurns
  have step (j : Fin word.length) : state j.castSucc = state j.succ := by
    have delta := chain.childEndState_step stations checked l r next j
    have same : (0 : ZMod 2) = state j.succ - state j.castSucc := by
      simpa only [empty, Finset.notMem_empty, ite_false, offset, ite_self, add_zero] using delta
    exact (sub_eq_zero.mp same.symm).symm
  have all (p : Gap word) : state 0 = state p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  let port := leftTunnelColumn word (chain.ray r).val
  have anchor : chain.Owns l.succ port := next.symm ▸ chain.leftPort r
  have initial : state 0 = 0 := (all port).trans (by
    simp only [state, childEndState, ite_eq_left anchor, port, (rightEndParity_of_ray (chain.ray r).property.1).1,
      base, ZMod.natCast_mod, sub_self])
  intro p own
  have zero : (rightEndParity word p : ZMod 2) - base = 0 := by
    simpa only [state, childEndState, ite_eq_left own] using (all p).symm.trans initial
  have bit : rightEndParity word p < 2 := by
    unfold rightEndParity
    split <;> omega
  exact (Nat.mod_eq_of_lt bit).symm.trans ((ZMod.natCast_eq_natCast_iff' _ _ 2).mp (sub_eq_zero.mp zero))

/-- With no retained cuts in any child, the facing contacts of an
interior child of a covered ceiling have opposite folded sides. If
neither gap at the contacts spans the child, the child contains both
word ends. Counting the rays of the maximal component gives their
endpoint parity in this case. -/
theorem Blocks.opposite_contacts_of_no_retained_child_cuts
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (noCut : ∀ t (j : Fin word.length), ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    (j k : Fin m) (next : j.val + 1 = k.val) : (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := by
  let t := j.succ
  have atRight : t = k.castSucc := Fin.ext next
  have after : 0 < t.val := Nat.zero_lt_succ _
  have before : t.val < m := by change j.val + 1 < m; rw [next]; exact k.isLt
  have spanning (span : ∃ p, chain.Spans t p) : (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := by
    obtain ⟨p, _, left, right⟩ := span
    rw [chain.rightStart j] at left
    rw [atRight, chain.leftEnd k] at right
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked left right
  by_cases both : chain.Owns t 0 ∧ chain.Owns t (Fin.last word.length)
  · exact blocks.opposite_contacts_of_turn_only_children_with_word_ends_in_child chain stations checked covered
      columns (fun t j left right => (noCut t j ⟨left, right⟩).elim) both.1 both.2 j k next
  · exact spanning (chain.interior_child_has_spanning_gap stations checked after before (noCut t) both)

end MapFolding.ComponentAssembly
