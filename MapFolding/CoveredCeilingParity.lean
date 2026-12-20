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

private noncomputable def Blocks.retainedRays : Finset (Fin word.length) := by
  classical
  exact Finset.univ.filter fun j => RetainedCut (blocks.columns i) j ∧ (word.get j).switchWalls = true

private theorem Blocks.mem_retainedRays {j : Fin word.length} :
    j ∈ blocks.retainedRays (i := i) ↔ RetainedCut (blocks.columns i) j ∧ (word.get j).switchWalls = true := by
  classical
  simp [retainedRays]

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

private theorem even_retained_rays_of_word_ends_in_child
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    {t : Fin (m + 1)} (start : chain.Owns t 0) (finish : chain.Owns t (Fin.last word.length)) :
    Even (blocks.retainedRays (i := i)).card := by
  classical
  let position (k : Fin m) := x (markerPoint (chain.ray k).val)
  let groups (k : Fin m) := raysAt x (position k)
  have gm : g ∈ blocks.columns i := by simp [columns]
  have atContact (k : Fin m) : Odd (groups k).card :=
    blocks.odd_rays_at_contact chain stations checked columns k
      (word_ends_same_side_of_contact chain stations checked start finish k)
  have grouped : blocks.retainedRays (i := i) = Finset.univ.biUnion groups := by
    ext j
    rw [blocks.mem_retainedRays, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨mem, ray⟩
      have lower {p q : Gap word} (pm : p ∈ blocks.columns i) (qm : q ∈ blocks.columns i)
          (eq : gapRun word p = gapRun word q) (different : p ≠ q) :
          p ∈ chain.lowerColumns := by
        apply (Finset.mem_insert.mp (columns ▸ pm)).resolve_left
        intro atG
        have qLow := (Finset.mem_insert.mp (columns ▸ qm)).resolve_left (fun atQ => different (atG.trans atQ.symm))
        have low := ((chain.mem_lowerColumns_iff_within checked).mp qLow).1
        simp only [Segment.height, gapSegment_height] at low
        exact (lt_irrefl _) (by rwa [← atG, ← eq] at low)
      have diff : j.castSucc ≠ j.succ :=
        fun eq => (Nat.ne_of_lt (Nat.lt_succ_self j.val)) (congrArg Fin.val eq)
      have eq := ray_same_run j ray
      obtain ⟨k, aligned⟩ := chain.exists_aligned_contact_of_no_retained_rays stations checked onlyTurns
        ⟨lower mem.1 mem.2 eq diff, lower mem.2 mem.1 eq.symm diff.symm⟩ ray
      exact ⟨k, mem_raysAt.mpr ⟨ray, aligned⟩⟩
    · rintro ⟨k, aligned⟩
      obtain ⟨ray, atJ⟩ := mem_raysAt.mp aligned
      have pass : InGap x (markerPoint j) g := by
        unfold InGap
        rw [atJ]
        exact (chain.ray k).property.2.1
      have a := blocks.overlaps (gap_overlap_at_end pass (order.gaps j.castSucc) (Or.inr rfl))
      have b := blocks.overlaps (gap_overlap_at_end pass (order.gaps j.succ) (Or.inl rfl))
      exact ⟨⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans a),
        blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans b)⟩, ray⟩
  have positionInj : Function.Injective position := by
    apply StrictMono.injective
    intro a b lt
    have inc := chain.ordered (show a.succ < b.succ from Nat.succ_lt_succ lt)
    change (chain.component a.succ).val.val.spanLeft < (chain.component b.succ).val.val.spanLeft at inc
    simpa only [position, chain.rightStart] using inc
  have disjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint groups := by
    intro a _ b _ ne
    change Disjoint (groups a) (groups b)
    rw [Finset.disjoint_left]
    intro j ja jb
    exact ne (positionInj ((mem_raysAt.mp ja).2.symm.trans (mem_raysAt.mp jb).2))
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [grouped, Finset.card_biUnion disjoint, Nat.cast_sum]
  calc
    ∑ k : Fin m, ((groups k).card : ZMod 2) = ∑ _k : Fin m, (1 : ZMod 2) :=
      Finset.sum_congr rfl (fun k _ => (atContact k).natCast_zmod_two)
    _ = (m : ZMod 2) := by simp
    _ = 0 := (Nat.even_iff.mpr (chain.even_contacts checked covered)).natCast_zmod_two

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

private noncomputable def childEndState
    (chain : CoveredCeilingChain order injective g m)
    (t : Fin (m + 1)) (base : ZMod 2) (p : Gap word) : ZMod 2 := by
  classical
  exact if chain.Owns t p then (rightEndParity word p : ZMod 2) - base else 0

/-- If the two contacts have the same folded side, the left crossing
count modulo two is the change of the child's endpoint state. -/
private theorem left_contact_parity_of_equal_sides
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (l r : Fin m) (next : l.succ = r.castSucc)
    (onlyTurns : ∀ j : Fin word.length, chain.Owns l.succ j.castSucc → chain.Owns l.succ j.succ →
      (word.get j).switchWalls = false)
    (same : (chain.ray l).val.val % 2 = (chain.ray r).val.val % 2) :
    let state := childEndState chain l.succ ((chain.ray r).val.val : ZMod 2)
    ((raysAt x (x (markerPoint (chain.ray l).val))).card : ZMod 2) =
      state (Fin.last word.length) - state 0 := by
  classical
  let t := l.succ
  let leftX := x (markerPoint (chain.ray l).val)
  let base : ZMod 2 := (chain.ray r).val.val
  let group := raysAt x leftX
  let state := childEndState chain t base
  change (group.card : ZMod 2) = state (Fin.last word.length) - state 0
  have after : 0 < t.val := Nat.zero_lt_succ _
  have before : t.val < m := by change l.succ.val < m; rw [next]; exact r.isLt
  have asBase {j : Fin word.length} (h : j.val % 2 = (chain.ray r).val.val % 2) :
      (j.val : ZMod 2) = base := by
    simpa only [ZMod.natCast_mod] using congrArg (fun a : Nat => (a : ZMod 2)) h
  have step (j : Fin word.length) : (if j ∈ group then (1 : ZMod 2) else 0) =
      state j.succ - state j.castSucc := by
    have memIff : j ∈ group ↔ (word.get j).switchWalls = true ∧ x (markerPoint j) = leftX := mem_raysAt
    by_cases atLeft : j ∈ group
    · obtain ⟨ray, aligned⟩ := memIff.mp atLeft
      obtain ⟨out, own⟩ := ports_at_left_contact chain checked l ray aligned
      change ¬ chain.Owns t (leftTunnelColumn word j) at out
      change chain.Owns t (rightTunnelColumn word j) at own
      have bits := (RayStationStack.aligned_agree order injective stations checked ray
        (chain.ray l).property.1 aligned).2
      have inside : (rightEndParity word (rightTunnelColumn word j) : ZMod 2) - base = 1 := by
        rw [(rightEndParity_of_ray ray).2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, asBase (bits.trans same)]
        abel
      rw [ite_eq_left atLeft]
      cases direction : goingRight word j.val <;>
        simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ↓reduceIte] at out own inside
      · simp [state, childEndState, out, own, inside, show -(1 : ZMod 2) = 1 by decide]
      · simp [state, childEndState, out, own, inside]
    · rw [ite_eq_right atLeft]
      have exitZero (exits : chain.Leaves t j) : state j.succ - state j.castSucc = 0 := by
        obtain ⟨k, ray, aligned, side⟩ := chain.interior_exit_at_contact stations checked after before exits
        rcases side with ⟨eq, _⟩ | ⟨eq, own⟩
        · have sameContact : k = l := Fin.ext (by have a := congrArg Fin.val eq; simp [t] at a; omega)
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
            rw [(rightEndParity_of_ray ray).1, ZMod.natCast_mod, asBase bits, sub_self]
          cases direction : goingRight word j.val <;>
            simp only [leftTunnelColumn, rightTunnelColumn, direction, Bool.false_eq_true, ↓reduceIte] at out own inside
          all_goals simp [state, childEndState, own, out, inside]
      by_cases first : chain.Owns t j.castSucc <;> by_cases second : chain.Owns t j.succ
      · simp [state, childEndState, first, second, rightEndParity_eq_of_turn (onlyTurns j first second)]
      · exact (exitZero (Or.inl ⟨first, second⟩)).symm
      · exact (exitZero (Or.inr ⟨second, first⟩)).symm
      · simp [state, childEndState, first, second]
  calc
    (group.card : ZMod 2) = ∑ j : Fin word.length, (if j ∈ group then (1 : ZMod 2) else 0) := by simp
    _ = ∑ j : Fin word.length, (state j.succ - state j.castSucc) :=
      Finset.sum_congr rfl (fun j _ => step j)
    _ = _ := sum_point_differences state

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
  intro same
  have count := left_contact_parity_of_equal_sides chain stations checked l r (Fin.ext next) onlyTurns same
  have odd := blocks.odd_rays_at_contact chain stations checked columns l sameSide
  simp only [childEndState, ite_eq_right start, ite_eq_right finish, sub_self, odd.natCast_zmod_two] at count
  exact one_ne_zero count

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
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
  have sameSide := word_ends_same_side_of_contact chain stations checked start finish l
  by_cases child : l.succ = u
  · intro same
    have count := left_contact_parity_of_equal_sides chain stations checked l r (Fin.ext next) (onlyTurns _) same
    have odd := blocks.odd_rays_at_contact chain stations checked columns l sameSide
    have even := even_retained_rays_of_word_ends_in_child blocks chain stations checked covered
      columns onlyTurns start finish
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
  · exact blocks.opposite_contacts_of_turn_only_interior_child chain stations checked columns l r next
      (onlyTurns _) (fun own => child (chain.owns_unique checked own start))
      (fun own => child (chain.owns_unique checked own finish)) sameSide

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
  classical
  let t := l.succ
  let base := (chain.ray r).val.val % 2
  let state (p : Gap word) := if chain.Owns t p then rightEndParity word p else base
  have after : 0 < t.val := Nat.zero_lt_succ _
  have before : t.val < m := by change l.succ.val < m; rw [next]; exact r.isLt
  have crossing {j : Fin word.length} (leaves : chain.Leaves t j) :
      state j.castSucc = state j.succ := by
    obtain ⟨k, ray, aligned, side⟩ := chain.interior_exit_at_contact stations checked after before leaves
    have bits := (RayStationStack.aligned_agree order injective stations checked ray
      (chain.ray k).property.1 aligned).2
    have exitsPort :
        (chain.Owns t (rightTunnelColumn word j) ∧ ¬ chain.Owns t (leftTunnelColumn word j)) ∨
        (chain.Owns t (leftTunnelColumn word j) ∧ ¬ chain.Owns t (rightTunnelColumn word j)) := by
      cases dir : goingRight word j.val <;>
        simpa [CoveredCeilingChain.Leaves, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using leaves
    have equal : state (leftTunnelColumn word j) = state (rightTunnelColumn word j) := by
      rcases side with ⟨eq, own⟩ | ⟨eq, own⟩
      · have same : k = l := Fin.succ_injective _ eq
        subst k
        have out := exitsPort.elim And.right (fun h => (h.2 own).elim)
        have inside : rightEndParity word (rightTunnelColumn word j) = base := by
          rw [(rightEndParity_of_ray ray).2]
          unfold base
          omega
        simp [state, own, out, inside]
      · have same : k = r := Fin.castSucc_injective _ (eq.trans next)
        subst k
        have out := exitsPort.elim (fun h => (h.2 own).elim) And.right
        simp [state, own, out, (rightEndParity_of_ray ray).1, base, bits]
    cases dir : goingRight word j.val
    · simpa only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] using equal.symm
    · simpa only [leftTunnelColumn, rightTunnelColumn, dir, ↓reduceIte] using equal
  have step (j : Fin word.length) : state j.castSucc = state j.succ := by
    by_cases a : chain.Owns t j.castSucc <;> by_cases b : chain.Owns t j.succ
    · simp [state, a, b, rightEndParity_eq_of_turn (onlyTurns j a b)]
    · exact crossing (Or.inl ⟨a, b⟩)
    · exact crossing (Or.inr ⟨b, a⟩)
    · simp [state, a, b]
  have all (p : Gap word) : state 0 = state p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  let port := leftTunnelColumn word (chain.ray r).val
  have anchor : chain.Owns t port := by
    change chain.Owns l.succ port
    rw [next]
    exact chain.leftPort r
  have initial : state 0 = base := (all port).trans (by
    rw [show state port = rightEndParity word port from ite_eq_left anchor]
    exact (rightEndParity_of_ray (chain.ray r).property.1).1)
  intro p own
  change chain.Owns t p at own
  simpa only [state, ite_eq_left own] using (all p).symm.trans initial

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
  · by_cases hasSpan : ∃ p, chain.Spans t p
    · exact spanning hasSpan
    have terminal {p : Gap word} (own : chain.Owns t p) : p = 0 ∨ p = Fin.last word.length := by
      by_contra! nonterminal
      exact hasSpan ⟨p, chain.nonterminal_gap_spans_interior_child stations checked after before (noCut t)
        own nonterminal.1 nonterminal.2⟩
    let p := rightTunnelColumn word (chain.ray j).val
    let q := leftTunnelColumn word (chain.ray k).val
    have pOwn : chain.Owns t p := chain.rightPort j
    have qOwn : chain.Owns t q := atRight.symm ▸ chain.leftPort k
    have left := congrArg x (adjacent_ray_gaps _ (chain.ray j).property.1).2
    have right := congrArg x (adjacent_ray_gaps _ (chain.ray k).property.1).1
    have neat : p ≠ q := by
      intro eq
      exact hasSpan ⟨p, pOwn, left.trans (chain.rightStart j).symm,
        eq.symm ▸ right.trans ((congrArg (fun a => (chain.component a).val.val.spanRight) atRight).trans
          (chain.leftEnd k)).symm⟩
    have even := even_retained_rays_of_word_ends_in_child blocks chain stations checked covered
      columns (fun t j left right => (noCut t j ⟨left, right⟩).elim) both.1 both.2
    have inside {p : Gap word} (own : chain.Owns t p) : p ∈ blocks.columns i :=
      columns.symm ▸ Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨_, own⟩)
    have atEnds := retainedRayCount_parity blocks order injective stations checked (inside both.1) (inside both.2)
    rw [even.natCast_zmod_two] at atEnds
    have stateEq := sub_eq_zero.mp atEnds.symm
    have same : (rightEndParity word p : ZMod 2) = (rightEndParity word q : ZMod 2) := by
      rcases terminal pOwn with hp | hp <;> rcases terminal qOwn with hq | hq
      · exact (neat (hp.trans hq.symm)).elim
      · rw [hp, hq]; exact stateEq.symm
      · rw [hp, hq]; exact stateEq
      · exact (neat (hp.trans hq.symm)).elim
    have leftSide : rightEndParity word p = ((chain.ray j).val.val + 1) % 2 :=
      (rightEndParity_of_ray (chain.ray j).property.1).2
    have rightSide : rightEndParity word q = (chain.ray k).val.val % 2 :=
      (rightEndParity_of_ray (chain.ray k).property.1).1
    rw [leftSide, rightSide] at same
    have bits := congrArg ZMod.val same
    simp only [ZMod.val_natCast, Nat.mod_mod] at bits
    omega
  · exact spanning (chain.interior_child_has_spanning_gap stations checked after before (noCut t) both)

end MapFolding.ComponentAssembly
