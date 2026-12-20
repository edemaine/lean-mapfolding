import MapFolding.ValleyObstruction
import MapFolding.TurnContraction

/-! A sequence of one or more E W pairs bounded by rays, possibly
with a W turn before the pairs or an E turn after them, is obstructed.
The heights of the peaks would have to decrease at the first pair,
increase at the last pair, and never have an interior minimum. -/

namespace MapFolding.RayDiagram

private theorem finish_eq_start_of_join {runs : List Run} {a b : Run}
    (joined : joins runs a b = true) : a.finish = b.start :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1

/-- Three successive peaks of a checked diagram cannot have a strict
interior height minimum. The runs may carry arbitrary ray marks. -/
theorem middle_peak_not_lower_than_both {runs : List Run} (checked : check runs = true)
    {a b c d e : Run} (ab : (a, b) ∈ runs.zip runs.tail) (bc : (b, c) ∈ runs.zip runs.tail)
    (cd : (c, d) ∈ runs.zip runs.tail) (de : (d, e) ∈ runs.zip runs.tail)
    (abDown : b.height < a.height) (bcUp : b.height < c.height)
    (cdDown : d.height < c.height) (deUp : d.height < e.height)
    (distinct : b.height ≠ d.height) (lowerA : c.height < a.height) (lowerE : c.height < e.height) :
    False := by
  have abJoin := joins_of_check checked ab
  have bcJoin := joins_of_check checked bc
  have cdJoin := joins_of_check checked cd
  have deJoin := joins_of_check checked de
  have cMem := (List.of_mem_zip cd).1
  have bMem := (List.of_mem_zip bc).1
  have dMem := (List.of_mem_zip de).1
  have leftSpan := (outer_span_inside_middle abJoin bcJoin).2 cMem
    (by simpa [min_eq_right abDown.le, max_eq_left abDown.le] using ⟨bcUp, lowerA⟩)
  have rightSpan := (outer_span_inside_middle cdJoin deJoin).1 cMem
    (by simpa [min_eq_left deUp.le, max_eq_right deUp.le] using ⟨cdDown, lowerE⟩)
  rcases lt_or_gt_of_ne distinct with lower | lower
  · have clear := avoids_connector_of_between bcJoin dMem
      (by simpa [min_eq_left bcUp.le, max_eq_right bcUp.le] using ⟨lower, cdDown⟩)
    rw [finish_eq_start_of_join bcJoin] at clear
    exact clear ⟨rightSpan.1.trans (min_le_left _ _), (le_max_left _ _).trans rightSpan.2⟩
  · have clear := avoids_connector_of_between cdJoin bMem
      (by simpa [min_eq_right cdDown.le, max_eq_left cdDown.le] using ⟨lower, bcUp⟩)
    exact clear ⟨leftSpan.1.trans (min_le_right _ _), (le_max_right _ _).trans leftSpan.2⟩

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate

open List TunnelWallOrder

private structure AlternatingValleys (w : List Junction) where
  start : Nat
  count : Nat
  positive : 0 < count
  left : Fin w.length
  right : Fin w.length
  bound : start + 2 * count < w.length
  leftRay : (w.get left).switchWalls = true
  rightRay : (w.get right).switchWalls = true
  east : ∀ i : Fin count, w[start + 2 * i.val]'(by have := i.isLt; omega) = .east
  west : ∀ i : Fin count, w[start + 2 * i.val + 1]'(by have := i.isLt; omega) = .west
  leftEnds : left.val + 1 = start ∨
    ∃ j : Fin w.length, left.val + 1 = j.val ∧ j.val + 1 = start ∧ w.get j = .west
  rightEnds : right.val = start + 2 * count ∨
    ∃ j : Fin w.length, j.val = start + 2 * count ∧ j.val + 1 = right.val ∧ w.get j = .east

/-- A contiguous block of one or more E W pairs, immediately bounded
by a ray or by a ray with an initial W or a final E turn. -/
def RayBoundedAlternatingValleys (w : List Junction) : Prop :=
  Nonempty (AlternatingValleys w)

private theorem no_height_sequence {n : Nat} (positive : 0 < n) (y : Fin (n + 1) → Nat)
    (different : ∀ j : Fin n, y j.castSucc ≠ y j.succ)
    (first : y (Fin.succ ⟨0, positive⟩) < y (Fin.castSucc ⟨0, positive⟩))
    (last : y (Fin.castSucc ⟨n - 1, by omega⟩) < y (Fin.succ ⟨n - 1, by omega⟩))
    (noMinimum : ∀ (j : Nat) (bound : j + 1 < n),
      y ⟨j + 1, by omega⟩ < y ⟨j, by omega⟩ →
      ¬ y ⟨j + 1, by omega⟩ < y ⟨j + 2, by omega⟩) : False := by
  have descending (j : Nat) (hj : j < n) : y ⟨j + 1, by omega⟩ < y ⟨j, by omega⟩ := by
    induction j with
    | zero => exact first
    | succ j ih =>
      rcases lt_or_gt_of_ne (different ⟨j + 1, hj⟩) with higher | lower
      · exact (noMinimum j hj (ih (by omega)) higher).elim
      · exact lower
  exact Nat.lt_asymm last (descending (n - 1) (by omega))

namespace AlternatingValleys

variable {w : List Junction} (v : AlternatingValleys w)

private def peak (i : Fin (v.count + 1)) : Fin (w.length + 1) :=
  ⟨v.start + 2 * i.val, by have := v.bound; have := i.isLt; omega⟩
private def low (i : Fin v.count) : Fin (w.length + 1) :=
  ⟨v.start + 2 * i.val + 1, by have := v.bound; have := i.isLt; omega⟩
private def e (i : Fin v.count) : Fin w.length :=
  ⟨v.start + 2 * i.val, by have := v.bound; have := i.isLt; omega⟩
private def u (i : Fin v.count) : Fin w.length :=
  ⟨v.start + 2 * i.val + 1, by have := v.bound; have := i.isLt; omega⟩
private def first : Fin v.count := ⟨0, v.positive⟩
private def last : Fin v.count := ⟨v.count - 1, by have := v.positive; omega⟩

@[simp] private theorem e_before (i : Fin v.count) : (v.e i).castSucc = v.peak i.castSucc := rfl
@[simp] private theorem e_after (i : Fin v.count) : (v.e i).succ = v.low i := rfl
@[simp] private theorem u_before (i : Fin v.count) : (v.u i).castSucc = v.low i := rfl
@[simp] private theorem u_after (i : Fin v.count) : (v.u i).succ = v.peak i.succ :=
  Fin.ext (by simp [u, peak, Nat.mul_add, Nat.add_assoc])

private theorem e_kind (i : Fin v.count) : w.get (v.e i) = .east := v.east i
private theorem u_kind (i : Fin v.count) : w.get (v.u i) = .west := v.west i
private theorem e_turn (i : Fin v.count) : (w.get (v.e i)).switchWalls = false := by
  rw [v.e_kind]; rfl
private theorem u_turn (i : Fin v.count) : (w.get (v.u i)).switchWalls = false := by
  rw [v.u_kind]; rfl
private theorem peak_ne {i j : Fin (v.count + 1)} (ne : i ≠ j) : v.peak i ≠ v.peak j := by
  intro eq
  have values := congrArg Fin.val eq
  change v.start + 2 * i.val = v.start + 2 * j.val at values
  exact ne (Fin.ext (by omega))

private theorem e_same_side (i j : Fin v.count) : (v.e i).val % 2 = (v.e j).val % 2 := by
  change (v.start + 2 * i.val) % 2 = (v.start + 2 * j.val) % 2
  omega
private theorem u_same_side (i j : Fin v.count) : (v.u i).val % 2 = (v.u j).val % 2 := by
  change (v.start + 2 * i.val + 1) % 2 = (v.start + 2 * j.val + 1) % 2
  omega
private theorem e_ne {i j : Fin v.count} (ne : i ≠ j) : v.e i ≠ v.e j := by
  intro eq
  have values := congrArg Fin.val eq
  change v.start + 2 * i.val = v.start + 2 * j.val at values
  exact ne (Fin.ext (by omega))
private theorem u_ne {i j : Fin v.count} (ne : i ≠ j) : v.u i ≠ v.u j := by
  intro eq
  have values := congrArg Fin.val eq
  change v.start + 2 * i.val + 1 = v.start + 2 * j.val + 1 at values
  exact ne (Fin.ext (by omega))

private theorem desc_inner (first : Bool) (layout : TunnelWallOrder first w.get) (i : Fin v.count) :
    InsideTunnel (wallInterval layout.wallRank (v.low i))
      (wallInterval layout.wallRank (v.peak i.castSucc)) := by
  simpa [turnInner, turnOuter, show w[(v.e i).val] = .east from v.e_kind i] using
    layout.turn_inner_inside (v.e i) (v.e_turn i)

private theorem asc_inner (first : Bool) (layout : TunnelWallOrder first w.get) (i : Fin v.count) :
    InsideTunnel (wallInterval layout.wallRank (v.low i))
      (wallInterval layout.wallRank (v.peak i.succ)) := by
  simpa [turnInner, turnOuter, show w[(v.u i).val] = .west from v.u_kind i] using
    layout.turn_inner_inside (v.u i) (v.u_turn i)

include v in
private theorem not_flat (seam : Bool) : ¬ FlatFoldable (Assignment.fromJunctions seam w.get) := by
  rw [flatFoldable_iff_tunnelWallOrder]
  rintro ⟨layout⟩
  let t := wallInterval layout.wallRank
  let p (i : Fin (v.count + 1)) := t (v.peak i)
  let l (i : Fin v.count) := t (v.low i)
  have e0 := v.desc_inner seam layout
  have u0 := v.asc_inner seam layout
  have order (i : Fin v.count) :
      InsideTunnel (p i.castSucc) (p i.succ) ∨ InsideTunnel (p i.succ) (p i.castSucc) := by
    have ne : i.castSucc ≠ i.succ := by
      intro eq
      have same := congrArg Fin.val eq
      simp at same
    exact LaminarTunnels.containers_comparable (layout.laminar (v.peak_ne ne))
      (show (l i).1 ≤ (l i).2 from (layout.ordered _).le) (e0 i) (u0 i)
  have left : InsideTunnel (p v.first.succ) (p v.first.castSucc) := by
    rcases v.leftEnds with rayAt | ⟨k, rayAt, cutAt, readK⟩
    · have col : v.left.succ = v.peak v.first.castSucc := Fin.ext (by simpa [peak, first] using rayAt)
      have dist : v.left ≠ v.u v.first := by
        intro eq
        have same := congrArg Fin.val eq
        simp [u, first] at same
        omega
      have side : v.left.val % 2 = (v.u v.first).val % 2 := by
        simp [u, first]
        omega
      have result := layout.same_side_ray_turn_force_inside dist side v.leftRay (v.u_turn v.first)
        (g := v.left.succ) (Or.inr rfl)
      simp only [turnInner, turnOuter, List.get_eq_getElem,
        show w[(v.u v.first).val] = .west from v.u_kind v.first, u_before, u_after,
        show Junction.west ≠ .east by decide, ite_false, col] at result
      exact result (e0 v.first)
    · refine (order v.first).resolve_left fun rise => ?_
      have ek : w[k.val] = .west := readK
      have turnK : (w.get k).switchWalls = false := by rw [readK]; rfl
      have a : k.castSucc = v.left.succ := Fin.ext rayAt.symm
      have b : k.succ = v.peak v.first.castSucc := Fin.ext (by simpa [peak, first] using cutAt)
      have dist : v.u v.first ≠ k := by
        intro eq
        have same := congrArg Fin.val eq
        simp [u, first] at same
        omega
      have side : (v.u v.first).val % 2 = k.val % 2 := by simp [u, first]; omega
      have result := layout.same_side_turns_force_inside dist side (v.u_turn v.first) turnK
      simp only [turnOuter, turnInner, List.get_eq_getElem, ek,
        show w[(v.u v.first).val] = .west from v.u_kind v.first,
        show Junction.west ≠ .east by decide, ite_false, u_before, u_after, b, a] at result
      have inner := result rise (e0 v.first)
      have different : v.left ≠ v.e v.first := by
        intro eq
        have same := congrArg Fin.val eq
        simp [e, first] at same
        omega
      have parity : v.left.val % 2 = (v.e v.first).val % 2 := by simp [e, first]; omega
      have force := layout.same_side_ray_turn_force_inside different parity v.leftRay (v.e_turn v.first)
        (g := v.left.succ) (Or.inr rfl)
      simp only [turnOuter, turnInner, List.get_eq_getElem,
        show w[(v.e v.first).val] = .east from v.e_kind v.first, ite_true, e_before, e_after] at force
      have opposite := force inner
      have step := layout.turn_inner_inside k turnK
      simp only [turnInner, turnOuter, List.get_eq_getElem, ek,
        show Junction.west ≠ .east by decide, ite_false, a, b] at step
      exact Nat.lt_asymm opposite.1 step.1
  have right : InsideTunnel (p v.last.castSucc) (p v.last.succ) := by
    have lastStep : v.last.val + 1 = v.count := by
      have := v.positive
      dsimp [last]
      omega
    rcases v.rightEnds with rayAt | ⟨k, cutAt, rayAt, readK⟩
    · have col : v.right.castSucc = v.peak v.last.succ := Fin.ext (by
        change v.right.val = v.start + 2 * (v.last.val + 1)
        omega)
      have dist : v.right ≠ v.e v.last := by
        intro eq
        have same := congrArg Fin.val eq
        change v.right.val = v.start + 2 * v.last.val at same
        omega
      have side : v.right.val % 2 = (v.e v.last).val % 2 := by
        change v.right.val % 2 = (v.start + 2 * v.last.val) % 2
        omega
      have result := layout.same_side_ray_turn_force_inside dist side v.rightRay (v.e_turn v.last)
        (g := v.right.castSucc) (Or.inl rfl)
      simp only [turnInner, turnOuter, List.get_eq_getElem,
        show w[(v.e v.last).val] = .east from v.e_kind v.last, ite_true, e_before, e_after, col] at result
      exact result (u0 v.last)
    · refine (order v.last).resolve_right fun fall => ?_
      have ek : w[k.val] = .east := readK
      have turnK : (w.get k).switchWalls = false := by rw [readK]; rfl
      have a : k.succ = v.right.castSucc := Fin.ext rayAt
      have b : k.castSucc = v.peak v.last.succ := Fin.ext (by
        change k.val = v.start + 2 * (v.last.val + 1)
        omega)
      have dist : v.e v.last ≠ k := by
        intro eq
        have same := congrArg Fin.val eq
        change v.start + 2 * v.last.val = k.val at same
        omega
      have side : (v.e v.last).val % 2 = k.val % 2 := by
        change (v.start + 2 * v.last.val) % 2 = k.val % 2
        omega
      have result := layout.same_side_turns_force_inside dist side (v.e_turn v.last) turnK
      simp only [turnOuter, turnInner, List.get_eq_getElem, ek,
        show w[(v.e v.last).val] = .east from v.e_kind v.last, ite_true, e_before, e_after, b, a] at result
      have inner := result fall (u0 v.last)
      have different : v.right ≠ v.u v.last := by
        intro eq
        have same := congrArg Fin.val eq
        change v.right.val = v.start + 2 * v.last.val + 1 at same
        omega
      have parity : v.right.val % 2 = (v.u v.last).val % 2 := by
        change v.right.val % 2 = (v.start + 2 * v.last.val + 1) % 2
        omega
      have force := layout.same_side_ray_turn_force_inside different parity v.rightRay (v.u_turn v.last)
        (g := v.right.castSucc) (Or.inl rfl)
      simp only [turnOuter, turnInner, List.get_eq_getElem, u_before, u_after,
        show w[(v.u v.last).val] = .west from v.u_kind v.last,
        show Junction.west ≠ .east by decide, ite_false] at force
      have opposite := force inner
      have step := layout.turn_inner_inside k turnK
      simp only [turnInner, turnOuter, List.get_eq_getElem, ek, ite_true, a, b] at step
      exact Nat.lt_asymm opposite.1 step.1
  refine no_height_sequence v.positive (fun i => (p i).2) ?_ left.2 right.2 ?_
  · intro j eq
    rcases order j with a | a
    · exact a.2.ne eq
    · exact a.2.ne eq.symm
  · intro j bound down up
    let a : Fin v.count := ⟨j, by omega⟩
    let b : Fin v.count := ⟨j + 1, bound⟩
    have same : a.succ = b.castSucc := rfl
    have ne : a ≠ b := by intro eq; have val := congrArg Fin.val eq; change j = j + 1 at val; omega
    have insideL : InsideTunnel (p a.succ) (p a.castSucc) :=
      (order a).resolve_left (fun h => Nat.lt_asymm down h.2)
    have insideR : InsideTunnel (p b.castSucc) (p b.succ) :=
      (order b).resolve_right (fun h => Nat.lt_asymm up h.2)
    have readEa : w[(v.e a).val] = .east := v.e_kind a
    have readEb : w[(v.e b).val] = .east := v.e_kind b
    have readUa : w[(v.u a).val] = .west := v.u_kind a
    have readUb : w[(v.u b).val] = .west := v.u_kind b
    have westNotEast : Junction.west ≠ .east := by decide
    have lowsL := layout.same_side_turns_force_inside (v.e_ne ne) (v.e_same_side a b) (v.e_turn a) (v.e_turn b)
    simp only [turnInner, turnOuter, List.get_eq_getElem, readEa, readEb, ite_true, e_before, e_after] at lowsL
    have lowsR := layout.same_side_turns_force_inside (v.u_ne ne.symm) (v.u_same_side b a) (v.u_turn b) (v.u_turn a)
    simp only [turnInner, turnOuter, List.get_eq_getElem, readUa, readUb, westNotEast, ite_false, u_before, u_after] at lowsR
    exact Nat.lt_asymm (lowsL (same ▸ insideL) (same ▸ u0 a)).1
      (lowsR (same.symm ▸ insideR) (same.symm ▸ e0 b)).1

open RayDiagram

include v in
private theorem not_checked {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : False := by
  classical
  let runs := drawWord x height
  have draw (g : Fin (w.length + 1)) :
      ∃ r ∈ runs, r.height = height (gapRun w g) := by
    obtain ⟨r, mem, level, _, _⟩ := drawWord_run_of_gap_of_order order.gaps injective g
    exact ⟨r, mem, level⟩
  let run (g : Fin (w.length + 1)) := Classical.choose (draw g)
  have runMem (g : Fin (w.length + 1)) : run g ∈ runs := (Classical.choose_spec (draw g)).1
  have level (g : Fin (w.length + 1)) : (run g).height = height (gapRun w g) :=
    (Classical.choose_spec (draw g)).2
  have pair (k : Fin w.length) (turn : (w.get k).switchWalls = false) :
      (run k.castSucc, run k.succ) ∈ runs.zip runs.tail := by
    obtain ⟨ab, mem, before, after, _⟩ := turn_pair_at_station order stations k turn
    have equalL := drawWord_run_eq_of_height injective (List.of_mem_zip mem).1 (runMem k.castSucc)
      (before.trans (level k.castSucc).symm)
    have equalR := drawWord_run_eq_of_height injective (List.mem_of_mem_tail (List.of_mem_zip mem).2)
      (runMem k.succ) (after.trans (level k.succ).symm)
    have eq : ab = (run k.castSucc, run k.succ) := Prod.ext equalL equalR
    exact eq ▸ mem
  let p (i : Fin (v.count + 1)) := run (v.peak i)
  let l (i : Fin v.count) := run (v.low i)
  have ePair (i : Fin v.count) : (p i.castSucc, l i) ∈ runs.zip runs.tail := by
    simpa only [e_before, e_after] using pair (v.e i) (v.e_turn i)
  have uPair (i : Fin v.count) : (l i, p i.succ) ∈ runs.zip runs.tail := by
    simpa only [u_before, u_after] using pair (v.u i) (v.u_turn i)
  have eLower (i : Fin v.count) : (l i).height < (p i.castSucc).height := by
    simpa only [← level, e_before, e_after] using order.east (v.e i) (v.e_kind i)
  have uLower (i : Fin v.count) : (l i).height < (p i.succ).height := by
    simpa only [← level, u_before, u_after] using order.west (v.u i) (v.u_kind i)
  have fromL (i : Fin v.count) (lt : (p i.castSucc).height < (p i.succ).height) :
      (l i).left ≤ (p i.castSucc).left ∧ (p i.castSucc).right ≤ (l i).right :=
    (outer_span_inside_middle (joins_of_check checked (ePair i)) (joins_of_check checked (uPair i))).1
      (runMem (v.peak i.castSucc))
      (by simpa [min_eq_left (uLower i).le, max_eq_right (uLower i).le] using ⟨eLower i, lt⟩)
  have fromR (i : Fin v.count) (lt : (p i.succ).height < (p i.castSucc).height) :
      (l i).left ≤ (p i.succ).left ∧ (p i.succ).right ≤ (l i).right :=
    (outer_span_inside_middle (joins_of_check checked (ePair i)) (joins_of_check checked (uPair i))).2
      (runMem (v.peak i.succ))
      (by simpa [min_eq_right (eLower i).le, max_eq_left (eLower i).le] using ⟨uLower i, lt⟩)
  have noMark (i : Fin v.count) (mark : Nat × RayMatching.Ray) (mem : mark ∈ (l i).marks) : False := by
    have aHeight : (l i).height = height (gapRun w (v.e i).succ) := by
      rw [e_after]; exact level (v.low i)
    have bHeight : (l i).height = height (gapRun w (v.u i).castSucc) := by
      rw [u_before]; exact level (v.low i)
    obtain ⟨j, _, lo, hi, _, _⟩ := mark_between_turns order injective (runMem (v.low i))
      (v.e_turn i) (v.u_turn i) aHeight bHeight mem
    change v.start + 2 * i.val < j.val at lo
    change j.val < v.start + 2 * i.val + 1 at hi
    omega
  have rayExists (k : Fin w.length) (ray : (w.get k).switchWalls = true) (g : Fin (w.length + 1))
      (same : gapRun w k.castSucc = gapRun w g) : ∃ m, m ∈ (run g).marks := by
    have reads : (toRay w[k.val]).isSome = true := (switchWalls_eq_isRay k).symm.trans ray
    obtain ⟨color, isRay⟩ := Option.isSome_iff_exists.mp reads
    exact ⟨_, marked_on_run order injective (runMem g) k isRay ((level g).trans (congrArg height same.symm))⟩
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have forbid (g : Fin (w.length + 1)) (i : Fin v.count) (lower : (l i).height < (run g).height)
      (span : (l i).left ≤ (run g).left ∧ (run g).right ≤ (l i).right)
      (marks : ∃ m, m ∈ (run g).marks) : False := by
    obtain ⟨m, mem⟩ := marks
    have ⟨lo, hi⟩ := (run g).mark_inside (List.all_eq_true.mp (ordered_of_check checked) _ (runMem g)) mem
    exact noMark i _ (match_of_matchingRays matched (runMem g) (runMem (v.low i)) mem lower
      (by simpa [Run.covers] using And.intro (span.1.trans lo.le) (hi.le.trans span.2)))
  have neighborDifferent (i : Fin v.count) : (p i.castSucc).height ≠ (p i.succ).height := by
    intro equal
    have same := congrArg Fin.val (injective ((level _).symm.trans (equal.trans (level _))))
    have stepE := turn_run_step (v.e i) (v.e_turn i)
    have stepU := turn_run_step (v.u i) (v.u_turn i)
    simp only [e_before, e_after, u_before, u_after] at stepE stepU
    change (gapRun w (v.peak i.castSucc)).val = (gapRun w (v.peak i.succ)).val at same
    omega
  have differentHeights (a b : Fin (w.length + 1))
      (ne : (gapRun w a).val ≠ (gapRun w b).val) : (run a).height ≠ (run b).height :=
    fun eq => ne (congrArg Fin.val (injective ((level a).symm.trans (eq.trans (level b)))))
  have left : (p v.first.succ).height < (p v.first.castSucc).height := by
    apply lt_of_le_of_ne (le_of_not_gt ?_) (neighborDifferent v.first).symm
    intro rise
    have span := fromL v.first rise
    rcases v.leftEnds with rayAt | ⟨k, rayAt, cutAt, readK⟩
    · have col : v.left.succ = v.peak v.first.castSucc := Fin.ext (by simpa [peak, first] using rayAt)
      exact forbid _ _ (eLower v.first) span
        (rayExists v.left v.leftRay _ ((ray_same_run v.left v.leftRay).trans (congrArg (gapRun w) col)))
    · have turnK : (w.get k).switchWalls = false := by rw [readK]; rfl
      have a : k.castSucc = v.left.succ := Fin.ext rayAt.symm
      have b : k.succ = v.peak v.first.castSucc := Fin.ext (by simpa [peak, first] using cutAt)
      let prev := run k.castSucc
      have prevPair : (prev, p v.first.castSucc) ∈ runs.zip runs.tail := by simpa only [b] using pair k turnK
      have prevJoin := joins_of_check checked prevPair
      have prevLow : prev.height < (p v.first.castSucc).height := by
        simpa only [← level, b] using order.west k readK
      have below : (l v.first).height < prev.height := by
        have stepK := turn_run_step k turnK
        have stepE := turn_run_step (v.e v.first) (v.e_turn v.first)
        rw [b] at stepK
        simp only [e_before, e_after] at stepE
        apply lt_of_le_of_ne _ (differentHeights _ _ (by omega))
        apply le_of_not_gt
        intro above
        have clear := avoids_connector_of_between prevJoin (runMem (v.low v.first))
          (by simpa [min_eq_left prevLow.le, max_eq_right prevLow.le] using ⟨above, eLower v.first⟩)
        rw [finish_eq_start_of_join prevJoin] at clear
        exact clear ⟨span.1.trans (min_le_left _ _), (le_max_left _ _).trans span.2⟩
      have prevSpan := (outer_span_inside_middle prevJoin (joins_of_check checked (ePair v.first))).1
        (runMem k.castSucc)
        (by simpa [min_eq_right (eLower v.first).le, max_eq_left (eLower v.first).le] using ⟨below, prevLow⟩)
      exact forbid _ _ below ⟨span.1.trans prevSpan.1, prevSpan.2.trans span.2⟩
        (rayExists v.left v.leftRay _ ((ray_same_run v.left v.leftRay).trans (congrArg (gapRun w) a.symm)))
  have right : (p v.last.castSucc).height < (p v.last.succ).height := by
    apply lt_of_le_of_ne (le_of_not_gt ?_) (neighborDifferent v.last)
    intro fall
    have span := fromR v.last fall
    have lastStep : v.last.val + 1 = v.count := by have := v.positive; dsimp [last]; omega
    rcases v.rightEnds with rayAt | ⟨k, cutAt, rayAt, readK⟩
    · have col : v.right.castSucc = v.peak v.last.succ := Fin.ext (by
        change v.right.val = v.start + 2 * (v.last.val + 1); omega)
      exact forbid _ _ (uLower v.last) span (rayExists v.right v.rightRay _ (congrArg (gapRun w) col))
    · have turnK : (w.get k).switchWalls = false := by rw [readK]; rfl
      have a : k.succ = v.right.castSucc := Fin.ext rayAt
      have b : k.castSucc = v.peak v.last.succ := Fin.ext (by
        change k.val = v.start + 2 * (v.last.val + 1); omega)
      let last := run k.succ
      have lastPair : (p v.last.succ, last) ∈ runs.zip runs.tail := by simpa only [b] using pair k turnK
      have lastJoin := joins_of_check checked lastPair
      have lastLow : last.height < (p v.last.succ).height := by
        simpa only [← level, b] using order.east k readK
      have below : (l v.last).height < last.height := by
        have stepK := turn_run_step k turnK
        have stepU := turn_run_step (v.u v.last) (v.u_turn v.last)
        rw [b] at stepK
        simp only [u_before, u_after] at stepU
        apply lt_of_le_of_ne _ (differentHeights _ _ (by omega))
        apply le_of_not_gt
        intro above
        have clear := avoids_connector_of_between lastJoin (runMem (v.low v.last))
          (by simpa [min_eq_right lastLow.le, max_eq_left lastLow.le] using ⟨above, uLower v.last⟩)
        exact clear ⟨span.1.trans (min_le_right _ _), (le_max_right _ _).trans span.2⟩
      have lastSpan := (outer_span_inside_middle (joins_of_check checked (uPair v.last)) lastJoin).2
        (runMem k.succ)
        (by simpa [min_eq_left (uLower v.last).le, max_eq_right (uLower v.last).le] using ⟨below, lastLow⟩)
      exact forbid _ _ below ⟨span.1.trans lastSpan.1, lastSpan.2.trans span.2⟩
        (rayExists v.right v.rightRay _ (congrArg (gapRun w) a.symm))
  refine no_height_sequence v.positive (fun i => (p i).height) neighborDifferent left right ?_
  intro j bound down up
  let a : Fin v.count := ⟨j, by omega⟩
  let b : Fin v.count := ⟨j + 1, bound⟩
  have same : a.succ = b.castSucc := rfl
  have types : (l a).height ≠ (l b).height := by
    have stepU := turn_run_step (v.u a) (v.u_turn a)
    have stepE := turn_run_step (v.e b) (v.e_turn b)
    simp only [u_before, u_after, e_before, e_after, same] at stepU stepE
    exact differentHeights _ _ (by omega)
  exact middle_peak_not_lower_than_both checked (ePair a) (uPair a)
    (same.symm ▸ ePair b) (uPair b) (eLower a) (uLower a) (same.symm ▸ eLower b) (uLower b)
    types down up

end AlternatingValleys

/-- A ray-bounded alternating valley block cannot have a static fold. -/
theorem RayBoundedAlternatingValleys.not_flatFoldable {w : List Junction}
    (bad : RayBoundedAlternatingValleys w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨v⟩ := bad
  exact v.not_flat first

/-- The ray-bounded word with the specified number of E W pairs and
optional outer turns. -/
def alternatingValleyWord (left right : Junction) (count : Nat) (extraWest extraEast : Bool) :
    List Junction :=
  (if extraWest then [left, .west] else [left]) ++
    (List.ofFn (fun i : Fin (2 * count) => if i.val % 2 = 0 then .east else .west) ++
      (if extraEast then [.east, right] else [right]))

/-- An occurrence of the entire ray-bounded alternation gives the indexed
obstruction, independently of its position in the word. -/
theorem RayBoundedAlternatingValleys.of_factor {w : List Junction} {left right : Junction}
    {count : Nat} {extraWest extraEast : Bool} (positive : 0 < count)
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (factor : alternatingValleyWord left right count extraWest extraEast <:+: w) :
    RayBoundedAlternatingValleys w := by
  let leading := if extraWest then [left, Junction.west] else [left]
  let middle : List Junction := List.ofFn (fun i : Fin (2 * count) => if i.val % 2 = 0 then .east else .west)
  let trailing := if extraEast then [Junction.east, right] else [right]
  let core := leading ++ (middle ++ trailing)
  change core <:+: w at factor
  obtain ⟨offset, bound, reads⟩ := List.infix_iff_getElem?.mp factor
  have middleSize : middle.length = 2 * count := by simp [middle]
  have nonemptyPrefix : 0 < leading.length := by cases extraWest <;> simp [leading]
  have nonemptySuffix : 0 < trailing.length := by cases extraEast <;> simp [trailing]
  have size : core.length = leading.length + 2 * count + trailing.length := by simp [core, middleSize, Nat.add_assoc]
  let start := offset + leading.length
  let last := start + 2 * count + (trailing.length - 1)
  have startBound : start + 2 * count < w.length := by omega
  have lastBound : last < w.length := by omega
  have read (i : Nat) (within : i < core.length) :
      w[offset + i]'(by omega) = core[i] := by
    have eq := reads i within
    rw [Nat.add_comm i offset, List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  have middleRead (j : Nat) (within : j < 2 * count) :
      w[start + j]'(by omega) = if j % 2 = 0 then .east else .west := by
    have eq := read (leading.length + j) (by omega)
    have hi : j < middle.length := by rw [middleSize]; exact within
    have coreAt : core[leading.length + j]'(by omega) = middle[j] := by
      change (leading ++ (middle ++ trailing))[leading.length + j]'(by change leading.length + j < core.length; omega) = middle[j]
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact List.getElem_append_left hi
    rw [coreAt] at eq
    simpa [middle, start, Nat.add_assoc] using eq
  have suffixRead (j : Nat) (within : j < trailing.length) :
      w[start + 2 * count + j]'(by omega) = trailing[j] := by
    have eq := read (leading.length + (2 * count + j)) (by omega)
    simpa [core, middleSize, List.getElem_append_right, start, Nat.add_assoc] using eq
  refine ⟨⟨start, count, positive, ⟨offset, by omega⟩, ⟨last, lastBound⟩, startBound,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have firstRead := read 0 (by omega)
    have letter : w[offset] = left := by
      cases extraWest <;> simpa [core, leading] using firstRead
    exact (congrArg Junction.switchWalls letter).trans rayL
  · have lastRead := suffixRead (trailing.length - 1) (by omega)
    have letter : w[last] = right := by
      cases extraEast <;> simpa [trailing, last] using lastRead
    exact (congrArg Junction.switchWalls letter).trans rayR
  · intro i
    have := i.isLt
    simpa using middleRead (2 * i.val) (by omega)
  · intro i
    have := i.isLt
    simpa [Nat.add_assoc] using middleRead (2 * i.val + 1) (by omega)
  · cases extraWest
    · exact Or.inl (by simp [start, leading])
    · refine Or.inr ⟨⟨offset + 1, by omega⟩, rfl, ?_, ?_⟩
      · simp [start, leading, Nat.add_assoc]
      · simpa [core, leading] using read 1 (by omega)
  · cases extraEast
    · exact Or.inl (by simp [last, trailing])
    · refine Or.inr ⟨⟨start + 2 * count, startBound⟩, rfl, ?_, ?_⟩
      · simp [last, trailing]
      · simpa [trailing] using suffixRead 0 (by simp [trailing])

/-- The cached solver rejects a ray-bounded alternating valley block in
any context. -/
theorem RayBoundedAlternatingValleys.solveWordCached_eq_false {w : List Junction}
    (bad : RayBoundedAlternatingValleys w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v⟩ := bad
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact v.not_checked order injective stations checked

/-- In a word with no adjacent equal turns, an adjacent E W between
two rays belongs to an obstructed alternating valley block. -/
theorem RayBoundedAlternatingValleys.of_interior_east_west {w : List Junction}
    (different : ∀ (k : Nat) (bound : k+1 < w.length),
      (w[k]'(by omega)).switchWalls = false → w[k]'(by omega) ≠ w[k+1])
    {left right : Fin w.length} {i : Nat} (lo : left.val < i) (hi : i+1 < right.val)
    (leftRay : (w.get left).switchWalls = true) (rightRay : (w.get right).switchWalls = true)
    (east : w[i]'(by have := right.isLt; omega) = .east)
    (west : w[i+1]'(by have := right.isLt; omega) = .west) :
    RayBoundedAlternatingValleys w := by
  classical
  let lefts := Finset.univ.filter fun k : Fin w.length => k.val < i ∧ (w.get k).switchWalls = true
  let rights := Finset.univ.filter fun k : Fin w.length => i+1 < k.val ∧ (w.get k).switchWalls = true
  obtain ⟨a,am,largest⟩ := Finset.exists_max_image lefts Fin.val
    ⟨left, by simpa only [lefts,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro lo leftRay⟩
  obtain ⟨b,bm,smallest⟩ := Finset.exists_min_image rights Fin.val
    ⟨right, by simpa only [rights,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hi rightRay⟩
  have aInfo : a.val < i ∧ (w.get a).switchWalls = true := by simpa [lefts] using am
  have bInfo : i+1 < b.val ∧ (w.get b).switchWalls = true := by simpa [rights] using bm
  have bBound := b.isLt
  have turns (k : Nat) (after : a.val < k) (before : k < b.val) :
      (w[k]'(by omega)).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    let t : Fin w.length := ⟨k,by omega⟩
    by_cases first : k < i
    · have mem : t ∈ lefts := by simp only [lefts,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨first,ray⟩
      exact after.not_ge (largest t mem)
    · by_cases last : i+1 < k
      · have mem : t ∈ rights := by simp only [rights,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨last,ray⟩
        exact before.not_ge (smallest t mem)
      · have pos : k = i ∨ k = i+1 := by omega
        rcases pos with rfl | rfl
        · simp [east,Junction.switchWalls] at ray
        · simp [west,Junction.switchWalls] at ray
  have step (k : Nat) (after : a.val < k) (before : k+1 < b.val) :
      w[k+1]'(by omega) = (w[k]'(by omega)).reverseTurn := by
    have t := turns k after (by omega)
    have u := turns (k+1) (by omega) before
    have ne := different k (by omega) t
    generalize w[k]'(by omega) = p at t ne ⊢
    generalize w[k+1]'(by omega) = q at u ne ⊢
    cases p <;> cases q <;> simp_all [Junction.switchWalls,Junction.reverseTurn]
  let start := if w[a.val+1]'(by omega) = .east then a.val+1 else a.val+2
  have start_le : start ≤ i := by
    by_cases near : a.val+1 = i
    · simp [start,near,east]
    · dsimp [start]; split <;> omega
  have start_pos : a.val < start := by dsimp [start]; split <;> omega
  have start_east : w[start]'(by omega) = .east := by
    by_cases e : w[a.val+1]'(by omega) = .east
    · simp [start,e]
    · have wst : w[a.val+1]'(by omega) = .west := by
        have turn := turns (a.val+1) (by omega) (by omega)
        generalize w[a.val+1]'(by omega) = t at turn e ⊢
        cases t <;> simp_all [Junction.switchWalls]
      simpa [start,e,wst,Junction.reverseTurn] using step (a.val+1) (by omega) (by omega)
  have alternates (j : Nat) (inside : start+j < b.val) :
      w[start+j]'(by omega) = if j%2 = 0 then .east else .west := by
    induction j with
    | zero => exact start_east
    | succ j ih =>
      have next := step (start+j) (by omega) (by omega)
      have prev := ih (by omega)
      change w[start+j+1]'(by omega) = _
      rw [next,prev]
      by_cases even : j%2 = 0
      · simp [even,show (j+1)%2 ≠ 0 by omega,Junction.reverseTurn]
      · simp [even,show (j+1)%2 = 0 by omega,Junction.reverseTurn]
  let count := (b.val-start)/2
  have positive : 0 < count := by dsimp [count]; omega
  have end_le : start + 2 * count ≤ b.val := by dsimp [count]; omega
  have end_bound : start + 2 * count < w.length := end_le.trans_lt bBound
  refine ⟨⟨start,count,positive,a,b,end_bound,aInfo.2,bInfo.2,?_,?_,?_,?_⟩⟩
  · intro j
    have := j.isLt
    simpa using alternates (2*j.val) (by omega)
  · intro j
    have := j.isLt
    simpa [Nat.add_assoc] using alternates (2*j.val+1) (by omega)
  · by_cases e : w[a.val+1]'(by omega) = .east
    · exact Or.inl (by simp [start,e])
    · refine Or.inr ⟨⟨a.val+1,by omega⟩,rfl,by simp [start,e,Nat.add_assoc],?_⟩
      have turn := turns (a.val+1) (by omega) (by omega)
      change w[a.val+1]'(by omega) = .west
      generalize w[a.val+1]'(by omega) = t at turn e ⊢
      cases t <;> simp_all [Junction.switchWalls]
  · by_cases atEnd : b.val = start + 2 * count
    · exact Or.inl atEnd
    · refine Or.inr ⟨⟨start+2*count,end_bound⟩,rfl,by dsimp [count] at *; omega,?_⟩
      change w[start+2*count]'(by omega) = .east
      simpa using alternates (2*count) (by omega)

/-- Equivalently, a reduced word is obstructed if a ray-bounded
factor contains adjacent E W. -/
theorem RayBoundedAlternatingValleys.of_ray_bounded_factor {w core : List Junction}
    (different : ∀ (k : Nat) (bound : k+1 < w.length),
      (w[k]'(by omega)).switchWalls = false → w[k]'(by omega) ≠ w[k+1])
    (factor : core <:+: w) (firstRay : core.head?.any Junction.switchWalls = true)
    (lastRay : core.getLast?.any Junction.switchWalls = true) (valley : [.east,.west] <:+: core) :
    RayBoundedAlternatingValleys w := by
  obtain ⟨l, fits, atCore⟩ := List.infix_iff_getElem?.mp factor
  obtain ⟨j, within, atValley⟩ := List.infix_iff_getElem?.mp valley
  have width : j+2 ≤ core.length := by simpa [Nat.add_comm] using within
  have leftBound : l < w.length := by omega
  have rightBound : l + (core.length-1) < w.length := by omega
  have read (k : Nat) (inside : k < core.length) :
      w[l+k]'(by omega) = core[k] := by
    have eq := atCore k inside
    rw [Nat.add_comm k l,List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  have first : (core[0]'(by omega)).switchWalls = true := by
    simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0 < core.length)] using firstRay
  have last : (core[core.length-1]'(by omega)).switchWalls = true := by
    have nonempty : core ≠ [] := by rintro rfl; simp at width
    simpa [List.getLast?_eq_some_getLast nonempty,List.getLast_eq_getElem] using lastRay
  have east : core[j]'(by omega) = .east := by
    simpa [List.getElem?_eq_getElem (by omega : j < core.length)] using atValley 0 (by decide)
  have west : core[j+1]'(by omega) = .west := by
    simpa [Nat.add_comm 1 j,List.getElem?_eq_getElem (by omega : j+1 < core.length)] using atValley 1 (by decide)
  have jPos : 0 < j := by
    by_contra! h
    have eq : j = 0 := by omega
    simp [eq] at east
    simp [east,Junction.switchWalls] at first
  have jLast : j+1 < core.length-1 := by
    by_contra! h
    have eq : core.length-1 = j+1 := by omega
    simp [eq,west,Junction.switchWalls] at last
  have firstRead : (w.get ⟨l,leftBound⟩).switchWalls = true := by
    have letter := read 0 (by omega)
    simpa only [List.get_eq_getElem,Nat.add_zero] using (congrArg Junction.switchWalls letter).trans first
  have lastRead : (w.get ⟨l+(core.length-1),rightBound⟩).switchWalls = true := by
    exact (congrArg Junction.switchWalls (read (core.length-1) (by omega))).trans last
  have ab : w[l+j]'(by omega) = .east := (read j (by omega)).trans east
  have bc : w[l+j+1]'(by omega) = .west := by
    simpa only [Nat.add_assoc] using (read (j+1) (by omega)).trans west
  exact RayBoundedAlternatingValleys.of_interior_east_west different
    (left := ⟨l,leftBound⟩) (right := ⟨l+(core.length-1),rightBound⟩)
    (i := l+j) (by dsimp; omega) (by dsimp; omega) firstRead lastRead ab bc

/-- A reduced word avoiding the alternating valley obstruction has
no adjacent E W inside a ray-bounded factor. -/
theorem RayBoundedAlternatingValleys.not_infix_east_west {w core : List Junction}
    (noValley : ¬ RayBoundedAlternatingValleys w) (reduced : TurnContraction.NoEqualTurnPair w)
    (factor : core <:+: w) (firstRay : core.head?.any Junction.switchWalls = true)
    (lastRay : core.getLast?.any Junction.switchWalls = true) : ¬ [.east,.west] <:+: core := by
  intro valley
  refine noValley (RayBoundedAlternatingValleys.of_ray_bounded_factor ?_ factor firstRay lastRay valley)
  intro i bound turn same
  let j := w[i]'(by omega)
  have found : [j,j] <:+: w := by
    refine List.infix_iff_getElem?.mpr ⟨i,by simp; omega,?_⟩
    intro k inside
    have kLt : k < 2 := inside
    interval_cases k
    · simp [j,List.getElem?_eq_getElem (show i < w.length by omega)]
    · simp [j,Nat.add_comm 1 i,List.getElem?_eq_getElem bound,same]
  obtain ⟨pre,post,reads⟩ := found
  have kind : j.switchWalls = false := turn
  cases label : j with
  | north | south => simp [label,Junction.switchWalls] at kind
  | east => exact reduced ⟨pre,post,true,by simpa [label] using reads.symm⟩
  | west => exact reduced ⟨pre,post,false,by simpa [label] using reads.symm⟩

end MapFolding.GluingCandidate
