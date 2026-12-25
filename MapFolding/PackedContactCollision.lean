import Mathlib.Algebra.BigOperators.Ring.Finset
import MapFolding.PackedContactPair
import MapFolding.PackedContactVertex

/-! Counting the vertices at which a pair of visits takes different directions.
Every edge contributes twice. The root end has zero label and disappears
when we count a nonzero label class. -/

namespace MapFolding.RayDiagram.Sweep.Packed.ContactTree

variable {α : Type} [Fintype α] (T : ContactTree α)

open Classical in
private theorem parent_sum (c : α) (L : α × α → ZMod 2) (ne : L ≠ 0)
    (z : ZMod 2) :
    (∑ a : α, bit₂ (T.label a = L) * (if T.child c a then z else 0)) =
      bit₂ (T.above c = L) * z := by
  by_cases ex : ∃ a, T.child c a
  · obtain ⟨a, ha⟩ := ex
    rw [Finset.sum_eq_single a, ite_eq_left ha, T.above_eq_label ha]
    · intro b _ diff
      rw [ite_eq_right (fun hb => diff (T.parent_unique hb ha)), mul_zero]
    · simp
  · push Not at ex
    rw [T.above_eq_zero_fun_of_no_parent ex, bit₂_false _ (Ne.symm ne), zero_mul]
    exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (ex a), mul_zero]

/-- The two visits have an even number of events in each nonzero label class. -/
theorem event_sum (P Q : α × α) (p : T.mate P.1 P.2) (q : T.mate Q.1 Q.2)
    (L : α × α → ZMod 2) (ne : L ≠ 0) :
    ∑ a : α, bit₂ (T.label a = L) * T.event a P Q = 0 := by
  classical
  have h := T.cancel P Q p q L
  rw [Finset.sum_add_distrib] at h
  simp only [event, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a c : α =>
    bit₂ (T.label a = L) * (if T.child c a then T.arm c P * T.arm c Q else 0))]
  simp only [T.parent_sum _ L ne]
  exact h

/-- A nonzero event with nonzero label forces a distinct branch with the
same label at which the same two visits have a nonzero event. -/
theorem event_collision {j : α} {P Q : α × α}
    (p : T.mate P.1 P.2) (q : T.mate Q.1 Q.2)
    (ne : T.label j ≠ 0) (ev : T.event j P Q ≠ 0) :
    ∃ m, m ≠ j ∧ T.label m = T.label j ∧ T.event m P Q ≠ 0 := by
  classical
  by_contra no
  have h := T.event_sum P Q p q (T.label j) ne
  rw [Finset.sum_eq_single j, bit₂_true _ rfl, one_mul] at h
  · exact ev h
  · intro m _ diff
    by_cases eq : T.label m = T.label j
    · rw [show T.event m P Q = 0 from by_contra fun hm => no ⟨m, diff, eq, hm⟩, mul_zero]
    · rw [bit₂_false _ eq, zero_mul]
  · simp

end MapFolding.RayDiagram.Sweep.Packed.ContactTree
