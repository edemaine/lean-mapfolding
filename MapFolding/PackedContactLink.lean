import MapFolding.PackedContactVertex

/-! Consequences of equal nonzero `ContactTree.label` functions:
two vertices with equal nonzero labels either share a common ancestor or have
ancestors paired by `mate`; when one of them is a root not above the other,
the other must have an ancestor mated to that root. -/

namespace MapFolding.RayDiagram.Sweep.Packed

namespace ContactTree

variable {α : Type} (T : ContactTree α) {x : α} {P : α × α}

private theorem label_ne_zero_iff_aux (h : T.label x P ≠ 0) :
    T.mate P.1 P.2 ∧ (T.under x P.1 ∨ T.under x P.2) := by
  refine ⟨?_, ?_⟩
  · by_contra hm
    apply h
    unfold label
    rw [bit₂_false _ hm, zero_mul]
  · by_contra hu
    apply h
    unfold label
    rw [bit₂_false _ (fun h1 => hu (.inl h1)), bit₂_false _ (fun h2 => hu (.inr h2)),
      add_zero, mul_zero]

/-- If `j` and `m` have equal nonzero labels, then either some ancestor of `j`
is mated to some ancestor of `m`, or `j` and `m` share a common ancestor. -/
theorem shared_ancestor_pair {j m : α} (ne : T.label j ≠ 0) (eq : T.label j = T.label m) :
    (∃ a b, T.under j a ∧ T.under m b ∧ T.mate a b) ∨ ∃ a, T.under j a ∧ T.under m a := by
  obtain ⟨P, hP⟩ := Function.ne_iff.mp ne
  have hPm : T.label m P ≠ 0 := eq ▸ hP
  obtain ⟨hmate, hj⟩ := T.label_ne_zero_iff_aux hP
  obtain ⟨_, hm⟩ := T.label_ne_zero_iff_aux hPm
  rcases hj with hj1 | hj2 <;> rcases hm with hm1 | hm2
  · exact .inr ⟨P.1, hj1, hm1⟩
  · exact .inl ⟨P.1, P.2, hj1, hm2, hmate⟩
  · exact .inl ⟨P.2, P.1, hj2, hm1, T.rev hmate⟩
  · exact .inr ⟨P.2, hj2, hm2⟩

/-- If `j` and `m` have equal nonzero labels, `¬ T.under j m`, and `m` is a
root (no strict ancestors), then some ancestor of `j` is mated directly to `m`. -/
theorem root_mate_of_eq {j m : α} (ne : T.label j ≠ 0) (eq : T.label j = T.label m)
    (njm : ¬ T.under j m) (root : ∀ z, ¬ T.below m z) :
    ∃ a, T.under j a ∧ T.mate a m := by
  rcases T.shared_ancestor_pair ne eq with ⟨a, b, hja, hmb, hab⟩ | ⟨a, hja, hma⟩
  · obtain rfl : m = b := hmb.resolve_right (root b)
    exact ⟨a, hja, hab⟩
  · obtain rfl : m = a := hma.resolve_right (root a)
    exact (njm hja).elim

end ContactTree

end MapFolding.RayDiagram.Sweep.Packed
