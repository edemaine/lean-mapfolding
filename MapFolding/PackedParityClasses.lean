import MapFolding.PackedBand

/-! Generic `ZMod 2` class-cancellation and triangularity lemmas over finite types.

1. If `f : α → ZMod 2` sums to `0` on every fiber `c ⁻¹' {t}` with `t ≠ z`, and
   `u a + v a = o (c a)` with `o z = 0`, then `∑ a, u a * f a = ∑ a, v a * f a`.
2. If `r : α → α → Prop` is reflexive and strictly decreases `rank` off the diagonal
   (`r a b → a ≠ b → rank b < rank a`), then any nonzero `f : α → ZMod 2` has some
   `b` with `(∑ a, if r a b then f a else 0) ≠ 0` (achieved at maximum `rank` in
   `supp f`). -/

namespace MapFolding.RayDiagram.Sweep.Packed

private theorem zmod2_eq_of_add_eq_zero_pc {p q : ZMod 2} (h : p + q = 0) : p = q := by
  revert p q h; decide

/-- If weights `f : α → ZMod 2` sum to `0` on every label class `t ≠ z`, and
`u a + v a = o (c a)` for a class observer `o` vanishing at `z`, then the
`f`-weighted sums of `u` and `v` agree. -/
theorem parity_class_sum_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (c : α → β) (z : β) (f : α → ZMod 2)
    (hbal : ∀ t : β, t ≠ z → (∑ a : α, if c a = t then f a else 0) = 0)
    (u v : α → ZMod 2) (o : β → ZMod 2)
    (huv : ∀ a : α, u a + v a = o (c a)) (hoz : o z = 0) :
    (∑ a : α, u a * f a) = ∑ a : α, v a * f a := by
  apply zmod2_eq_of_add_eq_zero_pc
  rw [← Finset.sum_add_distrib]
  have hcomb : (∑ a : α, (u a * f a + v a * f a)) = ∑ a : α, o (c a) * f a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_mul, huv a]
  rw [hcomb]
  have hgroup : (∑ a : α, o (c a) * f a) =
      ∑ t ∈ Finset.univ.image c, o t * (∑ a : α, if c a = t then f a else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmem : c a ∈ Finset.univ.image c := Finset.mem_image_of_mem c (Finset.mem_univ a)
    rw [Finset.sum_eq_single (c a)]
    · simp
    · intro t _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot hmem).elim
  rw [hgroup]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases htz : t = z
  · rw [htz, hoz, zero_mul]
  · rw [hbal t htz, mul_zero]

/-- Generic `ZMod 2` triangularity (witness form): if `r` is reflexive and strictly
decreases `rank` off the diagonal, then any `f : α → ZMod 2` with a nonzero entry
has some `b` where `∑ a, if r a b then f a else 0 ≠ 0`. -/
theorem exists_triangular_sum_ne_zero_of_exists {α : Type*} [Fintype α]
    (f : α → ZMod 2) (hf : ∃ a : α, f a ≠ 0)
    (r : α → α → Prop) [DecidableRel r] (rank : α → Nat)
    (hrefl : ∀ a : α, r a a) (hstrict : ∀ a b : α, r a b → a ≠ b → rank b < rank a) :
    ∃ b : α, (∑ a : α, if r a b then f a else 0) ≠ 0 := by
  classical
  let S := Finset.univ.filter fun a : α => f a ≠ 0
  have hne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hf
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S rank hne
  have hfb : f b ≠ 0 := (Finset.mem_filter.mp hbS).2
  refine ⟨b, ?_⟩
  rw [Finset.sum_eq_single b]
  · simp [hrefl b, hfb]
  · intro a _ hab
    by_cases hr : r a b
    · have hlt : rank b < rank a := hstrict a b hr hab
      have hfa : f a = 0 := by
        by_contra hne0
        have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne0⟩
        exact Nat.not_le_of_gt hlt (hbmax a haS)
      simp [hr, hfa]
    · simp [hr]
  · intro hnot
    exact (hnot (Finset.mem_univ b)).elim

/-- Generic `ZMod 2` triangularity (`f ≠ 0` form). -/
theorem exists_triangular_sum_ne_zero {α : Type*} [Fintype α]
    (f : α → ZMod 2) (hf : f ≠ 0)
    (r : α → α → Prop) [DecidableRel r] (rank : α → Nat)
    (hrefl : ∀ a : α, r a a) (hstrict : ∀ a b : α, r a b → a ≠ b → rank b < rank a) :
    ∃ b : α, (∑ a : α, if r a b then f a else 0) ≠ 0 :=
  exists_triangular_sum_ne_zero_of_exists f (Function.ne_iff.mp hf) r rank hrefl hstrict

end MapFolding.RayDiagram.Sweep.Packed
