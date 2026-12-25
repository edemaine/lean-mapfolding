import MapFolding.PackedBand

/-! Parity-support lemma for paired two-sided labelings on a finite set.

Given a nonempty finite type `α` and two label functions `c : Bool → α → β`
with neutral label `z : β` such that every non-neutral label occurring on
either side occurs at least twice, there exists a nonzero `f : α → ZMod 2`
whose sum vanishes on every non-neutral fibre of both sides.

Proof:
- Every non-neutral fibre on side `d` has size at least `2`, so the set `L d`
  of non-neutral labels appearing on side `d` satisfies
  `2 * (L d).card ≤ Fintype.card α`.
- If `(L false).card + (L true).card < Fintype.card α`, then by pigeonhole on
  `(α → ZMod 2) → ((L false ⊕ L true) → ZMod 2)` two distinct functions have
  the same fibre sums; their sum in `ZMod 2` is nonzero and has zero fibre
  sums.
- Otherwise both sides attain equality `2 * (L d).card = Fintype.card α`, so
  every non-neutral fibre has cardinality exactly `2`, and the constant `1`
  function works. -/

namespace MapFolding.RayDiagram.Sweep.Packed

private theorem zmod2_add_eq_one_of_ne_ps {x y : ZMod 2} (h : x ≠ y) : x + y = 1 := by
  revert x y h
  decide

private theorem zmod2_add_self_ps (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

private theorem zmod2_eq_zero_or_one_ps (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- If every non-neutral label appearing on either side `d : Bool` of
`c : Bool → α → β` appears at least twice, then there is a nonzero
`f : α → ZMod 2` whose sum over every non-neutral fibre vanishes. -/
theorem parity_support {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (c : Bool → α → β) (z : β)
    (pair : ∀ d a, c d a ≠ z → ∃ b, b ≠ a ∧ c d a = c d b) :
    ∃ f : α → ZMod 2, (∃ a, f a = 1) ∧
      ∀ d t, t ≠ z → ∑ a : α, (if c d a = t then f a else 0) = 0 := by
  classical
  let L : Bool → Finset β := fun d => (Finset.univ.image (c d)).erase z
  let fib : Bool → β → Finset α := fun d t => Finset.univ.filter fun a => c d a = t
  have hnotMem : ∀ d t, t ≠ z → t ∉ L d → ∀ a : α, c d a ≠ t := by
    intro d t htz hnt a ha
    exact hnt (Finset.mem_erase.mpr ⟨htz, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩⟩)
  have hfib_ge2 : ∀ d t, t ∈ L d → 2 ≤ (fib d t).card := by
    intro d t ht
    have ⟨htz, himg⟩ := Finset.mem_erase.mp ht
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp himg
    obtain ⟨b, hba, hab⟩ := pair d a (ha.symm ▸ htz)
    have hsub : ({a, b} : Finset α) ⊆ fib d t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm.trans ha⟩
    have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair (Ne.symm hba)
    exact hcard ▸ Finset.card_le_card hsub
  have hfib_sum_le : ∀ d, ∑ t ∈ L d, (fib d t).card ≤ Fintype.card α := by
    intro d
    have hdisj : Set.PairwiseDisjoint (↑(L d) : Set β) (fib d) := by
      intro t1 _ t2 _ hne
      refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
      exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have htwo_le : ∀ d, 2 * (L d).card ≤ Fintype.card α := by
    intro d
    calc
      2 * (L d).card = ∑ _t ∈ L d, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ L d, (fib d t).card := Finset.sum_le_sum fun t ht => hfib_ge2 d t ht
      _ ≤ Fintype.card α := hfib_sum_le d
  by_cases hlt : (L false).card + (L true).card < Fintype.card α
  · -- Pigeonhole on `(α → ZMod 2) → (L false ⊕ L true → ZMod 2)`
    let Φ : (α → ZMod 2) → (↥(L false) ⊕ ↥(L true) → ZMod 2) := fun g x =>
      match x with
      | .inl t => ∑ a : α, if c false a = t.val then g a else 0
      | .inr t => ∑ a : α, if c true a = t.val then g a else 0
    have hcard :
        Fintype.card (↥(L false) ⊕ ↥(L true) → ZMod 2) < Fintype.card (α → ZMod 2) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_coe, ZMod.card]
      exact Nat.pow_lt_pow_right (by decide) hlt
    obtain ⟨g1, g2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
    refine ⟨fun a => g1 a + g2 a, ?_, ?_⟩
    · have hex : ∃ a : α, g1 a ≠ g2 a := by
        by_contra h
        exact hne (funext fun a => by_contra fun ha => h ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, zmod2_add_eq_one_of_ne_ps ha⟩
    · intro d t htz
      by_cases ht : t ∈ L d
      · have hsplit :
            (∑ a : α, if c d a = t then g1 a + g2 a else 0) =
            (∑ a : α, if c d a = t then g1 a else 0) +
            (∑ a : α, if c d a = t then g2 a else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
        rw [hsplit]
        have hsame :
            (∑ a : α, if c d a = t then g1 a else 0) =
            (∑ a : α, if c d a = t then g2 a else 0) := by
          cases d
          · exact congrFun heq (.inl ⟨t, ht⟩)
          · exact congrFun heq (.inr ⟨t, ht⟩)
        rw [hsame]
        exact zmod2_add_self_ps _
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right (hnotMem d t htz ht a)]
  · -- Equality holds on both sides: every non-neutral fibre has size exactly `2`
    have heq_two : ∀ d, 2 * (L d).card = Fintype.card α := by
      have h0 := htwo_le false
      have h1 := htwo_le true
      intro d
      cases d <;> omega
    have hfib_eq2 : ∀ d t, t ∈ L d → (fib d t).card = 2 := by
      intro d t ht
      have hge := hfib_ge2 d t ht
      by_contra hne
      have hgt : 2 < (fib d t).card := lt_of_le_of_ne hge (Ne.symm hne)
      have hlt_sum : ∑ _u ∈ L d, 2 < ∑ u ∈ L d, (fib d u).card :=
        Finset.sum_lt_sum (fun u hu => hfib_ge2 d u hu) ⟨t, ht, hgt⟩
      rw [Finset.sum_const, smul_eq_mul, mul_comm, heq_two d] at hlt_sum
      exact (lt_of_lt_of_le hlt_sum (hfib_sum_le d)).false
    obtain ⟨a0⟩ := ‹Nonempty α›
    refine ⟨fun _ => 1, ⟨a0, rfl⟩, ?_⟩
    intro d t htz
    by_cases ht : t ∈ L d
    · have hsum_card :
          (∑ a : α, if c d a = t then (1 : ZMod 2) else 0) = ((fib d t).card : ZMod 2) := by
        simp only [fib, Finset.sum_boole]
      rw [hsum_card, hfib_eq2 d t ht]
      decide
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [ite_eq_right (hnotMem d t htz ht a)]

/-- Finset-support form of `parity_support`: there is a nonempty subset
`S : Finset α` meeting every non-neutral fibre of both sides in an even number
of elements. -/
theorem parity_support_finset {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (c : Bool → α → β) (z : β)
    (pair : ∀ d a, c d a ≠ z → ∃ b, b ≠ a ∧ c d a = c d b) :
    ∃ S : Finset α, S.Nonempty ∧
      ∀ d t, t ≠ z → (S.filter fun a => c d a = t).card % 2 = 0 := by
  classical
  obtain ⟨f, ⟨a0, ha0⟩, hsum⟩ := parity_support c z pair
  let S : Finset α := Finset.univ.filter fun a => f a = 1
  refine ⟨S, ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩, ?_⟩
  intro d t htz
  have hcast : ((S.filter fun a => c d a = t).card : ZMod 2) = 0 := by
    have hcard :
        ((S.filter fun a => c d a = t).card : ZMod 2) =
        ∑ a : α, if c d a = t then f a else 0 := by
      have hfilt : S.filter (fun a => c d a = t) =
          Finset.univ.filter (fun a => f a = 1 ∧ c d a = t) := by
        ext a; simp [S]
      rw [hfilt, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases zmod2_eq_zero_or_one_ps (f a) with h0 | h1
      · by_cases hca : c d a = t <;> simp [h0, hca]
      · by_cases hca : c d a = t <;> simp [h1, hca]
    rw [hcard]
    exact hsum d t htz
  rw [← ZMod.natCast_mod _ 2] at hcast
  have hlt2 : (S.filter fun a => c d a = t).card % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (S.filter fun a => c d a = t).card % 2
  · rfl
  · exact absurd hcast (by decide)

end MapFolding.RayDiagram.Sweep.Packed
