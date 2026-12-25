import MapFolding.PackedContactCollision

/-! Eliminating the nonzero-label assumption from `ContactTree.event_collision`
when the forest has at most two maximal roots: the boundary root contribution to
the zero-label class vanishes modulo 2 because the single root covers both ends
of every visit and two distinct roots partition the vertex set so their `arm`
values coincide. -/

namespace MapFolding.RayDiagram.Sweep.Packed.ContactTree

variable {α : Type} [Fintype α] (T : ContactTree α)

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

private theorem bit₂_congr {p q : Prop} (h : p ↔ q) : bit₂ p = bit₂ q :=
  congrArg bit₂ (propext h)

private theorem bit₂_not (p : Prop) : bit₂ (¬ p) = 1 + bit₂ p := by
  by_cases hp : p
  · rw [bit₂_true _ hp, bit₂_false _ (not_not.mpr hp)]
    decide
  · rw [bit₂_false _ hp, bit₂_true _ hp, add_zero]

/-- Every vertex of a finite `ContactTree` lies under a maximal root. -/
theorem exists_root (x : α) : ∃ r, (∀ t, ¬ T.below r t) ∧ T.under x r := by
  classical
  let S : α → Finset α := fun u => Finset.univ.filter fun z => T.below u z
  suffices ∀ n (u : α), (S u).card = n → T.under x u →
      ∃ r, (∀ t, ¬ T.below r t) ∧ T.under x r by
    exact this (S x).card x rfl (T.under_refl x)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hcard hxu
    by_cases hroot : ∀ t, ¬ T.below u t
    · exact ⟨u, hroot, hxu⟩
    · have hex : ∃ z, T.below u z := by
        by_contra hno
        exact hroot fun z huz => hno ⟨z, huz⟩
      obtain ⟨z, huz⟩ := hex
      have hsub : S z ⊆ S u := by
        intro y hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, T.trans huz (Finset.mem_filter.mp hy).2⟩
      have hmem : z ∈ S u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
      have hnmem : z ∉ S z := fun hz => T.irr z (Finset.mem_filter.mp hz).2
      have hlt : (S z).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hnmem (eq ▸ hmem)⟩)
      exact ih (S z).card hlt z rfl (.inr (T.under_below_of_below hxu huz))

omit [Fintype α] in
/-- Any vertex lies under at most one maximal root. -/
theorem root_unique_of_under {r₁ r₂ x : α}
    (hr₁ : ∀ t, ¬ T.below r₁ t) (hr₂ : ∀ t, ¬ T.below r₂ t)
    (u₁ : T.under x r₁) (u₂ : T.under x r₂) : r₁ = r₂ := by
  rcases T.under_chain u₁ u₂ with (rfl | h) | (rfl | h)
  · rfl
  · exact (hr₁ r₂ h).elim
  · rfl
  · exact (hr₂ r₁ h).elim

/-- If `r` is the unique maximal root, then every visit has zero `arm` at `r`. -/
theorem arm_eq_zero_of_unique_root {r : α}
    (huniq : ∀ y, (∀ t, ¬ T.below y t) → y = r) (P : α × α) :
    T.arm r P = 0 := by
  have hall : ∀ x, T.under x r := fun x => by
    obtain ⟨r', hr', hxr'⟩ := T.exists_root x
    exact huniq r' hr' ▸ hxr'
  unfold arm
  rw [bit₂_true _ (hall P.1), bit₂_true _ (hall P.2)]
  decide

/-- If `r₁ ≠ r₂` are the only two maximal roots, then every visit has equal
`arm` at `r₁` and `r₂`. -/
theorem arm_eq_of_two_roots {r₁ r₂ : α}
    (hr₁ : ∀ t, ¬ T.below r₁ t) (hr₂ : ∀ t, ¬ T.below r₂ t) (hne : r₁ ≠ r₂)
    (hpair : ∀ y, (∀ t, ¬ T.below y t) → y = r₁ ∨ y = r₂) (P : α × α) :
    T.arm r₂ P = T.arm r₁ P := by
  have hiff : ∀ x, T.under x r₂ ↔ ¬ T.under x r₁ := fun x => by
    constructor
    · intro u2 u1
      exact hne (T.root_unique_of_under hr₁ hr₂ u1 u2)
    · intro nu1
      obtain ⟨r, hr, hxr⟩ := T.exists_root x
      rcases hpair r hr with rfl | rfl
      · exact (nu1 hxr).elim
      · exact hxr
  unfold arm
  rw [bit₂_congr (hiff P.1), bit₂_congr (hiff P.2), bit₂_not, bit₂_not]
  calc
    (1 + bit₂ (T.under P.1 r₁)) + (1 + bit₂ (T.under P.2 r₁))
        = (1 + 1) + (bit₂ (T.under P.1 r₁) + bit₂ (T.under P.2 r₁)) := by ac_rfl
    _ = 0 + (bit₂ (T.under P.1 r₁) + bit₂ (T.under P.2 r₁)) := by rw [zmod2_add_self]
    _ = bit₂ (T.under P.1 r₁) + bit₂ (T.under P.2 r₁) := zero_add _

open Classical in
/-- With at most two maximal roots, the sum of `arm c P * arm c Q` over maximal
roots vanishes in `ZMod 2`. -/
theorem root_arm_sum_eq_zero
    (two : ∀ x y z, (∀ t, ¬ T.below x t) → (∀ t, ¬ T.below y t) →
      (∀ t, ¬ T.below z t) → x = y ∨ x = z ∨ y = z)
    (P Q : α × α) :
    (∑ c : α, if ∀ t, ¬ T.below c t then T.arm c P * T.arm c Q else 0) = 0 := by
  by_cases h1 : ∃ r₁, ∀ t, ¬ T.below r₁ t
  · obtain ⟨r₁, hr₁⟩ := h1
    by_cases h2 : ∃ r₂, (∀ t, ¬ T.below r₂ t) ∧ r₂ ≠ r₁
    · obtain ⟨r₂, hr₂, hne⟩ := h2
      have hpair : ∀ y, (∀ t, ¬ T.below y t) → y = r₁ ∨ y = r₂ := by
        intro y hy
        rcases two r₁ r₂ y hr₁ hr₂ hy with eq | eq | eq
        · exact (hne eq.symm).elim
        · exact .inl eq.symm
        · exact .inr eq.symm
      have hsub : ({r₁, r₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne.symm, ite_eq_left hr₁, ite_eq_left hr₂,
          T.arm_eq_of_two_roots hr₁ hr₂ hne.symm hpair P,
          T.arm_eq_of_two_roots hr₁ hr₂ hne.symm hpair Q]
        exact zmod2_add_self _
      · intro c _ hnc
        rw [Finset.mem_insert, Finset.mem_singleton] at hnc
        rw [ite_eq_right fun hc => hnc (hpair c hc)]
    · have huniq : ∀ y, (∀ t, ¬ T.below y t) → y = r₁ := by
        intro y hy
        by_contra hne
        exact h2 ⟨y, hy, hne⟩
      rw [Finset.sum_eq_single r₁]
      · rw [ite_eq_left hr₁, T.arm_eq_zero_of_unique_root huniq P, zero_mul]
      · intro c _ hne
        rw [ite_eq_right fun hc => hne (huniq c hc)]
      · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right fun hc => h1 ⟨c, hc⟩]

open Classical in
private theorem parent_sum_zero (c : α) (z : ZMod 2) :
    (∑ a : α, bit₂ (T.label a = 0) * (if T.child c a then z else 0)) +
      (if ∀ t, ¬ T.below c t then z else 0) =
      bit₂ (T.above c = 0) * z := by
  by_cases ex : ∃ a, T.child c a
  · obtain ⟨a, ha⟩ := ex
    have hnr : ¬ ∀ t, ¬ T.below c t := fun h => h a ha.1
    rw [ite_eq_right hnr, add_zero, Finset.sum_eq_single a, ite_eq_left ha, T.above_eq_label ha]
    · intro b _ diff
      rw [ite_eq_right (fun hb => diff (T.parent_unique hb ha)), mul_zero]
    · simp
  · push Not at ex
    have hr : ∀ t, ¬ T.below c t := T.no_below_of_no_parent ex
    rw [ite_eq_left hr, T.above_eq_zero_fun_of_no_parent ex, bit₂_true _ rfl, one_mul,
      Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (ex a), mul_zero], zero_add]

open Classical in
/-- With at most two maximal roots, the two visits have an even number of events
in every label class (including the zero label). -/
theorem event_sum_two_roots
    (two : ∀ x y z, (∀ t, ¬ T.below x t) → (∀ t, ¬ T.below y t) →
      (∀ t, ¬ T.below z t) → x = y ∨ x = z ∨ y = z)
    (P Q : α × α) (p : T.mate P.1 P.2) (q : T.mate Q.1 Q.2)
    (L : α × α → ZMod 2) :
    ∑ a : α, bit₂ (T.label a = L) * T.event a P Q = 0 := by
  by_cases hL : L = 0
  · subst hL
    have h := T.cancel P Q p q 0
    rw [Finset.sum_add_distrib] at h
    have hroot := T.root_arm_sum_eq_zero two P Q
    calc
      ∑ a : α, bit₂ (T.label a = 0) * T.event a P Q
          = (∑ a : α, bit₂ (T.label a = 0) * T.event a P Q) +
              ∑ c : α, (if ∀ t, ¬ T.below c t then T.arm c P * T.arm c Q else 0) := by
            rw [hroot, add_zero]
      _ = (∑ a : α, bit₂ (T.label a = 0) * (T.tip a P * T.tip a Q)) +
            ((∑ c : α, ∑ a : α, bit₂ (T.label a = 0) *
                (if T.child c a then T.arm c P * T.arm c Q else 0)) +
              ∑ c : α, (if ∀ t, ¬ T.below c t then T.arm c P * T.arm c Q else 0)) := by
            simp only [event, mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
            rw [Finset.sum_comm (f := fun a c : α =>
              bit₂ (T.label a = 0) * (if T.child c a then T.arm c P * T.arm c Q else 0))]
      _ = (∑ a : α, bit₂ (T.label a = 0) * (T.tip a P * T.tip a Q)) +
            ∑ c : α, bit₂ (T.above c = 0) * (T.arm c P * T.arm c Q) := by
            rw [← Finset.sum_add_distrib]
            simp only [T.parent_sum_zero]
      _ = 0 := h
  · exact T.event_sum P Q p q L hL

/-- With at most two maximal roots, any nonzero event forces a distinct vertex
with the same label (without requiring `T.label j ≠ 0`) at which the same two
visits have a nonzero event. -/
theorem event_collision_two_roots
    (two : ∀ x y z, (∀ t, ¬ T.below x t) → (∀ t, ¬ T.below y t) →
      (∀ t, ¬ T.below z t) → x = y ∨ x = z ∨ y = z)
    {j : α} {P Q : α × α}
    (p : T.mate P.1 P.2) (q : T.mate Q.1 Q.2)
    (ev : T.event j P Q ≠ 0) :
    ∃ m, m ≠ j ∧ T.label m = T.label j ∧ T.event m P Q ≠ 0 := by
  classical
  by_contra no
  have h := T.event_sum_two_roots two P Q p q (T.label j)
  rw [Finset.sum_eq_single j, bit₂_true _ rfl, one_mul] at h
  · exact ev h
  · intro m _ diff
    by_cases eq : T.label m = T.label j
    · rw [show T.event m P Q = 0 from by_contra fun hm => no ⟨m, diff, eq, hm⟩, mul_zero]
    · rw [bit₂_false _ eq, zero_mul]
  · simp

end MapFolding.RayDiagram.Sweep.Packed.ContactTree
