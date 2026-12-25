import MapFolding.PackedContactTree

/-! Foundational vertex and child-structure lemmas for `ContactTree`:
existence of children and unique immediate parents, `above` versus `label`
at children and roots, and `event_branch` (any nonzero `event` occurs at a
branching vertex). -/

namespace MapFolding.RayDiagram.Sweep.Packed

namespace ContactTree

variable {α : Type} (T : ContactTree α) {a b c c₁ c₂ x : α} {P Q : α × α}

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

theorem asymm (h : T.below a b) : ¬ T.below b a :=
  fun h' => T.irr a (T.trans h h')

theorem ne_of_below (h : T.below a b) : a ≠ b :=
  fun eq => T.irr a (eq ▸ h)

theorem under_refl (a : α) : T.under a a := .inl rfl

theorem under_trans (h₁ : T.under a b) (h₂ : T.under b c) : T.under a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (T.trans h₁ h₂)

theorem under_below_of_below (h₁ : T.under a b) (h₂ : T.below b c) : T.below a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact T.trans h₁ h₂

theorem below_under_of_below (h₁ : T.below a b) (h₂ : T.under b c) : T.below a c := by
  rcases h₂ with rfl | h₂
  · exact h₁
  · exact T.trans h₁ h₂

theorem under_antisymm (h₁ : T.under a b) (h₂ : T.under b a) : a = b := by
  rcases h₁ with rfl | h₁
  · rfl
  · rcases h₂ with rfl | h₂
    · rfl
    · exact (T.asymm h₁ h₂).elim

theorem under_chain (h₁ : T.under a b) (h₂ : T.under a c) :
    T.under b c ∨ T.under c b := by
  rcases h₁ with rfl | h₁
  · exact .inl h₂
  · rcases h₂ with rfl | h₂
    · exact .inr (.inr h₁)
    · by_cases eq : b = c
      · exact .inl (.inl eq)
      · exact (T.chain h₁ h₂ eq).imp Or.inr Or.inr

/-- Immediate parents are unique when they exist. -/
theorem parent_unique (h₁ : T.child c a) (h₂ : T.child c b) : a = b := by
  by_contra hne
  rcases T.chain h₁.1 h₂.1 hne with ab | ba
  · exact h₂.2 a h₁.1 ab
  · exact h₁.2 b h₂.1 ba

/-- At most one child of `a` can lie above a given contact `b`. -/
theorem child_unique_of_under (h₁ : T.child c₁ a) (h₂ : T.child c₂ a)
    (u₁ : T.under b c₁) (u₂ : T.under b c₂) : c₁ = c₂ := by
  rcases T.under_chain u₁ u₂ with le | le
  · rcases le with rfl | lt
    · rfl
    · exact (h₁.2 c₂ lt h₂.1).elim
  · rcases le with rfl | lt
    · rfl
    · exact (h₂.2 c₁ lt h₁.1).elim

/-- Every contact strictly below `a` lies under an immediate child of `a`. -/
theorem exists_child [Fintype α] (h : T.below b a) :
    ∃ c, T.child c a ∧ T.under b c := by
  classical
  let S : α → Finset α := fun x => Finset.univ.filter fun z => T.below x z ∧ T.below z a
  suffices ∀ n (x : α), (S x).card = n → T.below x a → T.under b x →
      ∃ c, T.child c a ∧ T.under b c by
    exact this (S b).card b rfl h (T.under_refl b)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard hxa hbx
    by_cases hch : ∀ z, T.below x z → ¬ T.below z a
    · exact ⟨x, ⟨hxa, hch⟩, hbx⟩
    · have hex : ∃ z, T.below x z ∧ T.below z a := by
        by_contra hno
        exact hch fun z hxz hza => hno ⟨z, hxz, hza⟩
      obtain ⟨z, hxz, hza⟩ := hex
      have hsub : S z ⊆ S x := by
        intro y hy
        obtain ⟨hzy, hya⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.trans hxz hzy, hya⟩
      have hmem : z ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hza⟩
      have hnmem : z ∉ S z := fun hz => T.irr z (Finset.mem_filter.mp hz).2.1
      have hlt : (S z).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hnmem (eq ▸ hmem)⟩)
      exact ih (S z).card hlt z rfl hza (.inr (T.under_below_of_below hbx hxz))

/-- Every contact with a strict ancestor `a` has an immediate parent under `a`. -/
theorem exists_parent [Fintype α] (h : T.below b a) :
    ∃ p, T.child b p ∧ T.under p a := by
  classical
  let S : α → Finset α := fun x => Finset.univ.filter fun z => T.below b z ∧ T.below z x
  suffices ∀ n (x : α), (S x).card = n → T.below b x → T.under x a →
      ∃ p, T.child b p ∧ T.under p a by
    exact this (S a).card a rfl h (T.under_refl a)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard hbx hxa
    by_cases hch : ∀ z, T.below b z → ¬ T.below z x
    · exact ⟨x, ⟨hbx, hch⟩, hxa⟩
    · have hex : ∃ z, T.below b z ∧ T.below z x := by
        by_contra hno
        exact hch fun z hbz hzx => hno ⟨z, hbz, hzx⟩
      obtain ⟨z, hbz, hzx⟩ := hex
      have hsub : S z ⊆ S x := by
        intro y hy
        obtain ⟨hby, hyz⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby, T.trans hyz hzx⟩
      have hmem : z ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz, hzx⟩
      have hnmem : z ∉ S z := fun hz => T.irr z (Finset.mem_filter.mp hz).2.2
      have hlt : (S z).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hnmem (eq ▸ hmem)⟩)
      exact ih (S z).card hlt z rfl hbz (.inr (T.below_under_of_below hzx hxa))

/-- Any contact with at least one strict ancestor has a unique immediate parent. -/
theorem exists_unique_parent [Fintype α] (h : ∃ a, T.below b a) :
    ∃! p, T.child b p := by
  obtain ⟨a, hba⟩ := h
  obtain ⟨p, hp, _⟩ := T.exists_parent hba
  exact ⟨p, hp, fun q hq => T.parent_unique hq hp⟩

/-- Strict ancestors of a child `c` of `a` are precisely the weak ancestors of `a`. -/
theorem below_iff_under_of_child (hc : T.child c a) (x : α) :
    T.below c x ↔ T.under a x := by
  constructor
  · intro hcx
    by_cases eq : a = x
    · exact .inl eq
    · rcases T.chain hc.1 hcx eq with ax | xa
      · exact .inr ax
      · exact (hc.2 x hcx xa).elim
  · intro hax
    exact T.below_under_of_below hc.1 hax

theorem above_eq_label_of_child (hc : T.child c a) (P : α × α) :
    T.above c P = T.label a P := by
  unfold above label
  simp only [T.below_iff_under_of_child hc]

theorem above_eq_label (hc : T.child c a) : T.above c = T.label a :=
  funext fun P => T.above_eq_label_of_child hc P

theorem above_eq_zero_of_no_below (hno : ∀ a, ¬ T.below c a) (P : α × α) :
    T.above c P = 0 := by
  unfold above
  rw [bit₂_false _ (hno P.1), bit₂_false _ (hno P.2), add_zero, mul_zero]

theorem above_eq_zero_fun_of_no_below (hno : ∀ a, ¬ T.below c a) :
    T.above c = 0 :=
  funext fun P => T.above_eq_zero_of_no_below hno P

theorem no_below_of_no_parent [Fintype α] (hno : ∀ a, ¬ T.child c a) (a : α) :
    ¬ T.below c a := fun hca => by
  obtain ⟨p, hp, _⟩ := T.exists_parent hca
  exact hno p hp

theorem above_eq_zero_of_no_parent [Fintype α] (hno : ∀ a, ¬ T.child c a) (P : α × α) :
    T.above c P = 0 :=
  T.above_eq_zero_of_no_below (T.no_below_of_no_parent hno) P

theorem above_eq_zero_fun_of_no_parent [Fintype α] (hno : ∀ a, ¬ T.child c a) :
    T.above c = 0 :=
  funext fun P => T.above_eq_zero_of_no_parent hno P

theorem tip_eq_zero_of_no_child [Fintype α] (hno : ∀ c, ¬ T.child c a) (P : α × α) :
    T.tip a P = 0 := by
  have hnb : ∀ x, ¬ T.below x a := fun x hxa => by
    obtain ⟨c, hc, _⟩ := T.exists_child hxa
    exact hno c hc
  unfold tip
  rw [bit₂_false _ (hnb P.1), bit₂_false _ (hnb P.2), add_zero]

theorem below_iff_under_of_unique_child [Fintype α]
    (hc : T.child c a) (huniq : ∀ d, T.child d a → d = c) (x : α) :
    T.below x a ↔ T.under x c := by
  constructor
  · intro hxa
    obtain ⟨d, hd, hxd⟩ := T.exists_child hxa
    exact (huniq d hd) ▸ hxd
  · intro hxc
    exact T.under_below_of_below hxc hc.1

theorem tip_eq_arm_of_unique_child [Fintype α]
    (hc : T.child c a) (huniq : ∀ d, T.child d a → d = c) (P : α × α) :
    T.tip a P = T.arm c P := by
  unfold tip arm
  simp only [T.below_iff_under_of_unique_child hc huniq]

/-- Any vertex where `T.event a P Q ≠ 0` must be a branching vertex (at least
two distinct immediate children). -/
theorem event_branch [Fintype α] (e : T.event a P Q ≠ 0) : T.branch a := by
  classical
  by_contra hnb
  have huniq : ∀ b c, T.child b a → T.child c a → b = c := by
    intro b c hb hc
    by_contra hne
    exact hnb ⟨b, c, hb, hc, hne⟩
  apply e
  unfold event
  by_cases hex : ∃ c, T.child c a
  · obtain ⟨c, hc⟩ := hex
    have huc : ∀ d, T.child d a → d = c := fun d hd => huniq d c hd hc
    rw [T.tip_eq_arm_of_unique_child hc huc P, T.tip_eq_arm_of_unique_child hc huc Q]
    have hsum : (∑ d : α, if T.child d a then T.arm d P * T.arm d Q else 0) =
        T.arm c P * T.arm c Q := by
      rw [Finset.sum_eq_single c]
      · simp [hc]
      · intro d _ hne
        have hnd : ¬ T.child d a := fun hd => hne (huc d hd)
        simp [hnd]
      · intro hnc
        exact (hnc (Finset.mem_univ c)).elim
    rw [hsum]
    exact zmod2_add_self _
  · have hno : ∀ c, ¬ T.child c a := fun c hc => hex ⟨c, hc⟩
    rw [T.tip_eq_zero_of_no_child hno P, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hno c]

end ContactTree

end MapFolding.RayDiagram.Sweep.Packed
