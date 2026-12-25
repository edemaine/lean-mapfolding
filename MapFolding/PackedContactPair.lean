import MapFolding.PackedContactTree

/-! Pair cancellation on a `ContactTree`: for any two visits `P, Q` and target
label function `L`, the weighted `tip`/`arm` contributions cancel in `ZMod 2`
by involution along `T.mate`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

namespace ContactTree

variable {α : Type} (T : ContactTree α)

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem zmod2_swap_add {a b c d : ZMod 2} (h : a + b = c + d) :
    a + c = b + d := by
  have h1 : a + b + (b + c) = c + d + (b + c) := congrArg (· + (b + c)) h
  calc
    a + c = a + c + 0 := (add_zero _).symm
    _ = a + c + (b + b) := by rw [zmod2_add_self]
    _ = a + b + (b + c) := by ac_rfl
    _ = c + d + (b + c) := h1
    _ = b + d + (c + c) := by ac_rfl
    _ = b + d + 0 := by rw [zmod2_add_self]
    _ = b + d := add_zero _

private theorem bit₂_congr {p q : Prop} (h : p ↔ q) : bit₂ p = bit₂ q :=
  congrArg bit₂ (propext h)

theorem asymm {a b : α} (h : T.below a b) : ¬ T.below b a :=
  fun hba => T.irr a (T.trans h hba)

theorem under_self (a : α) : T.under a a := Or.inl rfl

theorem under_iff_below {a b : α} (hne : a ≠ b) : T.under a b ↔ T.below a b :=
  ⟨fun h => h.resolve_left hne, Or.inr⟩

theorem mate_cases {a b c d : α} (hab : T.mate a b) (hcd : T.mate c d) :
    (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  by_cases hac : a = c
  · subst hac
    exact Or.inr (Or.inl ⟨rfl, (T.unique hab hcd).symm⟩)
  · by_cases had : a = d
    · subst had
      exact Or.inr (Or.inr ⟨(T.unique hab (T.rev hcd)).symm, rfl⟩)
    · by_cases hbc : b = c
      · subst hbc
        exact Or.inr (Or.inr ⟨rfl, (T.unique (T.rev hab) hcd).symm⟩)
      · by_cases hbd : b = d
        · subst hbd
          exact Or.inr (Or.inl ⟨(T.unique (T.rev hab) (T.rev hcd)).symm, rfl⟩)
        · exact Or.inl ⟨hac, had, hbc, hbd⟩

theorem label_eq_above_of_unmatched {a : α} (hun : ∀ b, ¬ T.mate a b) :
    T.label a = T.above a := by
  funext ⟨c, d⟩
  by_cases hcd : T.mate c d
  · have hac : a ≠ c := fun h => hun d (h ▸ hcd)
    have had : a ≠ d := fun h => hun c (h ▸ T.rev hcd)
    simp only [label, above, bit₂_congr (T.under_iff_below hac),
      bit₂_congr (T.under_iff_below had)]
  · simp only [label, above, bit₂_false _ hcd, zero_mul]

theorem tip_eq_arm_of_unmatched {a : α} (hun : ∀ b, ¬ T.mate a b)
    {P : α × α} (p : T.mate P.1 P.2) : T.tip a P = T.arm a P := by
  have h1 : P.1 ≠ a := fun h => hun P.2 (h ▸ p)
  have h2 : P.2 ≠ a := fun h => hun P.1 (h ▸ T.rev p)
  simp only [tip, arm, bit₂_congr (T.under_iff_below h1),
    bit₂_congr (T.under_iff_below h2)]

theorem label_eq_above_of_disjoint {a c d : α} (hac : a ≠ c) (had : a ≠ d) :
    T.label a (c, d) = T.above a (c, d) := by
  simp only [label, above, bit₂_congr (T.under_iff_below hac),
    bit₂_congr (T.under_iff_below had)]

theorem above_eq_of_disjoint {a b c d : α} (hab : T.mate a b) (hcd : T.mate c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    T.above a (c, d) = T.above b (c, d) := by
  simp only [above, T.square hab hcd hac had hbc hbd]

theorem tip_eq_arm_of_disjoint {a c d : α} (hca : c ≠ a) (hda : d ≠ a) :
    T.tip a (c, d) = T.arm a (c, d) := by
  simp only [tip, arm, bit₂_congr (T.under_iff_below hca),
    bit₂_congr (T.under_iff_below hda)]

theorem tip_eq_of_disjoint {a b c d : α} (hab : T.mate a b) (hcd : T.mate c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    T.tip a (c, d) = T.tip b (c, d) :=
  zmod2_swap_add (T.square hcd hab hac.symm hbc.symm had.symm hbd.symm)

theorem label_eq_of_unrelated {a b : α} (hab : T.mate a b)
    (h1 : ¬ T.below a b) (h2 : ¬ T.below b a) : T.label a = T.label b := by
  funext ⟨c, d⟩
  by_cases hcd : T.mate c d
  · rcases T.mate_cases hab hcd with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [T.label_eq_above_of_disjoint hac had, T.above_eq_of_disjoint hab hcd hac had hbc hbd,
        ← T.label_eq_above_of_disjoint hbc hbd]
    · subst hc; subst hd
      simp only [label, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
        bit₂_congr (T.under_iff_below (T.diff hab)),
        bit₂_congr (T.under_iff_below (T.diff hab).symm),
        bit₂_false _ h1, bit₂_false _ h2, add_zero, zero_add]
    · subst hc; subst hd
      simp only [label, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
        bit₂_congr (T.under_iff_below (T.diff hab)),
        bit₂_congr (T.under_iff_below (T.diff hab).symm),
        bit₂_false _ h1, bit₂_false _ h2, add_zero, zero_add]
  · simp only [label, bit₂_false _ hcd, zero_mul]

theorem above_eq_of_unrelated {a b : α} (hab : T.mate a b)
    (h1 : ¬ T.below a b) (h2 : ¬ T.below b a) : T.above a = T.above b := by
  funext ⟨c, d⟩
  by_cases hcd : T.mate c d
  · rcases T.mate_cases hab hcd with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact T.above_eq_of_disjoint hab hcd hac had hbc hbd
    · subst hc; subst hd
      simp only [above, bit₂_true _ hcd, one_mul, bit₂_false _ (T.irr _),
        bit₂_false _ h1, bit₂_false _ h2]
    · subst hc; subst hd
      simp only [above, bit₂_true _ hcd, one_mul, bit₂_false _ (T.irr _),
        bit₂_false _ h1, bit₂_false _ h2]
  · simp only [above, bit₂_false _ hcd, zero_mul]

theorem tip_eq_of_unrelated {a b : α} (hab : T.mate a b)
    (h1 : ¬ T.below a b) (h2 : ¬ T.below b a) {P : α × α} (p : T.mate P.1 P.2) :
    T.tip a P = T.tip b P := by
  rcases P with ⟨c, d⟩
  rcases T.mate_cases hab p with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact T.tip_eq_of_disjoint hab p hac had hbc hbd
  · subst hc; subst hd
    simp only [tip, bit₂_false _ (T.irr _), bit₂_false _ h1, bit₂_false _ h2]
  · subst hc; subst hd
    simp only [tip, bit₂_false _ (T.irr _), bit₂_false _ h1, bit₂_false _ h2]

theorem arm_eq_of_unrelated {a b : α} (hab : T.mate a b)
    (h1 : ¬ T.below a b) (h2 : ¬ T.below b a) {P : α × α} (p : T.mate P.1 P.2) :
    T.arm a P = T.arm b P := by
  rcases P with ⟨c, d⟩
  rcases T.mate_cases hab p with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [← T.tip_eq_arm_of_disjoint hac.symm had.symm, T.tip_eq_of_disjoint hab p hac had hbc hbd,
      T.tip_eq_arm_of_disjoint hbc.symm hbd.symm]
  · subst hc; subst hd
    simp only [arm, bit₂_true _ (T.under_self _),
      bit₂_congr (T.under_iff_below (T.diff hab)),
      bit₂_congr (T.under_iff_below (T.diff hab).symm),
      bit₂_false _ h1, bit₂_false _ h2, add_zero, zero_add]
  · subst hc; subst hd
    simp only [arm, bit₂_true _ (T.under_self _),
      bit₂_congr (T.under_iff_below (T.diff hab)),
      bit₂_congr (T.under_iff_below (T.diff hab).symm),
      bit₂_false _ h1, bit₂_false _ h2, add_zero, zero_add]

theorem label_eq_above_of_related {a b : α} (hab : T.mate a b)
    (hrel : T.below a b ∨ T.below b a) : T.label a = T.above b := by
  funext ⟨c, d⟩
  by_cases hcd : T.mate c d
  · rcases T.mate_cases hab hcd with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [T.label_eq_above_of_disjoint hac had, T.above_eq_of_disjoint hab hcd hac had hbc hbd]
    · subst hc; subst hd
      rcases hrel with h1 | h2
      · have h2 := T.asymm h1
        simp only [label, above, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
          bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_true _ h1,
          bit₂_false _ h2, bit₂_false _ (T.irr _)]
        rfl
      · have h1 := T.asymm h2
        simp only [label, above, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
          bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_false _ h1,
          bit₂_true _ h2, bit₂_false _ (T.irr _)]
    · subst hc; subst hd
      rcases hrel with h1 | h2
      · have h2 := T.asymm h1
        simp only [label, above, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
          bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_true _ h1,
          bit₂_false _ h2, bit₂_false _ (T.irr _)]
        rfl
      · have h1 := T.asymm h2
        simp only [label, above, bit₂_true _ hcd, one_mul, bit₂_true _ (T.under_self _),
          bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_false _ h1,
          bit₂_true _ h2, bit₂_false _ (T.irr _)]
  · simp only [label, above, bit₂_false _ hcd, zero_mul]

theorem tip_eq_arm_of_related {a b : α} (hab : T.mate a b)
    (hrel : T.below a b ∨ T.below b a) {P : α × α} (p : T.mate P.1 P.2) :
    T.tip a P = T.arm b P := by
  rcases P with ⟨c, d⟩
  rcases T.mate_cases hab p with ⟨hac, had, hbc, hbd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [T.tip_eq_of_disjoint hab p hac had hbc hbd, T.tip_eq_arm_of_disjoint hbc.symm hbd.symm]
  · subst hc; subst hd
    rcases hrel with h1 | h2
    · have h2 := T.asymm h1
      simp only [tip, arm, bit₂_false _ (T.irr _), bit₂_false _ h2,
        bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_true _ h1,
        bit₂_true _ (T.under_self _)]
      rfl
    · have h1 := T.asymm h2
      simp only [tip, arm, bit₂_false _ (T.irr _), bit₂_true _ h2,
        bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_false _ h1,
        bit₂_true _ (T.under_self _)]
  · subst hc; subst hd
    rcases hrel with h1 | h2
    · have h2 := T.asymm h1
      simp only [tip, arm, bit₂_false _ (T.irr _), bit₂_false _ h2,
        bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_true _ h1,
        bit₂_true _ (T.under_self _)]
      rfl
    · have h1 := T.asymm h2
      simp only [tip, arm, bit₂_false _ (T.irr _), bit₂_true _ h2,
        bit₂_congr (T.under_iff_below (T.diff hab)), bit₂_false _ h1,
        bit₂_true _ (T.under_self _)]

theorem cancel [Fintype α] (P Q : α × α)
    (p : T.mate P.1 P.2) (q : T.mate Q.1 Q.2) (L : α × α → ZMod 2) :
    ∑ a : α, (bit₂ (T.label a = L) * (T.tip a P * T.tip a Q) +
      bit₂ (T.above a = L) * (T.arm a P * T.arm a Q)) = 0 := by
  classical
  let f : α → ZMod 2 := fun a =>
    bit₂ (T.label a = L) * (T.tip a P * T.tip a Q) +
      bit₂ (T.above a = L) * (T.arm a P * T.arm a Q)
  have hun_zero : ∀ a, (∀ b, ¬ T.mate a b) → f a = 0 := by
    intro a hun
    change bit₂ (T.label a = L) * (T.tip a P * T.tip a Q) +
      bit₂ (T.above a = L) * (T.arm a P * T.arm a Q) = 0
    rw [T.label_eq_above_of_unmatched hun, T.tip_eq_arm_of_unmatched hun p,
      T.tip_eq_arm_of_unmatched hun q]
    exact zmod2_add_self _
  have hmate_eq : ∀ {a b}, T.mate a b → f a = f b := by
    intro a b hab
    change bit₂ (T.label a = L) * (T.tip a P * T.tip a Q) +
      bit₂ (T.above a = L) * (T.arm a P * T.arm a Q) =
      bit₂ (T.label b = L) * (T.tip b P * T.tip b Q) +
      bit₂ (T.above b = L) * (T.arm b P * T.arm b Q)
    by_cases hrel : T.below a b ∨ T.below b a
    · rw [T.label_eq_above_of_related hab hrel,
        ← T.label_eq_above_of_related (T.rev hab) hrel.symm,
        T.tip_eq_arm_of_related hab hrel p,
        T.tip_eq_arm_of_related hab hrel q,
        ← T.tip_eq_arm_of_related (T.rev hab) hrel.symm p,
        ← T.tip_eq_arm_of_related (T.rev hab) hrel.symm q,
        add_comm]
    · have ⟨h1, h2⟩ := not_or.mp hrel
      rw [T.label_eq_of_unrelated hab h1 h2,
        T.above_eq_of_unrelated hab h1 h2,
        T.tip_eq_of_unrelated hab h1 h2 p,
        T.tip_eq_of_unrelated hab h1 h2 q,
        T.arm_eq_of_unrelated hab h1 h2 p,
        T.arm_eq_of_unrelated hab h1 h2 q]
  let g : ∀ a ∈ (Finset.univ : Finset α), α := fun a _ =>
    if h : ∃ b, T.mate a b then Classical.choose h else a
  change ∑ a ∈ (Finset.univ : Finset α), f a = 0
  refine Finset.sum_involution g ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro a _
    dsimp only [g]
    split_ifs with h
    · rw [hmate_eq (Classical.choose_spec h)]
      exact zmod2_add_self _
    · rw [hun_zero a (fun b hb => h ⟨b, hb⟩), add_zero]
  · intro a _ hfa
    dsimp only [g]
    split_ifs with h
    · exact (T.diff (Classical.choose_spec h)).symm
    · exact absurd (hun_zero a (fun b hb => h ⟨b, hb⟩)) hfa
  · intro a _
    dsimp only [g]
    split_ifs with h1 h2
    · exact T.unique (Classical.choose_spec h2) (T.rev (Classical.choose_spec h1))
    · exact absurd ⟨a, T.rev (Classical.choose_spec h1)⟩ h2
    · rfl

end ContactTree
end MapFolding.RayDiagram.Sweep.Packed
