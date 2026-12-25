import MapFolding.PackedContactVertex

/-! Opposite-subtree structure for visits triggering simultaneous events at two
incomparable vertices `j` and `m` in a `ContactTree`.

If `j` and `m` are incomparable and `T.event j P Q ≠ 0`, `T.event m P Q ≠ 0`,
then each of `P` and `Q` connects a strict descendant of `j` to a strict
descendant of `m`, and the two descendants on the `m` side (as well as the two
on the `j` side) are incomparable. -/

namespace MapFolding.RayDiagram.Sweep.Packed

namespace ContactTree

variable {α : Type} (T : ContactTree α) {a b c d e j m : α} {P Q : α × α}

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- If neither endpoint of `P` lies strictly below `a`, then `T.event a P Q = 0`. -/
theorem event_eq_zero_of_no_below_left [Fintype α]
    (h1 : ¬ T.below P.1 a) (h2 : ¬ T.below P.2 a) : T.event a P Q = 0 := by
  classical
  unfold event tip
  rw [bit₂_false _ h1, bit₂_false _ h2, add_zero, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : T.child e a
  · have hu1 : ¬ T.under P.1 e := fun u => h1 (T.under_below_of_below u he.1)
    have hu2 : ¬ T.under P.2 e := fun u => h2 (T.under_below_of_below u he.1)
    simp [he, arm, bit₂_false _ hu1, bit₂_false _ hu2]
  · simp [he]

/-- If neither endpoint of `Q` lies strictly below `a`, then `T.event a P Q = 0`. -/
theorem event_eq_zero_of_no_below_right [Fintype α]
    (h1 : ¬ T.below Q.1 a) (h2 : ¬ T.below Q.2 a) : T.event a P Q = 0 := by
  classical
  unfold event tip
  rw [bit₂_false _ h1, bit₂_false _ h2, add_zero, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : T.child e a
  · have hu1 : ¬ T.under Q.1 e := fun u => h1 (T.under_below_of_below u he.1)
    have hu2 : ¬ T.under Q.2 e := fun u => h2 (T.under_below_of_below u he.1)
    simp [he, arm, bit₂_false _ hu1, bit₂_false _ hu2]
  · simp [he]

/-- A nonzero `T.event a P Q` forces at least one endpoint of `P` strictly below `a`. -/
theorem event_has_below_left [Fintype α] (e : T.event a P Q ≠ 0) :
    T.below P.1 a ∨ T.below P.2 a := by
  by_contra h
  exact e (T.event_eq_zero_of_no_below_left (fun h1 => h (.inl h1)) (fun h2 => h (.inr h2)))

/-- A nonzero `T.event a P Q` forces at least one endpoint of `Q` strictly below `a`. -/
theorem event_has_below_right [Fintype α] (e : T.event a P Q ≠ 0) :
    T.below Q.1 a ∨ T.below Q.2 a := by
  by_contra h
  exact e (T.event_eq_zero_of_no_below_right (fun h1 => h (.inl h1)) (fun h2 => h (.inr h2)))

private theorem tip_eq_one_of_one_below
    (hP : (P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a))
    (ha : ¬ T.below a m) (hb : T.below b m) : T.tip m P = 1 := by
  unfold tip
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, bit₂_false _ ha, bit₂_true _ hb, zero_add]
  · rw [h1, h2, bit₂_true _ hb, bit₂_false _ ha, add_zero]

private theorem arm_eq_bit_of_one_below
    (hP : (P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a))
    (ha : ¬ T.below a m) (he : T.child e m) :
    T.arm e P = bit₂ (T.under b e) := by
  have hua : ¬ T.under a e := fun u => ha (T.under_below_of_below u he.1)
  unfold arm
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, bit₂_false _ hua, zero_add]
  · rw [h1, h2, bit₂_false _ hua, add_zero]

/-- If `P` and `Q` each have exactly one endpoint strictly below `m` (`b` and `d`
respectively) and `T.event m P Q ≠ 0`, then `b` and `d` are incomparable. -/
theorem event_ends_incomparable [Fintype α]
    (hP : (P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a))
    (hQ : (Q.1 = c ∧ Q.2 = d) ∨ (Q.1 = d ∧ Q.2 = c))
    (ham : ¬ T.below a m) (hbm : T.below b m)
    (hcm : ¬ T.below c m) (hdm : T.below d m)
    (em : T.event m P Q ≠ 0) : ¬ T.under b d ∧ ¬ T.under d b := by
  classical
  have hcomp : ¬ (T.under b d ∨ T.under d b) := by
    intro hbd
    obtain ⟨cb, hcb, hbcb⟩ := T.exists_child hbm
    obtain ⟨cd, hcd, hdcd⟩ := T.exists_child hdm
    have hceq : cb = cd := by
      rcases hbd with bd | db
      · exact T.child_unique_of_under hcb hcd hbcb (T.under_trans bd hdcd)
      · exact T.child_unique_of_under hcb hcd (T.under_trans db hbcb) hdcd
    have hdcb : T.under d cb := hceq ▸ hdcd
    apply em
    unfold event
    rw [T.tip_eq_one_of_one_below hP ham hbm, T.tip_eq_one_of_one_below hQ hcm hdm, mul_one]
    have hsum : (∑ e : α, if T.child e m then T.arm e P * T.arm e Q else 0) = 1 := by
      rw [Finset.sum_eq_single cb]
      · simp only [hcb, ↓reduceIte,
          T.arm_eq_bit_of_one_below hP ham hcb,
          T.arm_eq_bit_of_one_below hQ hcm hcb,
          bit₂_true _ hbcb, bit₂_true _ hdcb, mul_one]
      · intro e _ hne
        by_cases he : T.child e m
        · have hnub : ¬ T.under b e := fun u => hne (T.child_unique_of_under he hcb u hbcb)
          simp only [he, ↓reduceIte, T.arm_eq_bit_of_one_below hP ham he, bit₂_false _ hnub,
            zero_mul]
        · simp [he]
      · intro hnc
        exact (hnc (Finset.mem_univ cb)).elim
    rw [hsum]
    exact zmod2_one_add_one
  exact ⟨fun h => hcomp (.inl h), fun h => hcomp (.inr h)⟩

private theorem split_pair_of_incomparable
    (njm : ¬ T.under j m) (nmj : ¬ T.under m j)
    (hj : T.below P.1 j ∨ T.below P.2 j) (hm : T.below P.1 m ∨ T.below P.2 m) :
    ∃ a b, ((P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a)) ∧ T.below a j ∧ T.below b m := by
  have disj : ∀ x, T.below x j → ¬ T.below x m := fun x hxj hxm =>
    (T.under_chain (.inr hxj) (.inr hxm)).elim njm nmj
  rcases hj with h1j | h2j
  · rcases hm with h1m | h2m
    · exact (disj P.1 h1j h1m).elim
    · exact ⟨P.1, P.2, .inl ⟨rfl, rfl⟩, h1j, h2m⟩
  · rcases hm with h1m | h2m
    · exact ⟨P.2, P.1, .inr ⟨rfl, rfl⟩, h2j, h1m⟩
    · exact (disj P.2 h2j h2m).elim

/-- Simultaneous nonzero events at incomparable vertices `j` and `m` force `P`
and `Q` to connect strict descendants of `j` to strict descendants of `m`, with
both pairs of same-side descendants incomparable. -/
theorem event_opposite_both [Fintype α]
    (njm : ¬ T.under j m) (nmj : ¬ T.under m j)
    (ej : T.event j P Q ≠ 0) (em : T.event m P Q ≠ 0) :
    ∃ a b c d,
      ((P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a)) ∧
      ((Q.1 = c ∧ Q.2 = d) ∨ (Q.1 = d ∧ Q.2 = c)) ∧
      T.below a j ∧ T.below b m ∧ T.below c j ∧ T.below d m ∧
      ¬ T.under a c ∧ ¬ T.under c a ∧ ¬ T.under b d ∧ ¬ T.under d b := by
  have disj : ∀ x, T.below x j → ¬ T.below x m := fun x hxj hxm =>
    (T.under_chain (.inr hxj) (.inr hxm)).elim njm nmj
  obtain ⟨a, b, hP, haj, hbm⟩ :=
    T.split_pair_of_incomparable njm nmj (T.event_has_below_left ej) (T.event_has_below_left em)
  obtain ⟨c, d, hQ, hcj, hdm⟩ :=
    T.split_pair_of_incomparable njm nmj (T.event_has_below_right ej) (T.event_has_below_right em)
  have ⟨nbd, ndb⟩ :=
    T.event_ends_incomparable hP hQ (disj a haj) hbm (disj c hcj) hdm em
  have ⟨nac, nca⟩ :=
    T.event_ends_incomparable hP.symm hQ.symm (fun h => disj b h hbm) haj
      (fun h => disj d h hdm) hcj ej
  exact ⟨a, b, c, d, hP, hQ, haj, hbm, hcj, hdm, nac, nca, nbd, ndb⟩

/-- Simultaneous nonzero events at incomparable vertices `j` and `m` force `P`
and `Q` to connect strict descendants of `j` to strict descendants of `m`, with
the two descendants of `m` incomparable. -/
theorem event_opposite [Fintype α]
    (njm : ¬ T.under j m) (nmj : ¬ T.under m j)
    (ej : T.event j P Q ≠ 0) (em : T.event m P Q ≠ 0) :
    ∃ a b c d,
      ((P.1 = a ∧ P.2 = b) ∨ (P.1 = b ∧ P.2 = a)) ∧
      ((Q.1 = c ∧ Q.2 = d) ∨ (Q.1 = d ∧ Q.2 = c)) ∧
      T.below a j ∧ T.below b m ∧ T.below c j ∧ T.below d m ∧
      ¬ T.under b d ∧ ¬ T.under d b := by
  obtain ⟨a, b, c, d, hP, hQ, haj, hbm, hcj, hdm, _, _, nbd, ndb⟩ :=
    T.event_opposite_both njm nmj ej em
  exact ⟨a, b, c, d, hP, hQ, haj, hbm, hcj, hdm, nbd, ndb⟩

end ContactTree

end MapFolding.RayDiagram.Sweep.Packed
