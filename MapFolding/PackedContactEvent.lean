import MapFolding.PackedContactVertex

/-! Local evaluation and support lemmas for `ContactTree.event`:
1. When two visits `P = (a, b)` and `Q = (c, d)` enter the strict interior of
   `j` along distinct child directions (`a` under child `x`, `b` outside `j`,
   `c` strictly below `j` outside `x`, and `d` either outside `j` or under `x`),
   `T.event j (a, b) (c, d) = 1`.
2. Whenever `T.event j P Q ≠ 0`, each of `P` and `Q` has at least one endpoint
   strictly below `j`. -/

namespace MapFolding.RayDiagram.Sweep.Packed

namespace ContactTree

variable {α : Type} (T : ContactTree α) {a b c d j x y : α} {P Q : α × α}

theorem event_comm [Fintype α] (j : α) (P Q : α × α) :
    T.event j P Q = T.event j Q P := by
  classical
  unfold event
  rw [mul_comm (T.tip j P) (T.tip j Q)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : T.child y j <;> simp [hy, mul_comm]

theorem arm_eq_zero_of_not_below (hy : T.child y j)
    (h1 : ¬ T.below P.1 j) (h2 : ¬ T.below P.2 j) :
    T.arm y P = 0 := by
  have n1 : ¬ T.under P.1 y := fun u => h1 (T.under_below_of_below u hy.1)
  have n2 : ¬ T.under P.2 y := fun u => h2 (T.under_below_of_below u hy.1)
  unfold arm
  rw [bit₂_false _ n1, bit₂_false _ n2, add_zero]

theorem tip_eq_zero_of_not_below (h1 : ¬ T.below P.1 j) (h2 : ¬ T.below P.2 j) :
    T.tip j P = 0 := by
  unfold tip
  rw [bit₂_false _ h1, bit₂_false _ h2, add_zero]

theorem event_eq_zero_of_not_below_left [Fintype α]
    (h1 : ¬ T.below P.1 j) (h2 : ¬ T.below P.2 j) :
    T.event j P Q = 0 := by
  classical
  unfold event
  rw [T.tip_eq_zero_of_not_below h1 h2, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : T.child y j
  · simp [hy, T.arm_eq_zero_of_not_below hy h1 h2]
  · simp [hy]

theorem event_eq_zero_of_not_below_right [Fintype α]
    (h1 : ¬ T.below Q.1 j) (h2 : ¬ T.below Q.2 j) :
    T.event j P Q = 0 := by
  rw [T.event_comm]
  exact T.event_eq_zero_of_not_below_left h1 h2

/-- If `T.event j P Q ≠ 0`, then each of `P` and `Q` has at least one endpoint
strictly below `j`. -/
theorem event_ends_below [Fintype α] (h : T.event j P Q ≠ 0) :
    (T.below P.1 j ∨ T.below P.2 j) ∧ (T.below Q.1 j ∨ T.below Q.2 j) := by
  constructor
  · by_contra hno
    exact h (T.event_eq_zero_of_not_below_left (fun h1 => hno (.inl h1)) (fun h2 => hno (.inr h2)))
  · by_contra hno
    exact h (T.event_eq_zero_of_not_below_right (fun h1 => hno (.inl h1)) (fun h2 => hno (.inr h2)))

/-- When `P = (a, b)` exits `j` from child `x` (`a` under `x`, `b` not below `j`)
and `Q = (c, d)` enters `j` outside `x` (`c` below `j` not under `x`, and `d`
either not below `j` or under `x`), the local event parity at `j` is `1`. -/
theorem event_eq_one_of_distinct_dir [Fintype α]
    (ha : T.below a j) (hb : ¬ T.below b j)
    (hx : T.child x j) (hax : T.under a x)
    (hc : T.below c j) (hcx : ¬ T.under c x)
    (hd : ¬ T.below d j ∨ T.under d x) :
    T.event j (a, b) (c, d) = 1 := by
  classical
  have htipP : T.tip j (a, b) = 1 := by
    unfold tip
    rw [bit₂_true _ ha, bit₂_false _ hb, add_zero]
  have hbx : ¬ T.under b x := fun u => hb (T.under_below_of_below u hx.1)
  have harmX : T.arm x (a, b) = 1 := by
    unfold arm
    rw [bit₂_true _ hax, bit₂_false _ hbx, add_zero]
  have hsum : (∑ y : α, if T.child y j then T.arm y (a, b) * T.arm y (c, d) else 0) =
      T.arm x (c, d) := by
    rw [Finset.sum_eq_single x]
    · simp [hx, harmX]
    · intro y _ hyx
      by_cases hy : T.child y j
      · have nay : ¬ T.under a y := fun hay => hyx (T.child_unique_of_under hy hx hay hax)
        have nby : ¬ T.under b y := fun hby => hb (T.under_below_of_below hby hy.1)
        have harmY : T.arm y (a, b) = 0 := by
          unfold arm
          rw [bit₂_false _ nay, bit₂_false _ nby, add_zero]
        simp [hy, harmY]
      · simp [hy]
    · intro hnx
      exact (hnx (Finset.mem_univ x)).elim
  unfold event
  rw [htipP, one_mul, hsum]
  rcases hd with hdj | hdx
  · have htipQ : T.tip j (c, d) = 1 := by
      unfold tip
      rw [bit₂_true _ hc, bit₂_false _ hdj, add_zero]
    have hndx : ¬ T.under d x := fun u => hdj (T.under_below_of_below u hx.1)
    have harmQ : T.arm x (c, d) = 0 := by
      unfold arm
      rw [bit₂_false _ hcx, bit₂_false _ hndx, add_zero]
    rw [htipQ, harmQ, add_zero]
  · have hdj : T.below d j := T.under_below_of_below hdx hx.1
    have htipQ : T.tip j (c, d) = 0 := by
      unfold tip
      rw [bit₂_true _ hc, bit₂_true _ hdj]
      decide
    have harmQ : T.arm x (c, d) = 1 := by
      unfold arm
      rw [bit₂_false _ hcx, bit₂_true _ hdx, zero_add]
    rw [htipQ, harmQ, zero_add]

end ContactTree

end MapFolding.RayDiagram.Sweep.Packed
