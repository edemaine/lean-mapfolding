import MapFolding.Common.Grid

/-! Every `1 × n` rectangular crease assignment is flat-foldable.
By induction on the width `n`, we extend a valid stack order on the `1 × (k + 1)`
prefix by inserting the new last cell `(0, k + 1)` immediately above or below its
previous neighbor `(0, k)` according to the last vertical crease. Because the new
crease spans adjacent order positions it cannot alternate with any other crease,
and the relative order of all earlier cells is unchanged. -/

namespace MapFolding.Common

/-- Embed a cell of the `1 × (k + 1)` strip into the `1 × (k + 2)` strip. -/
def embedOneRowCell {k : Nat} (x : Cell 1 (k + 1)) : Cell 1 (k + 2) :=
  (x.1, ⟨x.2.val, by omega⟩)

/-- Embed a segment of the `1 × (k + 1)` strip into the `1 × (k + 2)` strip. -/
def embedOneRowSegment {k : Nat} : Segment 1 (k + 1) → Segment 1 (k + 2)
  | .horizontal i _ => Fin.elim0 i
  | .vertical i j => .vertical i ⟨j.val, by omega⟩

/-- Restrict a `1 × (k + 2)` crease assignment to its `1 × (k + 1)` prefix. -/
def restrictOneRow {k : Nat} (a : Assignment 1 (k + 2)) : Assignment 1 (k + 1) :=
  fun s => a (embedOneRowSegment s)

/-- Project a cell of `1 × (k + 2)` to `1 × (k + 1)` by collapsing the last cell
`(0, k + 1)` onto its neighbor `(0, k)`. -/
def projOneRowCell {k : Nat} (x : Cell 1 (k + 2)) : Cell 1 (k + 1) :=
  (x.1, ⟨min x.2.val k, by omega⟩)

/-- The last vertical crease of a `1 × (k + 2)` strip, between `(0, k)` and `(0, k + 1)`. -/
def lastOneRowSegment (k : Nat) : Segment 1 (k + 2) :=
  .vertical 0 ⟨k, by omega⟩

/-- Extend a strict order on `1 × (k + 1)` cells to `1 × (k + 2)` by inserting
the new last cell immediately above or below its previous neighbor according to
the orientation of the last vertical crease. -/
def insertLastOrder {k : Nat} (lt : Cell 1 (k + 1) → Cell 1 (k + 1) → Prop)
    (a : Assignment 1 (k + 2)) (x y : Cell 1 (k + 2)) : Prop :=
  lt (projOneRowCell x) (projOneRowCell y) ∨
  (x = lower a (lastOneRowSegment k) ∧ y = upper a (lastOneRowSegment k))

private theorem projOneRowCell_embedOneRowCell {k : Nat} (x : Cell 1 (k + 1)) :
    projOneRowCell (embedOneRowCell x) = x := by
  cases x with | mk xi xj =>
  exact Prod.ext rfl (Fin.ext (by have := xj.isLt; simp [projOneRowCell, embedOneRowCell]; omega))

private theorem projOneRowCell_lastEndpoints {k : Nat} (a : Assignment 1 (k + 2)) :
    projOneRowCell (lower a (lastOneRowSegment k)) = (0, ⟨k, by omega⟩) ∧
    projOneRowCell (upper a (lastOneRowSegment k)) = (0, ⟨k, by omega⟩) := by
  unfold lower upper
  cases firstBelow a (lastOneRowSegment k) <;>
    exact ⟨Prod.ext rfl (Fin.ext (by simp [projOneRowCell, lastOneRowSegment, Segment.first, Segment.second])),
      Prod.ext rfl (Fin.ext (by simp [projOneRowCell, lastOneRowSegment, Segment.first, Segment.second]))⟩

private theorem projOneRowCell_last_eq {k : Nat} (a : Assignment 1 (k + 2)) :
    projOneRowCell (lower a (lastOneRowSegment k)) =
    projOneRowCell (upper a (lastOneRowSegment k)) := by
  have ⟨hl, hu⟩ := projOneRowCell_lastEndpoints a
  rw [hl, hu]

private theorem lastEndpoints_ne {k : Nat} (a : Assignment 1 (k + 2)) :
    lower a (lastOneRowSegment k) ≠ upper a (lastOneRowSegment k) := by
  unfold lower upper
  cases firstBelow a (lastOneRowSegment k)
  · exact (Segment.distinct (lastOneRowSegment k)).symm
  · exact Segment.distinct (lastOneRowSegment k)

private theorem eq_lastEndpoints_of_projOneRowCell_eq {k : Nat} (a : Assignment 1 (k + 2))
    {x y : Cell 1 (k + 2)} (hproj : projOneRowCell x = projOneRowCell y) (hne : x ≠ y) :
    (x = lower a (lastOneRowSegment k) ∧ y = upper a (lastOneRowSegment k)) ∨
    (x = upper a (lastOneRowSegment k) ∧ y = lower a (lastOneRowSegment k)) := by
  cases x with | mk xi xj =>
  cases y with | mk yi yj =>
  have hxi : xi = 0 := Fin.ext (by omega)
  have hyi : yi = 0 := Fin.ext (by omega)
  subst hxi
  subst hyi
  simp only [projOneRowCell, Prod.mk.injEq, Fin.ext_iff, true_and] at hproj
  have hjne : xj.val ≠ yj.val := fun heq => hne (Prod.ext rfl (Fin.ext heq))
  have hcases : (xj.val = k ∧ yj.val = k + 1) ∨ (xj.val = k + 1 ∧ yj.val = k) := by omega
  unfold lower upper
  cases firstBelow a (lastOneRowSegment k)
  · rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.first, hx])),
        Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.second, hy]))⟩
    · exact Or.inl ⟨Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.second, hx])),
        Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.first, hy]))⟩
  · rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.first, hx])),
        Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.second, hy]))⟩
    · exact Or.inr ⟨Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.second, hx])),
        Prod.ext rfl (Fin.ext (by simp [lastOneRowSegment, Segment.first, hy]))⟩

private theorem embedOneRowCell_ne_last_pair {k : Nat} (a : Assignment 1 (k + 2))
    (x y : Cell 1 (k + 1)) :
    ¬ (embedOneRowCell x = lower a (lastOneRowSegment k) ∧
       embedOneRowCell y = upper a (lastOneRowSegment k)) := by
  rintro ⟨hx, hy⟩
  have h : embedOneRowCell x = (lastOneRowSegment k).second ∨
           embedOneRowCell y = (lastOneRowSegment k).second := by
    unfold lower at hx
    unfold upper at hy
    cases hfb : firstBelow a (lastOneRowSegment k)
    · exact Or.inl (by simpa [hfb] using hx)
    · exact Or.inr (by simpa [hfb] using hy)
  rcases h with h | h
  · have hval := congrArg (fun c : Cell 1 (k + 2) => c.2.val) h
    simp only [embedOneRowCell, lastOneRowSegment, Segment.second] at hval
    have := x.2.isLt
    omega
  · have hval := congrArg (fun c : Cell 1 (k + 2) => c.2.val) h
    simp only [embedOneRowCell, lastOneRowSegment, Segment.second] at hval
    have := y.2.isLt
    omega

/-- The relative order of all cells from the `1 × (k + 1)` prefix is unchanged. -/
theorem insertLastOrder_embedOneRowCell {k : Nat}
    {lt : Cell 1 (k + 1) → Cell 1 (k + 1) → Prop} (a : Assignment 1 (k + 2))
    (x y : Cell 1 (k + 1)) :
    insertLastOrder lt a (embedOneRowCell x) (embedOneRowCell y) ↔ lt x y := by
  simp [insertLastOrder, projOneRowCell_embedOneRowCell, embedOneRowCell_ne_last_pair]

private theorem embedOneRowSegment_first {k : Nat} (s : Segment 1 (k + 1)) :
    (embedOneRowSegment s).first = embedOneRowCell s.first := by
  cases s with
  | horizontal i _ => exact Fin.elim0 i
  | vertical _ _ => rfl

private theorem embedOneRowSegment_second {k : Nat} (s : Segment 1 (k + 1)) :
    (embedOneRowSegment s).second = embedOneRowCell s.second := by
  cases s with
  | horizontal i _ => exact Fin.elim0 i
  | vertical _ _ => rfl

private theorem embedOneRowSegment_side {k : Nat} (s : Segment 1 (k + 1)) :
    (embedOneRowSegment s).side = s.side := by
  cases s with
  | horizontal i _ => exact Fin.elim0 i
  | vertical _ _ => rfl

private theorem firstBelow_embedOneRowSegment {k : Nat} (a : Assignment 1 (k + 2))
    (s : Segment 1 (k + 1)) :
    firstBelow a (embedOneRowSegment s) = firstBelow (restrictOneRow a) s := by
  simp [firstBelow, restrictOneRow, embedOneRowSegment_first, embedOneRowCell]

private theorem lower_embedOneRowSegment {k : Nat} (a : Assignment 1 (k + 2))
    (s : Segment 1 (k + 1)) :
    lower a (embedOneRowSegment s) = embedOneRowCell (lower (restrictOneRow a) s) := by
  unfold lower
  rw [firstBelow_embedOneRowSegment]
  cases firstBelow (restrictOneRow a) s <;>
    simp [embedOneRowSegment_first, embedOneRowSegment_second]

private theorem upper_embedOneRowSegment {k : Nat} (a : Assignment 1 (k + 2))
    (s : Segment 1 (k + 1)) :
    upper a (embedOneRowSegment s) = embedOneRowCell (upper (restrictOneRow a) s) := by
  unfold upper
  rw [firstBelow_embedOneRowSegment]
  cases firstBelow (restrictOneRow a) s <;>
    simp [embedOneRowSegment_first, embedOneRowSegment_second]

private theorem segment_eq_last_or_embed {k : Nat} (s : Segment 1 (k + 2)) :
    s = lastOneRowSegment k ∨ ∃ s₀ : Segment 1 (k + 1), s = embedOneRowSegment s₀ := by
  cases s with
  | horizontal i _ => exact Fin.elim0 i
  | vertical i j =>
      by_cases hj : j.val < k
      · exact Or.inr ⟨.vertical i ⟨j.val, hj⟩, rfl⟩
      · left
        simp only [lastOneRowSegment]
        congr 1
        · exact Fin.ext (by have := i.isLt; dsimp; omega)
        · exact Fin.ext (by have := j.isLt; dsimp; omega)

/-- No cell lies strictly between the two endpoints of the last crease. -/
private theorem not_between_lastOneRowSegment {k : Nat}
    {lt : Cell 1 (k + 1) → Cell 1 (k + 1) → Prop}
    (hirr : ∀ c, ¬ lt c c)
    (htrans : ∀ ⦃c₁ c₂ c₃⦄, lt c₁ c₂ → lt c₂ c₃ → lt c₁ c₃)
    (a : Assignment 1 (k + 2)) (z : Cell 1 (k + 2)) :
    ¬ (insertLastOrder lt a (lower a (lastOneRowSegment k)) z ∧
       insertLastOrder lt a z (upper a (lastOneRowSegment k))) := by
  have hpeq := projOneRowCell_last_eq a
  have hne := lastEndpoints_ne a
  rintro ⟨hlz, hzu⟩
  rcases hlz with hlz | ⟨_, rfl⟩ <;> rcases hzu with hzu | ⟨hzl, _⟩
  · have hlu := htrans hlz hzu
    rw [hpeq] at hlu
    exact hirr _ hlu
  · rw [hzl] at hlz
    exact hirr _ hlz
  · exact hirr _ hzu
  · exact hne hzl.symm

/-- Inserting the last cell immediately above or below its neighbor preserves `ValidStack`. -/
theorem validStack_insertLastOrder {k : Nat} {a : Assignment 1 (k + 2)}
    {lt : Cell 1 (k + 1) → Cell 1 (k + 1) → Prop}
    (h : ValidStack (restrictOneRow a) lt) :
    ValidStack a (insertLastOrder lt a) := by
  rcases h with ⟨hirr, htrans, htot, hseg, hnonalt⟩
  have hpeq := projOneRowCell_last_eq a
  have hne_last := lastEndpoints_ne a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rintro (hx | ⟨hxl, hxu⟩)
    · exact hirr _ hx
    · exact hne_last (hxl.symm.trans hxu)
  · intro x y z hxy hyz
    rcases hxy with hxy | ⟨rfl, rfl⟩ <;> rcases hyz with hyz | ⟨hyl, rfl⟩
    · exact Or.inl (htrans hxy hyz)
    · rw [hyl] at hxy
      exact Or.inl (by rwa [← hpeq])
    · exact Or.inl (by rwa [hpeq])
    · exact False.elim (hne_last hyl.symm)
  · intro x y hne
    by_cases hproj : projOneRowCell x = projOneRowCell y
    · rcases eq_lastEndpoints_of_projOneRowCell_eq a hproj hne with hxy | ⟨hx, hy⟩
      · exact Or.inl (Or.inr hxy)
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
    · rcases htot (projOneRowCell x) (projOneRowCell y) hproj with hxy | hyx
      · exact Or.inl (Or.inl hxy)
      · exact Or.inr (Or.inl hyx)
  · intro s
    rcases segment_eq_last_or_embed s with rfl | ⟨s₀, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rw [lower_embedOneRowSegment, upper_embedOneRowSegment, insertLastOrder_embedOneRowCell]
      exact hseg s₀
  · intro s t hside
    rcases segment_eq_last_or_embed s with rfl | ⟨s₀, rfl⟩
    · rintro (⟨h1, h2, _⟩ | ⟨_, h2, h3⟩)
      · exact not_between_lastOneRowSegment hirr htrans a _ ⟨h1, h2⟩
      · exact not_between_lastOneRowSegment hirr htrans a _ ⟨h2, h3⟩
    · rcases segment_eq_last_or_embed t with rfl | ⟨t₀, rfl⟩
      · rintro (⟨_, h2, h3⟩ | ⟨h1, h2, _⟩)
        · exact not_between_lastOneRowSegment hirr htrans a _ ⟨h2, h3⟩
        · exact not_between_lastOneRowSegment hirr htrans a _ ⟨h1, h2⟩
      · have hside₀ : s₀.side = t₀.side := by
          simpa [embedOneRowSegment_side] using hside
        rw [lower_embedOneRowSegment, upper_embedOneRowSegment,
          lower_embedOneRowSegment, upper_embedOneRowSegment]
        simpa [Alternates, insertLastOrder_embedOneRowCell] using hnonalt s₀ t₀ hside₀

/-- Every `1 × n` rectangular crease assignment is flat-foldable. -/
theorem flatFoldable_oneRow : ∀ {n : Nat} (a : Assignment 1 n), FlatFoldable a
  | 0, _ =>
      ⟨fun _ _ => False,
        fun _ => id,
        fun _ _ _ h => False.elim h,
        fun x => Fin.elim0 x.2,
        fun s => match s with | .horizontal i _ => Fin.elim0 i | .vertical _ j => Fin.elim0 j,
        fun s => match s with | .horizontal i _ => Fin.elim0 i | .vertical _ j => Fin.elim0 j⟩
  | 1, _ =>
      ⟨fun _ _ => False,
        fun _ => id,
        fun _ _ _ h => False.elim h,
        fun x y hne => False.elim (hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))),
        fun s => match s with | .horizontal i _ => Fin.elim0 i | .vertical _ j => Fin.elim0 j,
        fun s => match s with | .horizontal i _ => Fin.elim0 i | .vertical _ j => Fin.elim0 j⟩
  | _ + 2, a =>
      let ⟨lt, h⟩ := flatFoldable_oneRow (restrictOneRow a)
      ⟨insertLastOrder lt a, validStack_insertLastOrder h⟩

end MapFolding.Common
