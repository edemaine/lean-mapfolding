import MapFolding.Common.Grid

/-! Row-extension lemma for rectangular map folding (`Complexity/RowExtension.tex`).
Duplicating the last row of an `(r + 1) × n` crease assignment with inverted
vertical labels on the copied row and valley (`false`) creases along the new
horizontal seam preserves flat-foldability. -/

namespace MapFolding.Common

/-- Extend an `(r + 1) × n` crease assignment to `(r + 2) × n` by duplicating
the last row with inverted vertical labels and valley (`false`) creases along
the new horizontal seam. -/
def extend {r n : Nat} (a : Assignment (r + 1) n) : Assignment (r + 2) n
  | .horizontal i j =>
      if h : i.val < r then a (.horizontal ⟨i.val, h⟩ j) else false
  | .vertical i j =>
      if h : i.val < r + 1 then a (.vertical ⟨i.val, h⟩ j)
      else !(a (.vertical ⟨r, by omega⟩ j))

/-- Embed a cell of the `(r + 1) × n` grid into the `(r + 2) × n` grid. -/
def embedCell {r n : Nat} (x : Cell (r + 1) n) : Cell (r + 2) n :=
  (⟨x.1.val, by omega⟩, x.2)

/-- Embed a segment of the `(r + 1) × n` grid into the `(r + 2) × n` grid. -/
def embedSegment {r n : Nat} : Segment (r + 1) n → Segment (r + 2) n
  | .horizontal i j => .horizontal ⟨i.val, by omega⟩ j
  | .vertical i j => .vertical ⟨i.val, by omega⟩ j

/-- Restrict a strict order on `(r + 2) × n` cells to the original `(r + 1) × n` cells. -/
def restrictOrder {r n : Nat} (lt : Cell (r + 2) n → Cell (r + 2) n → Prop) :
    Cell (r + 1) n → Cell (r + 1) n → Prop :=
  fun x y => lt (embedCell x) (embedCell y)

/-- Project a cell of the `(r + 2) × n` grid to `(r + 1) × n` by collapsing the
copied row `r + 1` onto row `r`. -/
def projCell {r n : Nat} (x : Cell (r + 2) n) : Cell (r + 1) n :=
  (⟨min x.1.val r, by omega⟩, x.2)

/-- Project a non-seam segment of `(r + 2) × n` to `(r + 1) × n`; returns `none`
on the new horizontal seam between rows `r` and `r + 1`. -/
def projSegment {r n : Nat} : Segment (r + 2) n → Option (Segment (r + 1) n)
  | .horizontal i j =>
      if h : i.val < r then some (.horizontal ⟨i.val, h⟩ j) else none
  | .vertical i j =>
      some (.vertical ⟨min i.val r, by omega⟩ j)

/-- Extend a strict order on `(r + 1) × n` cells to `(r + 2) × n` by replacing
each last-row cell with the consecutive pair of the cell and its copy, placing
the odd-parity cell below the even-parity cell (matching valley creases in
`Grid.lean`). -/
def extendOrder {r n : Nat} (lt : Cell (r + 1) n → Cell (r + 1) n → Prop) :
    Cell (r + 2) n → Cell (r + 2) n → Prop :=
  fun x y =>
    lt (projCell x) (projCell y) ∨
    (projCell x = projCell y ∧
      (x.1.val + x.2.val) % 2 = 1 ∧ (y.1.val + y.2.val) % 2 = 0)

private theorem embedCell_injective {r n : Nat} {x y : Cell (r + 1) n}
    (h : embedCell x = embedCell y) : x = y := by
  cases x with | mk xi xj =>
  cases y with | mk yi yj =>
  simp [embedCell, Fin.ext_iff] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private theorem extend_embedSegment {r n : Nat} (a : Assignment (r + 1) n)
    (s : Segment (r + 1) n) : extend a (embedSegment s) = a s := by
  cases s with
  | horizontal i j =>
      have hi : i.val < r := by omega
      simp [embedSegment, extend, hi]
  | vertical i j =>
      have hi : i.val < r + 1 := i.isLt
      simp [embedSegment, extend, hi]

private theorem embedSegment_first {r n : Nat} (s : Segment (r + 1) n) :
    (embedSegment s).first = embedCell s.first := by
  cases s <;> rfl

private theorem embedSegment_second {r n : Nat} (s : Segment (r + 1) n) :
    (embedSegment s).second = embedCell s.second := by
  cases s <;> rfl

private theorem embedSegment_side {r n : Nat} (s : Segment (r + 1) n) :
    (embedSegment s).side = s.side := by
  cases s <;> rfl

private theorem firstBelow_extend_embedSegment {r n : Nat} (a : Assignment (r + 1) n)
    (s : Segment (r + 1) n) : firstBelow (extend a) (embedSegment s) = firstBelow a s := by
  simp [firstBelow, extend_embedSegment, embedSegment_first, embedCell]

private theorem lower_extend_embedSegment {r n : Nat} (a : Assignment (r + 1) n)
    (s : Segment (r + 1) n) :
    lower (extend a) (embedSegment s) = embedCell (lower a s) := by
  unfold lower
  rw [firstBelow_extend_embedSegment]
  cases firstBelow a s <;> simp [embedSegment_first, embedSegment_second]

private theorem upper_extend_embedSegment {r n : Nat} (a : Assignment (r + 1) n)
    (s : Segment (r + 1) n) :
    upper (extend a) (embedSegment s) = embedCell (upper a s) := by
  unfold upper
  rw [firstBelow_extend_embedSegment]
  cases firstBelow a s <;> simp [embedSegment_first, embedSegment_second]

/-- Restricting a valid stack of `extend a` to the original cells yields a valid
stack of `a`. -/
theorem validStack_restrictOrder {r n : Nat} {a : Assignment (r + 1) n}
    {lt : Cell (r + 2) n → Cell (r + 2) n → Prop}
    (h : ValidStack (extend a) lt) : ValidStack a (restrictOrder lt) := by
  rcases h with ⟨hirr, htrans, htot, hseg, hnonalt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hirr (embedCell x)
  · intro x y z hxy hyz
    exact htrans hxy hyz
  · intro x y hne
    exact htot (embedCell x) (embedCell y) (fun heq => hne (embedCell_injective heq))
  · intro s
    simpa [restrictOrder, lower_extend_embedSegment, upper_extend_embedSegment] using
      hseg (embedSegment s)
  · intro s t hside
    have hside' : (embedSegment s).side = (embedSegment t).side := by
      simpa [embedSegment_side] using hside
    simpa [restrictOrder, Alternates, lower_extend_embedSegment, upper_extend_embedSegment] using
      hnonalt (embedSegment s) (embedSegment t) hside'

private theorem parity_ne_of_projCell_eq {r n : Nat} {x y : Cell (r + 2) n}
    (hproj : projCell x = projCell y) (hne : x ≠ y) :
    (x.1.val + x.2.val) % 2 ≠ (y.1.val + y.2.val) % 2 := by
  cases x with | mk xi xj =>
  cases y with | mk yi yj =>
  simp [projCell, Fin.ext_iff] at hproj
  rcases hproj with ⟨hmin, hcol⟩
  have hcol' : xj = yj := Fin.ext hcol
  subst hcol'
  have hrow : xi.val ≠ yi.val := fun heq => hne (Prod.ext (Fin.ext heq) rfl)
  dsimp only
  omega

private theorem not_between_of_projCell_eq {r n : Nat}
    {lt : Cell (r + 1) n → Cell (r + 1) n → Prop}
    (hirr : ∀ c, ¬ lt c c)
    (htrans : ∀ ⦃c₁ c₂ c₃⦄, lt c₁ c₂ → lt c₂ c₃ → lt c₁ c₃)
    {x y : Cell (r + 2) n} (hproj : projCell x = projCell y) (z : Cell (r + 2) n) :
    ¬ (extendOrder lt x z ∧ extendOrder lt z y) := by
  rintro ⟨hxz, hzy⟩
  rcases hxz with hxz | ⟨hpxz, _, hz0⟩ <;> rcases hzy with hzy | ⟨hpzy, hz1, _⟩
  · have hxy := htrans hxz hzy
    rw [hproj] at hxy
    exact hirr (projCell y) hxy
  · rw [hpzy, ← hproj] at hxz
    exact hirr (projCell x) hxz
  · rw [← hpxz, hproj] at hzy
    exact hirr (projCell y) hzy
  · omega

private theorem not_alternates_left_of_projCell_eq {r n : Nat}
    {lt : Cell (r + 1) n → Cell (r + 1) n → Prop}
    (hirr : ∀ c, ¬ lt c c)
    (htrans : ∀ ⦃c₁ c₂ c₃⦄, lt c₁ c₂ → lt c₂ c₃ → lt c₁ c₃)
    {a b c d : Cell (r + 2) n} (hproj : projCell a = projCell b) :
    ¬ Alternates (extendOrder lt) a b c d := by
  rintro (⟨hac, hcb, _⟩ | ⟨_, had, hdb⟩)
  · exact not_between_of_projCell_eq hirr htrans hproj c ⟨hac, hcb⟩
  · exact not_between_of_projCell_eq hirr htrans hproj d ⟨had, hdb⟩

private theorem not_alternates_right_of_projCell_eq {r n : Nat}
    {lt : Cell (r + 1) n → Cell (r + 1) n → Prop}
    (hirr : ∀ c, ¬ lt c c)
    (htrans : ∀ ⦃c₁ c₂ c₃⦄, lt c₁ c₂ → lt c₂ c₃ → lt c₁ c₃)
    {a b c d : Cell (r + 2) n} (hproj : projCell c = projCell d) :
    ¬ Alternates (extendOrder lt) a b c d := by
  rintro (⟨_, hcb, hbd⟩ | ⟨hca, had, _⟩)
  · exact not_between_of_projCell_eq hirr htrans hproj b ⟨hcb, hbd⟩
  · exact not_between_of_projCell_eq hirr htrans hproj a ⟨hca, had⟩

private theorem endpoint_parity_ne {m n : Nat} (a : Assignment m n) (s : Segment m n) :
    ((lower a s).1.val + (lower a s).2.val) % 2 ≠
    ((upper a s).1.val + (upper a s).2.val) % 2 := by
  unfold lower upper
  cases firstBelow a s <;> cases s <;> simp [Segment.first, Segment.second] <;> omega

private theorem same_side_endpoints_ne {m n : Nat} {s t : Segment m n}
    (hside : s.side = t.side) (hne : s ≠ t) :
    s.first ≠ t.first ∧ s.first ≠ t.second ∧
    s.second ≠ t.first ∧ s.second ≠ t.second := by
  cases s with
  | horizontal si sj =>
      cases t with
      | horizontal ti tj =>
          have hmod : si.val % 2 = ti.val % 2 := by
            simp only [Segment.side] at hside
            split at hside <;> split at hside <;> simp_all <;> omega
          have hne' : si.val ≠ ti.val ∨ sj ≠ tj := by
            by_cases h1 : si.val = ti.val
            · exact Or.inr fun h2 => hne (by rw [Fin.ext h1, h2])
            · exact Or.inl h1
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
            simp [Segment.first, Segment.second, Prod.ext_iff, Fin.ext_iff] at h <;>
            rcases hne' with h1 | h2 <;> omega
      | vertical ti tj =>
          simp only [Segment.side] at hside
          split at hside <;> split at hside <;> simp at hside
  | vertical si sj =>
      cases t with
      | horizontal ti tj =>
          simp only [Segment.side] at hside
          split at hside <;> split at hside <;> simp at hside
      | vertical ti tj =>
          have hmod : sj.val % 2 = tj.val % 2 := by
            simp only [Segment.side] at hside
            split at hside <;> split at hside <;> simp_all <;> omega
          have hne' : si ≠ ti ∨ sj.val ≠ tj.val := by
            by_cases h1 : si = ti
            · exact Or.inr fun h2 => hne (by rw [h1, Fin.ext h2])
            · exact Or.inl h1
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
            simp [Segment.first, Segment.second, Prod.ext_iff, Fin.ext_iff] at h <;>
            rcases hne' with h1 | h2 <;> omega

private theorem same_side_disjoint {m n : Nat} (a : Assignment m n)
    {s t : Segment m n} (hside : s.side = t.side) (hne : s ≠ t) :
    lower a s ≠ lower a t ∧ lower a s ≠ upper a t ∧
    upper a s ≠ lower a t ∧ upper a s ≠ upper a t := by
  have ⟨h1, h2, h3, h4⟩ := same_side_endpoints_ne hside hne
  unfold lower upper
  cases firstBelow a s <;> cases firstBelow a t <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩

private theorem projSegment_none_spec {r n : Nat} (a : Assignment (r + 1) n)
    {s : Segment (r + 2) n} (hs : projSegment s = none) :
    projCell (lower (extend a) s) = projCell (upper (extend a) s) ∧
    ((lower (extend a) s).1.val + (lower (extend a) s).2.val) % 2 = 1 ∧
    ((upper (extend a) s).1.val + (upper (extend a) s).2.val) % 2 = 0 := by
  cases s with
  | vertical i j =>
      simp [projSegment] at hs
  | horizontal i j =>
      have hi : ¬ i.val < r := by
        intro h
        simp [projSegment, h] at hs
      have hir : i.val = r := by omega
      have ha : extend a (.horizontal i j) = false := by
        simp [extend, hi]
      have hproj : projCell (Segment.horizontal i j).first =
          projCell (Segment.horizontal i j).second := by
        simp [projCell, Segment.first, Segment.second, Fin.ext_iff]
        omega
      by_cases hp : (i.val + j.val) % 2 = 0
      · have hfb : firstBelow (extend a) (.horizontal i j) = false := by
          simp [firstBelow, ha, Segment.first, hp]
        refine ⟨?_, ?_, ?_⟩
        · simp [lower, upper, hfb, hproj]
        · simp [lower, hfb, Segment.second]; omega
        · simp [upper, hfb, Segment.first]; omega
      · have hfb : firstBelow (extend a) (.horizontal i j) = true := by
          simp [firstBelow, ha, Segment.first, hp]
        refine ⟨?_, ?_, ?_⟩
        · simp [lower, upper, hfb, hproj]
        · simp [lower, hfb, Segment.first]; omega
        · simp [upper, hfb, Segment.second]; omega

private theorem projSegment_some_spec {r n : Nat} (a : Assignment (r + 1) n)
    {s : Segment (r + 2) n} {s₀ : Segment (r + 1) n} (hs : projSegment s = some s₀) :
    s₀.side = s.side ∧
    projCell (lower (extend a) s) = lower a s₀ ∧
    projCell (upper (extend a) s) = upper a s₀ := by
  cases s with
  | horizontal i j =>
      by_cases hi : i.val < r
      · simp [projSegment, hi] at hs
        subst hs
        have hfb : firstBelow (extend a) (.horizontal i j) =
            firstBelow a (.horizontal ⟨i.val, hi⟩ j) := by
          simp only [firstBelow, extend, hi, ↓reduceDIte, Segment.first]
          rfl
        have hf : projCell (Segment.horizontal i j).first =
            (Segment.horizontal ⟨i.val, hi⟩ j).first := by
          simp [projCell, Segment.first, Fin.ext_iff]
          omega
        have hsec : projCell (Segment.horizontal i j).second =
            (Segment.horizontal ⟨i.val, hi⟩ j).second := by
          simp [projCell, Segment.second, Fin.ext_iff]
          omega
        refine ⟨rfl, ?_, ?_⟩
        · unfold lower; rw [hfb]; cases firstBelow a (.horizontal ⟨i.val, hi⟩ j) <;> simp [hf, hsec]
        · unfold upper; rw [hfb]; cases firstBelow a (.horizontal ⟨i.val, hi⟩ j) <;> simp [hf, hsec]
      · simp [projSegment, hi] at hs
  | vertical i j =>
      simp [projSegment] at hs
      subst hs
      have hfb : firstBelow (extend a) (.vertical i j) =
          firstBelow a (.vertical ⟨min i.val r, by omega⟩ j) := by
        by_cases hi : i.val < r + 1
        · have hmin : min i.val r = i.val := by omega
          have hval : extend a (.vertical i j) =
              a (.vertical ⟨min i.val r, by omega⟩ j) := by
            simp [extend, hi, hmin]
          simp only [firstBelow, hval, Segment.first, hmin]
          rfl
        · have hir : i.val = r + 1 := by omega
          have hmin : min i.val r = r := by omega
          have hval : extend a (.vertical i j) =
              !(a (.vertical ⟨min i.val r, by omega⟩ j)) := by
            simp [extend, hi, hmin]
          by_cases hp : (r + j.val) % 2 = 0
          · have hp1 : (r + 1 + j.val) % 2 ≠ 0 := by omega
            simp [firstBelow, hval, Segment.first, hir, hp, hp1]
          · have hp1 : (r + 1 + j.val) % 2 = 0 := by omega
            simp [firstBelow, hval, Segment.first, hir, hp, hp1]
      have hf : projCell (Segment.vertical i j).first =
          (Segment.vertical ⟨min i.val r, by omega⟩ j).first := by
        rfl
      have hsec : projCell (Segment.vertical i j).second =
          (Segment.vertical ⟨min i.val r, by omega⟩ j).second := by
        rfl
      refine ⟨rfl, ?_, ?_⟩
      · unfold lower; rw [hfb]
        cases firstBelow a (.vertical ⟨min i.val r, by omega⟩ j) <;> simp [hf, hsec]
      · unfold upper; rw [hfb]
        cases firstBelow a (.vertical ⟨min i.val r, by omega⟩ j) <;> simp [hf, hsec]

/-- Extending a valid stack of `a` by replacing each last-row cell with its
consecutive odd-below-even pair yields a valid stack of `extend a`. -/
theorem validStack_extendOrder {r n : Nat} {a : Assignment (r + 1) n}
    {lt : Cell (r + 1) n → Cell (r + 1) n → Prop}
    (h : ValidStack a lt) : ValidStack (extend a) (extendOrder lt) := by
  rcases h with ⟨hirr, htrans, htot, hseg, hnonalt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rintro (hx | ⟨_, h1, h0⟩)
    · exact hirr (projCell x) hx
    · omega
  · intro x y z hxy hyz
    rcases hxy with hxy | ⟨hpxy, hx1, hy0⟩ <;> rcases hyz with hyz | ⟨hpyz, hy1, hz0⟩
    · exact Or.inl (htrans hxy hyz)
    · exact Or.inl (hpyz ▸ hxy)
    · exact Or.inl (hpxy ▸ hyz)
    · omega
  · intro x y hne
    by_cases hproj : projCell x = projCell y
    · have hpar := parity_ne_of_projCell_eq hproj hne
      by_cases hx : (x.1.val + x.2.val) % 2 = 1
      · exact Or.inl (Or.inr ⟨hproj, hx, by omega⟩)
      · exact Or.inr (Or.inr ⟨hproj.symm, by omega, by omega⟩)
    · rcases htot (projCell x) (projCell y) hproj with hxy | hyx
      · exact Or.inl (Or.inl hxy)
      · exact Or.inr (Or.inl hyx)
  · intro s
    cases hs : projSegment s with
    | none =>
        rcases projSegment_none_spec a hs with ⟨hproj, hlow, hup⟩
        exact Or.inr ⟨hproj, hlow, hup⟩
    | some s₀ =>
        rcases projSegment_some_spec a hs with ⟨_, hlow, hup⟩
        exact Or.inl (by rw [hlow, hup]; exact hseg s₀)
  · intro s t hside
    cases hs : projSegment s with
    | none =>
        rcases projSegment_none_spec a hs with ⟨hproj, _, _⟩
        exact not_alternates_left_of_projCell_eq hirr htrans hproj
    | some s₀ =>
        cases ht : projSegment t with
        | none =>
            rcases projSegment_none_spec a ht with ⟨hproj, _, _⟩
            exact not_alternates_right_of_projCell_eq hirr htrans hproj
        | some t₀ =>
            rcases projSegment_some_spec a hs with ⟨hside_s, hsl, hsu⟩
            rcases projSegment_some_spec a ht with ⟨hside_t, htl, htu⟩
            have hside₀ : s₀.side = t₀.side := by rw [hside_s, hside, hside_t]
            by_cases hst : s₀ = t₀
            · subst hst
              have heq_l : projCell (lower (extend a) s) = projCell (lower (extend a) t) := by
                rw [hsl, htl]
              have heq_u : projCell (upper (extend a) s) = projCell (upper (extend a) t) := by
                rw [hsu, htu]
              rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩)
              · rcases h1 with h1 | ⟨_, hl1, _⟩
                · exact hirr _ (heq_l ▸ h1)
                · rcases h2 with h2 | ⟨_, hu1, _⟩
                  · exact hirr _ (heq_u ▸ h2)
                  · exact endpoint_parity_ne (extend a) s (by omega)
              · rcases h1 with h1 | ⟨_, hl1, _⟩
                · exact hirr _ (heq_l.symm ▸ h1)
                · rcases h2 with h2 | ⟨_, hu1, _⟩
                  · exact hirr _ (heq_u.symm ▸ h2)
                  · exact endpoint_parity_ne (extend a) t (by omega)
            · have ⟨hll, hlu, hul, huu⟩ := same_side_disjoint a hside₀ hst
              have lift : ∀ {x y : Cell (r + 2) n},
                  projCell x ≠ projCell y → extendOrder lt x y → lt (projCell x) (projCell y) := by
                intro x y hne hxy
                rcases hxy with hxy | ⟨heq, _, _⟩
                · exact hxy
                · exact False.elim (hne heq)
              intro halt
              apply hnonalt s₀ t₀ hside₀
              rcases halt with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · refine Or.inl ⟨?_, ?_, ?_⟩
                · rw [← hsl, ← htl]; exact lift (by rw [hsl, htl]; exact hll) h1
                · rw [← htl, ← hsu]; exact lift (by rw [htl, hsu]; exact hul.symm) h2
                · rw [← hsu, ← htu]; exact lift (by rw [hsu, htu]; exact huu) h3
              · refine Or.inr ⟨?_, ?_, ?_⟩
                · rw [← htl, ← hsl]; exact lift (by rw [htl, hsl]; exact hll.symm) h1
                · rw [← hsl, ← htu]; exact lift (by rw [hsl, htu]; exact hlu) h2
                · rw [← htu, ← hsu]; exact lift (by rw [htu, hsu]; exact huu.symm) h3

/-- Row extension preserves flat-foldability. -/
theorem flatFoldable_extend_iff {r n : Nat} (a : Assignment (r + 1) n) :
    FlatFoldable (extend a) ↔ FlatFoldable a :=
  ⟨fun ⟨lt, h⟩ => ⟨restrictOrder lt, validStack_restrictOrder h⟩,
   fun ⟨lt, h⟩ => ⟨extendOrder lt, validStack_extendOrder h⟩⟩

end MapFolding.Common
