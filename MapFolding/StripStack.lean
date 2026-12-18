import MapFolding.Junction

/-! A strip can be stacked by peeling off its first square and placing it
at the bottom or top of the remaining stack. -/

namespace MapFolding

/-- Column order with prescribed comparisons between neighbors. Each
column lies entirely below or above the suffix to its right. -/
def stripRank : {m : Nat} → (Fin m → Bool) → Fin (m + 1) → Fin (m + 1)
  | 0, _, i => i
  | m + 1, below, i =>
    let inner := stripRank (fun j => below j.succ)
    if below 0 then Fin.cases 0 (fun j => (inner j).succ) i
    else Fin.cases (Fin.last (m + 1)) (fun j => (inner j).castSucc) i

theorem stripRank_lt_of_lt {m : Nat} (below : Fin m → Bool) {i j : Fin (m + 1)}
    (order : i < j) (hi : i.val < m) :
    stripRank below i < stripRank below j ↔ below ⟨i.val, hi⟩ = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (Fin.lt_irrefl _ order).elim
      | succ j =>
        change _ ↔ below 0 = true
        cases h : below 0 <;>
          simp [stripRank, h, Fin.lt_def]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ order).elim
      | succ j =>
        have lower : i < j := Fin.succ_lt_succ_iff.mp order
        have bound : i.val < m := by simpa using hi
        have step := ih (fun j => below j.succ) lower bound
        cases h : below 0 <;> simp [stripRank, h, step]

theorem stripRank_injective {m : Nat} (below : Fin m → Bool) :
    Function.Injective (stripRank below) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    intro i j eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have bound := (stripRank (fun j => below j.succ) j).isLt
        cases h : below 0 <;> simp [stripRank, h] at eq
        all_goals
          have values := congrArg Fin.val eq
          simp at values <;> omega
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have bound := (stripRank (fun j => below j.succ) i).isLt
        cases h : below 0 <;> simp [stripRank, h] at eq
        all_goals
          have values := congrArg Fin.val eq
          simp at values <;> omega
      | succ j =>
        have values := congrArg Fin.val eq
        apply congrArg Fin.succ
        apply ih (fun j => below j.succ)
        apply Fin.ext
        cases h : below 0 <;> simp [stripRank, h] at values <;> omega

private theorem alternates_swap (a b c d : Nat) : Alternates a b c d ↔ Alternates c d a b := by
  exact or_comm

private theorem alternates_excludes_same_side {a b c d : Nat}
    (ha : a < c ↔ a < d) (hb : b < c ↔ b < d) : ¬ Alternates a b c d := by
  unfold Alternates
  omega

private theorem stripRank_same_side {m : Nat} (below : Fin m → Bool) {i j k : Fin (m + 1)}
    (ij : i < j) (ik : i < k) :
    stripRank below i < stripRank below j ↔ stripRank below i < stripRank below k := by
  have hi : i.val < m := by have := j.isLt; omega
  rw [stripRank_lt_of_lt below ij hi, stripRank_lt_of_lt below ik hi]

private theorem cuts_separated {m : Nat} {i j : Fin (m - 1)} {u v : Fin 2}
    (side : (Crease.vertical u i).side = (Crease.vertical v j).side) (order : i < j) :
    i.val + 1 < j.val := by
  have parity : i.val % 2 = 0 ↔ j.val % 2 = 0 := by
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp_all [Crease.side]
  omega

private theorem row_cases (row : Fin 2) : row = 0 ∨ row = 1 := by
  have bound := row.isLt
  have : row.val = 0 ∨ row.val = 1 := by omega
  exact this.imp Fin.ext Fin.ext

private def columnRank {m : Nat} (below : Fin m → Bool) (rowZeroLow : Fin (m + 1) → Bool)
    (c : Cell (m + 1)) : Fin (2 * (m + 1)) :=
  ⟨2 * (stripRank below c.2).val + if (c.1 == 0) == rowZeroLow c.2 then 0 else 1,
    by have := (stripRank below c.2).isLt; split <;> omega⟩

private theorem columnRank_lt_diff {m : Nat} (below : Fin m → Bool)
    (low : Fin (m + 1) → Bool) (u v : Fin 2) {i j : Fin (m + 1)} (different : i ≠ j) :
    (columnRank below low (u, i)).val < (columnRank below low (v, j)).val ↔
      stripRank below i < stripRank below j := by
  have ne : (stripRank below i).val ≠ (stripRank below j).val :=
    fun h => different (stripRank_injective below (Fin.ext h))
  simp only [columnRank, Fin.lt_def]
  split <;> split <;> omega

private theorem columnRank_lt_same {m : Nat} (below : Fin m → Bool)
    (low : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    columnRank below low (0, i) < columnRank below low (1, i) ↔ low i = true := by
  cases e : low i <;> simp [columnRank, Fin.lt_def, e]

private theorem columnRank_injective {m : Nat} (below : Fin m → Bool)
    (low : Fin (m + 1) → Bool) : Function.Injective (columnRank below low) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  by_cases same : i = j
  · subst j
    have offsets := congrArg Fin.val h
    change _ + (if (u == 0) == low i then 0 else 1) =
      _ + (if (v == 0) == low i then 0 else 1) at offsets
    have rows : u = v := by
      rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl <;>
        cases e : low i <;> simp [e] at offsets ⊢
    subst v
    rfl
  · have ne : (stripRank below i).val ≠ (stripRank below j).val :=
      fun eq => same (stripRank_injective below (Fin.ext eq))
    have values := congrArg Fin.val h
    simp only [columnRank] at values
    split at values <;> split at values <;> omega

private theorem columnRank_no_cross {m : Nat} (below : Fin m → Bool)
    (low : Fin (m + 1) → Bool)
    (toggle : ∀ i j : Fin (m + 1), j.val = i.val + 1 → low j = !low i)
    (e f : Crease (m + 1)) (side : e.side = f.side) :
    ¬ Crosses (columnRank below low) e f := by
  let rank := columnRank below low
  have seamEnds (i : Fin (m + 1)) :
      min (rank (0, i)).val (rank (1, i)).val = 2 * (stripRank below i).val ∧
      max (rank (0, i)).val (rank (1, i)).val = 2 * (stripRank below i).val + 1 := by
    cases h : low i <;> simp [rank, columnRank, h]
  cases e with
  | seam i =>
    cases f with
    | vertical u j => by_cases h : j.val % 2 = 0 <;> simp [Crease.side, h] at side
    | seam j =>
      change ¬ Alternates (rank (0, i)).val (rank (1, i)).val (rank (0, j)).val (rank (1, j)).val
      unfold Alternates
      rw [(seamEnds i).1, (seamEnds i).2, (seamEnds j).1, (seamEnds j).2]
      omega
  | vertical u j =>
    cases f with
    | seam i => by_cases h : j.val % 2 = 0 <;> simp [Crease.side, h] at side
    | vertical v k =>
      let a : Fin (m + 1) := (Crease.vertical u j).first.2
      let b : Fin (m + 1) := (Crease.vertical u j).second.2
      let c : Fin (m + 1) := (Crease.vertical v k).first.2
      let d : Fin (m + 1) := (Crease.vertical v k).second.2
      change ¬ Alternates (rank (u, a)).val (rank (u, b)).val (rank (v, c)).val (rank (v, d)).val
      have ha : a.val = j.val := rfl
      have hb : b.val = j.val + 1 := rfl
      have hc : c.val = k.val := rfl
      have hd : d.val = k.val + 1 := rfl
      have order : j < k ∨ j = k ∨ k < j :=
        (Nat.lt_trichotomy j.val k.val).imp id (Or.imp Fin.ext id)
      rcases order with earlier | same | later
      · have separated := cuts_separated side earlier
        have compare (i : Fin (m + 1)) (lt : i.val < c.val) :
            (rank (u, i)).val < (rank (v, c)).val ↔
              (rank (u, i)).val < (rank (v, d)).val := by
          have ic : i < c := lt
          have id : i < d := by omega
          rw [columnRank_lt_diff below low _ _ (Fin.ne_of_lt ic),
            columnRank_lt_diff below low _ _ (Fin.ne_of_lt id)]
          exact stripRank_same_side below ic id
        exact alternates_excludes_same_side (compare a (by omega)) (compare b (by omega))
      · have ac : a = c := by rw [Fin.ext_iff, ha, hc, same]
        have bd : b = d := by rw [Fin.ext_iff, hb, hd, same]
        rw [← ac, ← bd]
        have parity := toggle a b (by omega)
        rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl <;>
          cases h : low a <;>
          simp [rank, columnRank, parity, h, Alternates, Nat.min_def, Nat.max_def] <;>
          repeat' first | split | omega
      · rw [alternates_swap]
        have separated := cuts_separated side.symm later
        have compare (i : Fin (m + 1)) (lt : i.val < a.val) :
            (rank (v, i)).val < (rank (u, a)).val ↔
              (rank (v, i)).val < (rank (u, b)).val := by
          have ia : i < a := lt
          have ib : i < b := by omega
          rw [columnRank_lt_diff below low _ _ (Fin.ne_of_lt ia),
            columnRank_lt_diff below low _ _ (Fin.ne_of_lt ib)]
          exact stripRank_same_side below ia ib
        exact alternates_excludes_same_side (compare c (by omega)) (compare d (by omega))

/-- A map with a constant seam folds by stacking its columns as adjacent
pairs, provided the two halves of every cut agree on the column order. -/
theorem flatFoldable_of_constant_seam {m : Nat} (mv : Assignment (m + 1))
    (seam : ∀ i, mv.seam i = mv.seam 0)
    (agree : ∀ j, mv.firstBelow (.vertical 0 j) = mv.firstBelow (.vertical 1 j)) :
    FlatFoldable mv := by
  let below : Fin m → Bool := fun j =>
    mv.firstBelow (.vertical 0 (Fin.cast (Nat.add_sub_cancel m 1).symm j))
  let low : Fin (m + 1) → Bool := fun i => mv.firstBelow (.seam i)
  refine ⟨columnRank below low, columnRank_injective below low, ?_, ?_⟩
  · intro e
    cases e with
    | seam i => exact columnRank_lt_same below low i
    | vertical u j =>
      let a := (Crease.vertical u j).first.2
      let b := (Crease.vertical u j).second.2
      have lt : a < b := by exact Nat.lt_succ_self _
      have bound : a.val < m := by simp [a, Crease.first]
      change (columnRank below low (u, a)).val < (columnRank below low (u, b)).val ↔ _
      rw [columnRank_lt_diff below low _ _ (Fin.ne_of_lt lt), stripRank_lt_of_lt below lt bound]
      change mv.firstBelow (.vertical 0 j) = true ↔ mv.firstBelow (.vertical u j) = true
      rcases row_cases u with rfl | rfl
      · rfl
      · rw [agree]
  · apply columnRank_no_cross below low
    intro i j adjacent
    change (mv.seam j == decide ((0 + j.val) % 2 = 0)) =
      !(mv.seam i == decide ((0 + i.val) % 2 = 0))
    rw [seam i, seam j]
    simp only [Nat.zero_add]
    by_cases parity : i.val % 2 = 0
    · have h : j.val % 2 ≠ 0 := by omega
      cases mv.seam 0 <;> simp [parity, h]
    · have h : j.val % 2 = 0 := by omega
      cases mv.seam 0 <;> simp [parity, h]

/-- Every compass word using only north and south has a certified stack. -/
theorem flatFoldable_of_north_south {m : Nat} (first : Bool) (word : Fin m → Junction)
    (onlyNS : ∀ j, word j = .north ∨ word j = .south) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  let mv := Assignment.fromJunctions first word
  have labels (j : Fin m) : mv.incident j = (word j).labels (mv.seam j.castSucc) :=
    Assignment.fromJunctions_incident first word j
  apply flatFoldable_of_constant_seam mv
  · intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have step := congrArg IncidentLabels.east (labels j)
      change mv.seam j.succ = ((word j).labels (mv.seam j.castSucc)).east at step
      rcases onlyNS j with h | h <;> simpa [h, Junction.labels, ih] using step
  · intro cut
    let j : Fin m := Fin.cast (Nat.add_sub_cancel m 1) cut
    have north := congrArg IncidentLabels.north (labels j)
    have south := congrArg IncidentLabels.south (labels j)
    change mv.vertical 0 cut = ((word j).labels (mv.seam j.castSucc)).north at north
    change mv.vertical 1 cut = ((word j).labels (mv.seam j.castSucc)).south at south
    change (mv.vertical 0 cut == decide ((0 + cut.val) % 2 = 0)) =
      (mv.vertical 1 cut == decide ((1 + cut.val) % 2 = 0))
    rw [north, south]
    simp only [Nat.zero_add]
    rcases onlyNS j with h | h <;> rw [h] <;>
      cases mv.seam j.castSucc <;> by_cases parity : cut.val % 2 = 0
    all_goals
      have other : ((1 + cut.val) % 2 = 0) ↔ ¬ (cut.val % 2 = 0) := by omega
      simp [Junction.labels, parity, other]

/-- The lower row occupies the first half of the stack. The upper row
appears in reversed column order, so the seam creases nest. -/
private def nestedRank {m : Nat} (below : Fin m → Bool) (rowZeroLow : Bool)
    (c : Cell (m + 1)) : Fin (2 * (m + 1)) :=
  ⟨if (c.1 == 0) == rowZeroLow then (stripRank below c.2).val
    else 2 * (m + 1) - 1 - (stripRank below c.2).val,
    by have := (stripRank below c.2).isLt; split <;> omega⟩

private theorem nestedRank_lt_same_row {m : Nat} (below : Fin m → Bool)
    (low : Bool) (row : Fin 2) (i j : Fin (m + 1)) :
    nestedRank below low (row, i) < nestedRank below low (row, j) ↔
      if (row == 0) == low then stripRank below i < stripRank below j
      else stripRank below j < stripRank below i := by
  simp only [nestedRank, Fin.lt_def]
  have hi := (stripRank below i).isLt
  have hj := (stripRank below j).isLt
  split <;> omega

private theorem nestedRank_lt_other_row {m : Nat} (below : Fin m → Bool)
    (low : Bool) {u v : Fin 2} (diff : u ≠ v) (i j : Fin (m + 1)) :
    nestedRank below low (u, i) < nestedRank below low (v, j) ↔ ((u == 0) == low) = true := by
  have hi := (stripRank below i).isLt
  have hj := (stripRank below j).isLt
  rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl <;>
    cases low <;> simp [nestedRank, Fin.lt_def] at diff ⊢ <;> omega

private theorem nestedRank_injective {m : Nat} (below : Fin m → Bool) (low : Bool) :
    Function.Injective (nestedRank below low) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ eq
  have hi := (stripRank below i).isLt
  have hj := (stripRank below j).isLt
  have values := congrArg Fin.val eq
  rcases row_cases u with rfl | rfl <;> rcases row_cases v with rfl | rfl <;>
    cases low <;> simp [nestedRank] at values <;>
    first | omega | exact congrArg (fun c => (_, c)) (stripRank_injective below (Fin.ext (by omega)))

private theorem nestedRank_no_cross {m : Nat} (below : Fin m → Bool)
    (low : Bool) (e f : Crease (m + 1)) (side : e.side = f.side) :
    ¬ Crosses (nestedRank below low) e f := by
  let rank := nestedRank below low
  have seamEnds (i : Fin (m + 1)) :
      min (rank (0, i)).val (rank (1, i)).val = (stripRank below i).val ∧
      max (rank (0, i)).val (rank (1, i)).val = 2 * (m + 1) - 1 - (stripRank below i).val := by
    have := (stripRank below i).isLt
    cases low <;> simp [rank, nestedRank, Nat.min_def, Nat.max_def] <;>
      repeat' first | split | omega
  have compare (u : Fin 2) {i j k : Fin (m + 1)} (ij : i < j) (ik : i < k) :
      (rank (u, i)).val < (rank (u, j)).val ↔ (rank (u, i)).val < (rank (u, k)).val := by
    change rank (u, i) < rank (u, j) ↔ rank (u, i) < rank (u, k)
    rw [nestedRank_lt_same_row, nestedRank_lt_same_row]
    have h := stripRank_same_side below ij ik
    have ne₁ : (stripRank below i).val ≠ (stripRank below j).val :=
      fun eq => Fin.ne_of_lt ij (stripRank_injective below (Fin.ext eq))
    have ne₂ : (stripRank below i).val ≠ (stripRank below k).val :=
      fun eq => Fin.ne_of_lt ik (stripRank_injective below (Fin.ext eq))
    split
    · exact h
    · simp only [Fin.lt_def] at h ⊢
      omega
  cases e with
  | seam i =>
    cases f with
    | vertical u j => by_cases h : j.val % 2 = 0 <;> simp [Crease.side, h] at side
    | seam j =>
      change ¬ Alternates (rank (0, i)).val (rank (1, i)).val (rank (0, j)).val (rank (1, j)).val
      unfold Alternates
      rw [(seamEnds i).1, (seamEnds i).2, (seamEnds j).1, (seamEnds j).2]
      omega
  | vertical u j =>
    cases f with
    | seam i => by_cases h : j.val % 2 = 0 <;> simp [Crease.side, h] at side
    | vertical v k =>
      let a : Fin (m + 1) := (Crease.vertical u j).first.2
      let b : Fin (m + 1) := (Crease.vertical u j).second.2
      let c : Fin (m + 1) := (Crease.vertical v k).first.2
      let d : Fin (m + 1) := (Crease.vertical v k).second.2
      change ¬ Alternates (rank (u, a)).val (rank (u, b)).val (rank (v, c)).val (rank (v, d)).val
      by_cases diff : u ≠ v
      · apply alternates_excludes_same_side <;>
          exact (nestedRank_lt_other_row below low diff _ _).trans
            (nestedRank_lt_other_row below low diff _ _).symm
      have eq : u = v := by omega
      subst v
      have ha : a.val = j.val := rfl
      have hb : b.val = j.val + 1 := rfl
      have hc : c.val = k.val := rfl
      have hd : d.val = k.val + 1 := rfl
      have order : j < k ∨ j = k ∨ k < j :=
        (Nat.lt_trichotomy j.val k.val).imp id (Or.imp Fin.ext id)
      rcases order with earlier | same | later
      · have separated := cuts_separated side earlier
        exact alternates_excludes_same_side (compare u (by omega) (by omega))
          (compare u (by omega) (by omega))
      · subst k
        simp [Alternates, a, b, c, d]
      · have separated := cuts_separated side.symm later
        rw [alternates_swap]
        exact alternates_excludes_same_side (compare u (by omega) (by omega))
          (compare u (by omega) (by omega))

/-- Opposite orders along the two rows permit a stack with nested seams
when all the seam folds put the same row below the other. -/
theorem flatFoldable_of_nested_seam {m : Nat} (mv : Assignment (m + 1))
    (seam : ∀ i, mv.firstBelow (.seam i) = mv.firstBelow (.seam 0))
    (oppose : ∀ j, mv.firstBelow (.vertical 1 j) = !mv.firstBelow (.vertical 0 j)) :
    FlatFoldable mv := by
  let low := mv.firstBelow (.seam 0)
  let below : Fin m → Bool := fun j =>
    mv.firstBelow (.vertical (if low then 0 else 1) (Fin.cast (Nat.add_sub_cancel m 1).symm j))
  refine ⟨nestedRank below low, nestedRank_injective below low, ?_, nestedRank_no_cross below low⟩
  intro e
  cases e with
  | seam i =>
    rw [seam i]
    exact (nestedRank_lt_other_row below low (u := 0) (v := 1) (by decide) i i).trans (by simp [low])
  | vertical u j =>
    let a := (Crease.vertical u j).first.2
    let b := (Crease.vertical u j).second.2
    have lt : a < b := by exact Nat.lt_succ_self _
    have bound : a.val < m := by simp [a, Crease.first]
    have different : (stripRank below a).val ≠ (stripRank below b).val :=
      fun eq => Fin.ne_of_lt lt (stripRank_injective below (Fin.ext eq))
    have ascending := stripRank_lt_of_lt below lt bound
    change stripRank below a < stripRank below b ↔
      mv.firstBelow (.vertical (if low then 0 else 1) j) = true at ascending
    have descending : stripRank below b < stripRank below a ↔
        mv.firstBelow (.vertical (if low then 0 else 1) j) ≠ true := by
      change _ ↔ ¬ (mv.firstBelow (.vertical (if low then 0 else 1) j) = true)
      rw [← ascending]
      simp only [Fin.lt_def]
      omega
    change nestedRank below low (u, a) < nestedRank below low (u, b) ↔ _
    rw [nestedRank_lt_same_row]
    rcases row_cases u with rfl | rfl <;> cases h : low <;>
      simp [h, ascending, descending, oppose]

/-- Every compass word using only east and west has a certified stack. -/
theorem flatFoldable_of_east_west {m : Nat} (first : Bool) (word : Fin m → Junction)
    (onlyEW : ∀ j, word j = .east ∨ word j = .west) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  let mv := Assignment.fromJunctions first word
  have labels (j : Fin m) : mv.incident j = (word j).labels (mv.seam j.castSucc) :=
    Assignment.fromJunctions_incident first word j
  apply flatFoldable_of_nested_seam mv
  · intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ih
      have step := congrArg IncidentLabels.east (labels j)
      change mv.seam j.succ = ((word j).labels (mv.seam j.castSucc)).east at step
      change (mv.seam j.succ == decide ((0 + (j.val + 1)) % 2 = 0)) =
        (mv.seam j.castSucc == decide ((0 + j.val) % 2 = 0))
      have other : ((j.val + 1) % 2 = 0) ↔ ¬ (j.val % 2 = 0) := by omega
      rcases onlyEW j with h | h <;> rw [step, h] <;>
        cases mv.seam j.castSucc <;> by_cases parity : j.val % 2 = 0 <;>
        simp [Junction.labels, parity, other]
  · intro cut
    let j : Fin m := Fin.cast (Nat.add_sub_cancel m 1) cut
    have north := congrArg IncidentLabels.north (labels j)
    have south := congrArg IncidentLabels.south (labels j)
    change mv.vertical 0 cut = ((word j).labels (mv.seam j.castSucc)).north at north
    change mv.vertical 1 cut = ((word j).labels (mv.seam j.castSucc)).south at south
    change (mv.vertical 1 cut == decide ((1 + cut.val) % 2 = 0)) =
      !(mv.vertical 0 cut == decide ((0 + cut.val) % 2 = 0))
    have other : ((1 + cut.val) % 2 = 0) ↔ ¬ (cut.val % 2 = 0) := by omega
    rcases onlyEW j with h | h <;> rw [north, south, h] <;>
      cases mv.seam j.castSucc <;> by_cases parity : cut.val % 2 = 0 <;>
      simp [Junction.labels, parity, other]

end MapFolding
