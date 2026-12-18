import MapFolding.PeakDiagram
import MapFolding.StackAssembly
import MapFolding.WordReversal

/-! Glue two stacks with exposed terminal walls along a common column. -/

namespace MapFolding

private def ExposedColumn {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (pivot : Fin (n + 1)) : Prop :=
  ∀ b, (∀ i ≠ pivot, ∀ a, layout.wallRank (a, i) < layout.wallRank (b, pivot)) ∨
    (∀ i ≠ pivot, ∀ a, layout.wallRank (b, pivot) < layout.wallRank (a, i))

/-- The nonpivot walls occupy one interval of the order. -/
private theorem choose_band {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {pivot : Fin (n + 1)}
    (exposed : ExposedColumn layout pivot) :
    ∃ band : Fin 3, ∀ i ≠ pivot, ∀ a,
      (layout.wallRank (a, i) < layout.wallRank (false, pivot) ↔ band.val = 0) ∧
      (layout.wallRank (a, i) < layout.wallRank (true, pivot) ↔ band.val ≠ 2) := by
  rcases exposed false with lower | higher
  · refine ⟨0, fun i ne a => ?_⟩
    simp [lower i ne a, (lower i ne a).trans (layout.ordered pivot)]
  · rcases exposed true with lower | upper
    · refine ⟨1, fun i ne a => ?_⟩
      simp [(higher i ne a).not_gt, lower i ne a]
    · refine ⟨2, fun i ne a => ?_⟩
      simp [(higher i ne a).not_gt, (upper i ne a).not_gt]

private def pivotCoord (gap : Nat) (a : Bool) : Nat :=
  if a then 2 * gap else gap

private def bandStart (gap : Nat) (band : Fin 3) : Nat :=
  if band.val = 0 then 0 else pivotCoord gap (decide (band.val = 2)) + 1

private theorem band_pivot {gap width base x : Nat} {band : Fin 3}
    (room : base + width < gap) (hx : x < width) (a : Bool) :
    (bandStart gap band + base + x < pivotCoord gap a ↔
      if a then band.val ≠ 2 else band.val = 0) ∧
      bandStart gap band + base + x ≠ pivotCoord gap a := by
  have hb := band.isLt
  cases a <;> simp only [bandStart, pivotCoord, Bool.false_eq_true, ite_false, ite_true,
    decide_eq_true_eq] <;> split_ifs <;> omega

private def armCoord {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (pivot : Fin (n + 1)) (gap base : Nat)
    (band : Fin 3) (p : Bool × Fin (n + 1)) : Nat :=
  if p.2 = pivot then pivotCoord gap p.1
  else bandStart gap band + base + (layout.wallRank p).val

private theorem arm_compare {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {pivot : Fin (n + 1)} {gap base : Nat}
    {band : Fin 3} (room : base + 2 * (n + 1) < gap)
    (placement : ∀ i ≠ pivot, ∀ a,
      (layout.wallRank (a, i) < layout.wallRank (false, pivot) ↔ band.val = 0) ∧
      (layout.wallRank (a, i) < layout.wallRank (true, pivot) ↔ band.val ≠ 2))
    (p q : Bool × Fin (n + 1)) :
    armCoord layout pivot gap base band p < armCoord layout pivot gap base band q ↔
      layout.wallRank p < layout.wallRank q := by
  have forward (a b : Bool) (i : Fin (n + 1)) (ne : i ≠ pivot) :
      armCoord layout pivot gap base band (a, i) < pivotCoord gap b ↔
        layout.wallRank (a, i) < layout.wallRank (b, pivot) := by
    simp only [armCoord, ne, ite_false]
    rw [(band_pivot room (layout.wallRank (a, i)).isLt b).1]
    cases b
    · exact (placement i ne a).1.symm
    · exact (placement i ne a).2.symm
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  by_cases hi : i = pivot <;> by_cases hj : j = pivot
  · subst i j
    have ordered := layout.ordered pivot
    have pos : 0 < gap := by omega
    cases a <;> cases b <;> simp [armCoord, pivotCoord] at ordered ⊢ <;> omega
  · subst i
    have coordNe := (band_pivot (band := band) room (layout.wallRank (b, j)).isLt a).2
    have rankNe : layout.wallRank (b, j) ≠ layout.wallRank (a, pivot) :=
      fun eq => hj (congrArg Prod.snd (layout.distinct eq))
    have comp := forward b a j hj
    simp only [armCoord, hj, ite_false] at comp
    simp only [armCoord, hj, ite_false, ite_true]
    simp only [Fin.lt_def] at comp ⊢
    have := Fin.val_ne_of_ne rankNe
    omega
  · subst j
    exact (by simpa only [armCoord, ite_true] using forward a b i hi)
  · simp [armCoord, hi, hj]

open StackAssembly GluingCandidate List

section Join

variable {m n : Nat}

private def leftCol (n : Nat) (i : Fin (m + 1)) : Fin (m + n + 1) :=
  ⟨i.val, by omega⟩

private def rightCol (m : Nat) (i : Fin (n + 1)) : Fin (m + n + 1) :=
  ⟨m + i.val, by omega⟩

private def leftCut (n : Nat) (i : Fin m) : Fin (m + n) := Fin.castAdd n i
private def rightCut (m : Nat) (i : Fin n) : Fin (m + n) := Fin.natAdd m i

private theorem left_castSucc (j : Fin m) :
    leftCol n j.castSucc = (leftCut n j).castSucc := rfl
private theorem left_succ (j : Fin m) :
    leftCol n j.succ = (leftCut n j).succ := rfl
private theorem right_castSucc (j : Fin n) :
    rightCol m j.castSucc = (rightCut m j).castSucc := rfl
private theorem right_succ (j : Fin n) :
    rightCol m j.succ = (rightCut m j).succ := Fin.ext (Nat.add_assoc _ _ _).symm

variable {first : Bool} {word : Fin (m + n) → Junction}

private abbrev leftWord (word : Fin (m + n) → Junction) : Fin m → Junction :=
  fun j => word (leftCut n j)

private abbrev rightWord (word : Fin (m + n) → Junction) : Fin n → Junction :=
  fun j => word (rightCut m j)

private abbrev rightPhase (first : Bool) (word : Fin (m + n) → Junction) :=
  tunnelPhase first word (rightCol m 0)

private theorem phase_left (i : Fin (m + 1)) :
    tunnelPhase first word (leftCol n i) = tunnelPhase first (leftWord word) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [left_succ, tunnelPhase_succ, tunnelPhase_succ, ← left_castSucc, ih]

private theorem phase_right (i : Fin (n + 1)) :
    tunnelPhase first word (rightCol m i) = tunnelPhase (rightPhase first word) (rightWord word) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [right_succ, tunnelPhase_succ, tunnelPhase_succ, ← right_castSucc, ih]

private abbrev leftWidth (m : Nat) := 2 * (m + 1)
private abbrev rightWidth (n : Nat) := 2 * (n + 1)
private abbrev joinGap (m n : Nat) := leftWidth m + rightWidth n + 1

variable (left : TunnelWallOrder first (leftWord word))
  (right : TunnelWallOrder (rightPhase first word) (rightWord word))
  (lb rb : Fin 3)

private def leftCoord := armCoord left (Fin.last m) (joinGap m n) 0 lb
private def rightCoord := armCoord right 0 (joinGap m n) (leftWidth m) rb

private def joinCoord (p : Bool × Fin (m + n + 1)) : Nat :=
  if h : p.2.val < m then
    leftCoord left lb (p.1, ⟨p.2.val, by omega⟩)
  else
    rightCoord right rb (p.1, ⟨p.2.val - m, by omega⟩)

private theorem join_left (a : Bool) (i : Fin (m + 1)) :
    joinCoord left right lb rb (a, leftCol n i) = leftCoord left lb (a, i) := by
  by_cases h : i.val < m
  · rw [joinCoord]; exact dite_eq_left h
  · have eq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    subst i
    simp [joinCoord, leftCol, armCoord, leftCoord, rightCoord]

private theorem join_right (a : Bool) (i : Fin (n + 1)) :
    joinCoord left right lb rb (a, rightCol m i) = rightCoord right rb (a, i) := by
  simp [joinCoord, rightCol, Nat.not_lt.mpr (Nat.le_add_right m i.val)]

private theorem arm_bounds {n : Nat} {first : Bool} {word : Fin n → Junction}
    {layout : TunnelWallOrder first word} {pivot : Fin (n + 1)} {gap base : Nat}
    {band : Fin 3} (a : Bool) {i : Fin (n + 1)} (ne : i ≠ pivot) :
    armCoord layout pivot gap base band (a, i) ∈
      Set.Ico (bandStart gap band + base) (bandStart gap band + base + 2 * (n + 1)) := by
  have h := (layout.wallRank (a, i)).isLt
  simp only [armCoord, ne, ite_false, Set.mem_Ico]
  omega

private theorem bands_disjoint {gap l r : Nat} (room : l + r < gap) (lb rb : Fin 3) :
    bandStart gap lb + l ≤ bandStart gap rb + l ∨
      bandStart gap rb + l + r ≤ bandStart gap lb := by
  have hl := lb.isLt
  have hr := rb.isLt
  simp only [bandStart, pivotCoord, decide_eq_true_eq]
  split_ifs <;> omega

private theorem pivot_outside {gap base width : Nat} {band : Fin 3}
    (room : base + width < gap) (a : Bool) :
    pivotCoord gap a < bandStart gap band + base ∨
      bandStart gap band + base + width ≤ pivotCoord gap a := by
  have hb := band.isLt
  cases a <;> simp only [bandStart, pivotCoord, Bool.false_eq_true, ite_false, ite_true,
    decide_eq_true_eq] <;> split_ifs <;> omega

private theorem not_alternates_of_outside {lo hi a b c d : Nat}
    (ha : a < lo ∨ hi ≤ a) (hb : b < lo ∨ hi ≤ b)
    (hc : c ∈ Set.Ico lo hi) (hd : d ∈ Set.Ico lo hi) :
    ¬ Alternates a b c d := by
  simp only [Set.mem_Ico] at hc hd
  unfold Alternates
  omega


private theorem col_cases (i : Fin (m + n + 1)) :
    (∃ j, i = leftCol n j) ∨ (∃ j, i = rightCol m j) := by
  by_cases h : i.val ≤ m
  · exact Or.inl ⟨⟨i.val, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨i.val - m, by omega⟩, Fin.ext (by change i.val = m + (i.val - m); omega)⟩

private theorem cut_cases (j : Fin (m + n)) :
    (∃ k, j = leftCut n k) ∨ (∃ k, j = rightCut m k) := by
  by_cases h : j.val < m
  · exact Or.inl ⟨⟨j.val, h⟩, rfl⟩
  · exact Or.inr ⟨⟨j.val - m, by omega⟩, Fin.ext (by change j.val = m + (j.val - m); omega)⟩

private theorem preserved_interval {x y : Nat} {coord : Bool × Fin (x + 1) → Nat}
    {rank : Bool × Fin (y + 1) → Fin (2 * (y + 1))} {embed : Fin (y + 1) → Fin (x + 1)}
    (cmp : ∀ (a b : Bool) (i j : Fin (y + 1)),
      coord (a, embed i) < coord (b, embed j) ↔ rank (a, i) < rank (b, j)) (i j : Fin (y + 1)) :
    (BelowTunnel (coordinateInterval coord (embed i)) (coordinateInterval coord (embed j)) ↔
      BelowTunnel (wallInterval rank i) (wallInterval rank j)) ∧
    (InsideTunnel (coordinateInterval coord (embed i)) (coordinateInterval coord (embed j)) ↔
      InsideTunnel (wallInterval rank i) (wallInterval rank j)) := by
  simp only [BelowTunnel, InsideTunnel, coordinateInterval, wallInterval, ← Fin.lt_def, cmp, and_self]

/-- Two stacks can be joined along a column whose walls are individually
extreme in both stacks. -/
private theorem exists_joined_at_peak
    (leftExposed : ExposedColumn left (Fin.last m))
    (rightExposed : ExposedColumn right 0) : Nonempty (TunnelWallOrder first word) := by
  obtain ⟨lb, leftPlacement⟩ := choose_band leftExposed
  obtain ⟨rb, rightPlacement⟩ := choose_band rightExposed
  let coord := joinCoord left right lb rb
  have roomL : 0 + leftWidth m < joinGap m n := by unfold joinGap; omega
  have roomR : leftWidth m + rightWidth n < joinGap m n := by unfold joinGap; omega
  have cmpL (a b : Bool) (i j : Fin (m + 1)) :
      coord (a, leftCol n i) < coord (b, leftCol n j) ↔ left.wallRank (a, i) < left.wallRank (b, j) := by
    simpa only [coord, join_left, leftCoord] using arm_compare roomL leftPlacement (a, i) (b, j)
  have cmpR (a b : Bool) (i j : Fin (n + 1)) :
      coord (a, rightCol m i) < coord (b, rightCol m j) ↔ right.wallRank (a, i) < right.wallRank (b, j) := by
    simpa only [coord, join_right, rightCoord] using arm_compare roomR rightPlacement (a, i) (b, j)
  let loL := bandStart (joinGap m n) lb
  let loR := bandStart (joinGap m n) rb + leftWidth m
  let hiL := loL + leftWidth m
  let hiR := loR + rightWidth n
  have leftBounds (a : Bool) (i : Fin (m + 1)) (ne : i ≠ Fin.last m) :
      coord (a, leftCol n i) ∈ Set.Ico loL hiL := by
    simpa only [coord, join_left, leftCoord, loL, hiL, Nat.add_zero] using
      (arm_bounds (layout := left) (gap := joinGap m n) (base := 0) (band := lb) a ne)
  have rightBounds (a : Bool) (i : Fin (n + 1)) (ne : i ≠ 0) :
      coord (a, rightCol m i) ∈ Set.Ico loR hiR := by
    simpa only [coord, join_right, rightCoord, loR, hiR] using
      (arm_bounds (layout := right) (gap := joinGap m n) (base := leftWidth m) (band := rb) a ne)
  have separated : hiL ≤ loR ∨ hiR ≤ loL := bands_disjoint roomR lb rb
  have pivot : leftCol n (Fin.last m) = rightCol m (0 : Fin (n + 1)) := Fin.ext (by simp [leftCol, rightCol])
  have leftOutside (a : Bool) (i : Fin (m + 1)) :
      coord (a, leftCol n i) < loR ∨ hiR ≤ coord (a, leftCol n i) := by
    by_cases same : i = Fin.last m
    · subst i
      simpa [coord, join_left, leftCoord, armCoord, loR, hiR] using pivot_outside (band := rb) roomR a
    · have h := leftBounds a i same
      simp only [Set.mem_Ico] at h
      omega
  have rightOutside (a : Bool) (i : Fin (n + 1)) :
      coord (a, rightCol m i) < loL ∨ hiL ≤ coord (a, rightCol m i) := by
    by_cases same : i = 0
    · subst i
      simpa [coord, join_right, rightCoord, armCoord, loL, hiL] using pivot_outside (band := lb) roomL a
    · have h := rightBounds a i same
      simp only [Set.mem_Ico] at h
      omega
  have crossOrder {i : Fin (m + 1)} {j : Fin (n + 1)} (hi : i ≠ Fin.last m) (hj : j ≠ 0) :
      (∀ a b, coord (a, leftCol n i) < coord (b, rightCol m j)) ∨
      (∀ a b, coord (b, rightCol m j) < coord (a, leftCol n i)) := by
    rcases separated with h | h
    · left
      intro a b
      exact ((leftBounds a i hi).2.trans_le h).trans_le (rightBounds b j hj).1
    · right
      intro a b
      exact ((rightBounds b j hj).2.trans_le h).trans_le (leftBounds a i hi).1
  have mixed {i : Fin (m + 1)} {j : Fin (n + 1)} (hi : i ≠ Fin.last m) (hj : j ≠ 0) :
      LaminarTunnels (coordinateInterval coord (leftCol n i)) (coordinateInterval coord (rightCol m j)) :=
    (crossOrder hi hj).elim (fun h => Or.inl (h true false)) (fun h => Or.inr (Or.inl (h false true)))
  have distinct_of_comp {x : Nat} {embed : Fin (x + 1) → Fin (m + n + 1)}
      {rank : Bool × Fin (x + 1) → Fin (2 * (x + 1))}
      (injective : Function.Injective rank)
      (cmp : ∀ a b i j, coord (a, embed i) < coord (b, embed j) ↔ rank (a, i) < rank (b, j))
      {i j : Fin (x + 1)} {a b : Bool} (eq : coord (a, embed i) = coord (b, embed j)) :
      (a, embed i) = (b, embed j) := by
    have e := injective (le_antisymm (le_of_not_gt (fun h => ne_of_lt ((cmp b a j i).mpr h) eq.symm))
      (le_of_not_gt (fun h => ne_of_lt ((cmp a b i j).mpr h) eq)))
    exact congrArg (fun p => (p.1, embed p.2)) e
  have mixedDistinct (a b : Bool) (i : Fin (m + 1)) (j : Fin (n + 1))
      (eq : coord (a, leftCol n i) = coord (b, rightCol m j)) : (a, leftCol n i) = (b, rightCol m j) := by
    by_cases hi : i = Fin.last m
    · rw [hi, pivot] at eq ⊢
      exact distinct_of_comp right.distinct cmpR eq
    by_cases hj : j = 0
    · rw [hj, ← pivot] at eq ⊢
      exact distinct_of_comp left.distinct cmpL eq
    exact (crossOrder hi hj).elim (fun h => ((h a b).ne eq).elim) (fun h => ((h a b).ne eq.symm).elim)
  have injective : Function.Injective coord := by
    rintro ⟨a, i⟩ ⟨b, j⟩ eq
    rcases col_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases col_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact distinct_of_comp left.distinct cmpL eq
    · exact mixedDistinct a b i j eq
    · exact (mixedDistinct b a j i eq.symm).symm
    · exact distinct_of_comp right.distinct cmpR eq
  have ordered (i : Fin (m + n + 1)) : coord (false, i) < coord (true, i) := by
    rcases col_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (cmpL false true i i).mpr (left.ordered i)
    · exact (cmpR false true i i).mpr (right.ordered i)
  have intervalL := preserved_interval cmpL
  have intervalR := preserved_interval cmpR
  have localL {i j : Fin (m + 1)} (ne : leftCol n i ≠ leftCol n j) :
      LaminarTunnels (coordinateInterval coord (leftCol n i)) (coordinateInterval coord (leftCol n j)) := by
    simpa only [LaminarTunnels, (intervalL i j).1, (intervalL j i).1, (intervalL i j).2, (intervalL j i).2] using
      left.laminar (fun eq => ne (congrArg (leftCol n) eq))
  have localR {i j : Fin (n + 1)} (ne : rightCol m i ≠ rightCol m j) :
      LaminarTunnels (coordinateInterval coord (rightCol m i)) (coordinateInterval coord (rightCol m j)) := by
    simpa only [LaminarTunnels, (intervalR i j).1, (intervalR j i).1, (intervalR i j).2, (intervalR j i).2] using
      right.laminar (fun eq => ne (congrArg (rightCol m) eq))
  have mixLam {i : Fin (m + 1)} {j : Fin (n + 1)} (ne : leftCol n i ≠ rightCol m j) :
      LaminarTunnels (coordinateInterval coord (leftCol n i)) (coordinateInterval coord (rightCol m j)) := by
    by_cases hi : i = Fin.last m
    · rw [hi, pivot] at ne ⊢
      exact localR ne
    by_cases hj : j = 0
    · rw [hj, ← pivot] at ne ⊢
      exact localL ne
    exact mixed hi hj
  have laminar {i j : Fin (m + n + 1)} (ne : i ≠ j) :
      LaminarTunnels (coordinateInterval coord i) (coordinateInterval coord j) := by
    rcases col_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases col_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact localL ne
    · exact mixLam ne
    · exact (mixLam (Ne.symm ne)).symm
    · exact localR ne
  have step (j : Fin (m + n)) :
      TunnelStep (word j) (tunnelPhase first word j.castSucc)
        (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ) := by
    rcases cut_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← left_castSucc, ← left_succ, phase_left]
      have ij := intervalL j.castSucc j.succ
      have ji := intervalL j.succ j.castSucc
      have checked := left.step j
      change TunnelStep (leftWord word j) _ _ _
      cases kind : leftWord word j <;>
        cases phase : tunnelPhase first (leftWord word) j.castSucc <;>
        simpa only [kind, phase, TunnelStep, ↓reduceIte, ij.1, ij.2, ji.1, ji.2] using checked
    · rw [← right_castSucc, ← right_succ, phase_right]
      have ij := intervalR j.castSucc j.succ
      have ji := intervalR j.succ j.castSucc
      have checked := right.step j
      change TunnelStep (rightWord word j) _ _ _
      cases kind : rightWord word j <;>
        cases phase : tunnelPhase (rightPhase first word) (rightWord word) j.castSucc <;>
        simpa only [kind, phase, TunnelStep, ↓reduceIte, ij.1, ij.2, ji.1, ji.2] using checked
  have mixedLinks (j : Fin m) (k : Fin n)
      (parity : (leftCut n j).val % 2 = (rightCut m k).val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word (leftCut n j) a) (link word (rightCut m k) b) := by
    simp only [linkCrosses, link, ← left_castSucc, ← left_succ, ← right_castSucc, ← right_succ]
    by_cases internal : k.castSucc ≠ (0 : Fin (n + 1))
    · exact not_alternates_of_outside
        (leftOutside _ _) (leftOutside _ _) (rightBounds _ _ internal) (rightBounds _ _ (Fin.succ_ne_zero k))
    · rw [show ∀ a b c d, Alternates a b c d ↔ Alternates c d a b from fun _ _ _ _ => or_comm]
      have endNe : j.succ ≠ Fin.last m := by
        intro atPivot
        have hj := congrArg Fin.val atPivot
        have hk := congrArg Fin.val (not_not.mp internal)
        change j.val + 1 = m at hj
        change k.val = 0 at hk
        change j.val % 2 = (m + k.val) % 2 at parity
        omega
      exact not_alternates_of_outside (rightOutside _ _) (rightOutside _ _)
        (leftBounds _ _ (fun eq => by have := congrArg Fin.val eq; simp at this; omega))
        (leftBounds _ _ endNe)
  have links (j k : Fin (m + n)) (ne : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word j a) (link word k b) := by
    rcases cut_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rcases cut_cases k with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [linkCrosses, link, ← left_castSucc, ← left_succ]
      apply (not_congr (alternates_of_comparisons
        (f := fun (x : Wall m) => coord (x.1, leftCol n x.2))
        (g := fun x => (left.wallRank x).val)
        (fun x y => cmpL x.1 y.1 x.2 y.2) (_, _) (_, _) (_, _) (_, _))).mpr
      exact left.links j k (fun e => ne (congrArg (leftCut n) e)) parity a b
    · exact mixedLinks j k parity a b
    · apply (not_congr (show linkCrosses coord _ _ ↔ linkCrosses coord _ _ from or_comm)).mpr
      exact mixedLinks k j parity.symm b a
    · simp only [linkCrosses, link, ← right_castSucc, ← right_succ]
      apply (not_congr (alternates_of_comparisons
        (f := fun (x : Wall n) => coord (x.1, rightCol m x.2))
        (g := fun x => (right.wallRank x).val)
        (fun x y => cmpR x.1 y.1 x.2 y.2) (_, _) (_, _) (_, _) (_, _))).mpr
      have localParity : j.val % 2 = k.val % 2 := by
        change (m + j.val) % 2 = (m + k.val) % 2 at parity
        omega
      exact right.links j k (fun e => ne (congrArg (rightCut m) e)) localParity a b
  obtain ⟨layout, _⟩ := exists_wall_order_of_coordinates coord injective ordered laminar step links
  exact ⟨layout⟩

end Join


private theorem exists_exposed_last {n : Nat} (first : Bool) (word : Fin n → Junction)
    (noEast : ∀ j, word j ≠ .east) :
    ∃ layout : TunnelWallOrder first word, ExposedColumn layout (Fin.last n) := by
  obtain ⟨rank, valid, extremal⟩ := exists_extremalStack_of_no_east first word noEast
  let layout := TunnelWallOrder.ofStack valid
  refine ⟨layout, fun b => ?_⟩
  obtain ⟨row, eq⟩ := TunnelWallOrder.ofStack_wallRank_eq valid b (Fin.last n)
  change layout.wallRank (b, Fin.last n) = rank (row, Fin.last n) at eq
  have earlier (i : Fin (n + 1)) (ne : i ≠ Fin.last n) : i < Fin.last n :=
    lt_of_le_of_ne (Fin.le_last i) ne
  rcases extremal (row, Fin.last n) with upper | lower
  · left
    intro i ne a
    obtain ⟨other, e⟩ := TunnelWallOrder.ofStack_wallRank_eq valid a i
    change layout.wallRank (a, i) = rank (other, i) at e
    rw [e, eq]
    exact upper (other, i) (earlier i ne)
  · right
    intro i ne a
    obtain ⟨other, e⟩ := TunnelWallOrder.ofStack_wallRank_eq valid a i
    change layout.wallRank (a, i) = rank (other, i) at e
    rw [e, eq]
    exact lower (other, i) (earlier i ne)

private theorem exists_exposed_first {n : Nat} (first : Bool) (word : Fin n → Junction)
    (noWest : ∀ j, word j ≠ .west) :
    ∃ layout : TunnelWallOrder first word, ExposedColumn layout 0 := by
  let reversed : Fin n → Junction := fun j => (word j.rev).reverseTurn
  let last := tunnelPhase first word (Fin.last n)
  have noEast (j : Fin n) : reversed j ≠ .east := by
    intro eq
    change (word j.rev).reverseTurn = .east at eq
    have west := congrArg Junction.reverseTurn eq
    rw [Junction.reverseTurn_reverseTurn] at west
    exact noWest j.rev west
  obtain ⟨layout, exposed⟩ := exists_exposed_last last reversed noEast
  have ends : tunnelPhase last reversed (Fin.last n) = first := by
    simpa [last, reversed] using phase_reverse first word (Fin.last n)
  have letters : (fun j => (reversed (Fin.rev j)).reverseTurn) = word := by
    funext j
    simp [reversed]
  have reversedExposed : ExposedColumn layout.reverse 0 := by
    intro a
    have nonterminal (i : Fin (n + 1)) (ne : i ≠ 0) : i.rev ≠ Fin.last n := by
      intro eq
      exact ne (Fin.rev_injective (by simpa using eq))
    rcases exposed a with upper | lower
    · left
      intro i ne b
      simpa [TunnelWallOrder.reverse] using upper i.rev (nonterminal i ne) b
    · right
      intro i ne b
      simpa [TunnelWallOrder.reverse] using lower i.rev (nonterminal i ne) b
  have result : ∃ order : TunnelWallOrder (tunnelPhase last reversed (Fin.last n))
      (fun j => (reversed j.rev).reverseTurn), ExposedColumn order 0 :=
    ⟨layout.reverse, reversedExposed⟩
  rwa [ends, letters] at result

private theorem flatFoldable_of_peak {m n : Nat} (first : Bool) (word : Fin (m + n) → Junction)
    (noEast : ∀ j, leftWord word j ≠ .east) (noWest : ∀ j, rightWord word j ≠ .west) :
    FlatFoldable (Assignment.fromJunctions first word) := by
  obtain ⟨left, hleft⟩ := exists_exposed_last first (leftWord word) noEast
  obtain ⟨right, hright⟩ := exists_exposed_first (rightPhase first word) (rightWord word) noWest
  exact (flatFoldable_iff_tunnelWallOrder first word).mpr (exists_joined_at_peak left right hleft hright)

/-- A word with no east turn before a west turn admits a static folded stack. -/
theorem flatFoldable_of_no_east_before_west (first : Bool) {w : List Junction}
    (noValley : ¬ [.east, .west] <+ w) : FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨u, v, rfl, noEast, noWest⟩ := split_west_then_east noValley
  let word : Fin (u.length + v.length) → Junction := fun j =>
    (u ++ v).get (Fin.cast (List.length_append).symm j)
  have left (j : Fin u.length) : leftWord word j = u.get j := by
    simp only [leftWord, word, List.get_eq_getElem, Fin.val_cast, leftCut, Fin.val_castAdd,
      List.getElem_append_left j.isLt]
  have right (j : Fin v.length) : rightWord word j = v.get j := by
    simp only [rightWord, word, List.get_eq_getElem, Fin.val_cast, rightCut, Fin.val_natAdd,
      List.getElem_append_right (Nat.le_add_right u.length j.val), Nat.add_sub_cancel_left]
  have folded := flatFoldable_of_peak first word
    (fun j eq => noEast ((left j).symm.trans eq ▸ List.get_mem u j))
    (fun j eq => noWest ((right j).symm.trans eq ▸ List.get_mem v j))
  have castFoldable {k l : Nat} (eq : k = l) (labels : Fin l → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun i => labels (Fin.cast eq i))) ↔
        FlatFoldable (Assignment.fromJunctions first labels) := by
    subst l
    rfl
  exact (castFoldable _ _).mp folded

/-- The solver is correct for every word with no east turn before a west turn. -/
theorem solveWordCached_iff_flatFoldable_of_no_east_before_west (first : Bool) {w : List Junction}
    (noValley : ¬ [.east, .west] <+ w) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  ⟨fun _ => flatFoldable_of_no_east_before_west first noValley,
    fun _ => solveWordCached_of_no_east_before_west noValley⟩

/-- Leading and trailing turns preserve correctness for a core with no
east turn before a west turn. -/
theorem solveWordCached_iff_flatFoldable_of_peak_core (first : Bool)
    (leading w trailing : List Junction)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west)
    (noValley : ¬ [.east, .west] <+ w) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  rw [flatFoldable_iff_prepend_terminal_turns first leading (w ++ trailing) leftTurns,
    flatFoldable_iff_append_terminal_turns first w trailing rightTurns]
  exact ⟨fun _ => flatFoldable_of_no_east_before_west first noValley,
    fun _ => solveWordCached_prepend_turns
      (solveWordCached_append_turns (solveWordCached_of_no_east_before_west noValley) rightTurns) leftTurns⟩

end MapFolding
