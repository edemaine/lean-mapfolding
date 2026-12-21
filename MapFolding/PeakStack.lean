import MapFolding.PeakDiagram
import MapFolding.WordIntervalOrders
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

open StackAssembly GluingCandidate List TunnelWallOrder

/-- The two arms occupy separate intervals below, inside and above the
shared tunnel. Their order above the tunnel is reversed so two tunnels
enclosing the shared one are still nested. -/
private def splitSlot (right : Bool) (lo hi x : Nat) : Nat :=
  if x < lo then (if right then 1 else 0)
  else if x = lo then 2
  else if x < hi then (if right then 4 else 3)
  else if x = hi then 5
  else if right then 6 else 7

private def splitPlace (width : Nat) (right : Bool) (lo hi x : Nat) : Nat :=
  splitSlot right lo hi x * width + if x = lo ∨ x = hi then 0 else x

private theorem splitPlace_pivot (width : Nat) (right : Bool) {lo hi : Nat}
    (order : lo < hi) (a : Bool) :
    splitPlace width right lo hi (if a then hi else lo) = (if a then 5 else 2) * width := by
  cases a <;> simp [splitPlace,splitSlot,order.not_gt,order.ne.symm]

private theorem slot_bounds {width x : Nat} (fits : x < width) (right : Bool) (lo hi : Nat) :
    splitPlace width right lo hi x ∈ Set.Ico (splitSlot right lo hi x * width)
      ((splitSlot right lo hi x + 1) * width) := by
  simp only [splitPlace, Set.mem_Ico, Nat.add_mul, Nat.one_mul]
  split <;> omega

private theorem blocks_order {width a b x y : Nat}
    (hx : x ∈ Set.Ico (a * width) ((a + 1) * width))
    (hy : y ∈ Set.Ico (b * width) ((b + 1) * width)) (before : a < b) : x < y :=
  hx.2.trans_le ((Nat.mul_le_mul_right _ before).trans hy.1)

private theorem splitPlace_lt_iff {width lo hi x y : Nat} (pivot : lo < hi)
    (hx : x < width) (hy : y < width) (right : Bool) :
    splitPlace width right lo hi x < splitPlace width right lo hi y ↔ x < y := by
  suffices mono : ∀ (x y : Nat), x < width → y < width → x < y →
      splitPlace width right lo hi x < splitPlace width right lo hi y by
    exact ⟨fun h => lt_of_not_ge (fun rev => by
      rcases lt_or_eq_of_le rev with gt | same
      · exact h.not_gt (mono y x hy hx gt)
      · subst y
        exact (lt_irrefl _ h)),mono x y hx hy⟩
  intro a b ha hb less
  have slots : splitSlot right lo hi a ≤ splitSlot right lo hi b := by
    cases right <;> simp only [splitSlot, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
  rcases slots.lt_or_eq with h | h
  · exact blocks_order (slot_bounds ha right lo hi) (slot_bounds hb right lo hi) h
  · have notPivot : ¬ (a = lo ∨ a = hi) ∧ ¬ (b = lo ∨ b = hi) := by
      cases right <;> simp only [splitSlot, Bool.false_eq_true, ↓reduceIte] at h <;>
        split_ifs at h <;> omega
    simp [splitPlace,h,notPivot.1,notPivot.2,less]

private theorem slots_of_laminar {lo hi a b : Nat} (right : Bool) (pivot : lo < hi) (order : a < b)
    (laminar : LaminarTunnels (a,b) (lo,hi)) :
    (splitSlot right lo hi a = (if right then 1 else 0) ∧ splitSlot right lo hi b = (if right then 1 else 0)) ∨
    (splitSlot right lo hi a = (if right then 4 else 3) ∧ splitSlot right lo hi b = (if right then 4 else 3)) ∨
    (splitSlot right lo hi a = (if right then 6 else 7) ∧ splitSlot right lo hi b = (if right then 6 else 7)) ∨
    (splitSlot right lo hi a = (if right then 1 else 0) ∧ splitSlot right lo hi b = (if right then 6 else 7)) := by
  rcases laminar with below | above | inside | outside
  · have hb : b < lo := below
    exact Or.inl ⟨by simp [splitSlot,order.trans hb],by simp [splitSlot,hb]⟩
  · have ha : hi < a := above
    have hb := ha.trans order
    exact Or.inr (Or.inr (Or.inl
      ⟨by simp [splitSlot, show ¬ a < lo by
          omega,
          (pivot.trans ha).ne.symm, ha.ne.symm, ha.not_gt],
        by simp [splitSlot, show ¬ b < lo by
          omega,
          (pivot.trans hb).ne.symm, hb.ne.symm,hb.not_gt]⟩))
  · simp only [InsideTunnel] at inside
    exact Or.inr (Or.inl ⟨by
      simp [splitSlot, inside.1.not_gt, inside.1.ne.symm, order.trans inside.2],
      by simp [splitSlot, (inside.1.trans order).not_gt, (inside.1.trans order).ne.symm,inside.2]⟩)
  · simp only [InsideTunnel] at outside
    exact Or.inr (Or.inr (Or.inr ⟨by simp [splitSlot,outside.1],
      by simp [splitSlot,show ¬ b < lo by omega,show b ≠ lo by omega,outside.2.not_gt,outside.2.ne.symm]⟩))

private theorem slot_eq_of_exposed_link {lo hi a b : Nat} (right : Bool)
    (aLo : a ≠ lo) (aHi : a ≠ hi) (bLo : b ≠ lo) (bHi : b ≠ hi)
    (freeLo : ¬ BetweenWalls a b lo) (freeHi : ¬ BetweenWalls a b hi) :
    splitSlot right lo hi a = splitSlot right lo hi b := by
  have loOrder : a < lo ↔ b < lo := by unfold BetweenWalls at freeLo; omega
  have hiOrder : a < hi ↔ b < hi := by unfold BetweenWalls at freeHi; omega
  simp [splitSlot,loOrder,hiOrder,aLo,aHi,bLo,bHi]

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


private theorem splitSlot_ne_other {lo hi otherLo otherHi a b : Nat} (side : Bool)
    (aLo : a ≠ lo) (aHi : a ≠ hi) :
    splitSlot side lo hi a ≠ splitSlot (!side) otherLo otherHi b := by
  cases side <;> simp only [splitSlot, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    aLo, aHi, ↓reduceIte] <;> split_ifs <;> decide

private theorem not_alternates_of_splitSlots {width lo hi otherLo otherHi a b c d : Nat}
    (side : Bool) (ha : a < width) (hb : b < width) (hc : c < width) (hd : d < width)
    (aLo : a ≠ lo) (aHi : a ≠ hi) (bLo : b ≠ lo) (bHi : b ≠ hi)
    (freeLo : ¬ BetweenWalls a b lo) (freeHi : ¬ BetweenWalls a b hi) :
    ¬ Alternates (splitPlace width side lo hi a) (splitPlace width side lo hi b)
      (splitPlace width (!side) otherLo otherHi c) (splitPlace width (!side) otherLo otherHi d) := by
  let slot := splitSlot side lo hi a
  have same : splitSlot side lo hi b = slot :=
    (slot_eq_of_exposed_link side aLo aHi bLo bHi freeLo freeHi).symm
  have outside (r : Nat) (fits : r < width) :
      splitPlace width (!side) otherLo otherHi r < slot * width ∨
        (slot + 1) * width ≤ splitPlace width (!side) otherLo otherHi r := by
    rcases lt_or_gt_of_ne (splitSlot_ne_other (lo := lo) (hi := hi)
      (otherLo := otherLo) (otherHi := otherHi) (b := r) side aLo aHi) with low | high
    · exact Or.inr ((Nat.mul_le_mul_right _ low).trans (slot_bounds fits (!side) _ _).1)
    · exact Or.inl (((slot_bounds fits (!side) _ _).2).trans_le (Nat.mul_le_mul_right _ high))
  have bandB := slot_bounds hb side lo hi
  rw [same] at bandB
  rw [show ∀ a b c d, Alternates a b c d ↔ Alternates c d a b from fun _ _ _ _ => or_comm]
  exact not_alternates_of_outside (outside c hc) (outside d hd) (slot_bounds ha side lo hi) bandB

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

private theorem exists_joined_order (coord : Wall (m + n) → Nat)
    (cmpL : ∀ a b i j, coord (a, leftCol n i) < coord (b, leftCol n j) ↔
      left.wallRank (a, i) < left.wallRank (b, j))
    (cmpR : ∀ a b i j, coord (a, rightCol m i) < coord (b, rightCol m j) ↔
      right.wallRank (a, i) < right.wallRank (b, j))
    (mixed : ∀ {i : Fin (m + 1)} {j : Fin (n + 1)}, i ≠ Fin.last m → j ≠ 0 →
      LaminarTunnels (coordinateInterval coord (leftCol n i)) (coordinateInterval coord (rightCol m j)))
    (mixedWalls : ∀ {i : Fin (m + 1)} {j : Fin (n + 1)}, i ≠ Fin.last m → j ≠ 0 → ∀ a b,
      coord (a, leftCol n i) ≠ coord (b, rightCol m j))
    (mixedLinks : ∀ (j : Fin m) (k : Fin n), (leftCut n j).val % 2 = (rightCut m k).val % 2 →
      ∀ a b, ¬ linkCrosses coord (link word (leftCut n j) a) (link word (rightCut m k) b)) :
    ∃ layout : TunnelWallOrder first word, ∀ a b, layout.wallRank a < layout.wallRank b ↔ coord a < coord b := by
  have pivot : leftCol n (Fin.last m) = rightCol m (0 : Fin (n + 1)) := Fin.ext (by simp [leftCol, rightCol])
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
    exact (mixedWalls hi hj a b eq).elim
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
  exact exists_wall_order_of_coordinates coord injective ordered laminar step links

/-- On each folded side one arm's links stay strictly within one
interval of the shared tunnel. The two orders can therefore be joined. -/
private theorem exists_joined_at_exposed_pages
    (leftFree : left.TerminalPageExposed)
    (rightFree : right.InitialPageExposed) :
    ∃ layout : TunnelWallOrder first word,
      layout.SplitPageExposedAt (leftCol n (Fin.last m)) ∧
      (0 < n → ExposedColumn right (Fin.last n) → ExposedColumn layout (Fin.last (m+n))) := by
  let width := joinGap m n
  let pivot := Fin.last m
  let lRank := fun p => (left.wallRank p).val
  let rRank := fun p => (right.wallRank p).val
  let lLo := lRank (false,pivot)
  let lHi := lRank (true,pivot)
  let rLo := rRank (false,0)
  let rHi := rRank (true,0)
  let lSlot := fun p => splitSlot true lLo lHi (lRank p)
  let rSlot := fun p => splitSlot false rLo rHi (rRank p)
  let lPlace := fun p => splitPlace width true lLo lHi (lRank p)
  let rPlace := fun p => splitPlace width false rLo rHi (rRank p)
  have lBound (p : Wall m) : lRank p < width := (left.wallRank p).isLt.trans (by dsimp [width,joinGap,leftWidth,rightWidth]; omega)
  have rBound (p : Wall n) : rRank p < width := (right.wallRank p).isLt.trans (by dsimp [width,joinGap,leftWidth,rightWidth]; omega)
  have lNe {p : Wall m} (ne : p.2 ≠ pivot) (a : Bool) : lRank p ≠ lRank (a,pivot) :=
    fun eq => ne (congrArg Prod.snd (left.distinct (Fin.ext eq)))
  have rNe {p : Wall n} (ne : p.2 ≠ 0) (a : Bool) : rRank p ≠ rRank (a,0) :=
    fun eq => ne (congrArg Prod.snd (right.distinct (Fin.ext eq)))
  let coord (p : Wall (m + n)) : Nat :=
    if h : p.2.val < m then lPlace (p.1, ⟨p.2.val,by omega⟩)
    else rPlace (p.1,⟨p.2.val-m,by omega⟩)
  have lAt (a : Bool) (i : Fin (m + 1)) : coord (a,leftCol n i) = lPlace (a,i) := by
    by_cases prior : i.val < m
    · exact dite_eq_left prior
    · have eq : i = pivot := Fin.ext (by dsimp [pivot]; have := i.isLt; omega)
      subst i
      have index : leftCol n pivot = rightCol m (0 : Fin (n + 1)) :=
        Fin.ext (by simp [leftCol,rightCol,pivot])
      rw [index]
      have atRight : coord (a,rightCol m 0) = rPlace (a,0) := by
        simp [coord,rightCol]
      rw [atRight]
      have l := splitPlace_pivot width true (show lLo < lHi from left.ordered pivot) a
      have r := splitPlace_pivot width false (show rLo < rHi from right.ordered 0) a
      cases a <;> exact r.trans l.symm
  have rAt (a : Bool) (i : Fin (n + 1)) : coord (a,rightCol m i) = rPlace (a,i) := by
    simp [coord,rightCol,Nat.not_lt.mpr (Nat.le_add_right m i.val)]
  have cmpL a b i j : coord (a,leftCol n i) < coord (b,leftCol n j) ↔
      left.wallRank (a,i) < left.wallRank (b,j) := by
    rw [lAt,lAt]
    exact splitPlace_lt_iff (left.ordered pivot) (lBound _) (lBound _) true
  have cmpR a b i j : coord (a,rightCol m i) < coord (b,rightCol m j) ↔
      right.wallRank (a,i) < right.wallRank (b,j) := by
    rw [rAt,rAt]
    exact splitPlace_lt_iff (right.ordered 0) (rBound _) (rBound _) false
  have compare {p : Wall m} {q : Wall n} (away : p.2 ≠ pivot) :
      (lPlace p < rPlace q ↔ lSlot p < rSlot q) ∧
      (rPlace q < lPlace p ↔ rSlot q < lSlot p) ∧ lPlace p ≠ rPlace q := by
    have L := slot_bounds (lBound p) true lLo lHi
    have R := slot_bounds (rBound q) false rLo rHi
    rcases lt_or_gt_of_ne (splitSlot_ne_other (otherLo := rLo) (otherHi := rHi)
      (b := rRank q) true (lNe away false) (lNe away true)) with h | h
    · have h' := blocks_order L R h
      exact ⟨iff_of_true h' h,iff_of_false h'.not_gt h.not_gt,h'.ne⟩
    · have h' := blocks_order R L h
      exact ⟨iff_of_false h'.not_gt h.not_gt,iff_of_true h' h,h'.ne.symm⟩
  have mixed {i : Fin (m + 1)} {j : Fin (n + 1)} (hi : i ≠ pivot) (hj : j ≠ 0) :
      LaminarTunnels (coordinateInterval coord (leftCol n i)) (coordinateInterval coord (rightCol m j)) := by
    have L : LaminarTunnels (lRank (false,i),lRank (true,i)) (lLo,lHi) := left.laminar hi
    have R : LaminarTunnels (rRank (false,j),rRank (true,j)) (rLo,rHi) := right.laminar hj
    have bandsL := slots_of_laminar true (left.ordered pivot) (left.ordered i) L
    have bandsR := slots_of_laminar false (right.ordered 0) (right.ordered j) R
    simp only [LaminarTunnels,BelowTunnel,InsideTunnel,coordinateInterval,lAt,rAt,
      (compare (p := (false,i)) (q := (false,j)) hi).1,
      (compare (p := (false,i)) (q := (false,j)) hi).2.1,
      (compare (p := (true,i)) (q := (true,j)) hi).1,
      (compare (p := (true,i)) (q := (true,j)) hi).2.1,
      (compare (p := (true,i)) (q := (false,j)) hi).1,
      (compare (p := (false,i)) (q := (true,j)) hi).2.1]
    rcases bandsL with ⟨l,h⟩ | ⟨l,h⟩ | ⟨l,h⟩ | ⟨l,h⟩ <;>
      rcases bandsR with ⟨r,k⟩ | ⟨r,k⟩ | ⟨r,k⟩ | ⟨r,k⟩ <;>
      change lSlot (false,i) = _ at l <;> change lSlot (true,i) = _ at h <;>
      change rSlot (false,j) = _ at r <;> change rSlot (true,j) = _ at k <;>
      simp only [l,h,r,k,Bool.false_eq_true,↓reduceIte] <;> decide
  have mixedWalls (i : Fin (m + 1)) (j : Fin (n + 1)) (hi : i ≠ pivot) (a b : Bool) :
      coord (a,leftCol n i) ≠ coord (b,rightCol m j) := by
    rw [lAt,rAt]
    exact (compare (p := (a,i)) (q := (b,j)) hi).2.2
  have mixedLinks (j : Fin m) (k : Fin n)
      (same : (leftCut n j).val % 2 = (rightCut m k).val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word (leftCut n j) a) (link word (rightCut m k) b) := by
    simp only [linkCrosses, link, ← left_castSucc, ← left_succ, ← right_castSucc, ← right_succ, lAt, rAt]
    let A := (a,j.castSucc)
    let B := (a ^^ (leftWord word j).switchWalls,j.succ)
    let C := (b,k.castSucc)
    let D := (b ^^ (rightWord word k).switchWalls,k.succ)
    change ¬ Alternates (lPlace A) (lPlace B) (rPlace C) (rPlace D)
    change j.val % 2 = (m + k.val) % 2 at same
    by_cases side : j.val % 2 = m % 2
    · have endNe : j.succ ≠ pivot := by
        intro eq
        have val := congrArg Fin.val eq
        change j.val + 1 = m at val
        omega
      exact not_alternates_of_splitSlots true (lBound A) (lBound B) (rBound C) (rBound D)
        (lNe (Fin.castSucc_ne_last j) false) (lNe (Fin.castSucc_ne_last j) true)
        (lNe endNe false) (lNe endNe true) (leftFree j side false a) (leftFree j side true a)
    · have page : k.val % 2 = 1 := by omega
      have firstNe : k.castSucc ≠ 0 := by
        intro eq
        have val := congrArg Fin.val eq
        change k.val = 0 at val
        omega
      rw [show ∀ a b c d, Alternates a b c d ↔ Alternates c d a b from fun _ _ _ _ => or_comm]
      exact not_alternates_of_splitSlots false (rBound C) (rBound D) (lBound A) (lBound B)
        (rNe firstNe false) (rNe firstNe true) (rNe (Fin.succ_ne_zero k) false)
        (rNe (Fin.succ_ne_zero k) true) (rightFree k page false b) (rightFree k page true b)
  obtain ⟨layout,comparison⟩ := exists_joined_order left right coord cmpL cmpR mixed
    (fun hi _ => mixedWalls _ _ hi) mixedLinks
  have atSplit : leftCol n pivot = rightCol m (0 : Fin (n+1)) := Fin.ext (by simp [leftCol,rightCol,pivot])
  have splitFree : layout.SplitPageExposedAt (leftCol n pivot) := by
    intro k side a b
    rcases cut_cases k with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have prior : (leftCut n j).val < (leftCol n pivot).val := j.isLt
      have page : j.val % 2 = m % 2 := (side.resolve_right (fun h => prior.not_ge h.1)).2
      simpa only [link,← left_castSucc,← left_succ,BetweenWalls,← Fin.lt_def,comparison,cmpL]
        using leftFree j page a b
    · have later : (leftCol n pivot).val ≤ (rightCut m j).val := Nat.le_add_right _ _
      have page := (side.resolve_left (fun h => later.not_gt h.1)).2
      change (m+j.val) % 2 = (m+1) % 2 at page
      have localPage : j.val % 2 = 1 := by omega
      rw [atSplit]
      simpa only [link,← right_castSucc,← right_succ,BetweenWalls,← Fin.lt_def,comparison,cmpR]
        using rightFree j localPage a b
  refine ⟨layout,splitFree,fun positive extremal a => ?_⟩
  have lastAt : rightCol m (Fin.last n) = Fin.last (m+n) := Fin.ext (by simp [rightCol])
  rw [← lastAt]
  have initial : (0 : Fin (n+1)) ≠ Fin.last n := fun eq => by
    have h := congrArg Fin.val eq
    simp at h
    omega
  have loSlot (b : Bool) (i : Fin (m+1)) : 0 < lSlot (b,i) := by
    unfold lSlot splitSlot
    simp only [↓reduceIte]
    split_ifs <;> decide
  have hiSlot (b : Bool) (i : Fin (m+1)) : lSlot (b,i) < 7 := by
    unfold lSlot splitSlot
    simp only [↓reduceIte]
    split_ifs <;> decide
  rcases extremal a with upper | lower
  · left
    intro i ne b
    rcases col_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have past : rHi < rRank (a,Fin.last n) := upper 0 initial true
      have slot : rSlot (a,Fin.last n) = 7 := by
        have high : rLo < rHi := right.ordered 0
        simp [rSlot,splitSlot, (high.trans past).ne.symm,(high.trans past).not_gt,past.ne.symm,past.not_gt]
      apply (comparison _ _).mpr
      rw [lAt, rAt]
      apply blocks_order (slot_bounds (lBound _) true lLo lHi) (slot_bounds (rBound _) false rLo rHi)
      change lSlot (b,i) < rSlot (a,Fin.last n)
      rw [slot]
      exact hiSlot b i
    · exact (comparison _ _).mpr ((cmpR _ _ _ _).mpr (upper i (fun h => ne (congrArg (rightCol m) h)) b))
  · right
    intro i ne b
    rcases col_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · have past : rRank (a,Fin.last n) < rLo := lower 0 initial false
      have slot : rSlot (a,Fin.last n) = 0 := by simp [rSlot,splitSlot,past]
      apply (comparison _ _).mpr
      rw [rAt, lAt]
      apply blocks_order (slot_bounds (rBound _) false rLo rHi) (slot_bounds (lBound _) true lLo lHi)
      change rSlot (a,Fin.last n) < lSlot (b,i)
      rw [slot]
      exact loSlot b i
    · exact (comparison _ _).mpr ((cmpR _ _ _ _).mpr (lower i (fun h => ne (congrArg (rightCol m) h)) b))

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
  obtain ⟨layout, _⟩ := exists_joined_order left right coord cmpL cmpR mixed
    (fun hi hj a b => (crossOrder hi hj).elim (fun h => (h a b).ne) (fun h => (h a b).ne.symm))
    mixedLinks
  exact ⟨layout⟩


/-- Fill the first tunnel of the right stack with the left stack. The
shared tunnel encloses every left column and contains no right wall. -/
private theorem exists_joined_at_enclosing_terminal
    (encloses : ∀ i ≠ Fin.last m, InsideTunnel (wallInterval left.wallRank i)
      (wallInterval left.wallRank (Fin.last m)))
    (clear : ∀ i ≠ (0 : Fin (n+1)), ∀ a, right.wallRank (a,i) < right.wallRank (false,0) ∨
      right.wallRank (true,0) < right.wallRank (a,i)) :
    ∃ layout : TunnelWallOrder first word, 0 < n → ExposedColumn right (Fin.last n) →
      ExposedColumn layout (Fin.last (m+n)) := by
  let gap := joinGap m n
  let lcoord := leftCoord left (1 : Fin 3)
  let rcoord (p : Wall n) :=
    if p.2 = 0 then pivotCoord gap p.1
    else if right.wallRank p < right.wallRank (false,0) then (right.wallRank p).val
    else 2 * gap + 1 + (right.wallRank p).val
  let coord (p : Wall (m+n)) :=
    if h : p.2.val < m then lcoord (p.1, ⟨p.2.val, by omega⟩)
    else rcoord (p.1, ⟨p.2.val-m, by omega⟩)
  have leftAt (a : Bool) (i : Fin (m+1)) : coord (a, leftCol n i) = lcoord (a,i) := by
    by_cases before : i.val < m
    · exact dite_eq_left before
    · have eq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      subst i
      simp [coord, lcoord, leftCol, rcoord, leftCoord, armCoord, gap]
  have rightAt (a : Bool) (i : Fin (n+1)) : coord (a, rightCol m i) = rcoord (a,i) := by
    simp [coord, rightCol, Nat.not_lt.mpr (Nat.le_add_right m i.val)]
  have leftBound (a : Bool) (i : Fin (m+1)) (ne : i ≠ Fin.last m) :
      gap < lcoord (a,i) ∧ lcoord (a,i) < 2 * gap := by
    have bound := (left.wallRank (a,i)).isLt
    have calcCoord : lcoord (a,i) = gap + 1 + (left.wallRank (a,i)).val := by
      simp [lcoord,leftCoord,armCoord,ne,bandStart,pivotCoord,gap]
    rw [calcCoord]
    have room : 2 * (m+1) < gap := by dsimp [gap,joinGap,leftWidth,rightWidth]; omega
    omega
  have leftClosed (a : Bool) (i : Fin (m+1)) :
      gap ≤ lcoord (a,i) ∧ lcoord (a,i) ≤ 2 * gap := by
    by_cases same : i = Fin.last m
    · subst i
      cases a <;> simp [lcoord,leftCoord,armCoord,pivotCoord,gap]
    · exact ⟨(leftBound a i same).1.le, (leftBound a i same).2.le⟩
  have cmpL (a b : Bool) (i j : Fin (m+1)) :
      coord (a,leftCol n i) < coord (b,leftCol n j) ↔ left.wallRank (a,i) < left.wallRank (b,j) := by
    rw [leftAt,leftAt]
    apply arm_compare (by change 0 + 2 * (m+1) < 2*(m+1) + 2*(n+1) + 1; omega)
    intro k ne c
    have ⟨hleft, hright⟩ := encloses k ne
    have inside : left.wallRank (false,Fin.last m) < left.wallRank (c,k) ∧
        left.wallRank (c,k) < left.wallRank (true,Fin.last m) := by
      cases c
      · exact ⟨hleft, (left.ordered k).trans hright⟩
      · exact ⟨hleft.trans (left.ordered k), hright⟩
    simp [inside.1.not_gt, inside.2]
  have rcmp (a b : Bool) (i j : Fin (n+1)) :
      rcoord (a,i) < rcoord (b,j) ↔ right.wallRank (a,i) < right.wallRank (b,j) := by
    have ib := (right.wallRank (a,i)).isLt
    have jb := (right.wallRank (b,j)).isLt
    have ordered := right.ordered 0
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst i j
      have pos : 0 < gap := by dsimp [gap,joinGap,leftWidth,rightWidth]; omega
      cases a <;> cases b <;> simp only [rcoord, pivotCoord, ite_true, Bool.false_eq_true,
        ite_false, Fin.lt_def] at ordered ⊢ <;> omega
    · subst i
      have outside := clear j hj b
      cases a <;> simp only [rcoord, hj, ite_false, ite_true, pivotCoord, Fin.lt_def] at outside ordered ⊢ <;>
        split_ifs <;> dsimp [gap,joinGap,leftWidth,rightWidth] <;> omega
    · subst j
      have outside := clear i hi a
      cases b <;> simp only [rcoord, hi, ite_false, ite_true, pivotCoord, Fin.lt_def] at outside ordered ⊢ <;>
        split_ifs <;> dsimp [gap,joinGap,leftWidth,rightWidth] <;> omega
    · simp only [rcoord, hi, hj, ite_false, Fin.lt_def]
      split_ifs <;> (try dsimp [gap,joinGap,leftWidth,rightWidth]) <;> omega
  have cmpR (a b : Bool) (i j : Fin (n+1)) :
      coord (a,rightCol m i) < coord (b,rightCol m j) ↔ right.wallRank (a,i) < right.wallRank (b,j) := by
    rw [rightAt,rightAt]
    exact rcmp _ _ _ _
  have rightBound (a : Bool) (i : Fin (n+1)) (ne : i ≠ 0) :
      rcoord (a,i) < gap ∨ 2 * gap < rcoord (a,i) := by
    have bound := (right.wallRank (a,i)).isLt
    simp only [rcoord, ne, ite_false]
    split <;> dsimp [gap,joinGap,leftWidth,rightWidth] <;> omega
  have rightOutside (a : Bool) (i : Fin (n+1)) :
      rcoord (a,i) ≤ gap ∨ 2 * gap ≤ rcoord (a,i) := by
    by_cases same : i = 0
    · subst i
      cases a <;> simp [rcoord,pivotCoord]
    · exact (rightBound a i same).imp Nat.le_of_lt Nat.le_of_lt
  have joined : ∃ layout : TunnelWallOrder first word, ∀ a b,
      layout.wallRank a < layout.wallRank b ↔ coord a < coord b := by
    apply exists_joined_order left right coord cmpL cmpR
    · intro i j hi hj
      have loL := leftBound false i hi
      have hiL := leftBound true i hi
      have loR := rightBound false j hj
      have hiR := rightBound true j hj
      have rorder := (rcmp false true j j).mpr (right.ordered j)
      simp only [LaminarTunnels, BelowTunnel, InsideTunnel, coordinateInterval, leftAt, rightAt]
      omega
    · intro i j hi hj a b
      have aBound := leftBound a i hi
      have bBound := rightBound b j hj
      rw [leftAt,rightAt]
      omega
    · intro j k parity a b
      simp only [linkCrosses, link, ← left_castSucc, ← left_succ, ← right_castSucc, ← right_succ, leftAt, rightAt]
      have starts : j.castSucc ≠ Fin.last m := by
        intro eq
        have value := congrArg Fin.val eq
        change j.val = m at value
        have := j.isLt
        omega
      have firstWall := leftBound a j.castSucc starts
      have rightWall := rightBound (b ^^ (word (rightCut m k)).switchWalls) k.succ (Fin.succ_ne_zero k)
      by_cases atPivot : k.castSucc = (0 : Fin (n+1))
      · have ends : j.succ ≠ Fin.last m := by
          intro eq
          have hj := congrArg Fin.val eq
          have hk := congrArg Fin.val atPivot
          change j.val + 1 = m at hj
          change k.val = 0 at hk
          change j.val % 2 = (m + k.val) % 2 at parity
          omega
        have secondWall := leftBound (a ^^ (word (leftCut n j)).switchWalls) j.succ ends
        have out := rightOutside b k.castSucc
        unfold Alternates
        omega
      · have secondWall := leftClosed (a ^^ (word (leftCut n j)).switchWalls) j.succ
        have out := rightBound b k.castSucc atPivot
        unfold Alternates
        omega
  obtain ⟨layout, compares⟩ := joined
  refine ⟨layout, fun positive exposed a => ?_⟩
  have lastAt : rightCol m (Fin.last n) = Fin.last (m+n) := Fin.ext rfl
  have notFirst : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro eq
    have value := congrArg Fin.val eq
    change 0 = n at value
    omega
  rcases exposed a with above | below
  · left
    intro i ne b
    have root := (rcmp true a 0 (Fin.last n)).mpr (above 0 notFirst true)
    have room : 2 * gap < rcoord (a, Fin.last n) := by simpa [rcoord,pivotCoord] using root
    apply (compares _ _).mpr
    rw [← lastAt]
    rcases col_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [leftAt,rightAt]
      exact (leftClosed b j).2.trans_lt room
    · exact (cmpR _ _ _ _).mpr (above j (fun eq => ne (eq ▸ lastAt)) b)
  · right
    intro i ne b
    have root := (rcmp a false (Fin.last n) 0).mpr (below 0 notFirst false)
    have room : rcoord (a, Fin.last n) < gap := by simpa [rcoord,pivotCoord] using root
    apply (compares _ _).mpr
    rw [← lastAt]
    rcases col_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [rightAt,leftAt]
      exact room.trans_le (leftClosed b j).1
    · exact (cmpR _ _ _ _).mpr (below j (fun eq => ne (eq ▸ lastAt)) b)


end Join


private theorem exposed_last_of_extremal {n : Nat} {first : Bool} {word : Fin n → Junction}
    {rank : Ranking (n+1)} (valid : ValidStack (Assignment.fromJunctions first word) rank)
    (extremal : ExtremalColumns rank) : ExposedColumn (TunnelWallOrder.ofStack valid) (Fin.last n) := by
  let layout := TunnelWallOrder.ofStack valid
  intro b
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

private theorem exists_exposed_last {n : Nat} (first : Bool) (word : Fin n → Junction)
    (noEast : ∀ j, word j ≠ .east) :
    ∃ layout : TunnelWallOrder first word, ExposedColumn layout (Fin.last n) := by
  obtain ⟨rank, valid, extremal⟩ := exists_extremalStack_of_no_east first word noEast
  exact ⟨TunnelWallOrder.ofStack valid, exposed_last_of_extremal valid extremal⟩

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

private def appendLetters (u v : List Junction) (j : Fin (u.length + v.length)) : Junction :=
  (u ++ v).get (Fin.cast List.length_append.symm j)

private theorem leftWord_appendLetters (u v : List Junction) : leftWord (appendLetters u v) = u.get := by
  funext j
  simp only [leftWord, appendLetters, List.get_eq_getElem, Fin.val_cast, leftCut, Fin.val_castAdd,
    List.getElem_append_left j.isLt]

private theorem rightWord_appendLetters (u v : List Junction) (j : Fin v.length) :
    rightWord (appendLetters u v) j = v.get j := by
  simp only [rightWord, appendLetters, List.get_eq_getElem, Fin.val_cast, rightCut, Fin.val_natAdd,
    List.getElem_append_right (Nat.le_add_right u.length j.val), Nat.add_sub_cancel_left]

/-- Two exposed terminal orders can be joined along the common
column when the right word is traversed in reverse. The joined
stack still exposes that column on both required pages. -/
theorem exists_layout_join_with_exposed_split {u v : List Junction} {first seam : Bool}
    (left : TunnelWallOrder first u.get) (right : TunnelWallOrder seam v.get)
    (leftFree : left.TerminalPageExposed) (rightFree : right.TerminalPageExposed) :
    ∃ layout : TunnelWallOrder first (u ++ reverseWord v).get, layout.SplitPageExposed := by
  let suffix := reverseWord v
  let word := appendLetters u suffix
  have l : ∃ layout : TunnelWallOrder first (leftWord word), layout.TerminalPageExposed := by
    rw [leftWord_appendLetters]
    exact ⟨left,leftFree⟩
  have rightRead : rightWord word = suffix.get := funext (rightWord_appendLetters u suffix)
  have r : ∃ layout : TunnelWallOrder (rightPhase first word) (rightWord word), layout.InitialPageExposed := by
    rw [rightRead]
    exact right.exists_initialPageExposed_reverseWord rightFree _
  obtain ⟨l,lf⟩ := l
  obtain ⟨r,rf⟩ := r
  obtain ⟨joined,free,_⟩ := exists_joined_at_exposed_pages l r lf rf
  have castSplit {k l : Nat} (eq : k = l) (labels : Fin l → Junction) (p : Fin (k+1))
      (layout : TunnelWallOrder first (fun i => labels (i.cast eq))) (free : layout.SplitPageExposedAt p) :
      ∃ out : TunnelWallOrder first labels, out.SplitPageExposedAt (p.cast (congrArg (·+1) eq)) := by
    subst l
    exact ⟨layout, free⟩
  exact castSplit List.length_append.symm (u ++ suffix).get _ joined free

/-- The exposed orders of the two factors give a static fold. -/
theorem flatFoldable_join_of_terminal_pages {u v : List Junction} {first seam : Bool}
    (left : TunnelWallOrder first u.get) (right : TunnelWallOrder seam v.get)
    (leftFree : left.TerminalPageExposed) (rightFree : right.TerminalPageExposed) :
    FlatFoldable (Assignment.fromJunctions first (u ++ reverseWord v).get) := by
  obtain ⟨joined,_⟩ := exists_layout_join_with_exposed_split left right leftFree rightFree
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨joined⟩

private theorem exists_layout_append_no_east_of_enclosing_terminal {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first u.get)
    (encloses : ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval layout.wallRank i)
      (wallInterval layout.wallRank (Fin.last u.length)))
    (noEast : .east ∉ v) :
    ∃ result : TunnelWallOrder first (u ++ v).get, v ≠ [] → ExposedColumn result (Fin.last (u ++ v).length) := by
  let word := appendLetters u v
  have leftRead : leftWord word = u.get := leftWord_appendLetters u v
  have rightRead (j : Fin v.length) : rightWord word j = v.get j := rightWord_appendLetters u v j
  have prepared : ∃ left : TunnelWallOrder first (leftWord word), ∀ i ≠ Fin.last u.length,
      InsideTunnel (wallInterval left.wallRank i) (wallInterval left.wallRank (Fin.last u.length)) := by
    rw [leftRead]
    exact ⟨layout, encloses⟩
  obtain ⟨left, leftEncloses⟩ := prepared
  obtain ⟨rank, valid, extremal⟩ :=
    exists_extremalStack_of_no_east (rightPhase first word) (rightWord word)
      (fun j eq => noEast ((rightRead j).symm.trans eq ▸ List.get_mem v j))
  let right := TunnelWallOrder.ofStack valid
  have free (i : Fin (v.length+1)) (ne : i ≠ 0) (a : Bool) :
      right.wallRank (a,i) < right.wallRank (false,0) ∨ right.wallRank (true,0) < right.wallRank (a,i) := by
    obtain ⟨r, ri⟩ := TunnelWallOrder.ofStack_wallRank_eq valid a i
    obtain ⟨lower, lo⟩ := TunnelWallOrder.ofStack_wallRank_eq valid false 0
    obtain ⟨upper, hi⟩ := TunnelWallOrder.ofStack_wallRank_eq valid true 0
    change right.wallRank (a,i) = rank (r,i) at ri
    change right.wallRank (false,0) = rank (lower,0) at lo
    change right.wallRank (true,0) = rank (upper,0) at hi
    have earlier : (0 : Fin (v.length+1)) < i := Fin.pos_iff_ne_zero.mpr ne
    rw [ri,lo,hi]
    rcases extremal (r,i) with before | after
    · exact Or.inr (before (upper,0) earlier)
    · exact Or.inl (after (lower,0) earlier)
  obtain ⟨joined, exposed⟩ := exists_joined_at_enclosing_terminal left right leftEncloses free
  have ready : ∃ layout : TunnelWallOrder first word, v ≠ [] → ExposedColumn layout (Fin.last (u.length+v.length)) :=
    ⟨joined, fun nonempty => exposed (List.length_pos_iff.mpr nonempty) (exposed_last_of_extremal valid extremal)⟩
  have castLayout {k l : Nat} (eq : k = l) (labels : Fin l → Junction) :
      (∃ layout : TunnelWallOrder first (fun i => labels (Fin.cast eq i)),
        v ≠ [] → ExposedColumn layout (Fin.last k)) ↔
      (∃ layout : TunnelWallOrder first labels, v ≠ [] → ExposedColumn layout (Fin.last l)) := by
    subst l
    rfl
  exact (castLayout _ _).mp ready

private theorem flatFoldable_append_no_west_of_exposed_terminal {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first u.get) (exposed : ExposedColumn layout (Fin.last u.length))
    (noWest : .west ∉ v) : FlatFoldable (Assignment.fromJunctions first (u ++ v).get) := by
  let word := appendLetters u v
  have prepared : ∃ left : TunnelWallOrder first (leftWord word), ExposedColumn left (Fin.last u.length) := by
    rw [leftWord_appendLetters]
    exact ⟨layout, exposed⟩
  obtain ⟨left, leftExposed⟩ := prepared
  obtain ⟨right, rightExposed⟩ := exists_exposed_first (rightPhase first word) (rightWord word)
    (fun j eq => noWest ((rightWord_appendLetters u v j).symm.trans eq ▸ List.get_mem v j))
  have folded := (flatFoldable_iff_tunnelWallOrder first word).mpr
    (exists_joined_at_peak left right leftExposed rightExposed)
  have castFoldable {k l : Nat} (eq : k = l) (labels : Fin l → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun i => labels (Fin.cast eq i))) ↔
        FlatFoldable (Assignment.fromJunctions first labels) := by
    subst l
    rfl
  exact (castFoldable _ _).mp folded

/-- An enclosing last tunnel admits any suffix with all west turns
before all east turns. -/
theorem flatFoldable_append_peak_of_enclosing_terminal {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first u.get)
    (encloses : ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval layout.wallRank i)
      (wallInterval layout.wallRank (Fin.last u.length)))
    (noValley : ¬ [.east, .west] <+ v) : FlatFoldable (Assignment.fromJunctions first (u ++ v).get) := by
  obtain ⟨ascends, descends, rfl, noEast, noWest⟩ := split_west_then_east noValley
  by_cases empty : ascends = []
  · subst ascends
    simp only [List.nil_append]
    apply flatFoldable_append_no_west_of_exposed_terminal layout ?_ noWest
    intro a
    cases a
    · exact Or.inr fun i ne b => by
        have ⟨lo, _⟩ := encloses i ne
        cases b
        · exact lo
        · exact lo.trans (layout.ordered i)
    · exact Or.inl fun i ne b => by
        have ⟨_, hi⟩ := encloses i ne
        cases b
        · exact (layout.ordered i).trans hi
        · exact hi
  · obtain ⟨result, exposed⟩ := exists_layout_append_no_east_of_enclosing_terminal layout encloses noEast
    have folded := flatFoldable_append_no_west_of_exposed_terminal result (exposed empty) noWest
    let foldable (w : List Junction) := FlatFoldable (Assignment.fromJunctions first w.get)
    change foldable _ at folded ⊢
    exact List.append_assoc u ascends descends ▸ folded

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

private theorem exists_exposed_first_of_reverseWord {w : List Junction}
    (exposed : ∀ seam, ∃ layout : TunnelWallOrder seam (reverseWord w).get,
      ExposedColumn layout (Fin.last (reverseWord w).length))
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, ExposedColumn layout 0 := by
  let r : Fin w.length → Junction := fun j => (w.get j.rev).reverseTurn
  let seam := tunnelPhase first w.get (Fin.last w.length)
  have read : (fun j : Fin w.length => (reverseWord w).get (j.cast (reverseWord_length w).symm)) = r := by
    funext j
    simp only [r,reverseWord,List.get_eq_getElem,List.getElem_map,List.getElem_reverse,Fin.val_rev]
    congr 2
    change w.length - 1 - j.val = w.length - (j.val + 1)
    omega
  have transported : ∃ layout : TunnelWallOrder seam r,
      ExposedColumn layout (Fin.last w.length) := by
    have castLayout {n m : Nat} (eq : n = m) (v : Fin n → Junction) :
        (∃ layout : TunnelWallOrder seam v, ExposedColumn layout (Fin.last n)) →
        ∃ layout : TunnelWallOrder seam (fun i : Fin m => v (i.cast eq.symm)), ExposedColumn layout (Fin.last m) := by
      subst m
      exact id
    rw [← read]
    exact castLayout (reverseWord_length w) _ (exposed seam)
  obtain ⟨layout, free⟩ := transported
  have phase : tunnelPhase seam r (Fin.last w.length) = first := by
    simpa [seam,r] using phase_reverse first w.get (Fin.last w.length)
  have letters : (fun j => (r (Fin.rev j)).reverseTurn) = w.get := by
    funext j
    simp only [r,Fin.rev_rev,Junction.reverseTurn_reverseTurn]
  have result : ∃ layout : TunnelWallOrder (tunnelPhase seam r (Fin.last w.length))
      (fun j => (r j.rev).reverseTurn), ExposedColumn layout 0 := by
    refine ⟨layout.reverse,?_⟩
    intro a
    have notLast (i : Fin (w.length+1)) (ne : i ≠ 0) : i.rev ≠ Fin.last w.length :=
      fun eq => ne (Fin.rev_injective (by simpa using eq))
    rcases free a with low | high
    · exact Or.inl (fun i ne b => by simpa [TunnelWallOrder.reverse] using low i.rev (notLast i ne) b)
    · exact Or.inr (fun i ne b => by simpa [TunnelWallOrder.reverse] using high i.rev (notLast i ne) b)
  rwa [phase,letters] at result

private theorem flatFoldable_join_of_exposed_last {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first u.get)
    (leftExposed : ExposedColumn layout (Fin.last u.length))
    (rightExposed : ∀ seam, ∃ layout : TunnelWallOrder seam v.get, ExposedColumn layout 0) :
    FlatFoldable (Assignment.fromJunctions first (u ++ v).get) := by
  let word := appendLetters u v
  have left : ∃ l : TunnelWallOrder first (leftWord word), ExposedColumn l (Fin.last u.length) := by
    rw [leftWord_appendLetters]
    exact ⟨layout,leftExposed⟩
  have rightRead : rightWord word = v.get := funext (rightWord_appendLetters u v)
  have right : ∃ r : TunnelWallOrder (rightPhase first word) (rightWord word), ExposedColumn r 0 := by
    rw [rightRead]
    exact rightExposed (rightPhase first word)
  obtain ⟨l,lFree⟩ := left
  obtain ⟨r,rFree⟩ := right
  have folded := (flatFoldable_iff_tunnelWallOrder first word).mpr
    (exists_joined_at_peak l r lFree rFree)
  have castFoldable {k l : Nat} (eq : k = l) (labels : Fin l → Junction) :
      FlatFoldable (Assignment.fromJunctions first (fun i => labels (Fin.cast eq i))) ↔
        FlatFoldable (Assignment.fromJunctions first labels) := by
    subst l
    rfl
  exact (castFoldable _ _).mp folded

private theorem exists_exposed_last_append_no_east {u suffix : List Junction} {seam : Bool}
    (stack : TunnelWallOrder seam u.get)
    (inside : ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval stack.wallRank i)
      (wallInterval stack.wallRank (Fin.last u.length))) (noEast : .east ∉ suffix) :
    ∃ layout : TunnelWallOrder seam (u ++ suffix).get, ExposedColumn layout (Fin.last (u ++ suffix).length) := by
  cases suffix with
  | nil =>
    rw [List.append_nil]
    refine ⟨stack,?_⟩
    intro b
    cases b
    · right
      intro i ne a
      have fit := inside i ne
      cases a
      · exact fit.1
      · exact fit.1.trans (stack.ordered i)
    · left
      intro i ne a
      have fit := inside i ne
      cases a
      · exact (stack.ordered i).trans fit.2
      · exact fit.2
  | cons a more =>
    obtain ⟨layout,free⟩ := exists_layout_append_no_east_of_enclosing_terminal stack inside noEast
    exact ⟨layout,free (List.cons_ne_nil _ _)⟩

private theorem terminal_page_of_exposed_last {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (free : ExposedColumn layout (Fin.last w.length)) :
    layout.TerminalPageExposed := by
  intro k side a b
  let e := link w.get k b
  have left : e.1.2 ≠ Fin.last w.length := Fin.castSucc_ne_last _
  have right : e.2.2 ≠ Fin.last w.length := by
    intro eq
    have index : k.val + 1 = w.length := congrArg Fin.val eq
    omega
  change ¬ TunnelWallOrder.BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val
    (layout.wallRank (a,Fin.last w.length)).val
  intro between
  rcases free a with lower | higher
  · exact between.elim (fun h => (lower _ right e.2.1).not_gt h.2)
      (fun h => (lower _ left e.1.1).not_gt h.2)
  · exact between.elim (fun h => (higher _ left e.1.1).not_gt h.1)
      (fun h => (higher _ right e.2.1).not_gt h.1)

/-- A terminal ray or west turn can be added outside a stack whose
terminal walls are exposed on the joining page. -/
private theorem exists_exposed_last_append_junction {u : List Junction} {j : Junction} {first : Bool}
    (stack : TunnelWallOrder first u.get) (free : stack.TerminalPageExposed) (noEast : j ≠ .east) :
    ∃ layout : TunnelWallOrder first (u ++ [j]).get, ExposedColumn layout (Fin.last (u ++ [j]).length) := by
  let letters := appendLetters u [j]
  have prepared : ∃ layout : TunnelWallOrder first (leftWord letters), layout.TerminalPageExposed := by
    rw [leftWord_appendLetters]
    exact ⟨stack,free⟩
  have noEastRight (k : Fin 1) : rightWord letters k ≠ .east := by
    rw [rightWord_appendLetters u [j] k]
    have eq : k = 0 := Fin.eq_zero k
    subst k
    exact noEast
  obtain ⟨right,extreme⟩ := exists_exposed_last (rightPhase first letters) (rightWord letters) noEastRight
  have initial : right.InitialPageExposed := by
    intro k parity
    have bound : k.val < 1 := k.isLt
    omega
  obtain ⟨left,leftFree⟩ := prepared
  obtain ⟨joined,_,endFree⟩ := exists_joined_at_exposed_pages left right leftFree initial
  have ready : ∃ layout : TunnelWallOrder first letters, ExposedColumn layout (Fin.last (u.length+1)) :=
    ⟨joined, endFree (by simp) extreme⟩
  have castLayout {k l : Nat} (eq : k = l) (labels : Fin l → Junction) :
      (∃ layout : TunnelWallOrder first (fun i => labels (Fin.cast eq i)),
        ExposedColumn layout (Fin.last k)) ↔
      (∃ layout : TunnelWallOrder first labels, ExposedColumn layout (Fin.last l)) := by
    subst l
    rfl
  exact (castLayout _ _).mp ready

/-- Terminal exposure is preserved by continuation through rays
and west turns. No containing terminal tunnel is needed. -/
theorem TunnelWallOrder.exists_layout_append_no_east_of_terminal_page
    {u suffix : List Junction} {first : Bool} (layout : TunnelWallOrder first u.get)
    (free : layout.TerminalPageExposed) (noEast : .east ∉ suffix) :
    ∃ result : TunnelWallOrder first (u ++ suffix).get, result.TerminalPageExposed := by
  induction suffix generalizing u with
  | nil =>
    rw [List.append_nil]
    exact ⟨layout,free⟩
  | cons j rest ih =>
    obtain ⟨head,outer⟩ := exists_exposed_last_append_junction layout free (fun eq => noEast (eq ▸ List.mem_cons_self))
    obtain ⟨result,resultFree⟩ := ih head (terminal_page_of_exposed_last head outer)
      (fun mem => noEast (List.mem_cons_of_mem _ mem))
    rw [show u ++ j :: rest = (u ++ [j]) ++ rest from (List.append_assoc u [j] rest).symm]
    exact ⟨result,resultFree⟩

/-- A stack with an enclosing terminal tunnel can be continued by rays
and west turns with the resulting terminal walls exposed to the next page. -/
theorem exists_layout_append_no_east_with_terminal_page {u suffix : List Junction} {first : Bool}
    (stack : TunnelWallOrder first u.get)
    (inside : ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval stack.wallRank i)
      (wallInterval stack.wallRank (Fin.last u.length))) (noEast : .east ∉ suffix) :
    ∃ layout : TunnelWallOrder first (u ++ suffix).get, layout.TerminalPageExposed := by
  obtain ⟨layout,free⟩ := exists_exposed_last_append_no_east stack inside noEast
  exact ⟨layout, terminal_page_of_exposed_last layout free⟩

/-- Join two stacks with enclosing final tunnels after reversing the
second stack. A connecting word can have rays and any sequence of west
turns followed by east turns. -/
theorem flatFoldable_join_of_enclosing_tunnels {u v : List Junction} {first : Bool}
    (layout : TunnelWallOrder first u.get)
    (leftEncloses : ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval layout.wallRank i)
      (wallInterval layout.wallRank (Fin.last u.length)))
    (middle : List Junction) (noValley : ¬ [.east,.west] <+ middle)
    (rightEncloses : ∀ seam, ∃ layout : TunnelWallOrder seam v.get, ∀ i ≠ Fin.last v.length,
      InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank (Fin.last v.length))) :
    FlatFoldable (Assignment.fromJunctions first ((u ++ middle) ++ reverseWord v).get) := by
  obtain ⟨up,down,rfl,noEast,noWest⟩ := GluingCandidate.split_west_then_east noValley
  let downRev := reverseWord down
  have backward : .east ∉ downRev := by
    intro mem
    obtain ⟨j,member,tag⟩ := List.mem_map.mp mem
    have eq : j = .west := by simpa only [Junction.reverseTurn_reverseTurn,show Junction.east.reverseTurn = .west from rfl] using congrArg Junction.reverseTurn tag
    exact noWest (eq ▸ List.mem_reverse.mp member)
  obtain ⟨l,free⟩ := exists_exposed_last_append_no_east layout leftEncloses noEast
  have extendRight (seam : Bool) :
      ∃ r : TunnelWallOrder seam (v ++ downRev).get, ExposedColumn r (Fin.last (v ++ downRev).length) := by
    obtain ⟨r,inside⟩ := rightEncloses seam
    exact exists_exposed_last_append_no_east r inside backward
  have reversed := flatFoldable_join_of_exposed_last l free
    (exists_exposed_first_of_reverseWord (w := reverseWord (v ++ downRev))
      (by rw [reverseWord_reverseWord]; exact extendRight))
  have read : (u ++ up) ++ reverseWord (v ++ downRev) = (u ++ (up ++ down)) ++ reverseWord v := by
    rw [reverseWord_append,show reverseWord downRev = down from reverseWord_reverseWord down]
    simp only [List.append_assoc]
  rw [read] at reversed
  exact reversed

end MapFolding
