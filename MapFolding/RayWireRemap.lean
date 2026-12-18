import MapFolding.RayWireInventory

/-! A column reassignment after splicing three wires preserves the
order of every pair of wires active at a retained level. -/

namespace MapFolding.RayDiagram

namespace WireInventory

variable {runs : List Run}

/-- A column is occupied by an active wire at the indicated level. -/
def ActiveAt (inventory : WireInventory runs) (x y : Nat) : Prop :=
  ∃ i, inventory.column i = x ∧ inventory.layout.Active i y

theorem start_active {inventory : WireInventory runs} {r : Run} (mem : r ∈ runs) :
    inventory.ActiveAt r.start r.height := inventory.start r mem

theorem finish_active {inventory : WireInventory runs} {r : Run} (mem : r ∈ runs) :
    inventory.ActiveAt r.finish r.height := inventory.finish r mem

theorem ray_active_below {inventory : WireInventory runs} {r : Run} (mem : r ∈ runs)
    {m : RayMatching.Mark} (marked : m ∈ r.marks) {y : Nat} (below : y ≤ r.height) :
    inventory.ActiveAt m.1 y := by
  obtain ⟨i, coordinate, bottom, top⟩ := inventory.ray r mem m marked
  exact ⟨i, coordinate, bottom ▸ Nat.zero_le _, below.trans top⟩

theorem turn_active {inventory : WireInventory runs} {a b : Run}
    (adj : (a, b) ∈ runs.zip runs.tail) {y : Nat}
    (low : min a.height b.height ≤ y) (high : y ≤ max a.height b.height) :
    inventory.ActiveAt a.finish y := by
  obtain ⟨i, coordinate, bottom, top⟩ := inventory.connector a b adj
  exact ⟨i, coordinate, ⟨bottom.symm ▸ low, top.symm ▸ high⟩⟩

/-- The new column map coalesces exactly the selected columns among all
used columns, and retains the horizontal order on every retained level. -/
structure SpliceMap (inventory : WireInventory runs) (merged : List Nat)
    (firstRemoved secondRemoved : Nat) where
  column : Nat → Nat
  equality : ∀ i j : Fin inventory.count, column (inventory.column i) = column (inventory.column j) ↔
    inventory.column i = inventory.column j ∨
      inventory.column i ∈ merged ∧ inventory.column j ∈ merged
  order : ∀ {x y level}, level ≠ firstRemoved → level ≠ secondRemoved →
    inventory.ActiveAt x level → inventory.ActiveAt y level → (column x < column y ↔ x < y)

theorem SpliceMap.le_order {inventory : WireInventory runs} {merged : List Nat} {lo hi : Nat}
    (map : SpliceMap inventory merged lo hi) {x y level : Nat}
    (lower : level ≠ lo) (upper : level ≠ hi) (a : inventory.ActiveAt x level)
    (b : inventory.ActiveAt y level) : map.column x ≤ map.column y ↔ x ≤ y := by
  rw [← Nat.not_lt, ← Nat.not_lt, map.order lower upper b a]

/-- Straighten the three connectors through the two unmarked middle
runs, with one coordinate map on all old columns. -/
theorem exists_spliceMap (inventory : WireInventory runs) (checked : check runs = true)
    {a b c : Fin inventory.count} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {r s : Run} (rMem : r ∈ runs) (sMem : s ∈ runs) (rEmpty : r.marks = []) (sEmpty : s.marks = [])
    (lowHigh : r.height < s.height)
    (aTop : inventory.layout.high a = r.height) (bLow : inventory.layout.low b = r.height)
    (bTop : inventory.layout.high b = s.height) (cLow : inventory.layout.low c = s.height)
    (rEnds : (inventory.column a = r.start ∧ inventory.column b = r.finish) ∨
      (inventory.column a = r.finish ∧ inventory.column b = r.start))
    (sEnds : (inventory.column b = s.start ∧ inventory.column c = s.finish) ∨
      (inventory.column b = s.finish ∧ inventory.column c = s.start)) :
    Nonempty (SpliceMap inventory [inventory.column a, inventory.column b, inventory.column c] r.height s.height) := by
  classical
  obtain ⟨column, inj, _, retained, spliced⟩ :=
    exists_columns_across_unmarked_runs inventory.layout inventory.column checked inventory.straight inventory.supported
      ab ac bc rMem sMem rEmpty sEmpty lowHigh aTop bLow bTop cLow rEnds sEnds
  let merges (i : Fin inventory.count) := i = a ∨ i = b ∨ i = c
  let representative (i : Fin inventory.count) := if merges i then a else i
  let remap (x : Nat) : Nat :=
    if existsIndex : ∃ i, inventory.column i = x then column (representative (Classical.choose existsIndex)) else x
  have remap_at (i : Fin inventory.count) : remap (inventory.column i) = column (representative i) := by
    unfold remap
    split_ifs with haveIndex
    · congr 2
      exact inventory.distinct (Classical.choose_spec haveIndex)
    · exact (haveIndex ⟨i, rfl⟩).elim
  have member (i : Fin inventory.count) :
      inventory.column i ∈ [inventory.column a, inventory.column b, inventory.column c] ↔ merges i := by
    simp [merges, inventory.distinct.eq_iff]
  have lower : inventory.layout.low a ≤ r.height := aTop ▸ (inventory.supported a).low_le_high
  have upper : s.height ≤ inventory.layout.high c := cLow ▸ (inventory.supported c).low_le_high
  have selection {i : Fin inventory.count} {y : Nat} (hy₁ : y ≠ r.height) (hy₂ : y ≠ s.height)
      (hint : merges i) (active : inventory.layout.Active i y) :
      inventory.layout.low a ≤ y ∧ y ≤ inventory.layout.high c ∧
      inventory.column i =
        (if y ≤ r.height then inventory.column a else if y ≤ s.height then inventory.column b else inventory.column c) := by
    rcases hint with rfl | rfl | rfl
    · have lo := active.1
      have hi := aTop ▸ active.2
      simp [hi, lo, hi.trans (lowHigh.le.trans upper)]
    · have lo := bLow ▸ active.1
      have hi := bTop ▸ active.2
      have above : ¬ y ≤ r.height := by omega
      simp [above, hi, lower.trans lo, hi.trans upper]
    · have lo := cLow ▸ active.1
      have hi := active.2
      have aboveR : ¬ y ≤ r.height := by omega
      have aboveS : ¬ y ≤ s.height := by omega
      simp [aboveR, aboveS, hi, lower.trans (lowHigh.le.trans lo)]
  have mixed {i j : Fin inventory.count} {y : Nat} (notR : y ≠ r.height) (notS : y ≠ s.height)
      (iGroup : merges i) (jOther : ¬ merges j) (ia : inventory.layout.Active i y)
      (ja : inventory.layout.Active j y) :
      remap (inventory.column i) < remap (inventory.column j) ↔ inventory.column i < inventory.column j := by
    obtain ⟨lo, hi, eq⟩ := selection notR notS iGroup ia
    rw [remap_at, remap_at, show representative i = a by simp [representative, iGroup],
      show representative j = j by simp [representative, jOther], eq]
    exact spliced j y (fun he => jOther (Or.inl he)) (fun he => jOther (Or.inr (Or.inl he)))
      (fun he => jOther (Or.inr (Or.inr he))) ja lo hi
  refine ⟨⟨remap, ?_, ?_⟩⟩
  · intro i j
    rw [remap_at, remap_at, inj.eq_iff, member, member, inventory.distinct.eq_iff]
    by_cases hi : merges i <;> by_cases hj : merges j
    · simp [representative, hi, hj]
    · have ax : a ≠ j := fun eq => hj (Or.inl eq.symm)
      have ix : i ≠ j := fun eq => hj (eq ▸ hi)
      simp [representative, hi, hj, ax, ix]
    · have ax : i ≠ a := fun eq => hi (Or.inl eq)
      have ix : i ≠ j := fun eq => hi (eq.symm ▸ hj)
      simp [representative, hi, hj, ax, ix]
    · simp [representative, hi, hj]
  · rintro x y level notR notS ⟨i, rfl, ia⟩ ⟨j, rfl, ja⟩
    by_cases iGroup : merges i <;> by_cases jGroup : merges j
    · have same := (selection notR notS iGroup ia).2.2.trans (selection notR notS jGroup ja).2.2.symm
      simp [same]
    · exact mixed notR notS iGroup jGroup ia ja
    · have ne : inventory.column j ≠ inventory.column i :=
        fun eq => iGroup ((inventory.distinct eq).subst jGroup)
      have remapNe : remap (inventory.column j) ≠ remap (inventory.column i) := by
        rw [remap_at, remap_at]
        simp only [representative, jGroup, iGroup, ↓reduceIte]
        exact fun h => iGroup (Or.inl (inj h.symm))
      have order := mixed notR notS jGroup iGroup ja ia
      omega
    · rw [remap_at, remap_at]
      simp only [representative, iGroup, jGroup, ↓reduceIte]
      exact retained i j level
        (fun h => iGroup (Or.inl h)) (fun h => iGroup (Or.inr (Or.inl h))) (fun h => iGroup (Or.inr (Or.inr h)))
        (fun h => jGroup (Or.inl h)) (fun h => jGroup (Or.inr (Or.inl h))) (fun h => jGroup (Or.inr (Or.inr h))) ia ja

end WireInventory
end MapFolding.RayDiagram
