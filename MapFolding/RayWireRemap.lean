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

/-- Extend coordinates chosen on the finite inventory to a map on abscissas. -/
noncomputable def remapColumns (inventory : WireInventory runs) (column : Fin inventory.count → Nat)
    (x : Nat) : Nat := by
  classical
  exact if h : ∃ i, inventory.column i = x then column (Classical.choose h) else x

theorem remapColumns_at (inventory : WireInventory runs) (column : Fin inventory.count → Nat)
    (i : Fin inventory.count) : inventory.remapColumns column (inventory.column i) = column i := by
  unfold remapColumns
  split_ifs with existsIndex
  · exact congrArg column (inventory.distinct (Classical.choose_spec existsIndex))
  · exact (existsIndex ⟨i, rfl⟩).elim

/-- No active wire passes through the interior of this run. -/
def ClearAt (inventory : WireInventory runs) (r : Run) : Prop :=
  ∀ j, inventory.layout.Active j r.height → ¬ (r.left < inventory.column j ∧ inventory.column j < r.right)

/-- Straighten the three connectors through the two middle runs, with
one coordinate map on all old columns. -/
theorem exists_spliceMap (inventory : WireInventory runs)
    {a b c : Fin inventory.count} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {r s : Run} (rClear : inventory.ClearAt r) (sClear : inventory.ClearAt s)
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
    exists_columns_across_clear_runs inventory.layout inventory.column inventory.straight inventory.nonempty
      ab ac bc rClear sClear lowHigh aTop bLow bTop cLow rEnds sEnds
  let merges (i : Fin inventory.count) := i = a ∨ i = b ∨ i = c
  let representative (i : Fin inventory.count) := if merges i then a else i
  let remap := inventory.remapColumns (column ∘ representative)
  have remap_at (i : Fin inventory.count) : remap (inventory.column i) = column (representative i) :=
    inventory.remapColumns_at _ i
  have member (i : Fin inventory.count) :
      inventory.column i ∈ [inventory.column a, inventory.column b, inventory.column c] ↔ merges i := by
    simp [merges, inventory.distinct.eq_iff]
  have lower : inventory.layout.low a ≤ r.height := aTop ▸ inventory.nonempty a
  have upper : s.height ≤ inventory.layout.high c := cLow ▸ inventory.nonempty c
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

/-- Lengthen existing wires upwards and add downward probes at fresh columns.
The endpoints of actual connectors are kept fixed. -/
theorem exists_extension (inventory : WireInventory runs) (top : Fin inventory.count → Nat)
    (longer : ∀ i, inventory.layout.high i ≤ top i)
    (stations : ∀ i, inventory.column i ∈ stationAbscissas runs → top i = inventory.layout.high i)
    (probes : List (Nat × Nat)) (probeColumns : (probes.map Prod.fst).Nodup)
    (fresh : ∀ p ∈ probes, ∀ i, p.1 ≠ inventory.column i) :
    ∃ new : WireInventory runs,
      (∀ x y, new.ActiveAt x y ↔
        (∃ i, inventory.column i = x ∧ inventory.layout.low i ≤ y ∧ y ≤ top i) ∨
        ∃ p ∈ probes, p.1 = x ∧ y ≤ p.2) ∧
      (∀ j i, inventory.column i = new.column j → new.layout.high j = top i) ∧
      ∀ j p, p ∈ probes → p.1 = new.column j → new.layout.high j = p.2 := by
  let old (i : Fin inventory.count) : Fin (inventory.count + probes.length) := i.castAdd _
  let extra (i : Fin probes.length) : Fin (inventory.count + probes.length) := Fin.natAdd _ i
  let column : Fin (inventory.count + probes.length) → Nat :=
    Fin.addCases inventory.column (fun i => (probes.get i).1)
  let low : Fin (inventory.count + probes.length) → Nat :=
    Fin.addCases inventory.layout.low (fun _ => 0)
  let high : Fin (inventory.count + probes.length) → Nat :=
    Fin.addCases top (fun i => (probes.get i).2)
  have oldColumn (i) : column (old i) = inventory.column i := by simp [column, old]
  have oldLow (i) : low (old i) = inventory.layout.low i := by simp [low, old]
  have oldHigh (i) : high (old i) = top i := by simp [high, old]
  have extraColumn (i) : column (extra i) = (probes.get i).1 := by simp [column, extra]
  have extraLow (i) : low (extra i) = 0 := by simp [low, extra]
  have extraHigh (i) : high (extra i) = (probes.get i).2 := by simp [high, extra]
  have distinct : Function.Injective column := by
    intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        change column (old i) = column (old j) → _
        rw [oldColumn, oldColumn]
        exact fun eq => congrArg old (inventory.distinct eq)
      | right j =>
        change column (old i) = column (extra j) → _
        rw [oldColumn, extraColumn]
        exact fun eq => (fresh _ (List.get_mem probes j) i eq.symm).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        change column (extra i) = column (old j) → _
        rw [extraColumn, oldColumn]
        exact fun eq => (fresh _ (List.get_mem probes i) j eq).elim
      | right j =>
        change column (extra i) = column (extra j) → _
        rw [extraColumn, extraColumn]
        intro eq
        have read : (probes.map Prod.fst)[i.val]'(by simp [i.isLt]) =
            (probes.map Prod.fst)[j.val]'(by simp [j.isLt]) := by simpa using eq
        exact congrArg extra (Fin.ext (probeColumns.getElem_inj_iff.mp read))
  let layout : WireColumns.Layout (Fin (inventory.count + probes.length)) :=
    ⟨low, high, fun i _ => column i, fun ne _ _ _ _ eq => ne (distinct eq), fun _ _ _ _ _ _ _ _ lt => lt⟩
  have nonempty (i : Fin (inventory.count + probes.length)) : low i ≤ high i := by
    induction i using Fin.addCases with
    | left i =>
      change low (old i) ≤ high (old i)
      rw [oldLow, oldHigh]
      exact (inventory.nonempty i).trans (longer i)
    | right i =>
      change low (extra i) ≤ high (extra i)
      rw [extraLow]
      exact Nat.zero_le _
  have liftActive (i : Fin inventory.count) (y : Nat) (active : inventory.layout.Active i y) :
      layout.Active (old i) y := by
    change low (old i) ≤ y ∧ y ≤ high (old i)
    exact ⟨oldLow i ▸ active.1, oldHigh i ▸ active.2.trans (longer i)⟩
  refine ⟨⟨_, layout, column, fun _ _ => rfl, distinct, nonempty, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, col, active⟩ := inventory.start r hr
    exact ⟨old i, (oldColumn i).trans col, liftActive i _ active⟩
  · intro r hr
    obtain ⟨i, col, active⟩ := inventory.finish r hr
    exact ⟨old i, (oldColumn i).trans col, liftActive i _ active⟩
  · intro a b adj
    obtain ⟨i, col, lo, hi⟩ := inventory.connector a b adj
    have station : inventory.column i ∈ stationAbscissas runs := by
      rw [col, stationAbscissas]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.of_mem_zip adj).1)
    exact ⟨old i, (oldColumn i).trans col, (oldLow i).trans lo,
      (oldHigh i).trans ((stations i station).trans hi)⟩
  · intro r hr m hm
    obtain ⟨i, col, lo, hi⟩ := inventory.ray r hr m hm
    exact ⟨old i, (oldColumn i).trans col, (oldLow i).trans lo,
      show r.height ≤ high (old i) from oldHigh i ▸ hi.trans (longer i)⟩
  · intro x y
    change (∃ i, column i = x ∧ low i ≤ y ∧ y ≤ high i) ↔ _
    constructor
    · rintro ⟨i, read, lo, hi⟩
      induction i using Fin.addCases with
      | left i =>
        change column (old i) = x at read
        exact Or.inl ⟨i, (oldColumn i).symm.trans read, oldLow i ▸ lo, oldHigh i ▸ hi⟩
      | right i =>
        change column (extra i) = x at read
        exact Or.inr ⟨probes.get i, List.get_mem probes i, (extraColumn i).symm.trans read, extraHigh i ▸ hi⟩
    · rintro (⟨i, rfl, lo, hi⟩ | ⟨p, hp, rfl, hi⟩)
      · exact ⟨old i, oldColumn i, oldLow i ▸ lo, oldHigh i ▸ hi⟩
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨extra i, extraColumn i, extraLow i ▸ Nat.zero_le _, extraHigh i ▸ hi⟩

  · intro j i eq
    have atOld : old i = j := distinct ((oldColumn i).trans eq)
    change high j = top i
    exact atOld ▸ oldHigh i
  · intro j p hp eq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    have atExtra : extra i = j := distinct ((extraColumn i).trans eq)
    change high j = (probes.get i).2
    exact atExtra ▸ extraHigh i

end WireInventory
end MapFolding.RayDiagram
