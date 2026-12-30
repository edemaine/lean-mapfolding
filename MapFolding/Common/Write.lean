import MapFolding.Common.Input

/-! Row-major serialization, including grids with empty rows or columns. -/

namespace MapFolding.Common

private def rows {m n : Nat} (f : Fin m → Fin n → Bool) : List Bool :=
  List.ofFn fun k : Fin (m*n) =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro e
      have := k.isLt
      simp [e] at this)
    f ⟨k.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n m]; exact k.isLt)⟩
      ⟨k.val % n, Nat.mod_lt _ hn⟩

private theorem rows_length {m n : Nat} (f : Fin m → Fin n → Bool) :
    (rows f).length = m*n := List.length_ofFn

private theorem row_lt {m n : Nat} (i : Fin m) (j : Fin n) : i.val*n + j.val < m*n := by
  have h := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  omega

private theorem rows_get {m n : Nat} (f : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (rows f)[i.val*n + j.val]? = some (f i j) := by
  rw [rows, List.getElem?_ofFn, dite_eq_left (row_lt i j)]
  dsimp only
  congr 2 <;> apply Fin.ext <;> dsimp only
  · rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
      Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

def writeGrid {m n : Nat} (a : Assignment m n) : Input :=
  (n, rows (fun i j => a (.horizontal i j)) ++ rows (fun i j => a (.vertical i j)))

private theorem rows_eq_range {m n : Nat} {f : Fin m → Fin n → Bool}
    (g : Nat → Nat → Bool) (h : ∀ i j, f i j = g i.val j.val) :
    rows f = (List.range (m*n)).map (fun k => g (k/n) (k%n)) := by
  apply List.ext_getElem (by simp [rows_length])
  intro k hk _
  simp [rows, h]

/-- A machine can enumerate natural indices without manipulating dependent pairs. -/
theorem writeGrid_eq_range {m n : Nat} (a : Assignment m n)
    (south east : Nat → Nat → Bool)
    (hs : ∀ i j, a (.horizontal i j) = south i.val j.val)
    (he : ∀ i j, a (.vertical i j) = east i.val j.val) :
    writeGrid a = (n,
      (List.range ((m-1)*n)).map (fun k => south (k/n) (k%n)) ++
      (List.range (m*(n-1))).map (fun k => east (k/(n-1)) (k%(n-1)))) := by
  unfold writeGrid
  rw [rows_eq_range south hs, rows_eq_range east he]

theorem writeGrid_length {m n : Nat} (a : Assignment m n) :
    (writeGrid a).2.length = labelCount m n := by
  simp only [writeGrid, List.length_append, rows_length, labelCount]

theorem readGrid_writeGrid {m n : Nat} (a : Assignment m n) : readGrid m (writeGrid a) = a := by
  funext s
  cases s with
  | horizontal i j =>
    change Fin n at j
    simp only [readGrid, writeGrid]
    rw [List.getElem?_append_left (by rw [rows_length]; exact row_lt i j), rows_get]
    rfl
  | vertical i j =>
    change Fin (n - 1) at j
    simp only [readGrid, writeGrid, Nat.add_assoc]
    rw [List.getElem?_append_right (by rw [rows_length]; omega), rows_length,
      Nat.add_sub_cancel_left, rows_get]
    rfl

theorem language_writeGrid {m n : Nat} (hm : 0 < m) (hn : 0 < n) (a : Assignment m n) :
    language m (writeGrid a) ↔ FlatFoldable a := by
  exact ⟨fun h => readGrid_writeGrid a ▸ h.2.2.2,
    fun h => ⟨hm, hn, writeGrid_length a, by rw [readGrid_writeGrid]; exact h⟩⟩

end MapFolding.Common
