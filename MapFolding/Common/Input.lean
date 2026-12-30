import MapFolding.Common.Extend

/-! A fixed-height instance stores the width and a row-major sequence of
horizontal labels followed by a row-major sequence of vertical labels.
Dimensions count cells. We reject malformed lists and zero dimensions. -/

namespace MapFolding.Common

abbrev Input := Nat × List Bool

def labelCount (m n : Nat) := (m - 1) * n + m * (n - 1)

def readGrid (m : Nat) (x : Input) : Assignment m x.1
  | .horizontal i j => x.2[i.val * x.1 + j.val]?.getD false
  | .vertical i j => x.2[(m - 1) * x.1 + i.val * (x.1 - 1) + j.val]?.getD false

def language (m : Nat) (x : Input) : Prop :=
  0 < m ∧ 0 < x.1 ∧ x.2.length = labelCount m x.1 ∧ FlatFoldable (readGrid m x)

/-- Add an all-valley seam, retain all vertical labels and append a
complemented copy of the last row's vertical labels. -/
def pad (r : Nat) (x : Input) : Input :=
  (x.1, x.2.take (r*x.1) ++ List.replicate x.1 false ++ x.2.drop (r*x.1) ++
    (x.2.drop (r*x.1 + r*(x.1-1))).map Bool.not)

theorem pad_length (r : Nat) (x : Input) :
    (pad r x).2.length = labelCount (r + 2) x.1 ↔ x.2.length = labelCount (r + 1) x.1 := by
  simp only [pad, labelCount, List.length_append, List.length_take, List.length_replicate,
    List.length_drop, List.length_map, show r + 2 - 1 = r + 1 from rfl, Nat.add_sub_cancel, Nat.succ_mul]
  by_cases h : x.2.length ≤ r * x.1 + r * (x.1 - 1)
  · have h' := Nat.sub_eq_zero_of_le h
    rw [h']
    omega
  · constructor <;> intro eq <;> omega

private theorem row_bound {i m j n : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at this
  omega

theorem readGrid_pad (r : Nat) (x : Input) (valid : x.2.length = labelCount (r+1) x.1) :
    readGrid (r+2) (pad r x) = extend (readGrid (r+1) x) := by
  simp only [labelCount, Nat.add_sub_cancel, Nat.succ_mul] at valid
  change @Eq (Assignment (r+2) x.1) _ _
  funext s
  cases s with
  | horizontal i j =>
    change Fin x.1 at j
    simp only [readGrid, pad, extend]
    have bound := row_bound (m := r+1) i.isLt j.isLt
    rw [Nat.succ_mul] at bound
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop] <;> omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, List.length_take] <;> omega)]
    split
    · rename_i h
      have := row_bound h j.isLt
      rw [List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take, ite_eq_left this]
    · have eq : i.val = r := by omega
      rw [List.getElem?_append_right (by rw [List.length_take, eq]; omega),
        List.getElem?_replicate]
      split <;> rfl
  | vertical i j =>
    change Fin (x.1-1) at j
    simp only [readGrid, pad, extend, show r + 2 - 1 = r + 1 from rfl, Nat.add_sub_cancel, Nat.succ_mul]
    split
    · rename_i h
      have bound := row_bound h j.isLt
      rw [Nat.succ_mul] at bound
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop] <;> omega),
        List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, List.length_take] <;> omega), List.getElem?_drop]
      congr 2
      simp only [List.length_append, List.length_take, List.length_replicate]
      omega
    · have eq : i.val = r + 1 := by omega
      rw [eq, Nat.succ_mul, List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop] <;> omega),
        List.getElem?_map, List.getElem?_drop]
      simp only [List.length_append, List.length_drop, List.length_take, List.length_replicate]
      have last := j.isLt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.getD_some]
      congr 2
      omega

theorem pad_iff (r : Nat) (x : Input) :
    language (r+2) (pad r x) ↔ language (r+1) x := by
  unfold language
  change (0 < r+2 ∧ 0 < x.1 ∧ (pad r x).2.length = labelCount (r+2) x.1 ∧ _) ↔ _
  rw [pad_length]
  simp only [Nat.zero_lt_succ, true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro len
  rw [readGrid_pad r x len]
  exact flatFoldable_extend_iff _

end MapFolding.Common
