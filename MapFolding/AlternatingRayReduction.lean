import MapFolding.AlternatingRayRun
import MapFolding.AlternatingRayInsertion

/-! The stack contraction and checked reinsertion shorten the
completeness problem when one alternating run is sufficiently long. -/

namespace MapFolding

open RayMatching RayDiagram AlternatingRayContraction TurnSubdivision

private theorem ray_letter_at (ray : Ray) (n j : Nat) (h : j < n) :
    ((alternatingRayWord ray n)[j]'(by simpa using h)).switchWalls = true := by
  induction n generalizing j ray with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases ray <;> rfl
    | succ j => exact ih ray.reflectRows j (by omega)

private theorem next_alternating_letter (ray : Ray) (n j : Nat) (h : j + 1 < n) :
    (alternatingRayWord ray n)[j + 1]'(by simpa using h) =
      ((alternatingRayWord ray n)[j]'(by rw [alternatingRayWord_length]; omega)).reflectRows := by
  induction n generalizing j ray with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases n with
      | zero => omega
      | succ n => cases ray <;> rfl
    | succ j => exact ih ray.reflectRows j (by omega)

private theorem alternating_prefix (ray : Ray) (n : Nat) :
    ∃ tail : List Junction, tail.length = 2 ∧
      alternatingRayWord ray (n + 2) = alternatingRayWord ray n ++ tail := by
  induction n generalizing ray with
  | zero => exact ⟨_, alternatingRayWord_length ray 2, rfl⟩
  | succ n ih =>
    obtain ⟨tail, length, reads⟩ := ih ray.reflectRows
    exact ⟨tail, length, congrArg (fun l => (if ray = .north then Junction.north else Junction.south) :: l) reads⟩

private theorem contract_inserted_pair (left pair right : List Junction)
    (large : 0 < left.length) (two : pair.length = 2)
    (len : (left ++ right).length + 2 = (left ++ pair ++ right).length)
    (p : Fin (left ++ right).length) (position : p.val = left.length - 1) :
    contract (fun j => (left ++ pair ++ right).get (j.cast len)) p = (left ++ right).get := by
  funext j
  have bound := j.isLt
  by_cases before : j.val < left.length
  · have keep : (keepCut p j).val = j.val := by
      simp [keepCut, show j.val ≤ p.val by omega]
    have inLeft : j.val < (left ++ pair).length := by simp; omega
    simp only [contract, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, keep,
      List.getElem_append_left before, List.getElem_append_left inLeft]
  · have past : left.length ≤ j.val := by omega
    have keep : (keepCut p j).val = j.val + 2 := by
      simp [keepCut, show ¬ j.val ≤ p.val by omega]
    have after : (left ++ pair).length ≤ j.val + 2 := by simp [two, past]
    have same : j.val + 2 - (left ++ pair).length = j.val - left.length := by simp [two]
    simp only [contract, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, keep,
      List.getElem_append_right past, List.getElem_append_right after, same]

private theorem layout_cast {m k : Nat} {first : Bool} (len : m = k) (word : Fin k → Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first word)) :
    Nonempty (TunnelWallOrder first (fun i => word (i.cast len))) := by
  subst k
  exact (flatFoldable_iff_tunnelWallOrder first _).mp folded

/-- A stack for a sufficiently long alternating factor yields a stack
for the exact compass word obtained by removing its last two rays. -/
theorem flatFoldable_shorten_alternating_rays (first : Bool) (leading trailing : List Junction)
    (ray : Ray) (n : Nat) (many : 2 * (leading.length + trailing.length) < (n + 1) / 2)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (leading ++ alternatingRayWord ray (n + 2) ++ trailing).get)) :
    FlatFoldable (Assignment.fromJunctions first (leading ++ alternatingRayWord ray n ++ trailing).get) := by
  let short := leading ++ alternatingRayWord ray n ++ trailing
  let long := leading ++ alternatingRayWord ray (n + 2) ++ trailing
  have shortLen : short.length = leading.length + n + trailing.length := by simp [short, Nat.add_assoc]
  have longLen : short.length + 2 = long.length := by simp [short, long]; omega
  let word (i : Fin (short.length + 2)) := long.get (i.cast longLen)
  obtain ⟨layout⟩ := layout_cast longLen long.get folded
  have reads (i : Fin (short.length + 2)) (lo : leading.length ≤ i.val)
      (hi : i.val < leading.length + (n + 2)) :
      word i = (alternatingRayWord ray (n + 2))[i.val - leading.length]'(by
        rw [alternatingRayWord_length]; omega) := by
    have inLeft : i.val < (leading ++ alternatingRayWord ray (n + 2)).length := by
      simpa only [List.length_append, alternatingRayWord_length] using hi
    simp only [word, long, List.get_eq_getElem, Fin.val_cast, List.getElem_append_left inLeft,
      List.getElem_append_right lo]
  have run : AlternatingRun word leading.length (n + 2) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j lo hi
      rw [reads j lo hi]
      exact ray_letter_at ray (n + 2) (j.val - leading.length) (by omega)
    · intro j lo hi
      have next : leading.length ≤ j.val + 1 := by omega
      rw [reads _ next hi, reads j lo (by omega)]
      have diff : j.val + 1 - leading.length = j.val - leading.length + 1 := by omega
      simpa only [diff] using next_alternating_letter ray (n + 2) (j.val - leading.length) (by omega)
  let pivot : Fin short.length := ⟨leading.length + n - 1, by omega⟩
  have many' : 2 * (short.length + 2 - (n + 2)) < (n + 2 - 1) / 2 := by omega
  have contracted := flatFoldable_contract_long_run layout run many' (p := pivot)
    (by dsimp [pivot]; omega) (by dsimp [pivot]; omega)
  suffices exactWord : contract word pivot = short.get by
    rwa [exactWord] at contracted
  obtain ⟨pair, two, eq⟩ := alternating_prefix ray n
  let left := leading ++ alternatingRayWord ray n
  have eqLong : long = left ++ pair ++ trailing := by
    simp only [long, left, eq, List.append_assoc]
  have len : (left ++ trailing).length + 2 = (left ++ pair ++ trailing).length :=
    longLen.trans (congrArg List.length eqLong)
  have sameWord : word = fun i => (left ++ pair ++ trailing).get (i.cast len) := by
    funext i
    simp only [word, List.get_eq_getElem, Fin.val_cast]
    exact List.getElem_of_eq eqLong (by have := i.isLt; omega)
  rw [sameWord]
  apply contract_inserted_pair left pair trailing (by simp [left]; omega) two len pivot
  simp [pivot, left]

/-- A word contains an alternating factor with more disjoint internal
tunnel pairs than there are walls outside the factor. -/
def HasLongAlternatingRayRun (w : List Junction) : Prop :=
  ∃ (leading trailing : List Junction) (ray : Ray) (length : Nat),
    w = leading ++ alternatingRayWord ray (length + 2) ++ trailing ∧
      2 * (leading.length + trailing.length) < (length + 1) / 2

/-- On a foldable word with ray endpoints, a long alternating factor
provides a shorter foldable word. Acceptance of the shorter word
implies acceptance of the original word. -/
theorem HasLongAlternatingRayRun.exists_shorter {w : List Junction} {first : Bool}
    (run : HasLongAlternatingRayRun w) (lastRay : w.getLast?.any Junction.switchWalls = true)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    ∃ short : List Junction, short.length < w.length ∧ short.head? = w.head? ∧
      short.getLast?.any Junction.switchWalls = true ∧
      FlatFoldable (Assignment.fromJunctions first short.get) ∧
      (GluingCandidate.solveWordCached short = true → GluingCandidate.solveWordCached w = true) := by
  obtain ⟨leading, trailing, ray, n, rfl, bound⟩ := run
  have large : 0 < n := by omega
  let short := leading ++ alternatingRayWord ray n ++ trailing
  have last : short.getLast?.any Junction.switchWalls = true := by
    cases trailing with
    | nil =>
      have nonempty : alternatingRayWord ray n ≠ [] := by
        intro empty
        have eq := alternatingRayWord_length ray n
        rw [empty, List.length_nil] at eq
        omega
      simp only [short, List.append_nil, List.getLast?_append_of_ne_nil _ nonempty]
      cases atEnd : (alternatingRayWord ray n).getLast? with
      | none => exact (nonempty (List.getLast?_eq_none_iff.mp atEnd)).elim
      | some j =>
        obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (List.mem_of_getLast? atEnd)
        change j.switchWalls = true
        rw [← eq]
        exact ray_letter_at ray n i (by simpa using hi)
    | cons t rest =>
      simpa only [short, List.getLast?_append_cons] using lastRay
  have head : short.head? = (leading ++ alternatingRayWord ray (n + 2) ++ trailing).head? := by
    cases leading <;> cases n <;> first | omega | rfl
  exact ⟨short, by simp [short], head, last,
    flatFoldable_shorten_alternating_rays first leading trailing ray n bound folded,
    solveWordCached_extend_alternating_rays leading trailing ray n (by omega)⟩

end MapFolding
