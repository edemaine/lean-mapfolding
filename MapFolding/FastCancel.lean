import MapFolding.FastSearch
import MapFolding.Correctness

/-! Soundness of adjacent equal-turn cancellation (`Preprocess.cancel`):
it produces a word with no consecutive equal turns while preserving the
result of `solveWordCached`. -/

namespace MapFolding.GluingCandidate.Preprocess

private theorem push_reduced (j : Junction) {s : List Junction}
    (hs : TurnContraction.NoEqualTurnPair s) :
    TurnContraction.NoEqualTurnPair (push j s) := by
  cases s with
  | nil =>
    rintro ⟨leading, trailing, east, heq⟩
    have hlen := congrArg List.length heq
    simp [push] at hlen
    omega
  | cons k t =>
    simp only [push]
    split
    · rintro ⟨leading, trailing, east, rfl⟩
      exact hs ⟨k :: leading, trailing, east, rfl⟩
    · rename_i h
      rintro ⟨leading, trailing, east, heq⟩
      cases leading with
      | nil =>
        cases east <;> simp at heq
        · rcases heq with ⟨rfl, rfl, rfl⟩
          simp [Junction.switchWalls] at h
        · rcases heq with ⟨rfl, rfl, rfl⟩
          simp [Junction.switchWalls] at h
      | cons l ls =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hs ⟨ls, trailing, east, heq.2⟩

theorem cancel_reduced (w : List Junction) :
    TurnContraction.NoEqualTurnPair (cancel w) := by
  induction w with
  | nil =>
    rintro ⟨leading, trailing, east, heq⟩
    have hlen := congrArg List.length heq
    simp [cancel] at hlen
  | cons j t ih =>
    exact push_reduced j ih

private theorem solveWordCached_turn_pair (leading trailing : List Junction) (east : Bool) :
    solveWordCached (leading ++ (if east then .east else .west) ::
      (if east then .east else .west) :: trailing) =
    solveWordCached (leading ++ trailing) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    exact (solveWordCached_iff_flatFoldable false _).mpr
      (TurnContraction.flatFoldable_contract_turn_pair false leading trailing east
        ((solveWordCached_iff_flatFoldable false _).mp yes))
  · exact solveWordCached_insert_turn_pair leading trailing east

private theorem solveWordCached_push (leading : List Junction) (j : Junction)
    (s : List Junction) :
    solveWordCached (leading ++ push j s) = solveWordCached (leading ++ j :: s) := by
  cases s with
  | nil => rfl
  | cons k t =>
    simp only [push]
    split
    · rename_i h
      cases j <;> cases k <;> simp [Junction.switchWalls] at h
      · exact (solveWordCached_turn_pair leading t true).symm
      · exact (solveWordCached_turn_pair leading t false).symm
    · rfl

private theorem cancel_eq_aux (leading w : List Junction) :
    solveWordCached (leading ++ cancel w) = solveWordCached (leading ++ w) := by
  induction w generalizing leading with
  | nil => rfl
  | cons j t ih =>
    change solveWordCached (leading ++ push j (cancel t)) = solveWordCached (leading ++ j :: t)
    rw [solveWordCached_push]
    simpa [List.append_assoc] using ih (leading ++ [j])

theorem cancel_eq (w : List Junction) :
    solveWordCached (cancel w) = solveWordCached w :=
  cancel_eq_aux [] w

end MapFolding.GluingCandidate.Preprocess
