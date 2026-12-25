import MapFolding.FastSearch
import MapFolding.Correctness

/-! Correctness and structural properties of `Preprocess.trim`, which strips
leading and trailing turns from a compass word. -/

namespace MapFolding.GluingCandidate.Preprocess

private theorem dropTurns_spec (w : List Junction) :
    ∃ leading, w = leading ++ dropTurns w ∧
      (∀ j ∈ leading, j = .east ∨ j = .west) ∧
      (dropTurns w = [] ∨ (dropTurns w).head?.any Junction.switchWalls = true) := by
  induction w with
  | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, Or.inl rfl⟩
  | cons j rest ih =>
    cases j with
    | north =>
      exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim,
        Or.inr (by simp [dropTurns, Junction.switchWalls])⟩
    | south =>
      exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim,
        Or.inr (by simp [dropTurns, Junction.switchWalls])⟩
    | east =>
      obtain ⟨leading, heq, hturns, hhead⟩ := ih
      refine ⟨.east :: leading, ?_, ?_, ?_⟩
      · simpa [dropTurns, Junction.switchWalls] using congrArg (.east :: ·) heq
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inl rfl
        · exact hturns k hk'
      · simpa [dropTurns, Junction.switchWalls] using hhead
    | west =>
      obtain ⟨leading, heq, hturns, hhead⟩ := ih
      refine ⟨.west :: leading, ?_, ?_, ?_⟩
      · simpa [dropTurns, Junction.switchWalls] using congrArg (.west :: ·) heq
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inr rfl
        · exact hturns k hk'
      · simpa [dropTurns, Junction.switchWalls] using hhead

private theorem trim_decomp (w : List Junction) :
    ∃ leading trailing,
      w = leading ++ (trim w ++ trailing) ∧
      (∀ j ∈ leading, j = .east ∨ j = .west) ∧
      (∀ j ∈ trailing, j = .east ∨ j = .west) ∧
      (dropTurns w = trim w ++ trailing) ∧
      (dropTurns w = [] ∨ (dropTurns w).head?.any Junction.switchWalls = true) ∧
      (dropTurns (dropTurns w).reverse = [] ∨
        (dropTurns (dropTurns w).reverse).head?.any Junction.switchWalls = true) := by
  obtain ⟨leading, hw, hlead, hhead1⟩ := dropTurns_spec w
  obtain ⟨trailingRev, hrev, htrailRev, hhead2⟩ := dropTurns_spec (dropTurns w).reverse
  have hmid : dropTurns w = trim w ++ trailingRev.reverse := by
    have := congrArg List.reverse hrev
    simpa [trim, List.reverse_reverse, List.reverse_append] using this
  refine ⟨leading, trailingRev.reverse, hw.trans (congrArg (leading ++ ·) hmid),
    hlead, ?_, hmid, hhead1, hhead2⟩
  intro j hj
  exact htrailRev j (List.mem_reverse.mp hj)

/-- Stripping leading and trailing turns preserves `solveWordCached`. -/
theorem trim_eq (w : List Junction) : solveWordCached (trim w) = solveWordCached w := by
  obtain ⟨leading, trailing, hw, hlead, htrail, _, _, _⟩ := trim_decomp w
  have h1 := flatFoldable_iff_prepend_terminal_turns false leading (trim w ++ trailing) hlead
  have h2 := flatFoldable_iff_append_terminal_turns false (trim w) trailing htrail
  rw [← hw] at h1
  apply Bool.eq_iff_iff.mpr
  rw [solveWordCached_iff_flatFoldable false, solveWordCached_iff_flatFoldable false]
  exact (h1.trans h2).symm

/-- A nonempty trimmed word starts and ends with a ray. -/
theorem trim_rays (w : List Junction) :
    trim w = [] ∨
      ((trim w).head?.any Junction.switchWalls = true ∧
        (trim w).getLast?.any Junction.switchWalls = true) := by
  obtain ⟨_, trailing, _, _, _, hmid, hhead1, hhead2⟩ := trim_decomp w
  cases ht : trim w with
  | nil => exact Or.inl rfl
  | cons a rest =>
    right
    constructor
    · have hne : dropTurns w ≠ [] := by
        rw [hmid, ht]
        simp
      have h1 := hhead1.resolve_left hne
      simpa [hmid, ht] using h1
    · have hne : dropTurns (dropTurns w).reverse ≠ [] := by
        intro hnil
        have : trim w = [] := by simp [trim, hnil]
        rw [ht] at this
        contradiction
      have h2 := hhead2.resolve_left hne
      rw [← ht]
      simpa [trim, List.getLast?_reverse] using h2

/-- Trimming preserves the absence of equal consecutive turns. -/
theorem trim_reduced {w : List Junction} (h : TurnContraction.NoEqualTurnPair w) :
    TurnContraction.NoEqualTurnPair (trim w) := by
  obtain ⟨leading, trailing, hw, _, _, _, _, _⟩ := trim_decomp w
  rintro ⟨l, r, east, htrim⟩
  apply h
  refine ⟨leading ++ l, r ++ trailing, east, ?_⟩
  rw [hw, htrim]
  simp [List.append_assoc]

end MapFolding.GluingCandidate.Preprocess
