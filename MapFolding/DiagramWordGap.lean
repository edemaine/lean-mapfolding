import MapFolding.RayPairInsertion

/-! Every cut of the compass word occurs at a gap in its drawing. -/

namespace MapFolding.RayDiagram

open RayMatching IsolatedRayPair

private theorem exists_gap_at_prefix_length (runs : List Run) (nonempty : runs ≠ [])
    (index : Nat) (fits : index ≤ (word runs).length) :
    ∃ (past future : List Run) (r : Run) (pre post : List Mark),
      runs = past ++ r :: future ∧ r.marks = pre ++ post ∧
      (word (past ++ [{r with marks := []}]) ++ markWord pre).length = index := by
  induction runs generalizing index with
  | nil => exact (nonempty rfl).elim
  | cons run tail ih =>
    by_cases here : index ≤ run.marks.length
    · refine ⟨[],tail,run,run.marks.take index,run.marks.drop index,rfl,
        (List.take_append_drop index run.marks).symm,?_⟩
      simpa [word,markWord] using here
    · have nonemptyTail : tail ≠ [] := by
        rintro rfl
        exact here (by simpa [word] using fits)
      let skip := run.marks.length+1
      have connector : (nextTurn run tail).length = 1 := by
        cases tail with
        | nil => exact (nonemptyTail rfl).elim
        | cons => rfl
      have length : (word (run :: tail)).length = skip+(word tail).length := by
        change (markWord run.marks ++ nextTurn run tail ++ word tail).length = _
        simp only [List.length_append,markWord,List.length_map,connector,skip]
      have lower : skip ≤ index := Nat.succ_le_of_lt (Nat.lt_of_not_ge here)
      have inside : index-skip ≤ (word tail).length := by rw [length] at fits; omega
      obtain ⟨past,future,r,pre,post,aligned,marks,position⟩ := ih nonemptyTail _ inside
      refine ⟨run :: past,future,r,pre,post,by simp only [List.cons_append,← aligned],marks,?_⟩
      have turn : nextTurn run (past ++ [{r with marks := []}]) = nextTurn run tail := by
        rw [aligned]
        cases past <;> rfl
      change (markWord run.marks ++ nextTurn run (past ++ [{r with marks := []}]) ++
        word (past ++ [{r with marks := []}]) ++ markWord pre).length = index
      rw [turn]
      simp only [List.length_append,markWord,List.length_map,connector] at position ⊢
      dsimp only [skip] at lower position
      omega

/-- The two words on either side of a cut are the words on either side
of some split of a run's markers. This includes cuts next to a turn. -/
theorem exists_gap_at_word_split {runs : List Run} (nonempty : runs ≠ [])
    {left right : List Junction} (read : word runs = left ++ right) :
    ∃ (past future : List Run) (r : Run) (pre post : List Mark),
      runs = past ++ r :: future ∧ r.marks = pre ++ post ∧
      left = word (past ++ [{r with marks := []}]) ++ markWord pre ∧
      right = markWord post ++ nextTurn r future ++ word future := by
  have fits : left.length ≤ (word runs).length := by rw [read,List.length_append]; exact Nat.le_add_right _ _
  obtain ⟨past,future,r,pre,post,split,marks,size⟩ :=
    exists_gap_at_prefix_length runs nonempty left.length fits
  have combined :
      word runs = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++
        (markWord post ++ nextTurn r future ++ word future) := by
    rw [split,word_through_run,marks]
    simp only [markWord,List.map_append,List.append_assoc]
  obtain ⟨before,after⟩ := List.append_inj (read.symm.trans combined) size.symm
  exact ⟨past,future,r,pre,post,split,marks,before,after⟩


/-- Reading only the turn letters records the height comparisons at
successive connectors. -/
theorem word_filter_turns (runs : List Run) :
    (word runs).filter (fun j => !j.switchWalls) =
      (runs.zip runs.tail).map (fun (a,b) => if b.height < a.height then Junction.east else Junction.west) := by
  have noMark (marks : List Mark) : (markWord marks).filter (fun j => !j.switchWalls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    simp only
    split <;> simp [Junction.switchWalls]
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    change (markWord a.marks ++ nextTurn a rest ++ word rest).filter _ = _
    rw [List.filter_append,List.filter_append,noMark,List.nil_append,ih]
    cases rest with
    | nil => rfl
    | cons b tail =>
      have kept :
          (nextTurn a (b :: tail)).filter (fun j => !j.switchWalls) = nextTurn a (b :: tail) := by
        simp only [nextTurn]
        split <;> rfl
      rw [kept]
      rfl

end MapFolding.RayDiagram
