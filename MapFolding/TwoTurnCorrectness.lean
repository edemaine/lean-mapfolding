import MapFolding.ValleyCorrectness
import MapFolding.EndpointReduction
import MapFolding.PeakStack

/-! The previously settled peak and cone cases and the valley
equivalence give full correctness whenever there are at most two turns. -/

namespace MapFolding.GluingCandidate

open List RayMatching

private theorem read_first_turn {w rest : List Junction} {turn : Junction}
    (read : w.filter (fun j => !j.switchWalls) = turn :: rest) :
    ∃ rays tail, w = rays ++ turn :: tail ∧
      (∀ j ∈ rays, j.switchWalls = true) ∧ tail.filter (fun j => !j.switchWalls) = rest := by
  induction w with
  | nil => simp at read
  | cons a w ih =>
    cases state : a.switchWalls
    · have parts : a = turn ∧ w.filter (fun j => !j.switchWalls) = rest := by
        simpa only [List.filter_cons, state, Bool.not_false, ↓reduceIte, List.cons.injEq] using read
      exact ⟨[], w, by rw [parts.1]; rfl, by simp, parts.2⟩
    · have tailRead : w.filter (fun j => !j.switchWalls) = turn :: rest := by
        simpa only [List.filter_cons, state, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using read
      obtain ⟨rays, tail, eq, all, follows⟩ := ih tailRead
      exact ⟨a :: rays, tail, congrArg (List.cons a) eq,
        fun j mem => (List.mem_cons.mp mem).elim (fun same => same.symm ▸ state) (all j), follows⟩

private theorem list_is_ray_labels {w : List Junction} (rays : ∀ j ∈ w, j.switchWalls = true) :
    ∃ xs : List Ray, w = valleyLabels xs := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨tail, eq⟩ := ih (fun j hj => rays j (List.mem_cons_of_mem _ hj))
    have ray := rays a List.mem_cons_self
    cases a
    · exact ⟨.north :: tail, congrArg (List.cons _) eq⟩
    · exact ⟨.south :: tail, congrArg (List.cons _) eq⟩
    · cases ray
    · cases ray

private theorem no_turn_in_ray_labels {rays : List Ray} {j : Junction} (turn : j.switchWalls = false) :
    j ∉ valleyLabels rays := by
  intro mem
  obtain ⟨r, _, eq⟩ := List.mem_map.mp mem
  cases r <;> subst j <;> cases turn

private theorem solveWordCached_iff_foldable_of_valley_or_terminal (first : Bool) (left middle right : List Ray) :
    let w := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let correct (w : List Junction) :=
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get)
  change correct _
  by_cases hasLeft : left = []
  · subst left
    let core := valleyLabels middle ++ [.west] ++ valleyLabels right
    have noEast : .east ∉ core := by
      simp only [core, List.mem_append, List.mem_singleton]
      rintro ((inMiddle | wrong) | inRight)
      · exact no_turn_in_ray_labels rfl inMiddle
      · cases wrong
      · exact no_turn_in_ray_labels rfl inRight
    have shape : valleyLabels [] ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels right =
        [.east] ++ (core ++ []) := by simp [core, valleyLabels, List.append_assoc]
    rw [shape]
    exact solveWordCached_iff_flatFoldable_of_cone_core first [.east] core [] (by simp) (by simp) (Or.inl noEast)
  by_cases hasRight : right = []
  · subst right
    let core := valleyLabels left ++ [.east] ++ valleyLabels middle
    have noWest : .west ∉ core := by
      simp only [core, List.mem_append, List.mem_singleton]
      rintro ((inLeft | wrong) | inMiddle)
      · exact no_turn_in_ray_labels rfl inLeft
      · cases wrong
      · exact no_turn_in_ray_labels rfl inMiddle
    have shape : valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++ valleyLabels [] =
        [] ++ (core ++ [.west]) := by simp [core, valleyLabels, List.append_assoc]
    rw [shape]
    exact solveWordCached_iff_flatFoldable_of_cone_core first [] core [.west] (by simp) (by simp) (Or.inr noWest)
  exact solveWordCached_iff_flatFoldable_valley first left middle right hasLeft hasRight

/-- The solver is correct on every word with at most two turns, including
when either of the turns lies at a word endpoint. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_two_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  by_cases valley : [.east,.west] <+ w
  · have filtered : [.east,.west] <+ w.filter (fun j => !j.switchWalls) := by
      simpa [Junction.switchWalls] using valley.filter (fun j => !j.switchWalls)
    have read : w.filter (fun j => !j.switchWalls) = [.east,.west] :=
      (filtered.eq_of_length_le (by simpa using few)).symm
    obtain ⟨left, tail, rfl, leftRays, tailRead⟩ := read_first_turn read
    obtain ⟨middle, right, rfl, middleRays, rightRead⟩ := read_first_turn tailRead
    have rightRays (j : Junction) (mem : j ∈ right) : j.switchWalls = true := by
      by_contra turn
      have keep : j ∈ right.filter (fun j => !j.switchWalls) := by
        simpa [List.mem_filter, mem] using turn
      rw [rightRead] at keep
      exact List.not_mem_nil keep
    obtain ⟨leftLabels,rfl⟩ := list_is_ray_labels leftRays
    obtain ⟨middleLabels,rfl⟩ := list_is_ray_labels middleRays
    obtain ⟨rightLabels,rfl⟩ := list_is_ray_labels rightRays
    let correct (word : List Junction) := solveWordCached word = true ↔ FlatFoldable (Assignment.fromJunctions first word.get)
    change correct _
    have shape : valleyLabels leftLabels ++ .east :: (valleyLabels middleLabels ++ .west :: valleyLabels rightLabels) =
      valleyLabels leftLabels ++ [.east] ++ valleyLabels middleLabels ++ [.west] ++ valleyLabels rightLabels := by
      simp [List.append_assoc]
    rw [shape]
    exact solveWordCached_iff_foldable_of_valley_or_terminal first leftLabels middleLabels rightLabels
  · exact solveWordCached_iff_flatFoldable_of_no_east_before_west first valley


/-- The public assignment solver decides every map encoded by a word
with at most two turns. -/
theorem solveAssignment_iff_flatFoldable_of_at_most_two_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) :
    solveAssignment (Assignment.fromJunctions first w.get) = true ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  simpa only [solveAssignment, Assignment.fromJunctions_junctions, List.map_get_finRange,
    Option.map_some, Option.getD_some] using solveWordCached_iff_flatFoldable_of_at_most_two_turns first w few

end MapFolding.GluingCandidate
