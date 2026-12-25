import MapFolding.TerminalValleyCorrectness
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

private theorem solveWordCached_iff_foldable_of_valley_or_terminal (first : Bool)
    (leading trailing : List Junction) (left middle right : List Ray)
    (leadingTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (trailingTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    let core := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    let w := leading ++ (core ++ trailing)
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let correct (w : List Junction) :=
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get)
  change correct _
  by_cases hasLeft : left = []
  · subst left
    let core := valleyLabels middle ++ [Junction.west] ++ valleyLabels right
    have noEast : .east ∉ core := by
      simp only [core, List.mem_append, List.mem_singleton]
      rintro ((inMiddle | wrong) | inRight)
      · exact no_turn_in_ray_labels rfl inMiddle
      · cases wrong
      · exact no_turn_in_ray_labels rfl inRight
    have shape : leading ++ ((valleyLabels [] ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) ++ trailing) =
        (leading ++ [Junction.east]) ++ (core ++ trailing) := by simp [core, valleyLabels, List.append_assoc]
    have turns (j : Junction) (mem : j ∈ leading ++ [.east]) : j = .east ∨ j = .west :=
      (List.mem_append.mp mem).elim (leadingTurns j) (fun h => Or.inl (List.mem_singleton.mp h))
    rw [shape]
    exact solveWordCached_iff_flatFoldable_of_cone_core first _ core trailing turns trailingTurns (Or.inl noEast)
  by_cases hasRight : right = []
  · subst right
    let core := valleyLabels left ++ [Junction.east] ++ valleyLabels middle
    have noWest : .west ∉ core := by
      simp only [core, List.mem_append, List.mem_singleton]
      rintro ((inLeft | wrong) | inMiddle)
      · exact no_turn_in_ray_labels rfl inLeft
      · cases wrong
      · exact no_turn_in_ray_labels rfl inMiddle
    have shape : leading ++ ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels []) ++ trailing) =
        leading ++ (core ++ ([Junction.west] ++ trailing)) := by simp [core, valleyLabels, List.append_assoc]
    have turns (j : Junction) (mem : j ∈ [.west] ++ trailing) : j = .east ∨ j = .west :=
      (List.mem_append.mp mem).elim (fun h => Or.inr (List.mem_singleton.mp h)) (trailingTurns j)
    rw [shape]
    exact solveWordCached_iff_flatFoldable_of_cone_core first leading core _ leadingTurns turns (Or.inr noWest)
  exact solveWordCached_iff_flatFoldable_of_valley_core first leading trailing left middle right
    hasLeft hasRight leadingTurns trailingTurns

/-- A word with one east turn and no other turn consists of two ray runs. -/
theorem exists_east_labels_of_at_most_one_turn (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 1) (east : .east ∈ w) :
    ∃ left right : List Ray, w = valleyLabels left ++ [Junction.east] ++ valleyLabels right := by
  have eastIn : .east ∈ w.filter (fun j => !j.switchWalls) := List.mem_filter.mpr ⟨east,rfl⟩
  have same : w.filter (fun j => !j.switchWalls) = [.east] :=
    ((List.singleton_sublist.mpr eastIn).eq_of_length_le few).symm
  obtain ⟨left,right,rfl,leftRays,read⟩ := read_first_turn same
  have rightRays (j : Junction) (mem : j ∈ right) : j.switchWalls = true := by
    by_contra turn
    have keep : j ∈ right.filter (fun j => !j.switchWalls) := by
      simpa [List.mem_filter,mem] using turn
    rw [read] at keep
    exact List.not_mem_nil keep
  obtain ⟨leftLabels,rfl⟩ := list_is_ray_labels leftRays
  obtain ⟨rightLabels,rfl⟩ := list_is_ray_labels rightRays
  exact ⟨leftLabels,rightLabels,by simp [List.append_assoc]⟩

/-- Reading the two turn labels determines the three intervening ray runs. -/
theorem exists_ray_runs_of_two_turns {w : List Junction} {turn₁ turn₂ : Junction}
    (read : w.filter (fun j => !j.switchWalls) = [turn₁,turn₂]) :
    ∃ left middle right : List Ray,
      w = valleyLabels left ++ [turn₁] ++ valleyLabels middle ++ [turn₂] ++ valleyLabels right := by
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
  exact ⟨leftLabels,middleLabels,rightLabels,by simp [List.append_assoc]⟩

/-- Reading three turns determines the four ray runs between and around them. -/
theorem exists_ray_runs_of_three_turns {w : List Junction} {a b c : Junction}
    (read : w.filter (fun j => !j.switchWalls) = [a,b,c]) :
    ∃ left before after right : List Ray,
      w = valleyLabels left ++ [a] ++ valleyLabels before ++ [b] ++
        valleyLabels after ++ [c] ++ valleyLabels right := by
  obtain ⟨left, tail, rfl, leftRays, tailRead⟩ := read_first_turn read
  obtain ⟨before, after, right, rfl⟩ := exists_ray_runs_of_two_turns tailRead
  obtain ⟨leftLabels, rfl⟩ := list_is_ray_labels leftRays
  exact ⟨leftLabels, before, after, right, by simp [List.append_assoc]⟩

/-- A word with at most two turns and an east turn before a west turn
has three ray runs separated by those two turns. -/
theorem exists_valley_labels_of_at_most_two_turns (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) (valley : [.east,.west] <+ w) :
    ∃ left middle right : List Ray,
      w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right := by
  have filtered : [.east,.west] <+ w.filter (fun j => !j.switchWalls) := by
    simpa [Junction.switchWalls] using valley.filter (fun j => !j.switchWalls)
  have read : w.filter (fun j => !j.switchWalls) = [.east,.west] :=
    (filtered.eq_of_length_le (by simpa using few)).symm
  exact exists_ray_runs_of_two_turns read

/-- A word with at most two turns and a west before an east is a
west-east peak between three ray runs. -/
theorem exists_peak_labels_of_at_most_two_turns (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) (peak : [.west,.east] <+ w) :
    ∃ left middle right : List Ray,
      w = valleyLabels left ++ [Junction.west] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels right := by
  have filtered : [.west,.east] <+ w.filter (fun j => !j.switchWalls) := by
    simpa [Junction.switchWalls] using peak.filter (fun j => !j.switchWalls)
  exact exists_ray_runs_of_two_turns ((filtered.eq_of_length_le (by simpa using few)).symm)

/-- The solver is correct when the core has at most two turns, with
any number of additional turns at either word endpoint. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_two_core_turns (first : Bool)
    (leading w trailing : List Junction) (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2)
    (leadingTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (trailingTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  by_cases valley : [.east,.west] <+ w
  · obtain ⟨left,middle,right,rfl⟩ := exists_valley_labels_of_at_most_two_turns w few valley
    exact solveWordCached_iff_foldable_of_valley_or_terminal first leading trailing left middle right
      leadingTurns trailingTurns
  · exact solveWordCached_iff_flatFoldable_of_peak_core first leading w trailing leadingTurns trailingTurns valley

/-- The solver is correct on every word with at most two turns. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_two_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let correct (u : List Junction) := solveWordCached u = true ↔ FlatFoldable (Assignment.fromJunctions first u.get)
  have result : correct ([] ++ (w ++ [])) :=
    solveWordCached_iff_flatFoldable_of_at_most_two_core_turns first [] w [] few (by simp) (by simp)
  rw [show ([] : List Junction) ++ (w ++ []) = w by simp] at result
  exact result


/-- The public assignment solver decides every map encoded by a word
with at most two turns. -/
theorem solveAssignment_iff_flatFoldable_of_at_most_two_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2) :
    solveAssignment (Assignment.fromJunctions first w.get) = true ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  simpa only [solveAssignment, Assignment.fromJunctions_junctions, List.map_get_finRange,
    Option.map_some, Option.getD_some] using solveWordCached_iff_flatFoldable_of_at_most_two_turns first w few

end MapFolding.GluingCandidate
