import MapFolding.GluingEncoding

/-! An explicit gluing tree for the ray diagram of `NENWS` in Algorithm.md.
The proof checks four candidates directly and lifts their tree to the full
dynamic program using `solveAt_of_selected_solution`. -/

namespace MapFolding.NenwsGluing

open GluingCandidate RayDiagram

def nenwsWord : List Junction := [.north, .east, .north, .west, .south]

/-- Layer ranks in the six-column counterexample to deleting a ray.
Rank 0 is the bottom of the stack. -/
def nenwsRanking : Ranking 6 := fun (row, col) =>
  if row = 0 then ([6, 7, 8, 5, 11, 0] : List (Fin 12)).get col
  else ([3, 10, 9, 4, 2, 1] : List (Fin 12)).get col

theorem nenws_validStack :
    ValidStack (Assignment.fromJunctions false nenwsWord.get) nenwsRanking :=
  (checkStack_iff (Assignment.fromJunctions false nenwsWord.get) nenwsRanking).mp (by decide)

def nenwsMiddle : Run := ⟨3, 0, 0, [(2, .north)]⟩

def nenwsDiagram : List Run :=
  [⟨1, 3, 1, [(2, .north)]⟩, nenwsMiddle, ⟨0, 5, 2, [(4, .south)]⟩]

theorem nenwsDiagram_word : word nenwsDiagram = nenwsWord := by decide

theorem nenwsDiagram_check : check nenwsDiagram = true := by decide

/-- The west turn at point `4` is leftmost (`x = 0`, rank `0`) and unbounded on both sides. -/
def nenwsWest : ExteriorCandidate 5 := ⟨4, 6, 6, 5⟩

/-- The finish at point `6` is rightmost (`x = 5`, rank `3`) and unbounded on both sides. -/
def nenwsFinish : ExteriorCandidate 5 := ⟨6, 9, 9, 5⟩

/-- East turn at point `2` (`x = 3`, rank `2`), upper contact gap `4` (`diff = +1`), unbounded below. -/
def nenwsEast : ExteriorCandidate 5 := ⟨2, 4, 8, 6⟩

/-- Start at point `0` (`x = 1`, rank `1`), upper contact gap `4` (`diff = 0`), lower contact gap `3`. -/
def nenwsStart : ExteriorCandidate 5 := ⟨0, 4, 3, 5⟩

/-- Bit `i` of each mask activates port `i`. In tree order the active sets are
`{1}`, `{0, 2}`, `{0, 2}` and `{2}`. All four coverage flags are true. -/
def nenwsCandidates : Array (Prepared nenwsWord 4) :=
  ([Prepared.withMask nenwsWord 4 nenwsWest true 2,
    Prepared.withMask nenwsWord 4 nenwsFinish true 5,
    Prepared.withMask nenwsWord 4 nenwsEast true 5,
    Prepared.withMask nenwsWord 4 nenwsStart true 4].filterMap id).toArray

/-- Direct witness that the four selected candidates form a valid gluing tree
`west (0) --(1,2)--> finish (1) --(0,2)--> east (2) --(0,2)--> start (3)`. -/
theorem nenwsCandidates_checked :
    HiddenTree.HasSolution (selectedOracles nenwsCandidates) := by
  let o := selectedOracles nenwsCandidates
  let west : Fin nenwsCandidates.size := ⟨0, by decide⟩
  let finish : Fin nenwsCandidates.size := ⟨1, by decide⟩
  let east : Fin nenwsCandidates.size := ⟨2, by decide⟩
  let start : Fin nenwsCandidates.size := ⟨3, by decide⟩
  refine ⟨west, by decide, fun p active => ?_⟩
  have eq : p = 1 := (show ∀ a, o.active west a = true → a = 1 by decide) p active
  subst p
  refine .join (u := finish) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun p other active => ?_)
  have eq : p = 0 :=
    (show ∀ a, a ≠ 2 → o.active finish a = true → a = 0 by decide) p other active
  subst p
  refine .join (u := east) (q := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨0, by decide, by decide⟩ (fun p other active => ?_)
  have eq : p = 0 :=
    (show ∀ a, a ≠ 2 → o.active east a = true → a = 0 by decide) p other active
  subst p
  exact .leaf (u := start) (q := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem nenws_gluing : solveAt nenwsWord 4 = true :=
  solveAt_of_selected_solution nenwsCandidates nenwsCandidates_checked

theorem nenwsDiagram_gluing : solveAt (word nenwsDiagram) 4 = true :=
  nenws_gluing

end MapFolding.NenwsGluing
