import MapFolding.ValleyObstruction

/-! The ray-bounded valley is the only obstruction through four junctions. -/

namespace MapFolding.GluingCandidate

private def peakRank (first : Bool) (left right : Junction) : Ranking 5 := fun (row, col) =>
  let word : List Junction := [left, .west, .east, right]
  let swapLeft := first ^^ (left == .south)
  let swapRight := (!first) ^^ (right == .south)
  let lows : List (Fin 10) :=
    [if swapLeft then 3 else 1, if swapLeft then 1 else 3, 0,
      if swapRight then 7 else 5, if swapRight then 5 else 7]
  let highs : List (Fin 10) :=
    [if swapLeft then 4 else 2, if swapLeft then 2 else 4, 9,
      if swapRight then 8 else 6, if swapRight then 6 else 8]
  if (row == 0) == tunnelPhase first word.get col then lows.get col else highs.get col

/-- A west-east peak with a ray at each end folds. The two ray pairs
occupy disjoint layer blocks inside the middle tunnel. -/
theorem flatFoldable_of_ray_west_east_ray (first : Bool) {left right : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true) :
    FlatFoldable (Assignment.fromJunctions first ([left, .west, .east, right] : List Junction).get) := by
  refine ⟨peakRank first left right, (checkStack_iff _ _).mp ?_⟩
  cases left <;> cases right <;> simp [Junction.switchWalls] at leftRay rightRay
  all_goals cases first <;> decide

/-- The two outer runs can have disjoint spans, with an uncovered
interval between them beneath the unmarked middle run. -/
theorem solveWordCached_of_ray_west_east_ray {left right : Junction}
    (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true) :
    solveWordCached [left, .west, .east, right] = true := by
  let runs : List RayDiagram.Run :=
    [⟨6, 8, 0, [(7, if left = .north then .north else .south)]⟩, ⟨8, 0, 2, []⟩,
      ⟨0, 2, 1, [(1, if right = .north then .north else .south)]⟩]
  apply (AcceptedGap.solveWordCached_iff_diagram _).mpr
  refine ⟨runs, ?_, ?_⟩ <;>
    cases left <;> cases right <;> simp [Junction.switchWalls] at leftRay rightRay
  all_goals decide

private theorem short_ray_ends {w : List Junction} (length : w.length ≤ 4)
    (leftRay : w.head?.any Junction.switchWalls = true) (rightRay : w.getLast?.any Junction.switchWalls = true)
    (east : .east ∈ w) (west : .west ∈ w) :
    ∃ left right, left.switchWalls = true ∧ right.switchWalls = true ∧
      (w = [left, .east, .west, right] ∨ w = [left, .west, .east, right]) := by
  rcases w with _ | ⟨left, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  · simp at east
  · have ray : left.switchWalls = true := by simpa using leftRay
    have eq : .east = left := by simpa using east
    simp [← eq, Junction.switchWalls] at ray
  · have leftSwitch : left.switchWalls = true := by simpa using leftRay
    have rightSwitch : b.switchWalls = true := by simpa using rightRay
    simp only [List.mem_cons, List.not_mem_nil, or_false] at east
    rcases east with eq | eq <;> simp [← eq, Junction.switchWalls] at leftSwitch rightSwitch
  · have leftSwitch : left.switchWalls = true := by simpa using leftRay
    have rightSwitch : c.switchWalls = true := by simpa using rightRay
    simp only [List.mem_cons, List.not_mem_nil, or_false] at east west
    rcases east with eq | eq | eq
    · simp [← eq, Junction.switchWalls] at leftSwitch
    · rcases west with eq' | eq' | eq'
      · simp [← eq', Junction.switchWalls] at leftSwitch
      · exact Junction.east.noConfusion (eq.trans eq'.symm)
      · simp [← eq', Junction.switchWalls] at rightSwitch
    · simp [← eq, Junction.switchWalls] at rightSwitch
  · have nil : tail = [] := List.length_eq_zero_iff.mp (by simp at length; omega)
    subst tail
    have leftSwitch : left.switchWalls = true := by simpa using leftRay
    have rightSwitch : d.switchWalls = true := by simpa using rightRay
    have turn_mem {j : Junction} (turn : j.switchWalls = false) (mem : j ∈ [left, b, c, d]) :
        b = j ∨ c = j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with eq | eq | eq | eq
      · exact (Bool.false_ne_true (turn.symm.trans (eq ▸ leftSwitch))).elim
      · exact Or.inl eq.symm
      · exact Or.inr eq.symm
      · exact (Bool.false_ne_true (turn.symm.trans (eq ▸ rightSwitch))).elim
    refine ⟨left, d, leftSwitch, rightSwitch, ?_⟩
    rcases turn_mem (j := .east) rfl east with rfl | rfl <;>
      rcases turn_mem (j := .west) rfl west with eq | eq <;> simp_all

private theorem isTurn {j : Junction} (notRay : j.switchWalls ≠ true) : j = .east ∨ j = .west := by
  cases j <;> simp [Junction.switchWalls] at notRay ⊢

private theorem short_fold_and_accept (first : Bool) (w : List Junction) (length : w.length ≤ 4)
    (unobstructed : ¬ EastWestBetweenRays w) :
    FlatFoldable (Assignment.fromJunctions first w.get) ∧ solveWordCached w = true := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_cases east : .east ∈ w
    · by_cases west : .west ∈ w
      · by_cases leftRay : w.head?.any Junction.switchWalls = true
        · by_cases rightRay : w.getLast?.any Junction.switchWalls = true
          · obtain ⟨l, r, rl, rr, rfl | rfl⟩ := short_ray_ends length leftRay rightRay east west
            · exact (unobstructed ⟨0, by simp, rl, rfl, rfl, rr⟩).elim
            · exact ⟨flatFoldable_of_ray_west_east_ray first rl rr, solveWordCached_of_ray_west_east_ray rl rr⟩
          · have nonempty : w ≠ [] := by rintro rfl; simp at east
            let last := w.getLast nonempty
            have read : w.getLast? = some last := List.getLast?_eq_some_getLast nonempty
            have split : w.dropLast ++ [last] = w := List.dropLast_append_getLast nonempty
            have shorter : w.dropLast.length < w.length := by
              have size := congrArg List.length split
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at size
              omega
            have turns : ∀ j ∈ [last], j = .east ∨ j = .west := by
              intro j mem
              have eq := List.mem_singleton.mp mem
              subst j
              exact isTurn (fun ray => rightRay (by simp [read, ray]))
            have ⟨folded, accepted⟩ := ih w.dropLast shorter (by omega) (fun ⟨i, bound, _⟩ => by omega)
            rw [← split]
            exact ⟨(flatFoldable_iff_append_terminal_turns first _ _ turns).mpr folded,
              solveWordCached_append_turns accepted turns⟩
        · cases w with
          | nil => simp at east
          | cons head tail =>
            have turn : head = .east ∨ head = .west := isTurn (by simpa using leftRay)
            have turns : ∀ j ∈ [head], j = .east ∨ j = .west := by simpa
            have size : tail.length < (head :: tail).length := by simp
            have ⟨folded, accepted⟩ := ih tail size (by omega) (fun ⟨i, bound, _⟩ => by omega)
            exact ⟨(flatFoldable_iff_prepend_terminal_turns first _ _ turns).mpr folded,
              solveWordCached_prepend_turns accepted turns⟩
      · have accepted := solveWordCached_of_no_west w west
        exact ⟨(solveWordCached_iff_flatFoldable_of_no_west w first west).mp accepted, accepted⟩
    · exact ⟨flatFoldable_of_no_east first w.get (fun j eq => east (eq ▸ List.get_mem w j)),
        solveWordCached_of_no_east w east⟩

/-- Through four junctions, rejection is exactly the ray-bounded east-west
obstruction. -/
theorem solveWordCached_eq_false_iff_of_length_le_four (w : List Junction) (length : w.length ≤ 4) :
    solveWordCached w = false ↔ EastWestBetweenRays w := by
  refine ⟨fun rejected => ?_, solveWordCached_reject_eastWestBetweenRays⟩
  by_contra clear
  exact Bool.false_ne_true (rejected.symm.trans (short_fold_and_accept false w length clear).2)

/-- The cached ray-diagram solver decides static flat foldability on
all words through four junctions, for either first seam. -/
theorem solveWordCached_iff_flatFoldable_of_length_le_four (first : Bool) (w : List Junction)
    (length : w.length ≤ 4) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  by_cases obstruction : EastWestBetweenRays w
  · rw [solveWordCached_reject_eastWestBetweenRays obstruction]
    exact ⟨fun h => (Bool.false_ne_true h).elim, fun folded => (obstruction.not_flatFoldable first folded).elim⟩
  · obtain ⟨folded, accepted⟩ := short_fold_and_accept first w length obstruction
    exact ⟨fun _ => folded, fun _ => accepted⟩

/-- If the core has at most four junctions, adding leading and trailing
turns preserves and reflects acceptance by the cached solver. -/
theorem solveWordCached_eq_of_short_core (leading w trailing : List Junction) (length : w.length ≤ 4)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = solveWordCached w := by
  cases h : solveWordCached w
  · have obstruction : EastWestBetweenRays w := (solveWordCached_eq_false_iff_of_length_le_four w length).mp h
    exact solveWordCached_reject_eastWestBetweenRays (EastWestBetweenRays.in_context obstruction leading trailing)
  · exact solveWordCached_prepend_turns (solveWordCached_append_turns h rightTurns) leftTurns

/-- Correctness extends to any number of turns at either end of a core
with at most four junctions. -/
theorem solveWordCached_iff_flatFoldable_of_short_core (first : Bool) (leading w trailing : List Junction)
    (length : w.length ≤ 4) (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  rw [solveWordCached_eq_of_short_core leading w trailing length leftTurns rightTurns,
    flatFoldable_iff_prepend_terminal_turns first leading (w ++ trailing) leftTurns,
    flatFoldable_iff_append_terminal_turns first w trailing rightTurns]
  exact solveWordCached_iff_flatFoldable_of_length_le_four first w length

/-- Both remaining correctness obligations may assume that the word has
at least five junctions and avoids a ray-bounded east-west pair. -/
theorem solveAssignment_correct_iff_of_long_unobstructed_words :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    (∀ w : List Junction, 4 < w.length → ¬ EastWestBetweenRays w →
      (∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true) →
      FlatFoldable (Assignment.fromJunctions false w.get)) ∧
    (∀ w : List Junction, 4 < w.length → ¬ EastWestBetweenRays w →
      w.head?.any Junction.switchWalls = true → w.getLast?.any Junction.switchWalls = true →
      .east ∈ w → .west ∈ w → FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  rw [solveAssignment_correct_iff_without_eastWestBetweenRays]
  refine ⟨fun ⟨sound, complete⟩ => ⟨fun w _ => sound w, fun w _ => complete w⟩, ?_⟩
  rintro ⟨sound, complete⟩
  constructor
  · intro w unobstructed diagram
    by_cases length : w.length ≤ 4
    · exact (short_fold_and_accept false w length unobstructed).1
    · exact sound w (Nat.lt_of_not_ge length) unobstructed diagram
  · intro w unobstructed firstRay lastRay east west folded
    by_cases length : w.length ≤ 4
    · exact (short_fold_and_accept false w length unobstructed).2
    · exact complete w (Nat.lt_of_not_ge length) unobstructed firstRay lastRay east west folded

end MapFolding.GluingCandidate
