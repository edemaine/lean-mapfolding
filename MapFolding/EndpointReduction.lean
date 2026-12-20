import MapFolding.ConeDiagram
import MapFolding.ForestStack
import MapFolding.TerminalTurn

/-! Reduce completeness of the cached search for static stacks to
words with two ray endpoints and both kinds of turn. -/

namespace MapFolding.GluingCandidate

/-- A checked witness with a highest final run admits every suffix
consisting of north and south rays. -/
theorem solveWordCached_append_rays_of_highest_finish {pre : List RayDiagram.Run} {r : RayDiagram.Run}
    (checked : RayDiagram.check (pre ++ [r]) = true)
    (highest : ∀ s ∈ pre, s.height < r.height) (labels : List RayMatching.Ray) :
    solveWordCached (RayDiagram.word (pre ++ [r]) ++
      labels.map (fun label => if label = .north then Junction.north else .south)) = true := by
  obtain ⟨before, last, valid, read, _⟩ := RayDiagram.check_append_rays_of_highest_finish checked highest labels
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨before ++ [last], read, valid⟩

/-- A prefix of an accepted highest final run remains accepted after
deleting its trailing rays. -/
theorem solveWordCached_prefix_of_highest_finish
    {pre : List RayDiagram.Run} {r : RayDiagram.Run} {keep drop : List RayMatching.Mark}
    (checked : RayDiagram.check (pre ++ [r]) = true)
    (highest : ∀ s ∈ pre, s.height ≤ r.height) (marks : r.marks = keep ++ drop) :
    ∃ w, solveWordCached w = true ∧ RayDiagram.word (pre ++ [r]) = w ++
      drop.map (fun m => if m.2 = .north then Junction.north else .south) := by
  obtain ⟨valid,read⟩ := RayDiagram.check_trim_rays_of_highest_finish checked highest marks
  exact ⟨_,(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨_,rfl,valid⟩,read⟩

/-- An uncovered terminal gap lets the solver delete an exposed
suffix of ray labels while keeping the remaining run endpoints. -/
theorem solveWordCached_prefix_of_exposed_final_rays
    {pre : List RayDiagram.Run} {r : RayDiagram.Run} {keep drop : List RayMatching.Mark} {lo hi : Nat}
    (checked : RayDiagram.check (pre ++ [r]) = true) (marks : r.marks = keep ++ drop)
    (exposed : ∀ m ∈ drop, ∀ s ∈ pre, r.height < s.height → s.covers m.1 = false)
    (terminal : (lo,hi) ∈ r.segments) (atFinish : lo = r.finish ∨ hi = r.finish)
    (uncovered : RayDiagram.constrained (pre ++ [r]) r lo hi = false) :
    ∃ w, solveWordCached w = true ∧ RayDiagram.word (pre ++ [r]) = w ++
      drop.map (fun m => if m.2 = .north then Junction.north else Junction.south) := by
  obtain ⟨valid,read⟩ := RayDiagram.check_trim_exposed_rays_of_uncovered_finish
    checked marks exposed terminal atFinish uncovered
  exact ⟨_,(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨_,rfl,valid⟩,read⟩

private theorem noEast_reverseWord {w : List Junction} (noWest : .west ∉ w) :
    .east ∉ reverseWord w := by
  intro mem
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  have turn : j = .west := by cases j <;> simp [Junction.reverseTurn] at eq ⊢
  exact noWest (turn ▸ List.mem_reverse.mp hj)

/-- Reversing the no-west case reduces it to the no-east cone. -/
theorem solveWordCached_iff_flatFoldable_of_no_west (w : List Junction)
    (first : Bool) (noWest : .west ∉ w) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [← solveWordCached_reverseWord w, flatFoldable_iff_reverseWord first w]
  exact solveWordCached_iff_flatFoldable_of_no_east _ first (noEast_reverseWord noWest)

/-- Every word without a west turn admits a checked diagram by reversal. -/
theorem solveWordCached_of_no_west (w : List Junction) (noWest : .west ∉ w) :
    solveWordCached w = true := by
  rw [← solveWordCached_reverseWord w]
  exact solveWordCached_of_no_east _ (noEast_reverseWord noWest)

/-- The cone cases extend to words with any number of turns before and
after a block that is missing one of the two turn labels. -/
theorem solveWordCached_iff_flatFoldable_of_cone_core (first : Bool) (leading w trailing : List Junction)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west)
    (cone : .east ∉ w ∨ .west ∉ w) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  have core : solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
    rcases cone with noEast | noWest
    · exact ⟨solveWordCached_of_no_east w noEast,
        flatFoldable_of_no_east first w.get (fun j eq => noEast (eq ▸ List.get_mem w j))⟩
    · have accepted := solveWordCached_of_no_west w noWest
      exact ⟨accepted, (solveWordCached_iff_flatFoldable_of_no_west w first noWest).mp accepted⟩
  refine ⟨fun _ => ?_, fun _ => solveWordCached_prepend_turns
    (solveWordCached_append_turns core.1 rightTurns) leftTurns⟩
  exact ((flatFoldable_iff_prepend_terminal_turns first leading (w ++ trailing) leftTurns).trans
    (flatFoldable_iff_append_terminal_turns first w trailing rightTurns)).mpr core.2

private theorem turn_of_not_ray {j : Junction} (notRay : j.switchWalls ≠ true) :
    j = .east ∨ j = .west := by
  cases j <;> simp [Junction.switchWalls] at notRay ⊢

/-- Restricting completeness to ray endpoints uses only words no longer
than the input word. -/
theorem solveWordCached_complete_of_ray_endpoint_cases_at_most (first : Bool) (w : List Junction)
    (core : ∀ u : List Junction, u.length ≤ w.length → u.head?.any Junction.switchWalls = true →
      u.getLast?.any Junction.switchWalls = true → .east ∈ u → .west ∈ u →
      FlatFoldable (Assignment.fromJunctions first u.get) → solveWordCached u = true)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) : solveWordCached w = true := by
  revert core folded
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    intro core folded
    by_cases east : .east ∈ w
    · by_cases west : .west ∈ w
      · by_cases firstRay : w.head?.any Junction.switchWalls = true
        · by_cases lastRay : w.getLast?.any Junction.switchWalls = true
          · exact core w le_rfl firstRay lastRay east west folded
          · have nonempty : w ≠ [] := by rintro rfl; simp at east
            let last := w.getLast nonempty
            have read : w.getLast? = some last := List.getLast?_eq_some_getLast nonempty
            have eq : w.dropLast ++ [last] = w := List.dropLast_append_getLast nonempty
            have shorter : w.dropLast.length < w.length := by
              have size := congrArg List.length eq
              simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at size
              omega
            have turn : last = .east ∨ last = .west :=
              turn_of_not_ray (fun ray => lastRay (by simp [read, ray]))
            rw [← eq] at folded ⊢
            exact solveWordCached_append_turns
              (ih w.dropLast shorter (fun u len => core u (len.trans shorter.le))
                ((flatFoldable_iff_append_terminal_turns first _ _ (by simpa)).mp folded))
              (by simpa)
        · cases w with
          | nil => simp at east
          | cons head tail =>
            have turn : head = .east ∨ head = .west := turn_of_not_ray (by simpa using firstRay)
            have allTurns : ∀ j ∈ [head], j = .east ∨ j = .west := by
              intro j mem
              simpa [List.mem_singleton.mp mem] using turn
            change solveWordCached ([head] ++ tail) = true
            exact solveWordCached_prepend_turns
              (ih tail (Nat.lt_succ_self _) (fun u len => core u (len.trans (Nat.le_succ _)))
                ((flatFoldable_iff_prepend_terminal_turns first _ _ allTurns).mp folded))
              allTurns
      · exact (solveWordCached_iff_flatFoldable_of_no_west w first west).mpr folded
    · exact solveWordCached_of_no_east w east

/-- To show every statically foldable word is accepted, it suffices to
prove acceptance for statically foldable words that start and end with
an N or S marker and contain both an E and a W. -/
theorem solveWordCached_complete_iff_ray_endpoints (first : Bool) :
    (∀ w : List Junction,
      FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true) ↔
    (∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true) := by
  exact ⟨fun all w _ _ _ _ => all w, fun core w =>
    solveWordCached_complete_of_ray_endpoint_cases_at_most first w (fun u _ => core u)⟩

private theorem flatFoldable_iff_junctions {n : Nat} {mv : Assignment (n + 1)} {w : List Junction}
    (decoded : mv.junctions = some w) : FlatFoldable mv ↔ FlatFoldable (Assignment.fromJunctions false w.get) := by
  let letters (j : Fin n) := ((mv.incident j).junction).getD .north
  have reads (j : Fin n) : (mv.incident j).junction = some (letters j) := by
    have success := List.exists_mapM_eq_some_iff.mp ⟨w, decoded⟩
    obtain ⟨label, eq⟩ := success j (List.mem_finRange j)
    simp [letters, eq]
  have rebuilt : mv.junctions = some ((List.finRange n).map letters) :=
    congrArg Assignment.junctions (Assignment.fromJunctions_encode mv letters reads).symm |>.trans
      (Assignment.fromJunctions_junctions _ _)
  have wordEq := Option.some.inj (decoded.symm.trans rebuilt)
  have size : w.length = n := by simp [wordEq]
  have get (j : Fin n) : w.get (j.cast size.symm) = letters j := by
    simp [wordEq, List.get_eq_getElem]
  have castFoldable (m : Nat) (equal : w.length = m) :
      FlatFoldable (Assignment.fromJunctions false w.get) ↔
        FlatFoldable (Assignment.fromJunctions false (fun j : Fin m => w.get (j.cast equal.symm))) := by
    subst m
    rfl
  exact (flatFoldable_iff_word mv letters reads).trans (by simpa only [get] using (castFoldable n size).symm)

/-- Map-level soundness is equivalent to soundness on compass words
whose first seam is fixed to valley. -/
theorem solveAssignment_sound_iff_word :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    (∀ w : List Junction, solveWordCached w = true → FlatFoldable (Assignment.fromJunctions false w.get)) := by
  constructor
  · intro sound w solved
    exact sound _ (by simpa [solveAssignment, List.map_get_finRange] using solved)
  · intro sound n mv solved
    cases decoded : mv.junctions with
    | none => simp [solveAssignment, decoded] at solved
    | some w =>
      have accepted : solveWordCached w = true := by simpa [solveAssignment, decoded] using solved
      exact (flatFoldable_iff_junctions decoded).mpr (sound w accepted)

/-- The same completeness reduction applies to fully labeled maps.
The word case can fix the first seam to valley. -/
theorem solveAssignment_complete_iff_ray_endpoints :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    (∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  rw [← solveWordCached_complete_iff_ray_endpoints false]
  constructor
  · intro complete w folded
    simpa [solveAssignment, List.map_get_finRange] using
      complete (Assignment.fromJunctions false w.get) folded
  · intro complete n mv folded
    obtain ⟨rank, valid⟩ := folded
    obtain ⟨w, decoded⟩ := valid.junctions_exists
    have accepted := complete w ((flatFoldable_iff_junctions decoded).mp ⟨rank, valid⟩)
    simpa [solveAssignment, decoded] using accepted

/-- The two geometric proof obligations suffice for full correctness of
the map solver. The soundness obligation ranges over arbitrary diagrams,
and the completeness obligation has the endpoint and turn restrictions. -/
theorem solveAssignment_correct_iff :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    (∀ w : List Junction,
      (∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true) →
      FlatFoldable (Assignment.fromJunctions false w.get)) ∧
    (∀ w : List Junction, w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true → .east ∈ w → .west ∈ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  have sound : (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
      (∀ w : List Junction,
        (∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true) →
        FlatFoldable (Assignment.fromJunctions false w.get)) := by
    rw [solveAssignment_sound_iff_word]
    simp only [AcceptedGap.solveWordCached_iff_diagram]
  exact ⟨fun correct => ⟨sound.mp (fun mv => (correct mv).mp),
      solveAssignment_complete_iff_ray_endpoints.mp (fun mv => (correct mv).mpr)⟩,
    fun ⟨raySound, coreComplete⟩ {_} mv =>
      ⟨sound.mpr raySound mv, solveAssignment_complete_iff_ray_endpoints.mpr coreComplete mv⟩⟩

/-- A compatible containment forest for every checked indexed diagram
suffices to show that every map accepted by the cached solver folds. -/
theorem solveAssignment_sound_of_forests
    (construction : ∀ (w : List Junction) (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      RayDiagram.WordDrawingOrder x height → Function.Injective height →
      (∀ {p q}, IsStation w p → x p = x q → p = q) →
      RayDiagram.check (RayDiagram.drawWord x height) = true →
      ∃ (forest : TunnelForest (Fin (w.length + 1))) (priority : Fin (w.length + 1) → Fin (w.length + 1)),
        Function.Injective priority ∧ forest.PriorityChecks (fun a => (priority a).val) false w.get ∧
        ∀ a b, height (gapRun w a) < height (gapRun w b) → GapOverlap x a b → forest.inside a b) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w accepted
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  obtain ⟨layout, _⟩ := (TunnelForest.exists_layout_respecting_diagram_iff x height).mpr
    (construction w x height order injective stations checked)
  exact (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩

end MapFolding.GluingCandidate
