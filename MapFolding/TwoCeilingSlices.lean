import MapFolding.ThreeRayCaps
import MapFolding.CeilingCapOrders

/-! A window that clips only two high runs needs no new balance
condition when the higher run sees no markers. -/

namespace MapFolding.RayDiagram

open ComponentAssembly

/-- A cut met by only two runs preserves the conditions on horizontal
runs on either side. The lower cut piece has an uncovered unit at the
boundary. The higher run must be balanced on every subinterval. -/
theorem RunConditions.slice_at_two_high_runs {runs : List Run}
    (valid : RunConditions runs) {roof cap : Run} {line bound : Nat}
    (bounded : ∀ s ∈ runs, s.right ≤ bound)
    (high : cap.height < roof.height)
    (apart : ∀ s ∈ runs, s ≠ roof → s ≠ cap → s.right < line ∨ line < s.left)
    (roofBalanced : ∀ u v, roof.left ≤ u → v ≤ roof.right → visibleBalance runs roof u v = 0)
    (keepLeft : Bool) :
    let lo := if keepLeft then 0 else line
    let hi := if keepLeft then line else bound
    RunConditions (RayDiagram.slice runs lo hi) := by
  let lo := if keepLeft then 0 else line
  let hi := if keepLeft then line else bound
  change RunConditions (RayDiagram.slice runs lo hi)
  refine ⟨?_, ?_, matchingRays_slice valid.matched lo hi, ?_⟩
  · apply List.all_eq_true.mpr
    intro s mem
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp mem
    exact Run.clipped_ordered (List.all_eq_true.mp valid.ordered r rm) positive
  · simp only [RayDiagram.slice, List.map_map, Function.comp_def, Run.clipped_height]
    exact valid.heights.sublist (List.filter_sublist.map _)
  · simp only [balancedSegments, List.all_eq_true]
    intro s sm
    obtain ⟨r, rm, positive, rfl⟩ := mem_slice.mp sm
    rintro ⟨a, b⟩ clipped
    have ordered := List.all_eq_true.mp valid.ordered r rm
    obtain ⟨c, d, seg, rfl, rfl, width⟩ :=
      (Run.clipped_segments_iff_intersects ordered positive).mp clipped
    rw [constrained_slice (Nat.le_max_left ..) (Nat.min_le_left ..),
      visibleBalance_slice valid.ordered (Nat.le_max_left ..) (Nat.min_le_left ..) positive]
    obtain ⟨atC, atD⟩ := Run.segment_endpoints_mem seg
    have cBound := (r.point_between_edges ordered atC).1
    have dBound := (r.point_between_edges ordered atD).2
    by_cases cut : c < lo ∨ hi < d
    · by_cases atRoof : r = roof
      · subst r
        simp [roofBalanced _ _ (cBound.trans (Nat.le_max_right ..)) ((Nat.min_le_right ..).trans dBound)]
      have bound := bounded r rm
      have atCap : r = cap := by
        by_contra ne
        have side := apart r rm atRoof ne
        cases direction : keepLeft <;> simp [lo, hi, direction] at width cut <;> omega
      subst r
      let unit := if keepLeft then line - 1 else line
      have unitIn : max lo c ≤ unit ∧ unit < min hi d := by
        cases direction : keepLeft <;> simp [unit, lo, hi, direction] at width cut ⊢ <;> omega
      have free : constrained runs cap (max lo c) (min hi d) = false := by
        apply Bool.eq_false_iff.mpr
        intro covered
        obtain ⟨s, mem, below, left, right⟩ :=
          (constrained_iff _ _ _ _).mp covered unit unitIn.1 unitIn.2
        have notRoof : s ≠ roof := fun eq => high.not_gt (eq ▸ below)
        have notCap : s ≠ cap := fun eq => (lt_irrefl _) (eq ▸ below)
        have side := apart s mem notRoof notCap
        cases direction : keepLeft <;> simp [unit, direction] at left right <;> omega
      simp [free]
    · have left : max lo c = c := max_eq_right (by omega)
      have right : min hi d = d := min_eq_right (by omega)
      rw [left, right]
      exact List.all_eq_true.mp (List.all_eq_true.mp valid.balanced r rm) (c, d) seg

/-- Replace the excursion between two high runs by a turn. When the
excursion contains another run, this gives a strictly shorter checked
word for induction. -/
theorem check_slice_outside_two_high_runs
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (roofBalanced : let roof := if a.height < b.height then b else a
      ∀ l r, roof.left ≤ l → r ≤ roof.right →
        visibleBalance (pre ++ a :: (middle ++ b :: post)) roof l r = 0)
    (nonempty : middle ≠ []) :
    let lo := if a.forward then 0 else line
    let hi := if a.forward then line else bound
    let out := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    check out = true ∧ out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post ∧
      drawingSize (word out) < drawingSize (word (pre ++ a :: (middle ++ b :: post))) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then 0 else line
  let hi := if a.forward then line else bound
  let out := slice full lo hi
  change check out = true ∧ out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post ∧
    drawingSize (word out) < drawingSize (word full)
  have heightNe : a.height ≠ b.height := by
    have heights := (RunConditions.of_check checked).heights
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at heights
    intro eq
    apply heights.2.1.1
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  have others (s : Run) (sm : s ∈ full) (neA : s ≠ a) (neB : s ≠ b) :
      s.right < line ∨ line < s.left := by
    simp only [full, List.mem_append, List.mem_cons] at sm
    apply apart s
    simp only [List.mem_append]
    aesop
  have conditions : RunConditions out := by
    have valid := RunConditions.of_check checked
    by_cases high : a.height < b.height
    · exact valid.slice_at_two_high_runs bounded high (fun s sm nb na => others s sm na nb)
        (by simpa only [high, ite_true] using roofBalanced) a.forward
    · exact valid.slice_at_two_high_runs bounded (lt_of_le_of_ne (Nat.le_of_not_gt high) heightNe.symm)
        others (by simpa only [high, ite_false] using roofBalanced) a.forward
  obtain ⟨valid, shape⟩ := check_slice_outside_excursion_of_conditions
    checked bounded aCross bCross apart fresh conditions
  change out = pre ++ a.clipped lo hi :: b.clipped lo hi :: post at shape
  refine ⟨valid, shape, ?_⟩
  have oldWord := word_length_from_run_sizes (runs := full) (by simp [full])
  have newWord := word_length_from_run_sizes (runs := out) (by rw [shape]; simp)
  have removed : 0 < (middle.map (fun r => r.marks.length + 1)).sum := by
    cases middle with
    | nil => exact (nonempty rfl).elim
    | cons r rs => simp
  have clips (r : Run) : (r.clipped lo hi).marks.length ≤ r.marks.length := by
    rw [Run.clipped_marks]
    exact List.length_filter_le ..
  conv at newWord => rhs; rw [shape]
  dsimp only [full] at oldWord
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at oldWord newWord
  have aCount := clips a
  have bCount := clips b
  have rayCount : (word out).countP Junction.switchWalls ≤ (word full).countP Junction.switchWalls := by
    rw [word_ray_count, word_ray_count, shape]
    simp only [full, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  unfold drawingSize
  dsimp only [full] at rayCount ⊢
  omega

end MapFolding.RayDiagram
