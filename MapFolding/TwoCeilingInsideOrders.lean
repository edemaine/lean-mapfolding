import MapFolding.ExcursionWallOrders
import MapFolding.TwoCeilingSlices

/-! Expose the two ports on the inside of an excursion cut between
word points. -/

namespace MapFolding.RayDiagram

open ComponentAssembly

private theorem drawingSize_word_of_nonempty {runs : List Run} (nonempty : runs ≠ []) :
    drawingSize (word runs) + 1 = runs.length + 4 * (runs.map (fun r => r.marks.length)).sum := by
  have count (rs : List Run) :
      (rs.map (fun r => r.marks.length + 1)).sum = rs.length + (rs.map (fun r => r.marks.length)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  have length := word_length_from_run_sizes nonempty
  rw [count] at length
  unfold drawingSize
  rw [word_ray_count]
  omega

/-- The inside word is smaller when the outside runs and markers
pay for the optional caps. -/
theorem drawingSize_return_inside_lt {pre middle post inside : List Run} {a b : Run} {lo hi : Nat}
    (shape : inside = a.clipped lo hi :: (middle ++ [b.clipped lo hi]))
    (capped : Bool)
    (exterior : (if capped then 2 else 0) < (pre ++ post).length + 4 * ((pre ++ post).map (fun r => r.marks.length)).sum) :
    drawingSize (if capped then .east :: (word inside ++ [.west]) else word inside) < drawingSize (word (pre ++ a :: (middle ++ b :: post))) := by
  let full := pre ++ a :: (middle ++ b :: post)
  have fullSize := drawingSize_word_of_nonempty (runs := full) (by simp [full])
  have insideSize := drawingSize_word_of_nonempty (runs := inside) (by rw [shape]; simp)
  have clips (r : Run) : (r.clipped lo hi).marks.length ≤ r.marks.length := by
    rw [Run.clipped_marks]
    exact List.length_filter_le ..
  have aCount := clips a
  have bCount := clips b
  conv at insideSize => rhs; rw [shape]
  dsimp only [full] at fullSize
  simp only [List.length_append, List.length_cons, List.length_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    at fullSize insideSize exterior
  have capCost : drawingSize (if capped then .east :: (word inside ++ [.west]) else word inside) =
      drawingSize (word inside) + (if capped then 2 else 0) := by
    cases capped <;> simp [drawingSize, List.countP_append, Junction.switchWalls, Nat.add_right_comm, Nat.add_assoc]
  rw [capCost]
  omega

/-- The two added caps cost less than the removed runs and rays if the
exterior contributes more than two to the drawing size before clipping. -/
theorem drawingSize_capped_inside_lt {pre middle post inside : List Run} {a b : Run} {lo hi : Nat}
    (shape : inside = a.clipped lo hi :: (middle ++ [b.clipped lo hi]))
    (exterior : 2 < (pre ++ post).length + 4 * ((pre ++ post).map (fun r => r.marks.length)).sum) :
    drawingSize (.east :: word inside ++ [.west]) < drawingSize (word (pre ++ a :: (middle ++ b :: post))) := by
  exact drawingSize_return_inside_lt shape true exterior

/-- The inside of a rightward rising excursion has both boundary pages
exposed if the two added caps cost less than the removed exterior runs. -/
theorem exposed_orders_of_shorter_two_high_right_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ s ∈ pre ++ a :: (middle ++ b :: post), s.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (roofBalanced : ∀ l r, b.left ≤ l → r ≤ b.right →
        visibleBalance (pre ++ a :: (middle ++ b :: post)) b l r = 0)
    (exterior : 2 < (pre ++ post).length + 4 * ((pre ++ post).map (fun r => r.marks.length)).sum)
    (smaller : ∀ u : List Junction,
      drawingSize u < drawingSize (word (pre ++ a :: (middle ++ b :: post))) → CompatibleDrawingOrders u)
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) line bound
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  let full := pre ++ a :: (middle ++ b :: post)
  let inside := slice full line bound
  have others (s : Run) (sm : s ∈ full) (neB : s ≠ b) (neA : s ≠ a) :
      s.right < line ∨ line < s.left := by
    simp only [full, List.mem_append, List.mem_cons] at sm
    apply apart s
    simp only [List.mem_append]
    aesop
  have valid : RunConditions inside :=
    (RunConditions.of_check checked).slice_at_two_high_runs bounded rise others roofBalanced false
  apply exposed_orders_of_right_excursion_of_conditions
    checked bounded aCross bCross apart valid fresh goRight rise _ first
  apply smaller
  have shape : inside = a.clipped line bound :: (middle ++ [b.clipped line bound]) :=
    slice_inside_right_excursion checked bounded aCross bCross apart goRight
  exact drawingSize_capped_inside_lt shape exterior

end MapFolding.RayDiagram
