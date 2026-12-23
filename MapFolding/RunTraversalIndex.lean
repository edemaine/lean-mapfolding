import MapFolding.RayFaceAccounting

/-! The order of runs in an indexed centerline agrees with word traversal. -/

namespace MapFolding.RayDiagram

open GluingCandidate

private theorem no_turns_in_mark_prefix (r : Run) (i : Nat) :
    ((r.marks.map (fun m => if m.2 = .north then Junction.north else Junction.south)).take i).countP
      (fun j => decide (j = .east ∨ j = .west)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro j mem
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
  split <;> simp

private theorem height_at_runNumber_of_traversalData {runs : List Run} {i level a b : Nat}
    (record : (runs.flatMap (fun s => (s.points.zip s.points.tail).map (s.height, ·)))[i]? =
      some (level, a, b)) :
    (runs.map Run.height)[runNumber (word runs) i]? = some level := by
  induction runs generalizing i with
  | nil => simp at record
  | cons r rest ih =>
    let data := (r.points.zip r.points.tail).map (r.height, ·)
    let count := r.marks.length + 1
    let marks := r.marks.map (fun m => if m.2 = .north then Junction.north else Junction.south)
    have countData : data.length = count := by
      simp [data, count, Run.points, List.length_zip]
    have countMarks : marks.length + 1 = count := by simp [marks, count]
    change (data ++ rest.flatMap (fun s => (s.points.zip s.points.tail).map (s.height, ·)))[i]? = _ at record
    by_cases earlier : i < count
    · have inData : i < data.length := countData.symm ▸ earlier
      rw [List.getElem?_append_left inData] at record
      have same : r.height = level := by
        change ((r.points.zip r.points.tail).map (r.height, ·))[i]? = _ at record
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [data] using inData)] at record
        exact congrArg Prod.fst (Option.some.inj record)
      have number : runNumber (word (r :: rest)) i = 0 := by
        have takes : (word (r :: rest)).take i = marks.take i := by
          have width : i ≤ marks.length := by omega
          rw [word.eq_def]
          change (marks ++ _ ++ _).take i = marks.take i
          rw [List.append_assoc]
          exact List.take_append_of_le_length width
        rw [runNumber, takes]
        exact no_turns_in_mark_prefix r i
      rw [number, List.map_cons, List.getElem?_cons_zero, same]
    · rw [List.getElem?_append_right (by rw [countData]; exact Nat.le_of_not_gt earlier), countData] at record
      cases rest with
      | nil => simp at record
      | cons s tail =>
        have next := ih record
        let turn := if r.height > s.height then Junction.east else Junction.west
        have number : runNumber (word (r :: s :: tail)) i = 1 + runNumber (word (s :: tail)) (i - count) := by
          have read : word (r :: s :: tail) = (marks ++ [turn]) ++ word (s :: tail) := by simp [word, marks, turn]
          have length : (marks ++ [turn]).length = count := by simp [countMarks]
          have fullMarks := no_turns_in_mark_prefix r marks.length
          change (marks.take marks.length).countP _ = 0 at fullMarks
          rw [List.take_length] at fullMarks
          unfold runNumber
          rw [read, List.take_append, List.take_of_length_le (by omega : (marks ++ [turn]).length ≤ i),
            List.countP_append, List.countP_append, fullMarks, length]
          by_cases dir : r.height > s.height <;> simp [turn, dir]
        rw [number, List.map_cons, Nat.add_comm 1, List.getElem?_cons_succ]
        exact next

/-- The run number of a word gap is its run's list index in the indexed
drawing. In particular, the height stored there is the height assigned
to that gap. -/
theorem drawWord_height_at_runNumber {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Fin (w.length + 1)) :
    ((drawWord x h).map Run.height)[(gapRun w p).val]? = some (h (gapRun w p)) := by
  have index : p.val < (List.finRange (w.length + 1)).length := by simpa using p.isLt
  have atP : (List.finRange (w.length + 1))[p.val] = p := Fin.ext (by simp)
  have record : ((drawWord x h).flatMap (fun s => (s.points.zip s.points.tail).map (s.height, ·)))[p.val]? =
      some (h (gapRun w p), x p.castSucc, x p.succ) := by
    rw [drawWord_traversalData order, List.getElem?_map, List.getElem?_eq_getElem index, atP]
    rfl
  have atRun := height_at_runNumber_of_traversalData record
  rwa [word_drawWord_of_order order] at atRun

end MapFolding.RayDiagram
