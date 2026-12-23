import MapFolding.TwoCeilingMarking
import MapFolding.RayFaceAccounting
import MapFolding.RayPairInsertion
import MapFolding.SeparatorShortcut

/-! Equal folded sides of the two inserted markers determine the
parity of the traversal between the crossing runs. -/

namespace MapFolding.RayDiagram.TwoCeilingMarking

open GluingCandidate RayMatching RayFaceAccounting IsolatedRayPair

private def runData (r : Run) : List (Nat × Nat × Nat) :=
  (r.points.zip r.points.tail).map (r.height, ·)

private theorem length_runData (r : Run) : (runData r).length = r.marks.length + 1 := by
  simp [runData, Run.points, List.length_zip, Nat.add_assoc]

private theorem length_runData_prefix (before : List Run) (r : Run) :
    (word (before ++ [{r with marks := []}])).length = (before.flatMap runData).length := by
  have count := word_length_from_run_sizes (runs := before ++ [{r with marks := []}]) (by simp)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at count
  simpa [List.length_flatMap, length_runData] using Nat.add_right_cancel count

private theorem index_of_single_mark {before after : List Run} {r : Run} {m : Mark}
    (markRead : r.marks = [m]) {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (drawn : drawWord x h = before ++ r :: after) :
    ∃ j : Fin w.length,
      j.val = (before.flatMap runData).length ∧ (w.get j).switchWalls = true ∧
      x (markerPoint j) = m.1 ∧ h (gapRun w j.castSucc) = r.height := by
  let front := before.flatMap runData
  have read : w = word (before ++ [{r with marks := []}]) ++ markWord [m] ++
      nextTurn r after ++ word after := by
    rw [← word_drawWord_of_order order, drawn, word_through_run, markRead]
  have size := length_runData_prefix before r
  have bound : front.length < w.length := by
    have length := congrArg List.length read
    simp only [List.length_append, markWord, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil] at length
    change (before.flatMap runData).length < w.length
    omega
  let j : Fin w.length := ⟨front.length, bound⟩
  have letter : w[j.val]? = some (if m.2 = .north then .north else .south) := by
    change w[front.length]? = _
    rw [read]
    simp only [List.append_assoc, markWord, List.map_cons, List.map_nil]
    rw [List.getElem?_append_right (by simpa only [size] using le_rfl (a := front.length)),
      show (word (before ++ [{r with marks := []}])).length = front.length from size,
      Nat.sub_self]
    rfl
  have ray : (w.get j).switchWalls = true := by
    rw [List.getElem?_eq_getElem bound, Option.some.injEq] at letter
    change w.get j = _ at letter
    rw [letter]
    split <;> rfl
  have data := drawWord_traversalData order
  rw [drawn] at data
  change (before ++ r :: after).flatMap runData = _ at data
  have cell := congrArg (fun xs : List (Nat × Nat × Nat) => xs[front.length]?) data
  simp only [List.flatMap_append, List.flatMap_cons] at cell
  change (front ++ (runData r ++ after.flatMap runData))[front.length]? = _ at cell
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at cell
  have readFirst : (runData r ++ after.flatMap runData)[0]? = some (r.height, r.start, m.1) := by
    simp [runData, Run.points, markRead]
  rw [readFirst, List.getElem?_map, List.getElem?_eq_getElem (by
    simpa using Nat.lt_succ_of_lt bound)] at cell
  have frontBound : front.length < (List.finRange (w.length + 1)).length := by
    simpa using Nat.lt_succ_of_lt bound
  have atIndex : (List.finRange (w.length + 1))[front.length]'frontBound = j.castSucc :=
    Fin.ext (by simp [j])
  rw [atIndex] at cell
  have atMarker : j.castSucc.succ = markerPoint j := Fin.ext rfl
  have coordinates : r.height = h (gapRun w j.castSucc) ∧ r.start = x j.castSucc.castSucc ∧
      m.1 = x (markerPoint j) := by
    simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq, atMarker] using cell
  obtain ⟨level, _, coordinate⟩ := coordinates
  exact ⟨j, rfl, ray, coordinate.symm, level.symm⟩

variable {runs : List Run} (cut : TwoCeilingMarking runs)

private theorem updated_mark {r : Run} (hit : cut.selected r) :
    (cut.update r).marks = [cut.mark] := by
  have blank : r.marks = [] := hit.elim (fun eq => eq ▸ cut.roofBlank) (fun eq => eq ▸ cut.capBlank)
  simp [update, hit, blank]

private theorem middle_unselected {pre middle post : List Run} {a b : Run}
    (checked : check runs = true) (split : runs = pre ++ a :: (middle ++ b :: post))
    (pair : (a = cut.roof ∧ b = cut.cap) ∨ (a = cut.cap ∧ b = cut.roof)) :
    ∀ r ∈ middle, ¬ cut.selected r := by
  have distinct := (heights_nodup_of_check checked).of_map
  rw [split] at distinct
  simp only [List.nodup_append, List.nodup_cons] at distinct
  intro r mem hit
  have na : r ≠ a := fun eq => distinct.2.1.1 (List.mem_append_left _ (eq ▸ mem))
  have nb : r ≠ b := fun eq => distinct.2.1.2.2.2 _ (eq ▸ mem) _ List.mem_cons_self rfl
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hit.elim na nb
  · exact hit.elim nb na

/-- Removing the interior runs of the excursion preserves junction
parity on the retained suffix. -/
theorem even_excursion_length {pre middle post : List Run} {a b : Run}
    (checked : check runs = true) (split : runs = pre ++ a :: (middle ++ b :: post))
    (pair : (a = cut.roof ∧ b = cut.cap) ∨ (a = cut.cap ∧ b = cut.roof))
    (roofBalanced : ∀ l u, cut.roof.left ≤ l → u ≤ cut.roof.right → visibleBalance runs cut.roof l u = 0) :
    (middle.map (fun r => r.marks.length + 1)).sum % 2 = 0 := by
  let before := pre.map cut.update
  let after := post.map cut.update
  let a' := cut.update a
  let b' := cut.update b
  have shift : middle.map cut.update = middle :=
    (List.map_congr_left (fun r rm => cut.update_of_not_selected (cut.middle_unselected checked split pair r rm))).trans
      (List.map_id _)
  have augmented : cut.diagram = before ++ a' :: (middle ++ b' :: after) := by
    exact (congrArg (List.map cut.update) split).trans (by
      simp only [List.map_append, List.map_cons, shift, before, a', b', after])
  have aMark : a'.marks = [cut.mark] :=
    cut.updated_mark (pair.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
  have bMark : b'.marks = [cut.mark] :=
    cut.updated_mark (pair.elim (fun p => Or.inr p.2) (fun p => Or.inl p.2))
  have valid := cut.check_update checked roofBalanced
  obtain ⟨x, h, order, inj, stations, drawn⟩ := exists_indexed_drawing_of_check valid
  have factored : drawWord x h = before ++ a' :: (middle ++ b' :: after) := drawn.trans augmented
  have lastSplit : drawWord x h = (before ++ [a'] ++ middle) ++ b' :: after := by
    rw [factored]
    simp [List.append_assoc]
  obtain ⟨i, iSize, iRay, iLine, iHeight⟩ := index_of_single_mark aMark order factored
  obtain ⟨j, jSize, jRay, jLine, jHeight⟩ := index_of_single_mark bMark order lastSplit
  have aligned := alignedRaysSameSide order inj (fun {_ _} => stations) (drawn.symm ▸ valid)
  have way : i.val % 2 = j.val % 2 := by
    rcases pair with ⟨eqA, eqB⟩ | ⟨eqA, eqB⟩
    · have below : h (gapRun _ j.castSucc) < h (gapRun _ i.castSucc) := by
        rw [jHeight, iHeight, height_update, height_update, eqA, eqB]
        exact cut.high
      exact aligned i j iRay jRay below (iLine.trans jLine.symm)
    · have below : h (gapRun _ i.castSucc) < h (gapRun _ j.castSucc) := by
        rw [jHeight, iHeight, height_update, height_update, eqA, eqB]
        exact cut.high
      exact (aligned j i jRay iRay below (jLine.trans iLine.symm)).symm
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, length_runData a', aMark, List.length_singleton] at jSize
  simp only [List.length_flatMap, length_runData] at iSize jSize
  omega

end MapFolding.RayDiagram.TwoCeilingMarking
