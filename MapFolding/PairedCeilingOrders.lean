import MapFolding.RaySeparatorInduction
import MapFolding.CoveredCeilingSlices

/-! The auxiliary pair makes the outside slices small enough for the
drawing-size induction. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate ComponentAssembly RayDiagram RayDiagram.Segment
  RayMatching DiagramSeparator

private theorem marked_line_has_two_rays {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (order : WordDrawingOrder x h) {r s : Run} {a b : Ray}
    (rm : r ∈ drawWord x h) (sm : s ∈ drawWord x h) (distinct : r.height ≠ s.height)
    (one : (line, a) ∈ r.marks) (two : (line, b) ∈ s.marks) :
    2 ≤ (raysAt x line).card := by
  classical
  obtain ⟨j, c, rayJ, levelJ, pointJ⟩ := drawWord_mark_origin_of_order order rm one
  obtain ⟨k, d, rayK, levelK, pointK⟩ := drawWord_mark_origin_of_order order sm two
  have seenJ : j ∈ raysAt x line := mem_raysAt.mpr
    ⟨(switchWalls_eq_isRay j).trans (by simp [rayJ]), (congrArg Prod.fst pointJ).symm⟩
  have seenK : k ∈ raysAt x line := mem_raysAt.mpr
    ⟨(switchWalls_eq_isRay k).trans (by simp [rayK]), (congrArg Prod.fst pointK).symm⟩
  have ne : j ≠ k := fun eq => distinct (levelJ.trans (eq ▸ levelK.symm))
  calc
    2 = ({j, k} : Finset (Fin w.length)).card := by simp [ne]
    _ ≤ (raysAt x line).card := Finset.card_le_card (by
      intro i im
      rcases Finset.mem_insert.mp im with rfl | onlyK
      · exact seenJ
      · obtain rfl := Finset.mem_singleton.mp onlyK
        exact seenK)

private theorem diagramSeparator_of_raw {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (separator : IsSeparator (drawWord x h) line) : DiagramSeparator x line := by
  refine ⟨order.gaps, fun p => ?_⟩
  let s := gapSegment order injective p
  have away : ¬ (x (gapLeft w p) < line ∧ line < x (gapRight w p)) :=
    separator s.run s.runMem s.left s.right s.segmentMem
  omega

/-- Inserting two aligned rays into the highest gap still permits
exposed orders on both outside pieces from strictly smaller drawings. -/
theorem exists_outer_orders_of_paired_ceiling
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w} (covered : GapCovered x h g)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (seen : ∃ j, VisibleToGap x h j g)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ (pair : IsolatedRayPair (drawWord x h))
      (xs : WordPoint (word pair.diagram) → Nat) (hs : RunIndex (word pair.diagram) → Nat),
      WordDrawingOrder xs hs ∧ Function.Injective hs ∧ drawWord xs hs = pair.diagram ∧
      DiagramSeparator xs pair.left ∧ DiagramSeparator xs pair.right ∧
      Nonempty (SideWallOrder xs pair.left hs first false) ∧
      Nonempty (SideWallOrder xs pair.right hs first true) := by
  classical
  obtain ⟨j, k, pair, seesJ, seesK, onRoof, atJ, atK, valid, sepL, sepR⟩ :=
    exists_two_separators_at_highest_gap order injective checked covered highest unmarked seen
  obtain ⟨xs, hs, ord, inj, stations, draw⟩ := exists_indexed_drawing_of_check valid
  let top := pair.update pair.run
  have topMem : top ∈ drawWord xs hs := draw.symm ▸ List.mem_map_of_mem pair.member
  have pairMarks : (pair.left, pair.label) ∈ top.marks ∧
      (pair.right, pair.label.reflectRows) ∈ top.marks := by
    change (pair.left, pair.label) ∈ (pair.update pair.run).marks ∧
      (pair.right, pair.label.reflectRows) ∈ (pair.update pair.run).marks
    cases direction : pair.run.forward <;> simp [IsolatedRayPair.update, IsolatedRayPair.marks, direction]
  have lowerMark (u : Fin w.length) (visible : VisibleToGap x h u g) :
      ∃ r ∈ drawWord xs hs, ∃ c : Ray, r.height ≠ top.height ∧ (x (markerPoint u), c) ∈ r.marks := by
    obtain ⟨c, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay u).symm.trans visible.1)
    obtain ⟨low, lowMem, lowHeight, lowMark⟩ := drawWord_mark_of_order order read
    have diffHeight : low.height ≠ pair.run.height :=
      (lowHeight.trans_lt (visible.2.2.1.trans_eq ((gapSegment_height order injective g).symm.trans
        (congrArg Run.height onRoof).symm))).ne
    have different : low ≠ pair.run := fun eq => diffHeight (congrArg Run.height eq)
    have lower : low ∈ drawWord xs hs := by
      rw [draw, IsolatedRayPair.diagram]
      exact List.mem_map.mpr ⟨low, lowMem, by simp [IsolatedRayPair.update, different]⟩
    exact ⟨low, lower, c, diffHeight, lowMark⟩
  obtain ⟨l, lm, lc, ld, lMark⟩ := lowerMark j seesJ
  obtain ⟨r, rm, rc, rd, rMark⟩ := lowerMark k seesK
  have manyLeft := marked_line_has_two_rays ord lm topMem ld (atJ.symm ▸ lMark) pairMarks.1
  have manyRight := marked_line_has_two_rays ord rm topMem rd (atK.symm ▸ rMark) pairMarks.2
  have left : DiagramSeparator xs pair.left := diagramSeparator_of_raw ord inj (draw.symm ▸ sepL)
  have right : DiagramSeparator xs pair.right := diagramSeparator_of_raw ord inj (draw.symm ▸ sepR)
  have size : drawingSize (word pair.diagram) = drawingSize w + 8 := by
    obtain ⟨pre, post, read, insert⟩ := pair.word_insert checked
    rw [word_drawWord_of_order order] at read
    rcases insert with ins | ins <;>
      simp [ins, read, drawingSize, List.countP_cons, Junction.switchWalls] <;> omega
  have topOrdered := List.all_eq_true.mp (ordered_of_check (draw.symm ▸ valid)) top topMem
  have leftFar (_ : true = true) :
      ∃ r ∈ drawWord xs hs, (r.left < pair.left ∧ pair.left < r.right) ∧
        ∃ m ∈ r.marks, pair.left < m.1 :=
    ⟨top, topMem, top.mark_inside topOrdered pairMarks.1, (pair.right, pair.label.reflectRows),
      pairMarks.2, pair.apart⟩
  have rightFar (_ : true = true) :
      ∃ r ∈ drawWord xs hs, (r.left < pair.right ∧ pair.right < r.right) ∧
        ∃ m ∈ r.marks, m.1 < pair.right :=
    ⟨top, topMem, top.mark_inside topOrdered pairMarks.2, (pair.left, pair.label), pairMarks.1, pair.apart⟩
  have leftOrder := exists_left_side_order_of_ray_separator_with_extra_saving left
    (Finset.card_pos.mp (by omega)) ord inj (fun {_ _} => stations) (draw.symm ▸ valid) true leftFar
    (fun u savings => smaller u (by simp only [ite_true, size] at savings; omega)) first
  have rightOrder := exists_right_side_order_of_ray_separator_with_extra_saving right
    (Finset.card_pos.mp (by omega)) ord (fun {_ _} => stations) (draw.symm ▸ valid) true rightFar
    (fun u savings => smaller u (by simp only [ite_true, size] at savings; omega)) first
  exact ⟨pair, xs, hs, ord, inj, draw, left, right, leftOrder, rightOrder⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.DiagramSeparator

open GluingCandidate ComponentAssembly StackAssembly RayDiagram

/-- Between two separators, an omitted excursion stays on one side
of the window. Its two ends therefore use the same folded page. -/
theorem retainedPositions_between_separators_alternate {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {left right : Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (first : DiagramSeparator x left) (second : DiagramSeparator x right) (apart : left < right) :
    (retainedPositions (fun p => rightBlock x left p && !rightBlock x right p)).IsChain
      (fun a b => a.val % 2 ≠ b.val % 2) := by
  let keep (p : Gap w) := rightBlock x left p && !rightBlock x right p
  have endBounds (j : Fin w.length) (p : Gap w) (inc : GapIncident p j) :
      x (gapLeft w p) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight w p) := by
    rcases marker_at_end_of_incident_gap (x := x) inc with atLeft | atRight
    · rw [atLeft]
      exact ⟨le_rfl, (order.gaps p).le⟩
    · rw [atRight]
      exact ⟨(order.gaps p).le, le_rfl⟩
  have sideLeft (p : Gap w) (side : rightBlock x left p = false) : x (gapRight w p) ≤ left :=
    (first.separated p).resolve_right (of_decide_eq_false side)
  have sideRight (p : Gap w) (side : rightBlock x left p = true) (out : keep p = false) :
      rightBlock x right p = true := by
    change (rightBlock x left p && (!rightBlock x right p)) = false at out
    simpa [side] using out
  have stays (j : Fin w.length) (a : keep j.castSucc = false) (b : keep j.succ = false) :
      rightBlock x left j.castSucc = rightBlock x left j.succ := by
    have aBounds := endBounds j j.castSucc (Or.inl rfl)
    have bBounds := endBounds j j.succ (Or.inr rfl)
    cases sideA : rightBlock x left j.castSucc <;> cases sideB : rightBlock x left j.succ
    · rfl
    · have lower : right ≤ x (gapLeft w j.succ) := of_decide_eq_true (sideRight _ sideB b)
      exact (apart.not_ge ((lower.trans bBounds.1).trans (aBounds.2.trans (sideLeft _ sideA)))).elim
    · have lower : right ≤ x (gapLeft w j.castSucc) := of_decide_eq_true (sideRight _ sideA a)
      exact (apart.not_ge ((lower.trans aBounds.1).trans (bBounds.2.trans (sideLeft _ sideB)))).elim
    · rfl
  apply retainedPositions_alternate_parity_of_excursions keep
  intro j k before inJ inK missed
  have jOut := missed j.succ Fin.castSucc_lt_succ (by change j.val + 1 < k.val + 1; omega)
  have kOut := missed k.castSucc (by change j.val < k.val; exact before) Fin.castSucc_lt_succ
  have sameSide : rightBlock x left j.succ = rightBlock x left k.castSucc := by
    have propagates (d : Nat) (hd : j.val + 1 + d ≤ k.val) :
        rightBlock x left j.succ = rightBlock x left ⟨j.val + 1 + d, by omega⟩ := by
      induction d with
      | zero => rfl
      | succ d ih =>
        let next : Fin w.length := ⟨j.val + 1 + d, by omega⟩
        have aMiss : keep next.castSucc = false := missed next.castSucc (by change j.val < j.val + 1 + d; omega)
          (by change j.val + 1 + d < k.val + 1; omega)
        have bMiss : keep next.succ = false := missed next.succ (by change j.val < j.val + 1 + d + 1; omega)
          (by change j.val + 1 + d + 1 < k.val + 1; omega)
        exact (ih (by omega)).trans (stays next aMiss bMiss)
    have result := propagates (k.val - j.val - 1) (by omega)
    have eq : (⟨j.val + 1 + (k.val - j.val - 1), by omega⟩ : Gap w) = k.castSucc := Fin.ext (by
      change j.val + 1 + (k.val - j.val - 1) = k.val
      omega)
    exact (congrArg (rightBlock x left) eq) ▸ result
  obtain ⟨leftJ, rightJ⟩ := Bool.and_eq_true_iff.mp inJ
  obtain ⟨leftK, rightK⟩ := Bool.and_eq_true_iff.mp inK
  have aligned (cut : Nat) (sep : DiagramSeparator x cut)
      (crossJ : joinsBlocks (rightBlock x cut) j) (crossK : joinsBlocks (rightBlock x cut) k) :
      j.val % 2 = k.val % 2 := by
    obtain ⟨rayJ, markJ⟩ := sep.joinsBlocks_iff.mp crossJ
    obtain ⟨rayK, markK⟩ := sep.joinsBlocks_iff.mp crossK
    exact (RayStationStack.aligned_agree order injective (fun {_ _} => stations) checked
      rayJ rayK (markJ.trans markK.symm)).2
  cases side : rightBlock x left j.succ
  · have kSide := sameSide.symm.trans side
    exact aligned left first (fun eq => Bool.noConfusion (leftJ.symm.trans (eq.trans side)))
      (fun eq => Bool.noConfusion (kSide.symm.trans (eq.trans leftK)))
  · have rJ := sideRight _ side jOut
    have rK := sideRight _ (sameSide.symm.trans side) kOut
    have innerJ : rightBlock x right j.castSucc = false := by simpa using rightJ
    have innerK : rightBlock x right k.succ = false := by simpa using rightK
    exact aligned right second (fun eq => Bool.noConfusion (innerJ.symm.trans (eq.trans rJ)))
      (fun eq => Bool.noConfusion (rK.symm.trans (eq.trans innerK)))

end MapFolding.DiagramSeparator
