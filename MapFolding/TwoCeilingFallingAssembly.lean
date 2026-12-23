import MapFolding.TwoCeilingRisingAssembly
import MapFolding.TwoCeilingReversal
import MapFolding.SeparatorInduction

/-! Apply rising-excursion assembly after reversing a falling excursion. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting DiagramSeparator TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- A falling excursion with shorter exterior and interior words. Each exterior private gap reaches the upper ceiling. -/
def HasFallingCoveringExcursion (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  let y (p : WordPoint w) := 2 * x p
  let line := 2 * cut.left + 1
  ∃ e : TwoRayExcursion (drawWord y h) line,
    e.leaving.height < e.entering.height ∧ e.middle ≠ [] ∧
    cut.HasInteriorAssembly h e ∧
    ∀ p : Gap w, DiagramCut.HasGap y line (!e.entering.forward) p → p ≠ g → p ≠ q → Rising x h p g

private theorem points_bounded_of_gap_spans {v : List Junction} {xs : WordPoint v → Nat}
    {gaps : Gap w ≃ Gap v} {bound : Nat} {mirror : Bool} (spans : ReversedSpans x xs gaps bound mirror) :
    ∀ t : WordPoint w, x t ≤ bound := by
  have ends (p : Gap w) : x p.castSucc ≤ bound ∧ x p.succ ≤ bound := by
    have hp : x (gapLeft w p) ≤ bound ∧ x (gapRight w p) ≤ bound := ⟨(spans p).1, (spans p).2.1⟩
    cases dir : goingRight w p.val <;> simpa [gapLeft, gapRight, dir, and_comm] using hp
  intro t
  refine Fin.lastCases ?_ (fun p => (ends p).1) t
  simpa only [Fin.succ_last] using (ends (Fin.last w.length)).2

set_option maxHeartbeats 800000 in
/-- Reversing a falling excursion preserves the size bounds and
exterior paths, so the rising-excursion construction applies. -/
theorem exists_layout_of_falling_covering_excursion (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (fits : cut.HasFallingCoveringExcursion h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨old, fall, nonemptyMiddle, ⟨caps, sizeOutside, insidePaths⟩, paths⟩ := fits
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', gaps, points, reversedCheck, reversedDraw,
    reversedRuns, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry_with_runs order inj checked drawn
  let v := word (pre ++ [last])
  have draw : drawWord xs hs = reverseRuns (drawWord x h) bound mirror := by
    rw [drawn]
    exact reversedDraw.trans reversedRuns
  have levels (p : Gap w) : hs (gapRun v (gaps p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have spans := reversedSpans_of_gap_data order inj ord inj' gaps bound mirror gapData
  have within := points_bounded_of_gap_spans spans
  let reversed := cut.reversed spans
  have reversedLow : hs (gapRun v (gaps q)) < hs (gapRun v (gaps g)) := by
    rwa [levels, levels]
  have reversedBelow (p : Gap v) (pg : p ≠ gaps g) (pq : p ≠ gaps q) :
      hs (gapRun v p) < hs (gapRun v (gaps q)) := by
    obtain ⟨p, rfl⟩ := gaps.surjective p
    rw [levels, levels]
    exact below p (fun eq => pg (congrArg gaps eq)) (fun eq => pq (congrArg gaps eq))
  have reversedInvisible (j : Fin v.length) : ¬ VisibleToGap xs hs j (gaps g) := by
    obtain ⟨k, rfl⟩ := (reverseIndex ((congrArg List.length read).trans (reverseWord_length w))).surjective j
    exact fun seen => invisible k
      ((visible_reversed_iff order inj ord inj' checked draw read gaps points index pointData levels spans within k g).mp seen)
  have reversedSize : drawingSize v = drawingSize w := by
    change drawingSize (word (pre ++ [last])) = _
    simp [read, drawingSize, reverseWord, List.countP_map, Function.comp_def]
  have reversedSmaller (u : List Junction) (less : drawingSize u < drawingSize v) : CompatibleDrawingOrders u :=
    smaller u (reversedSize ▸ less)
  let bound' := Finset.univ.sup xs
  have within' (p : WordPoint v) : xs p ≤ bound' := Finset.le_sup (Finset.mem_univ p)
  obtain ⟨candidate, _, _, _, outcome⟩ := reversed.exists_doubled_shortcut ord inj' reversedCheck
    reversedLow reversedBelow reversedInvisible reversedSmaller within'
  let y (p : WordPoint w) := 2 * x p
  let ys (p : WordPoint v) := 2 * xs p
  let line := 2 * cut.left + 1
  let line' := 2 * reversed.left + 1
  have doubledDraw : drawWord ys hs = reverseRuns (drawWord y h) (2 * bound) mirror := by
    change drawWord ((2 * ·) ∘ xs) (id ∘ hs) =
      reverseRuns (drawWord ((2 * ·) ∘ x) (id ∘ h)) (2 * bound) mirror
    rw [drawWord_reindex, drawWord_reindex, draw]
    exact double_reverseRuns _ _ _
  have cutBound : cut.left < bound := cut.insideFirst.2.trans_le (spans g).2.1
  have lineRead : reverseX (2 * bound) mirror line = line' := by
    change reverseX (2 * bound) mirror (2 * cut.left + 1) =
      2 * (if mirror then bound - (cut.left + 1) else cut.left) + 1
    cases mirror
    · rfl
    · simp [reverseX]
      omega
  have bounded (r : Run) (rm : r ∈ drawWord y h) : r.right ≤ 2 * bound := by
    obtain ⟨p, _, _, right⟩ := drawWord_run_span_of_gaps (doubled_drawing_order order).gaps rm
    exact right.trans_le (Nat.mul_le_mul_left _ (within _))
  have ordered := ordered_of_check (doubled_drawing_checked checked)
  have fresh : reverseX (2 * bound) mirror line ∉ stationAbscissas (reverseRuns (drawWord y h) (2 * bound) mirror) := by
    rw [lineRead, ← doubledDraw]
    exact candidate.fresh
  let next := old.ofReversedTraversal (2 * bound) mirror bounded ordered fresh
  have oldChecked := doubled_drawing_checked checked
  have opposite := (runs_on_sides_of_two_crossings (old.drawing ▸ oldChecked)
    old.enters old.leaves old.apart).1
  have leaveMem : old.leaving ∈ drawWord y h :=
    (congrArg (fun rs => old.leaving ∈ rs) old.drawing).mpr (by simp)
  have forward : next.entering.forward = (old.entering.forward ^^ mirror) := by
    change (reverseRun (2 * bound) mirror old.leaving).forward = _
    have travel := (reverseRun_bounds_and_direction old.leaving (2 * bound) mirror
      ((le_max_left _ _).trans (bounded _ leaveMem)) ((le_max_right _ _).trans (bounded _ leaveMem))
      (List.all_eq_true.mp ordered _ leaveMem)).2
    rw [travel]
    cases enter : old.entering.forward <;> cases leave : old.leaving.forward <;> cases mirror <;>
      simp [enter, leave] at opposite ⊢
  have transported : ∃ e : TwoRayExcursion (drawWord ys hs) line',
      e.entering.height < e.leaving.height ∧ e.middle ≠ [] ∧
      caps.cost < (e.pre ++ e.post).length + 4 * ((e.pre ++ e.post).map (fun r => r.marks.length)).sum ∧
      e.entering.forward = (old.entering.forward ^^ mirror) := by
    rw [doubledDraw, ← lineRead]
    refine ⟨next, fall, ?_, ?_, forward⟩
    · simpa [next, TwoRayExcursion.ofReversedTraversal] using nonemptyMiddle
    · have eq := old.reversed_exterior_size bounded ordered fresh
      change (next.pre ++ next.post).length + 4 * ((next.pre ++ next.post).map (fun r => r.marks.length)).sum =
        (old.pre ++ old.post).length + 4 * ((old.pre ++ old.post).map (fun r => r.marks.length)).sum at eq
      rwa [eq]
  obtain ⟨e, rise, middle, enough, heading⟩ := transported
  have same : candidate = e := TwoRayExcursion.eq_of_crossings candidate e
  have enough' := same.symm ▸ enough
  have rise' := same.symm ▸ rise
  have middle' := same.symm ▸ middle
  have heading' := (congrArg (fun e : TwoRayExcursion (drawWord ys hs) line' => e.entering.forward) same).trans heading
  have exteriorSide : (!old.entering.forward ^^ mirror) = !candidate.entering.forward := by
    rw [heading']
    cases old.entering.forward <;> cases mirror <;> decide
  have reversedPaths := cut.rising_paths_reversed spans levels paths
  rw [exteriorSide] at reversedPaths
  rcases outcome with empty | ⟨_, _, _, exterior⟩
  · exact (middle' empty).elim
  have interior : reversed.HasInteriorAssembly hs candidate := by
    refine ⟨caps, enough', ?_⟩
    intro missing
    have reversedPaths := cut.rising_paths_reversed spans levels (insidePaths missing)
    rw [← heading'] at reversedPaths
    by_cases bare : caps = .none
    · simpa only [ite_eq_left bare] using reversedPaths
    · simpa only [ite_eq_right bare] using reversedPaths
  have rising : reversed.HasRisingCoveringShortcut hs :=
    ⟨candidate, _, exterior, rise', interior, reversedPaths⟩
  obtain ⟨walls, nested⟩ := reversed.exists_layout_of_rising_covering_shortcut ord inj' reversedLow reversedBelow rising first
  exact exists_layout_of_reversed_nesting read gaps index levels
    (fun p r ov => (spans.overlap p r).mpr ov) walls nested first

end MapFolding.ComponentAssembly.TwoCeilingCut
