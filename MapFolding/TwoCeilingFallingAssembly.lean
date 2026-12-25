import MapFolding.TwoCeilingRisingAssembly
import MapFolding.EnclosedTwoCeilingAssembly
import MapFolding.ExteriorRayReversal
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
private theorem exists_layout_of_falling_cut_orders (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (old : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1))
    (fall : old.leaving.height < old.entering.height) (nonemptyMiddle : old.middle ≠ [])
    {caps : ReturnCaps} (sizeOutside : InteriorCapsFit old caps)
    (joins : let inside (p : Gap w) := DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) old.entering.forward p
      let outside (p : Gap w) := DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!old.entering.forward) p
      ((caps ≠ .both → ∀ p : Gap w, inside p → p ≠ g → p ≠ q → Rising x h p (if caps = .none then q else g)) ∧
        (∀ p : Gap w, outside p → p ≠ g → p ≠ q → Rising x h p g)) ∨
        (caps = .initial ∧ (g.val = 0 ∨ g.val = w.length) ∧ cut.HasExteriorUnderLowerCeiling h old) ∨
        (caps = .both ∧ ExteriorTurnsOnly g q))
    (first : Bool) : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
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
  have reversedSize : drawingInductionSize v = drawingInductionSize w := by
    change drawingInductionSize (word (pre ++ [last])) = _
    simp [read]
  have reversedSmaller (u : List Junction) (less : drawingInductionSize u < drawingInductionSize v) :
      CompatibleDrawingOrders u := prior u (reversedSize ▸ less)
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
      InteriorCapsFit e caps ∧
      e.entering.forward = (old.entering.forward ^^ mirror) := by
    rw [doubledDraw, ← lineRead]
    refine ⟨next, fall, ?_, ?_, forward⟩
    · simpa [next, TwoRayExcursion.ofReversedTraversal] using nonemptyMiddle
    · rcases sizeOutside with budget | ⟨rfl, wrongWay | ⟨r, single, blank, nothing, _⟩⟩ |
        ⟨rfl, ⟨r, s, before, after, blankR, blankS⟩ | ⟨r, s, blankR, blankS, climbs, wrongWay | ascending⟩⟩
      · left
        have eq := old.reversed_exterior_size bounded ordered fresh
        change (next.pre ++ next.post).length + 4 * ((next.pre ++ next.post).map (fun r => r.marks.length)).sum =
          (old.pre ++ old.post).length + 4 * ((old.pre ++ old.post).map (fun r => r.marks.length)).sum at eq
        rwa [eq]
      · obtain ⟨_, _, _, _, rise⟩ := wrongWay
        exact (rise.not_gt fall).elim
      · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨reverseRun (2 * bound) mirror r,
          by simp [next, TwoRayExcursion.ofReversedTraversal, single],
          by simp [reverseRun, blank], by simp [next, TwoRayExcursion.ofReversedTraversal, nothing], fall⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨reverseRun (2 * bound) mirror s, reverseRun (2 * bound) mirror r,
          by simp [next, TwoRayExcursion.ofReversedTraversal, after],
          by simp [next, TwoRayExcursion.ofReversedTraversal, before],
          by simp [reverseRun, blankS], by simp [reverseRun, blankR]⟩⟩)
      · exact (wrongWay.2.2.2.not_gt fall).elim
      · obtain ⟨postPair, preEmpty, near, _⟩ := ascending
        exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨reverseRun (2 * bound) mirror r, reverseRun (2 * bound) mirror s,
          by simp [reverseRun, blankR], by simp [reverseRun, blankS], climbs, Or.inl
            ⟨by simp [next, TwoRayExcursion.ofReversedTraversal, postPair],
              by simp [next, TwoRayExcursion.ofReversedTraversal, preEmpty], near, fall⟩⟩⟩)
  obtain ⟨e, rise, middle, enough, heading⟩ := transported
  have same : candidate = e := TwoRayExcursion.eq_of_crossings candidate e
  have enough' := same.symm ▸ enough
  have rise' := same.symm ▸ rise
  have middle' := same.symm ▸ middle
  have heading' := (congrArg (fun e : TwoRayExcursion (drawWord ys hs) line' => e.entering.forward) same).trans heading
  have exteriorSide : (!old.entering.forward ^^ mirror) = !candidate.entering.forward := by
    rw [heading']
    cases old.entering.forward <;> cases mirror <;> decide
  rcases outcome with empty | ⟨_, _, _, exterior⟩
  · exact (middle' empty.1).elim
  suffices ∃ walls : TunnelWallOrder first v.get, RespectsTunnelNesting walls xs hs by
    obtain ⟨walls, nested⟩ := this
    exact exists_layout_of_reversed_nesting read gaps index levels
      (fun p r ov => (spans.overlap p r).mpr ov) walls nested first
  have len : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have reverseTurns (turns : ExteriorTurnsOnly g q) : ExteriorTurnsOnly (gaps g) (gaps q) := by
    intro k outside
    obtain ⟨j, rfl⟩ := (reverseIndex len).surjective k
    have bound := j.isLt
    have atJ := reverseIndex_val len j
    have indexValue : w.length - 1 - (reverseIndex len j).val = j.val := by omega
    have label : v.get (reverseIndex len j) = (w.get j).reverseTurn := by
      change v[(reverseIndex len j).val] = _
      rw [List.getElem_of_eq read]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext indexValue))
    rw [label, Junction.switchWalls_reverseTurn]
    apply turns
    rw [index g, index q] at outside
    have gb := g.isLt
    have qb := q.isLt
    omega
  rcases joins with ⟨insidePaths, paths⟩ | ⟨initial, terminal, cover⟩ | ⟨both, turns⟩
  · have reversedPaths := cut.rising_paths_reversed spans levels paths
    rw [exteriorSide] at reversedPaths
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
    exact reversed.exists_layout_of_rising_covering_shortcut ord inj' reversedLow reversedBelow rising first
  · have reversedTerminal : (gaps g).val = 0 ∨ (gaps g).val = v.length := by
      rw [index g, len]
      rcases terminal with start | finish
      · exact Or.inr (by simp [start])
      · exact Or.inl (by simp [finish])
    have reversedCover : reversed.HasExteriorUnderLowerCeiling hs candidate := by
      rcases cover with paths | ⟨_, turns | ray⟩
      · have reversedPaths := cut.rising_paths_reversed spans levels paths
        rw [exteriorSide] at reversedPaths
        exact Or.inl reversedPaths
      · exact Or.inr ⟨reversedCheck, Or.inl (reverseTurns turns)⟩
      · exact Or.inr ⟨reversedCheck, Or.inr (ray.reversed read index points pointData spans)⟩
    exact reversed.exists_layout_of_rising_enclosed_exterior ord inj' reversedLow reversedBelow exterior
      rise' (initial ▸ enough') reversedTerminal reversedCover first
  · exact reversed.exists_layout_of_double_capped_interior_and_exterior_turns ord inj' reversedCheck
      reversedLow reversedBelow exterior rise' (both ▸ enough') (reverseTurns turns) first

/-- Reversing a falling excursion preserves the size bounds and
exterior paths, so the rising-excursion construction applies. -/
theorem exists_layout_of_falling_covering_excursion (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (fits : cut.HasFallingCoveringExcursion h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, fall, middle, ⟨caps, enough, insidePaths⟩, paths⟩ := fits
  exact cut.exists_layout_of_falling_cut_orders order inj checked low below invisible prior
    e fall middle enough (Or.inl ⟨insidePaths, paths⟩) first

private theorem exterior_of_overlapping_exterior {a b : Gap w}
    (cut : TwoCeilingCut x a b) (order : WordDrawingOrder x h) (before : a < b)
    {p r : Gap w} (exterior : p.val < a.val ∨ b.val < p.val)
    (ra : r ≠ a) (rb : r ≠ b) (overlap : GapOverlap x p r) :
    r.val < a.val ∨ b.val < r.val := by
  have doubled : GapOverlap (fun t => 2 * x t) p r :=
    ⟨Nat.mul_lt_mul_of_pos_left overlap.1 (by decide), Nat.mul_lt_mul_of_pos_left overlap.2 (by decide)⟩
  obtain ⟨side, hasP, hasR⟩ := DiagramCut.overlap_has_common_piece (cut := 2 * cut.left + 1)
    (doubled_drawing_order order).gaps doubled
  rw [cut.doubled_hasGap_iff order before side] at hasP hasR
  have ra' : r.val ≠ a.val := fun eq => ra (Fin.ext eq)
  have rb' : r.val ≠ b.val := fun eq => rb (Fin.ext eq)
  by_cases direction : side = goingRight w a.val <;> simp only [direction, ite_true, ite_false] at hasP hasR <;> omega

/-- A rising path between gaps below both ceilings cannot leave the
exterior. Crossing the cut would require visiting a ceiling gap. -/
theorem exterior_of_rising_below (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    {p r : Gap w} (path : Rising x h p r)
    (exterior : p.val < min g.val q.val ∨ max g.val q.val < p.val)
    (rg : h (gapRun w r) < h (gapRun w g)) (rq : h (gapRun w r) < h (gapRun w q)) :
    r.val < min g.val q.val ∨ max g.val q.val < r.val := by
  have advance {u v : Gap w} (outer : u.val < min g.val q.val ∨ max g.val q.val < u.val)
      (vg : h (gapRun w v) < h (gapRun w g)) (vq : h (gapRun w v) < h (gapRun w q))
      (edge : RisingOverlap x h u v) : v.val < min g.val q.val ∨ max g.val q.val < v.val := by
    have notG : v ≠ g := fun eq => (lt_irrefl _) (eq ▸ vg)
    have notQ : v ≠ q := fun eq => (lt_irrefl _) (eq ▸ vq)
    rcases lt_or_gt_of_ne cut.different with forward | backward
    · simp only [min_eq_left (Fin.le_def.mp forward.le), max_eq_right (Fin.le_def.mp forward.le)] at outer ⊢
      exact exterior_of_overlapping_exterior cut order forward outer notG notQ edge.1
    · simp only [min_eq_right (Fin.le_def.mp backward.le), max_eq_left (Fin.le_def.mp backward.le)] at outer ⊢
      exact exterior_of_overlapping_exterior cut.swap order backward outer notQ notG edge.1
  induction path with
  | single edge => exact advance exterior rg rq edge
  | tail _ edge ih => exact advance (ih (edge.2.trans rg) (edge.2.trans rq)) rg rq edge

/-- Adjacent gaps at different heights meet at a turn and overlap
on the side of their shared endpoint. -/
theorem overlap_of_adjacent_distinct_heights (order : WordDrawingOrder x h)
    {a b : Gap w} (adjacent : a.val + 1 = b.val)
    (different : h (gapRun w a) ≠ h (gapRun w b)) : GapOverlap x a b := by
  let j : Fin w.length := ⟨a.val, by have := b.isLt; omega⟩
  have left : j.castSucc = a := rfl
  have right : j.succ = b := Fin.ext adjacent
  have turn : (w.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
    different (congrArg h (left ▸ right ▸ ray_same_run j ray))
  exact left ▸ right ▸ RayStationStack.incident_gaps_overlap_of_turn order turn

/-- Two caps fit if there are three exterior junctions, or if there
is one exterior junction at each end to replace. -/
def RoomForTwoInteriorCaps (g q : Gap w) : Prop :=
  max g.val q.val + 3 ≤ w.length + min g.val q.val ∨
    min g.val q.val = 1 ∧ max g.val q.val + 1 = w.length

/-- With one exterior gap at each end, each overlaps its adjacent
ceiling at a turn and reaches the upper ceiling. -/
theorem exterior_paths_of_one_turn_at_each_end (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (ends : min g.val q.val = 1 ∧ max g.val q.val + 1 = w.length)
    (p : Gap w) (exterior : p.val < min g.val q.val ∨ max g.val q.val < p.val) : Rising x h p g := by
  have pg : p ≠ g := fun eq => (eq ▸ exterior).elim
    (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
  have pq : p ≠ q := fun eq => (eq ▸ exterior).elim
    (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
  have touches (a b : Gap w) (left : a.val = 1) (right : b.val + 1 = w.length)
      (lowerA : h (gapRun w p) < h (gapRun w a)) (lowerB : h (gapRun w p) < h (gapRun w b))
      (outside : p.val < a.val ∨ b.val < p.val) : Rising x h p a ∨ Rising x h p b := by
    rcases outside with first | last
    · exact Or.inl (.single ⟨overlap_of_adjacent_distinct_heights order (by omega) lowerA.ne, lowerA⟩)
    · exact Or.inr (.single ⟨(overlap_of_adjacent_distinct_heights order (by have := p.isLt; omega)
        lowerB.ne.symm).symm, lowerB⟩)
  have both := below p pg pq
  have nearPort : Rising x h p g ∨ Rising x h p q := by
    rcases le_total g.val q.val with forward | backward
    · rw [min_eq_left forward, max_eq_right forward] at ends exterior
      exact touches g q ends.1 ends.2 (both.trans low) both exterior
    · rw [min_eq_right backward, max_eq_left backward] at ends exterior
      exact (touches q g ends.1 ends.2 both (both.trans low) exterior).symm
  exact nearPort.elim id (fun path => .tail path ⟨cut.overlap.symm, low⟩)

/-- An exterior gap sharing an endpoint with the lower ceiling lies
within its horizontal span, with its other endpoint strictly inside. -/
theorem span_of_adjacent_at_cut (cut : TwoCeilingCut x g q)
    {v : Gap w} (vg : v ≠ g) (vq : v ≠ q) (overlaps : GapOverlap x v q)
    {meet far : WordPoint w}
    (ends : (meet = v.castSucc ∧ far = v.succ) ∨ (meet = v.succ ∧ far = v.castSucc))
    (meets : meet = q.castSucc ∨ meet = q.succ) :
    (x (gapLeft w q) ≤ x (gapLeft w v) ∧ x (gapRight w v) ≤ x (gapRight w q)) ∧ InGap x far q := by
  have noCut := cut.excludes v vg vq
  have inCut := cut.insideSecond
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases meets with same | same <;> have value := congrArg x same <;>
    cases dv : goingRight w v.val <;> cases dq : goingRight w q.val <;>
    simp only [gapLeft, gapRight, dv, dq, Bool.false_eq_true, ite_true, ite_false,
      GapOverlap, InGap] at noCut inCut overlaps ⊢ <;> omega

/-- When a terminal ceiling leaves at most two exterior junctions,
every exterior gap overlaps the other ceiling. -/
theorem exterior_paths_of_short_terminal_cut (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h)
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (short : w.length + min g.val q.val ≤ max g.val q.val + 2)
    (p : Gap w) (exterior : p.val < min g.val q.val ∨ max g.val q.val < p.val) : Rising x h p q := by
  have pg : p ≠ g := fun eq => (eq ▸ exterior).elim
    (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
  have pq : p ≠ q := fun eq => (eq ▸ exterior).elim
    (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
  apply Relation.TransGen.single
  refine ⟨?_, below p pg pq⟩
  rcases terminal with start | finish
  · have gq : g.val ≤ q.val := by omega
    rw [min_eq_left gq, max_eq_right gq] at short exterior
    have qBefore : q.val < p.val := by omega
    have endBound := p.isLt
    by_cases nearEnd : q.val + 1 = p.val
    · exact (overlap_of_adjacent_distinct_heights order nearEnd (below p pg pq).ne.symm).symm
    let r : Gap w := ⟨q.val + 1, by omega⟩
    have rVal : r.val = q.val + 1 := rfl
    have rg : r ≠ g := fun eq => by rw [eq, start] at rVal; omega
    have rq : r ≠ q := fun eq => by rw [eq] at rVal; omega
    have relation : GapOverlap x r q := (overlap_of_adjacent_distinct_heights order rVal (below r rg rq).ne.symm).symm
    have joined : r.castSucc = q.succ := Fin.ext rVal
    have atP : r.succ = p.castSucc := Fin.ext (by change q.val + 1 + 1 = p.val; omega)
    have inside := (cut.span_of_adjacent_at_cut rg rq relation (Or.inl ⟨rfl, rfl⟩) (Or.inr joined)).2
    exact (gap_overlap_at_end inside
      (order.gaps p) (Or.inl atP)).symm
  · have qg : q.val ≤ g.val := by have := q.isLt; omega
    rw [min_eq_right qg, max_eq_left qg] at short exterior
    have pBefore : p.val < q.val := by have := p.isLt; omega
    by_cases nearEnd : p.val + 1 = q.val
    · exact overlap_of_adjacent_distinct_heights order nearEnd (below p pg pq).ne
    let r : Gap w := ⟨p.val + 1, by have := q.isLt; omega⟩
    have rVal : r.val + 1 = q.val := by change p.val + 1 + 1 = q.val; omega
    have rg : r ≠ g := fun eq => by have := q.isLt; rw [eq, finish] at rVal; omega
    have rq : r ≠ q := fun eq => by rw [eq] at rVal; omega
    have relation : GapOverlap x r q := overlap_of_adjacent_distinct_heights order rVal (below r rg rq).ne
    have joined : r.succ = q.castSucc := Fin.ext rVal
    have atP : r.castSucc = p.succ := rfl
    have inside := (cut.span_of_adjacent_at_cut rg rq relation (Or.inr ⟨rfl, rfl⟩) (Or.inl joined)).2
    exact (gap_overlap_at_end inside
      (order.gaps p) (Or.inr atP)).symm

private theorem exists_layout_of_compatible_cut_pieces (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    {e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1)} {short : List Junction}
    (exterior : HasExteriorWallOrder e x h g q short) (fits : cut.HasInteriorAssembly h e)
    (paths : ∀ p : Gap w, DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!e.entering.forward) p →
      p ≠ g → p ≠ q → Rising x h p g) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have keep := exterior
  obtain ⟨words, _, _, excursionRead, long, _, ports, _, leftHeight, rightHeight, _⟩ := exterior
  rcases ports with ⟨atLeft, atRight⟩ | ⟨atLeft, atRight⟩
  · have fall : e.leaving.height < e.entering.height := by
      rw [← leftHeight, ← rightHeight, atLeft, atRight]
      exact low
    have nonempty : e.middle ≠ [] := by
      intro empty
      rw [excursionRead, empty] at long
      exact (lt_irrefl _) long
    exact cut.exists_layout_of_falling_covering_excursion order inj checked low below invisible prior
      ⟨e, fall, nonempty, fits, paths⟩ first
  · have rise : e.entering.height < e.leaving.height := by
      rw [← leftHeight, ← rightHeight, atLeft, atRight]
      exact low
    exact cut.exists_layout_of_rising_covering_shortcut order inj low below ⟨e, short, keep, rise, fits, paths⟩ first

/-- At most one run lies on each exterior side and at least one of
the exterior runs is marked. -/
def HasMarkedSingleRunExteriors (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  ∃ e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1), ∃ short : List Junction,
    HasExteriorWallOrder e x h g q short ∧ e.pre.length ≤ 1 ∧ e.post.length ≤ 1 ∧
      ∃ r ∈ e.pre ++ e.post, r.marks ≠ []

/-- One run on each exterior side supplies exterior enclosure. A ray
in either run pays for two interior caps. -/
theorem exists_layout_of_marked_single_run_exteriors (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (ends : cut.HasMarkedSingleRunExteriors h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, exterior, preOne, postOne, r, member, marked⟩ := ends
  have caps : InteriorCapsFit e .both := by
    have pos := List.length_pos_iff.mpr marked
    have le := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : Run => s.marks.length) member)
    exact Or.inl (show 2 < _ by omega)
  apply cut.exists_layout_of_compatible_cut_pieces order inj checked low below invisible prior exterior
    ⟨.both, caps, fun absent => (absent rfl).elim⟩ _ first
  obtain ⟨words, _, _, _, _, _, ports, _, _, _, _, outCols, _, ⟨front, back⟩, _⟩ := exterior
  intro p onSide pg pq
  have outside := words.mem_exteriorColumns.mp (outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr onSide)
  have rises (port : Gap w) (which : port = g ∨ port = q) (ov : GapOverlap x p port) : Rising x h p g := by
    rcases which with rfl | rfl
    · exact .single ⟨ov, (below p pg pq).trans low⟩
    · exact .tail (.single ⟨ov, below p pg pq⟩) ⟨cut.overlap.symm, low⟩
  rcases outside with before | after
  · have which := ports.imp And.left And.left
    refine rises words.leftPort which (front preOne p (lt_of_le_of_ne before ?_))
    exact fun eq => which.elim (fun gEq => pg ((Fin.ext eq).trans gEq)) (fun qEq => pq ((Fin.ext eq).trans qEq))
  · have which : words.rightPort = g ∨ words.rightPort = q := (ports.imp And.right And.right).symm
    refine rises words.rightPort which (back postOne p (lt_of_le_of_ne after ?_))
    exact fun eq => which.elim (fun gEq => pg ((Fin.ext eq.symm).trans gEq)) (fun qEq => pq ((Fin.ext eq.symm).trans qEq))

/-- A nonempty excursion whose only exterior consists of two unmarked
runs climbing toward the lower ceiling. -/
def HasAscendingExteriorPair (cut : TwoCeilingCut x g q) (h : RunIndex w → Nat) : Prop :=
  ∃ e : TwoRayExcursion (drawWord (fun p => 2 * x p) h) (2 * cut.left + 1), ∃ short : List Junction,
    HasExteriorWallOrder e x h g q short ∧ AscendingExteriorPair e

/-- The exterior turns force both exterior tunnels inside the adjacent
ceiling. The two-cap replacement gives the interior order. -/
theorem exists_layout_of_ascending_exterior_pair (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (shape : cut.HasAscendingExteriorPair h) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨e, short, exterior, pair⟩ := shape
  apply cut.exists_layout_of_compatible_cut_pieces order inj checked low below invisible prior exterior
    ⟨.both, Or.inr (Or.inr ⟨rfl, Or.inr pair⟩), fun absent => (absent rfl).elim⟩ _ first
  obtain ⟨words, beforeRead, afterRead, _, _, _, ports, _, _, _, _, outCols, _⟩ := exterior
  have reads : word (e.pre ++ e.entering :: (e.middle ++ e.leaving :: e.post)) = w :=
    e.drawing ▸ word_drawWord_of_order (doubled_drawing_order order)
  have len := congrArg List.length words.originalRead
  simp only [List.length_append] at len
  have leftPort : words.leftPort.val = words.before.length := rfl
  have rightPort : words.rightPort.val = words.before.length + words.excursion.length := rfl
  have westStep (j : Fin w.length) (letter : w.get j = .west) : RisingOverlap x h j.castSucc j.succ :=
    ⟨RayStationStack.incident_gaps_overlap_of_turn order (by rw [letter]; rfl), order.west j letter⟩
  have eastStep (j : Fin w.length) (letter : w.get j = .east) : RisingOverlap x h j.succ j.castSucc :=
    ⟨(RayStationStack.incident_gaps_overlap_of_turn order (by rw [letter]; rfl)).symm, order.east j letter⟩
  intro p onSide pg pq
  have out := words.mem_exteriorColumns.mp (outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr onSide)
  change p.val ≤ words.leftPort.val ∨ words.rightPort.val ≤ p.val at out
  have missLeft : p.val ≠ words.leftPort.val := fun eq => ports.elim
    (fun pair => pg ((Fin.ext eq).trans pair.1)) (fun pair => pq ((Fin.ext eq).trans pair.1))
  have missRight : p.val ≠ words.rightPort.val := fun eq => ports.elim
    (fun pair => pq ((Fin.ext eq).trans pair.2)) (fun pair => pg ((Fin.ext eq).trans pair.2))
  have extend {a : Gap w} (atPort : a = g ∨ a = q) (walk : Rising x h p a) : Rising x h p g := by
    rcases atPort with rfl | rfl
    · exact walk
    · exact walk.tail ⟨cut.overlap.symm, low⟩
  obtain ⟨r, s, blankR, blankS, climbs, ascends | falls⟩ := pair
  · obtain ⟨prePair, postEmpty, rise, _⟩ := ascends
    have leftAt : words.leftPort.val = 2 := by simp [leftPort, beforeRead, prePair, blankR, blankS]
    have rightAt : words.rightPort.val = w.length := by simp [afterRead, postEmpty] at len; omega
    have before : p.val < 2 := by have := p.isLt; omega
    let core := word (e.entering :: (e.middle ++ [e.leaving]))
    have whole : w = .west :: .west :: core := by
      rw [← reads, prePair, postEmpty]
      change word (r :: s :: e.entering :: (e.middle ++ [e.leaving])) = _
      rw [word, word]
      simp only [core, blankR, blankS, List.map_nil, List.nil_append, climbs.not_gt, rise.not_gt,
        ite_false, List.singleton_append]
    let i : Fin w.length := ⟨0, by simp [whole]⟩
    let j : Fin w.length := ⟨1, by simp [whole]⟩
    have firstWest : w.get i = .west := by simp [List.get_eq_getElem, i, whole]
    have secondWest : w.get j = .west := by simp [List.get_eq_getElem, j, whole]
    have qPort : j.succ = words.leftPort := Fin.ext leftAt.symm
    have lastStep : RisingOverlap x h j.castSucc words.leftPort := qPort ▸ westStep j secondWest
    apply extend (ports.imp And.left And.left)
    by_cases atZero : p.val = 0
    · have start : p = i.castSucc := Fin.ext atZero
      exact start.symm ▸ Relation.TransGen.tail (Relation.TransGen.single (westStep i firstWest)) lastStep
    · have start : p = j.castSucc := Fin.ext (by change p.val = 1; omega)
      exact start.symm ▸ Relation.TransGen.single lastStep
  · obtain ⟨postPair, preEmpty, fall, _⟩ := falls
    have leftAt : words.leftPort.val = 0 := by simp [leftPort, beforeRead, preEmpty]
    have lastTwo : words.after.length = 2 := by simp [afterRead, postPair, blankR, blankS]
    have rightAt : words.rightPort.val + 2 = w.length := by omega
    have after : words.rightPort.val < p.val := by omega
    let core := word (e.entering :: (e.middle ++ [e.leaving]))
    have whole : w = core ++ [Junction.east, Junction.east] := by
      rw [← reads, preEmpty, postPair]
      change word (e.entering :: (e.middle ++ e.leaving :: [s, r])) = _
      rw [show e.entering :: (e.middle ++ e.leaving :: [s, r]) =
        (((e.entering :: e.middle) ++ [e.leaving]) ++ [s]) ++ [r] by simp [List.append_assoc]]
      rw [word_snoc_unmarked ((e.entering :: e.middle) ++ [e.leaving]) s r blankR,
        word_snoc_unmarked (e.entering :: e.middle) e.leaving s blankS]
      simp [core, climbs, fall, List.append_assoc]
    have coreLen : core.length = words.rightPort.val := by
      have size := congrArg List.length whole
      simp only [List.length_append, List.length_cons, List.length_nil] at size
      omega
    let i : Fin w.length := ⟨words.rightPort.val, by omega⟩
    let j : Fin w.length := ⟨words.rightPort.val + 1, by omega⟩
    have firstEast : w.get i = .east := by
      simp [List.get_eq_getElem, i, whole, List.getElem_append_right coreLen.le, coreLen]
    have secondEast : w.get j = .east := by
      simp [List.get_eq_getElem, j, whole, List.getElem_append_right (by omega : core.length ≤ words.rightPort.val + 1), coreLen]
    have lastStep : RisingOverlap x h i.succ words.rightPort := eastStep i firstEast
    apply extend ((ports.imp And.right And.right).symm)
    by_cases atEnd : p.val = w.length
    · have start : p = j.succ := Fin.ext (by change p.val = words.rightPort.val + 1 + 1; omega)
      exact start.symm ▸ Relation.TransGen.tail (Relation.TransGen.single (eastStep j secondEast)) lastStep
    · have start : p = i.succ := Fin.ext (by have := p.isLt; change p.val = words.rightPort.val + 1; omega)
      exact start.symm ▸ Relation.TransGen.single lastStep

private theorem exists_layout_of_ceilings_using_caps (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (room : max g.val q.val + 2 ≤ w.length + min g.val q.val ∨ 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (joins :
      ((∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p g) ∧
        (RoomForTwoInteriorCaps g q ∨
          ∀ p : Gap w, min g.val q.val < p.val → p.val < max g.val q.val → Rising x h p g)) ∨
      ((g.val = 0 ∨ g.val = w.length) ∧
        ((∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p q) ∨
          (ExteriorTurnsOnly g q ∨ ExteriorSingleSeparatingRay x g q))) ∨
      (RoomForTwoInteriorCaps g q ∧ ExteriorTurnsOnly g q))
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨bound, e, _, _, levels, _, _, empty | ⟨valid, shape, orders, exterior⟩⟩ := clipped
  · exact (separated empty.2).elim
  have exteriorKeep := exterior
  obtain ⟨words, prefixRead, suffixRead, excursionRead, long, _, ports, _, leftHeight, _, _, outCols, inCols, _⟩ := exterior
  have portOrder : words.leftPort.val ≤ words.rightPort.val := by
    change words.before.length ≤ words.before.length + words.excursion.length
    omega
  have indices : words.leftPort.val = min g.val q.val ∧ words.rightPort.val = max g.val q.val := by
    rcases ports with ⟨left, right⟩ | ⟨left, right⟩
    · rw [left, right] at portOrder ⊢
      simp only [max_eq_right portOrder, min_eq_left portOrder, and_self]
    · rw [left, right] at portOrder ⊢
      simp only [max_eq_left portOrder, min_eq_right portOrder, and_self]
  have left := indices.1
  have right := indices.2
  change words.before.length = _ at left
  change words.before.length + words.excursion.length = _ at right
  have len := congrArg List.length words.originalRead
  simp only [List.length_append] at len
  have counts (runs : List Run) :
      (runs.map (fun r => r.marks.length + 1)).sum =
        (runs.map (fun r => r.marks.length)).sum + runs.length := by
    induction runs with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  have budget (cost : Nat) (enough : max g.val q.val + (cost + 1) ≤ w.length + min g.val q.val) :
      cost < (e.pre ++ e.post).length + 4 * ((e.pre ++ e.post).map (fun r => r.marks.length)).sum := by
    have enough : cost + 1 ≤ words.before.length + words.after.length := by omega
    rw [prefixRead, suffixRead, counts, counts] at enough
    rw [List.length_append, List.map_append, List.sum_append]
    omega
  have singleRun {runs : List Run} (one : (runs.map (fun r => r.marks.length + 1)).sum = 1) :
      ∃ r, runs = [r] ∧ r.marks = [] := by
    rw [counts] at one
    cases runs with
    | nil => simp at one
    | cons r rest =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at one
      have restEmpty : rest = [] := List.length_eq_zero_iff.mp (by omega)
      have blank : r.marks = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨r, by rw [restEmpty], blank⟩
  have oneCap : InteriorCapsFit e .initial := by
    by_cases enough : max g.val q.val + 2 ≤ w.length + min g.val q.val
    · exact Or.inl (budget 1 enough)
    have interiorQ := room.resolve_left enough
    have atMostOne : words.before.length + words.after.length ≤ 1 := by omega
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases levels with ⟨enter, leave⟩ | ⟨enter, leave⟩
    · have atRight : words.rightPort = q := by
        rcases ports with ⟨_, atRight⟩ | ⟨atLeft, _⟩
        · exact atRight
        · exact (low.ne (atLeft ▸ (leftHeight.trans enter))).elim
      have rightLength : q.val = words.before.length + words.excursion.length :=
        congrArg Fin.val atRight.symm
      have one : words.after.length = 1 := by have := interiorQ.2; omega
      have none : words.before.length = 0 := by omega
      obtain ⟨r, run, blank⟩ := singleRun (suffixRead.symm.trans one)
      exact Or.inr ⟨r, run, blank, List.length_eq_zero_iff.mp (by rw [prefixRead, counts] at none; omega),
        by rwa [enter, leave]⟩
    · have atLeft : words.leftPort = q := by
        rcases ports with ⟨atLeft, _⟩ | ⟨atLeft, _⟩
        · exact (low.ne (atLeft ▸ (leftHeight.trans enter)).symm).elim
        · exact atLeft
      have leftLength : q.val = words.before.length := congrArg Fin.val atLeft.symm
      have one : words.before.length = 1 := by have := interiorQ.1; omega
      have none : words.after.length = 0 := by omega
      obtain ⟨r, run, blank⟩ := singleRun (prefixRead.symm.trans one)
      exact Or.inl ⟨r, run, blank, List.length_eq_zero_iff.mp (by rw [suffixRead, counts] at none; omega),
        by rwa [enter, leave]⟩
  have twoCaps (room : RoomForTwoInteriorCaps g q) : InteriorCapsFit e .both := by
    rcases room with enough | ⟨before, after⟩
    · exact Or.inl (budget 2 enough)
    obtain ⟨r, pre, blankR⟩ := singleRun (prefixRead.symm.trans (left.trans before))
    obtain ⟨s, post, blankS⟩ := singleRun (suffixRead.symm.trans (by omega))
    exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨r, s, pre, post, blankR, blankS⟩⟩)
  have outsidePaths {root : Gap w}
      (outside : ∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p root)
      (p : Gap w)
      (onSide : DiagramCut.HasGap (fun t => 2 * x t) (2 * cut.left + 1) (!e.entering.forward) p)
      (pg : p ≠ g) (pq : p ≠ q) : Rising x h p root := by
    have region := words.mem_exteriorColumns.mp (outCols.symm ▸ DiagramCut.mem_pieceColumns.mpr onSide)
    change p.val ≤ words.before.length ∨ words.before.length + words.excursion.length ≤ p.val at region
    have low : p.val ≠ (min g.val q.val) := by
      rw [← indices.1]
      intro eq
      exact ports.elim (fun pair => pg ((Fin.ext eq).trans pair.1)) (fun pair => pq ((Fin.ext eq).trans pair.1))
    have high : p.val ≠ (max g.val q.val) := by
      rw [← indices.2]
      intro eq
      exact ports.elim (fun pair => pq ((Fin.ext eq).trans pair.2)) (fun pair => pg ((Fin.ext eq).trans pair.2))
    exact outside p (by omega)
  have middle : e.middle ≠ [] := by
    intro empty
    simp [empty] at excursionRead
    omega
  rcases joins with ⟨outside, inside⟩ | ⟨terminal, outside⟩ | ⟨both, turns⟩
  · have fits : cut.HasInteriorAssembly h e := by
      rcases inside with roomForBoth | paths
      · exact ⟨.both, twoCaps roomForBoth, fun absent => (absent rfl).elim⟩
      refine ⟨.initial, oneCap, fun _ p onSide pg pq => ?_⟩
      have region := words.mem_interiorColumns.mp (inCols.symm ▸ DiagramCut.mem_pieceColumns.mpr onSide)
      change words.before.length ≤ p.val ∧ p.val ≤ words.before.length + words.excursion.length at region
      have low : p.val ≠ words.before.length := by
        intro eq
        exact ports.elim (fun pair => pg ((Fin.ext eq).trans pair.1)) (fun pair => pq ((Fin.ext eq).trans pair.1))
      have high : p.val ≠ words.before.length + words.excursion.length := by
        intro eq
        exact ports.elim (fun pair => pq ((Fin.ext eq).trans pair.2)) (fun pair => pg ((Fin.ext eq).trans pair.2))
      exact paths p (by omega) (by omega)
    exact cut.exists_layout_of_compatible_cut_pieces order inj checked low below invisible prior exteriorKeep fits (outsidePaths outside) first
  · have cover : cut.HasExteriorUnderLowerCeiling h e :=
      outside.imp (fun paths => outsidePaths paths) (fun turns => ⟨checked, turns⟩)
    rcases levels with ⟨enter, leave⟩ | ⟨enter, leave⟩
    · have fall : e.leaving.height < e.entering.height := by rwa [enter, leave]
      exact cut.exists_layout_of_falling_cut_orders order inj checked low below invisible prior e fall middle
        oneCap (Or.inr (Or.inl ⟨rfl, terminal, cover⟩)) first
    · have rise : e.entering.height < e.leaving.height := by rwa [enter, leave]
      exact cut.exists_layout_of_rising_enclosed_exterior order inj low below exteriorKeep rise oneCap
        terminal cover first
  · rcases levels with ⟨enter, leave⟩ | ⟨enter, leave⟩
    · have fall : e.leaving.height < e.entering.height := by rwa [enter, leave]
      exact cut.exists_layout_of_falling_cut_orders order inj checked low below invisible prior e fall middle
        (twoCaps both) (Or.inr (Or.inr ⟨rfl, turns⟩)) first
    · have rise : e.entering.height < e.leaving.height := by rwa [enter, leave]
      exact cut.exists_layout_of_double_capped_interior_and_exterior_turns order inj checked low below exteriorKeep
        rise (twoCaps both) turns first

/-- One cap suffices when the interior gaps reach the upper ceiling.
It can replace a lone exterior turn at the lower port. Two caps give
exposure without interior paths. -/
theorem exists_layout_of_ceilings_with_exterior_room (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (room : max g.val q.val + 2 ≤ w.length + min g.val q.val ∨ 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (outside : ∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p g)
    (inside : RoomForTwoInteriorCaps g q ∨
      ∀ p : Gap w, min g.val q.val < p.val → p.val < max g.val q.val → Rising x h p g)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_ceilings_using_caps order inj checked low below invisible prior
    clipped room separated (Or.inl ⟨outside, inside⟩) first

/-- A terminal upper ceiling needs no interior exposure when all
exterior private gaps reach the lower ceiling by rising overlaps. -/
theorem exists_layout_of_terminal_enclosed_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (inside : 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (outside : ∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p q)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_ceilings_using_caps order inj checked low below invisible prior
    clipped (Or.inr inside) separated (Or.inr (Or.inl ⟨terminal, Or.inl outside⟩)) first

/-- At a terminal upper ceiling, a turn-only exterior can be swept
under the lower ceiling and joined to the one-cap interior order. -/
theorem exists_layout_of_terminal_turn_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (inside : 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (turns : ExteriorTurnsOnly g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_ceilings_using_caps order inj checked low below invisible prior
    clipped (Or.inr inside) separated (Or.inr (Or.inl ⟨terminal, Or.inr (Or.inl turns)⟩)) first

/-- A terminal exterior with one separating ray fits under the lower
ceiling and joins the one-cap interior order. -/
theorem exists_layout_of_terminal_separating_ray_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (inside : 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (ray : ExteriorSingleSeparatingRay x g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_ceilings_using_caps order inj checked low below invisible prior
    clipped (Or.inr inside) separated (Or.inr (Or.inl ⟨terminal, Or.inr (Or.inr ray)⟩)) first

/-- A turn-only exterior can be swept under the lower ceiling
and joined at both ports when the interior has room for two caps. -/
theorem exists_layout_of_exterior_turns_with_two_caps (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (clipped : cut.HasClippedOrders h)
    (inside : 0 < q.val ∧ q.val < w.length)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (room : RoomForTwoInteriorCaps g q) (turns : ExteriorTurnsOnly g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  exact cut.exists_layout_of_ceilings_using_caps order inj checked low below invisible prior
    clipped (Or.inr inside) separated (Or.inr (Or.inr ⟨room, turns⟩)) first

end MapFolding.ComponentAssembly.TwoCeilingCut
