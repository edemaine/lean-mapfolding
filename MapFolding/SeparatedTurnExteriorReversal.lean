import MapFolding.UpperSeparatedTurnExterior
import MapFolding.TwoCeilingReversal

/-! Reverse a separating exterior ray beyond the lower ceiling. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting TunnelInsertion

variable {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
variable {g q : Gap w}

/-- A ray in the lower ceiling's suffix separates the private exterior
gaps. The private gaps before the upper ceiling are on the near side. -/
def HasSeparatedTurnExteriorAfterCeilings (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  g.val + 1 < q.val ∧ ∃ j : Fin w.length,
    q.val < j.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, (k.val < g.val ∨ q.val ≤ k.val) → k ≠ j →
      (w.get k).switchWalls = false) ∧
    (∀ p : Gap w, j.succ ≤ p → OnRaySide x (x (markerPoint j)) (goingRight w j.val) p) ∧
    (∀ p : Gap w, (q < p ∧ p ≤ j.castSucc) ∨ p < g →
      OnRaySide x (x (markerPoint j)) (!goingRight w j.val) p)

/-- The separating ray lies in the upper ceiling's prefix. -/
def HasSeparatedTurnExteriorBeforeUpperCeiling (x : WordPoint w → Nat) (g q : Gap w) : Prop :=
  HasSeparatedTurnExteriorBeforeCeilings x q g

private theorem reversed_junction_kind
    (read : v = reverseWord w) (i : Fin w.length) :
    (v.get (reverseIndex ((congrArg List.length read).trans (reverseWord_length w)) i)).switchWalls =
      (w.get i).switchWalls := by
  let rev := reverseIndex ((congrArg List.length read).trans (reverseWord_length w))
  have size := i.isLt
  have oldIndex : w.length - 1 - (rev i).val = i.val := by
    unfold rev
    rw [reverseIndex_val]
    omega
  change (v.get (rev i)).switchWalls = _
  have readLabel : v.get (rev i) = (w.get i).reverseTurn := by
    change v[(rev i).val] = _
    rw [List.getElem_of_eq read]
    simp only [reverseWord, List.getElem_map, List.getElem_reverse]
    exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext (by
      simpa only [List.length_reverse] using oldIndex)))
  rw [readLabel, Junction.switchWalls_reverseTurn]

private theorem side_of_reversed_exterior_ray
    (len : v.length = w.length) (gaps : Gap w ≃ Gap v) (points : WordPoint w ≃ WordPoint v)
    {bound : Nat} {mirror : Bool}
    (pointData : ∀ p, (points p).val = w.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (spans : ReversedSpans x xs gaps bound mirror) (j : Fin w.length) (p : Gap w) {heading : Bool}
    (onSide : OnRaySide x (x (markerPoint j)) heading p) :
    OnRaySide xs (xs (markerPoint (reverseIndex len j))) (heading ^^ mirror) (gaps p) := by
  have marker : markerPoint (reverseIndex len j) = points (markerPoint j) := Fin.ext (by
    have := j.isLt
    simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, reverseIndex_val, (pointData _).1]
    omega)
  have boundJ : x (markerPoint j) ≤ bound := by
    have ends := marker_at_end_of_incident_gap (x := x) (show GapIncident j.succ j from Or.inr rfl)
    rcases ends with atLeft | atRight
    · exact atLeft ▸ (spans j.succ).1
    · exact atRight ▸ (spans j.succ).2.1
  rw [marker, (pointData _).2]
  obtain ⟨lo, hi, ends⟩ := spans p
  cases heading <;> cases mirror <;> simp [OnRaySide] at ends onSide ⊢ <;> omega

private theorem HasSeparatedTurnExteriorAfterCeilings.reversed
    (shape : HasSeparatedTurnExteriorAfterCeilings x g q)
    (read : v = reverseWord w) (gaps : Gap w ≃ Gap v) (points : WordPoint w ≃ WordPoint v)
    (index : ∀ p, (gaps p).val = w.length - p.val)
    {bound : Nat} {mirror : Bool}
    (pointData : ∀ p, (points p).val = w.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (spans : ReversedSpans x xs gaps bound mirror) (reversed : WordDrawingOrder xs hs) :
    HasSeparatedTurnExteriorBeforeCeilings xs (gaps g) (gaps q) := by
  obtain ⟨space, j, after, ray, turns, far, near⟩ := shape
  have len : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let rev := reverseIndex len
  let k := rev j
  have indexOf (i : Fin w.length) : (rev i).val = w.length - (i.val + 1) := reverseIndex_val len i
  have label (i : Fin w.length) : (v.get (rev i)).switchWalls = (w.get i).switchWalls :=
    reversed_junction_kind read i
  have rayK : (v.get k).switchWalls = true := (label j).trans ray
  have portK : k.castSucc = gaps j.succ := Fin.ext (by
    simp only [k, Fin.val_castSucc, indexOf, index, Fin.val_succ])
  have side (p : Gap w) {heading : Bool} (onSide : OnRaySide x (x (markerPoint j)) heading p) :
      OnRaySide xs (xs (markerPoint k)) (heading ^^ mirror) (gaps p) :=
    side_of_reversed_exterior_ray len gaps points pointData spans j p onSide
  have farHeading : (goingRight w j.val ^^ mirror) = !goingRight v k.val := by
    have moved := side j.succ (sides_at_exterior_ray (x := x) ray).2
    rw [← portK] at moved
    have atK := (sides_at_exterior_ray (x := xs) rayK).1
    have width := reversed.gaps k.castSucc
    cases beforeDir : goingRight w j.val <;> cases afterDir : goingRight v k.val <;> cases mirror <;>
      simp [OnRaySide, beforeDir, afterDir] at moved atK ⊢ <;> omega
  have nearHeading : (!goingRight w j.val ^^ mirror) = goingRight v k.val := by
    cases beforeDir : goingRight w j.val <;> cases afterDir : goingRight v k.val <;> cases mirror <;>
      simp_all
  have gBound := g.isLt
  have qBound := q.isLt
  have jBound := j.isLt
  refine ⟨by rw [index, index]; omega, k, by rw [show k.val = _ from indexOf j, index]; omega,
    rayK, ?_, ?_, ?_⟩
  · intro l outside ne
    obtain ⟨l, rfl⟩ := rev.surjective l
    rw [label]
    have lBound := l.isLt
    rw [indexOf, index, index] at outside
    exact turns l (by omega) (fun eq => ne (congrArg rev eq))
  · intro p early
    obtain ⟨p, rfl⟩ := gaps.surjective p
    have atP : (gaps p).val ≤ k.val := early
    have pBound := p.isLt
    rw [index, show k.val = _ from indexOf j] at atP
    rw [← farHeading]
    exact side p (far p (show j.val + 1 ≤ p.val by omega))
  · intro p loc
    obtain ⟨p, rfl⟩ := gaps.surjective p
    have atP : (k.val + 1 ≤ (gaps p).val ∧ (gaps p).val < (gaps q).val) ∨
        (gaps g).val < (gaps p).val := loc
    have pBound := p.isLt
    rw [index, index, index, show k.val = _ from indexOf j] at atP
    rw [← nearHeading]
    exact side p (near p (show (q.val < p.val ∧ p.val ≤ j.val) ∨ p.val < g.val by omega))

private theorem HasSeparatedTurnExteriorBeforeUpperCeiling.reversed
    (shape : HasSeparatedTurnExteriorBeforeUpperCeiling x g q)
    (read : v = reverseWord w) (gaps : Gap w ≃ Gap v) (points : WordPoint w ≃ WordPoint v)
    (index : ∀ p, (gaps p).val = w.length - p.val)
    {bound : Nat} {mirror : Bool}
    (pointData : ∀ p, (points p).val = w.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (spans : ReversedSpans x xs gaps bound mirror) (reversed : WordDrawingOrder xs hs) :
    HasSeparatedTurnExteriorAfterUpperCeiling xs (gaps g) (gaps q) := by
  obtain ⟨space, j, before, ray, turns, far, near⟩ := shape
  have len : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let rev := reverseIndex len
  let k := rev j
  have indexOf (i : Fin w.length) : (rev i).val = w.length - (i.val + 1) := reverseIndex_val len i
  have label (i : Fin w.length) : (v.get (rev i)).switchWalls = (w.get i).switchWalls :=
    reversed_junction_kind read i
  have rayK : (v.get k).switchWalls = true := (label j).trans ray
  have jBound := j.isLt
  have portK : k.succ = gaps j.castSucc := Fin.ext (by
    simp only [k, Fin.val_succ, indexOf, index, Fin.val_castSucc]
    omega)
  have side (p : Gap w) {heading : Bool} (onSide : OnRaySide x (x (markerPoint j)) heading p) :
      OnRaySide xs (xs (markerPoint k)) (heading ^^ mirror) (gaps p) :=
    side_of_reversed_exterior_ray len gaps points pointData spans j p onSide
  have farHeading : (!goingRight w j.val ^^ mirror) = goingRight v k.val := by
    have moved := side j.castSucc (sides_at_exterior_ray (x := x) ray).1
    rw [← portK] at moved
    have atK := (sides_at_exterior_ray (x := xs) rayK).2
    have width := reversed.gaps k.succ
    cases beforeDir : goingRight w j.val <;> cases afterDir : goingRight v k.val <;> cases mirror <;>
      simp [OnRaySide, beforeDir, afterDir] at moved atK ⊢ <;> omega
  have nearHeading : (goingRight w j.val ^^ mirror) = !goingRight v k.val := by
    cases beforeDir : goingRight w j.val <;> cases afterDir : goingRight v k.val <;> cases mirror <;>
      simp_all
  have gBound := g.isLt
  have qBound := q.isLt
  refine ⟨by rw [index, index]; omega, k, by rw [show k.val = _ from indexOf j, index]; omega,
    rayK, ?_, ?_, ?_⟩
  · intro l outside ne
    obtain ⟨l, rfl⟩ := rev.surjective l
    rw [label]
    have lBound := l.isLt
    rw [indexOf, index, index] at outside
    exact turns l (by omega) (fun eq => ne (congrArg rev eq))
  · intro p late
    obtain ⟨p, rfl⟩ := gaps.surjective p
    have atP : k.val + 1 ≤ (gaps p).val := late
    have pBound := p.isLt
    rw [index, show k.val = _ from indexOf j] at atP
    rw [← farHeading]
    exact side p (far p (show p.val ≤ j.val by omega))
  · intro p loc
    obtain ⟨p, rfl⟩ := gaps.surjective p
    have atP : ((gaps g).val < (gaps p).val ∧ (gaps p).val ≤ k.val) ∨
        (gaps p).val < (gaps q).val := loc
    have pBound := p.isLt
    rw [index, index, index, show k.val = _ from indexOf j] at atP
    rw [← nearHeading]
    exact side p (near p (show (j.val + 1 ≤ p.val ∧ p.val < g.val) ∨ q.val < p.val by omega))

/-- Reverse a falling cut and assemble a separating ray on either
exterior flank. -/
theorem exists_layout_of_falling_cut_with_separated_turn_exterior (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (shape : HasSeparatedTurnExteriorAfterCeilings x g q ∨
      (q.val < w.length ∧ HasSeparatedTurnExteriorBeforeUpperCeiling x g q)) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', gaps, points, valid, reversedDraw,
    reversedRuns, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry_with_runs order injective checked drawn
  let v := word (pre ++ [last])
  have draw : drawWord xs hs = reverseRuns (drawWord x h) bound mirror := by
    rw [drawn]
    exact reversedDraw.trans reversedRuns
  have levels (p : Gap w) : hs (gapRun v (gaps p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have spans := reversedSpans_of_gap_data order injective ord inj' gaps bound mirror gapData
  have ends (p : Gap w) : x p.castSucc ≤ bound ∧ x p.succ ≤ bound := by
    have edges : x (gapLeft w p) ≤ bound ∧ x (gapRight w p) ≤ bound := ⟨(spans p).1, (spans p).2.1⟩
    cases dir : goingRight w p.val <;> simpa [gapLeft, gapRight, dir, and_comm] using edges
  have within (p : WordPoint w) : x p ≤ bound := by
    refine Fin.lastCases ?_ (fun p => (ends p).1) p
    simpa only [Fin.succ_last] using (ends (Fin.last w.length)).2
  let revCut := cut.reversed spans
  have revLow : hs (gapRun v (gaps q)) < hs (gapRun v (gaps g)) := by rwa [levels, levels]
  have revBelow (p : Gap v) (pg : p ≠ gaps g) (pq : p ≠ gaps q) :
      hs (gapRun v p) < hs (gapRun v (gaps q)) := by
    obtain ⟨p, rfl⟩ := gaps.surjective p
    rw [levels, levels]
    exact below p (fun eq => pg (congrArg gaps eq)) (fun eq => pq (congrArg gaps eq))
  have len : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  have revInvisible (k : Fin v.length) : ¬ VisibleToGap xs hs k (gaps g) := by
    obtain ⟨k, rfl⟩ := (reverseIndex len).surjective k
    exact fun visible => invisible k
      ((visible_reversed_iff order injective ord inj' checked draw read gaps points index pointData levels spans within k g).mp visible)
  have revSize : drawingInductionSize v = drawingInductionSize w := by
    change drawingInductionSize (word (pre ++ [last])) = _
    simp [read]
  have shorter (u : List Junction) (less : drawingInductionSize u < drawingInductionSize v) :
      CompatibleDrawingOrders u := prior u (revSize ▸ less)
  have revShape : HasSeparatedTurnExteriorBeforeCeilings xs (gaps g) (gaps q) ∨
      (0 < (gaps q).val ∧ HasSeparatedTurnExteriorAfterUpperCeiling xs (gaps g) (gaps q)) := by
    rcases shape with suffix | ⟨inside, initial⟩
    · exact Or.inl (suffix.reversed read gaps points index pointData spans ord)
    · exact Or.inr ⟨by rw [index]; omega, initial.reversed read gaps points index pointData spans ord⟩
  let rightBound := Finset.univ.sup xs
  have bounded (p : WordPoint v) : xs p ≤ rightBound := Finset.le_sup (Finset.mem_univ p)
  obtain ⟨e, _, _, _, empty | ⟨_, _, _, exterior⟩⟩ := revCut.exists_doubled_shortcut ord inj' valid
    revLow revBelow revInvisible shorter bounded
  · have space : (gaps q).val + 1 < (gaps g).val :=
      revShape.elim (fun initial => initial.1) (fun suffix => suffix.2.1)
    exfalso
    rcases empty.2 with eq | eq <;> omega
  · have layouts : ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs := by
      rcases revShape with initial | ⟨inside, suffix⟩
      · exact revCut.exists_layout_of_separated_turn_prefix_at_ceilings ord inj' valid
          revLow revBelow ⟨e, _, exterior⟩ initial first
      · exact revCut.exists_layout_of_separated_turn_suffix_after_upper_ceiling ord inj' valid
          revLow revBelow ⟨e, _, exterior⟩ inside suffix first
    obtain ⟨layout, nested⟩ := layouts
    exact exists_layout_of_reversed_nesting read gaps index levels
      (fun p r ov => (spans.overlap p r).mpr ov) layout nested first

theorem exists_layout_of_separated_turn_suffix_at_ceilings (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (shape : HasSeparatedTurnExteriorAfterCeilings x g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  cut.exists_layout_of_falling_cut_with_separated_turn_exterior order injective checked low below
    invisible prior (Or.inl shape) first

end MapFolding.ComponentAssembly.TwoCeilingCut
