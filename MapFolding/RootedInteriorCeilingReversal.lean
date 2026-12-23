import MapFolding.RootedInteriorCeilings
import MapFolding.TwoCeilingReversal

/-! Reverse the rooted exterior of a falling interior excursion. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram DiagramSeparator RayFaceAccounting TunnelInsertion

variable {w v : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {xs : WordPoint v → Nat} {hs : RunIndex v → Nat}
variable {g q : Gap w}

/-- Read the rooted exterior from its final block. The ray lies on
the page opposite the exterior junction incident to the upper gap. -/
def HasRootedExteriorAfterCeilings (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  g.val + 1 < q.val ∧ 0 < g.val ∧ ∃ j : Fin w.length,
    q.val < j.val ∧ (w.get j).switchWalls = true ∧ j.val % 2 = g.val % 2 ∧
    (∀ p s : Gap w, j.succ ≤ p → (q < s ∧ s ≤ j.castSucc) ∨ s < g → ¬ GapOverlap x p s) ∧
    (∀ p : Gap w, (q < p ∧ p ≤ j.castSucc) ∨ p < g → Rising x h p q) ∧
    (∀ p : Gap w, j.succ < p → Rising x h p j.succ)

private theorem HasRootedExteriorAfterCeilings.reversed
    (shape : HasRootedExteriorAfterCeilings x h g q) (read : v = reverseWord w) (gaps : Gap w ≃ Gap v)
    (index : ∀ p, (gaps p).val = w.length - p.val)
    (levels : ∀ p, hs (gapRun v (gaps p)) = h (gapRun w p))
    (overlap : ∀ p s, GapOverlap xs (gaps p) (gaps s) ↔ GapOverlap x p s) :
    HasRootedExteriorBeforeCeilings xs hs (gaps g) (gaps q) := by
  obtain ⟨space, starts, j, after, ray, page, separated, near, far⟩ := shape
  have len : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let k := reverseIndex len j
  have atK : k.val = w.length - (j.val + 1) := reverseIndex_val len j
  have jBound := j.isLt
  have qBound := q.isLt
  have gBound := g.isLt
  have rayLabel : (v.get k).switchWalls = true := by
    have oldIndex : w.length - 1 - k.val = j.val := by omega
    have label : v.get k = (w.get j).reverseTurn := by
      change v[k.val] = _
      rw [List.getElem_of_eq read]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext (by
        simpa only [List.length_reverse] using oldIndex)))
    rw [label, Junction.switchWalls_reverseTurn]
    exact ray
  have port : k.castSucc = gaps j.succ := Fin.ext (by rw [Fin.val_castSucc, atK, index, Fin.val_succ])
  have laterPort : k.succ = gaps j.castSucc := Fin.ext (by
    rw [Fin.val_succ, atK, index, Fin.val_castSucc]
    omega)
  have farIndex (p : Gap w) : gaps p ≤ k.castSucc ↔ j.succ ≤ p := by
    change (gaps p).val ≤ k.val ↔ j.val + 1 ≤ p.val
    rw [index, atK]
    have pb := p.isLt
    omega
  have nearIndex (p : Gap w) : ((k.succ ≤ gaps p ∧ gaps p < gaps q) ∨ gaps g < gaps p) ↔
      (q < p ∧ p ≤ j.castSucc) ∨ p < g := by
    rw [laterPort]
    change (((gaps j.castSucc).val ≤ (gaps p).val ∧ (gaps p).val < (gaps q).val) ∨
      (gaps g).val < (gaps p).val) ↔ (q.val < p.val ∧ p.val ≤ j.val) ∨ p.val < g.val
    simp only [index, Fin.val_castSucc]
    have pb := p.isLt
    omega
  have rises {p s : Gap w} (path : Rising x h p s) : Rising xs hs (gaps p) (gaps s) :=
    Relation.TransGen.lift gaps (fun a b step =>
      ⟨(overlap a b).mpr step.1, by rw [levels, levels]; exact step.2⟩) p s path
  refine ⟨by rw [index, index]; omega, by rw [index, len]; omega,
    k, by rw [atK, index]; omega, rayLabel, ?_, ?_, ?_, ?_⟩
  · rw [atK, index]
    omega
  · intro p s early late intersects
    obtain ⟨p, rfl⟩ := gaps.surjective p
    obtain ⟨s, rfl⟩ := gaps.surjective s
    exact separated p s ((farIndex p).mp early) ((nearIndex s).mp late) ((overlap p s).mp intersects)
  · intro p late
    obtain ⟨p, rfl⟩ := gaps.surjective p
    exact rises (near p ((nearIndex p).mp late))
  · intro p early
    obtain ⟨p, rfl⟩ := gaps.surjective p
    rw [port] at early ⊢
    have before : (gaps p).val < (gaps j.succ).val := early
    rw [index, index, Fin.val_succ] at before
    exact rises (far p (show j.val + 1 < p.val by omega))

/-- Read a rooted final exterior backward, obtain its smaller shortcut,
and transport the assembled wall order to the original traversal. -/
theorem exists_layout_of_rooted_suffix_at_interior_ceilings (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (shape : HasRootedExteriorAfterCeilings x h g q) (first : Bool) :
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
  have revShape := shape.reversed read gaps index levels spans.overlap
  let rightBound := Finset.univ.sup xs
  have bounded (p : WordPoint v) : xs p ≤ rightBound := Finset.le_sup (Finset.mem_univ p)
  obtain ⟨e, _, _, _, empty | ⟨_, _, _, exterior⟩⟩ := revCut.exists_doubled_shortcut ord inj' valid
    revLow revBelow revInvisible shorter bounded
  · have space := revShape.1
    exfalso
    rcases empty.2 with eq | eq <;> omega
  · obtain ⟨layout, nested⟩ := revCut.exists_layout_of_rooted_prefix_at_interior_ceilings ord inj'
      revLow revBelow ⟨e, _, exterior⟩ revShape first
    exact exists_layout_of_reversed_nesting read gaps index levels
      (fun p r ov => (spans.overlap p r).mpr ov) layout nested first

end MapFolding.ComponentAssembly.TwoCeilingCut
