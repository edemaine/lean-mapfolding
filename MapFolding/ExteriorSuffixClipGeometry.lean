import MapFolding.ExteriorPrefixClipGeometry
import MapFolding.SeparatedExteriorOrders
import MapFolding.TwoCeilingReversal

/-! Use a separating ray to clip the exterior of an initial upper ceiling. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- The exterior of the initial ceiling has a separating ray. The near
block is turn-only or both blocks rise to their enclosing tunnels. -/
def HasSeparatingExteriorSuffix (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g q : Gap w) : Prop :=
  g.val = 0 ∧ ∃ j : Fin w.length,
    q.val < j.val ∧ (w.get j).switchWalls = true ∧
    (∀ k : Fin w.length, q.val ≤ k.val → k ≠ j → x (markerPoint k) ≠ x (markerPoint j)) ∧
    (∀ p : Gap w, q < p → ¬ InGap x (markerPoint j) p) ∧
    ((∀ k : Fin w.length, q.val ≤ k.val → k < j → (w.get k).switchWalls = false) ∨
      ((∀ p : Gap w, q < p → p ≤ j.castSucc → Rising x h p q) ∧
        (∀ p : Gap w, j.succ < p → Rising x h p j.succ)))

/-- Reversing an initial upper ceiling converts its separated suffix
into a clipped prefix. The resulting wall order transfers back. -/
theorem exists_layout_of_initial_ceiling_with_separating_suffix_ray (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (inj : Function.Injective h) (checked : check (drawWord x h) = true)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j : Fin w.length, ¬ VisibleToGap x h j g)
    (prior : ∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u)
    (separated : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val))
    (shape : HasSeparatingExteriorSuffix x h g q) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨terminal, j, after, ray, distinct, noThrough, paths⟩ := shape
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj', gaps, points, valid, reversedDraw,
    reversedRuns, read, _, index, pointData, gapData⟩ :=
    exists_indexed_reversal_geometry_with_runs order inj checked drawn
  let v := word (pre ++ [last])
  have draw : drawWord xs hs = reverseRuns (drawWord x h) bound mirror := by
    rw [drawn]
    exact reversedDraw.trans reversedRuns
  have levels (p : Gap w) : hs (gapRun v (gaps p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (gapData p).1
  have spans := reversedSpans_of_gap_data order inj ord inj' gaps bound mirror gapData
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
  let rev := reverseIndex len
  have revInvisible (k : Fin v.length) : ¬ VisibleToGap xs hs k (gaps g) := by
    obtain ⟨k, rfl⟩ := rev.surjective k
    exact fun visible => invisible k
      ((visible_reversed_iff order inj ord inj' checked draw read gaps points index pointData levels spans within k g).mp visible)
  have revSize : drawingInductionSize v = drawingInductionSize w := by
    change drawingInductionSize (word (pre ++ [last])) = _
    simp [read]
  have shorter (u : List Junction) (less : drawingInductionSize u < drawingInductionSize v) :
      CompatibleDrawingOrders u := prior u (revSize ▸ less)
  have revTerminal : (gaps g).val = v.length := by rw [index, terminal, Nat.sub_zero, len]
  have qBound := q.isLt
  have qPos : 0 < q.val := Nat.pos_of_ne_zero (fun eq => cut.different (Fin.ext (terminal.trans eq.symm)))
  have revSeparated : ¬ ((gaps g).val + 1 = (gaps q).val ∨ (gaps q).val + 1 = (gaps g).val) := by
    rw [index, index, terminal]
    rintro (eq | eq)
    · omega
    · exact separated (Or.inl (by omega))
  have atIndex (k : Fin w.length) : (rev k).val = w.length - (k.val + 1) := reverseIndex_val len k
  have label (k : Fin w.length) : (v.get (rev k)).switchWalls = (w.get k).switchWalls := by
    have atK := atIndex k
    have kb := k.isLt
    have originalIndex : w.length - 1 - (rev k).val = k.val := by omega
    have readK : v.get (rev k) = (w.get k).reverseTurn := by
      change v[(rev k).val] = _
      rw [List.getElem_of_eq read]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext (by
        simpa only [List.length_reverse] using originalIndex)))
    rw [readK, Junction.switchWalls_reverseTurn]
  have marker (k : Fin w.length) : markerPoint (rev k) = points (markerPoint k) := Fin.ext (by
    simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, atIndex, (pointData _).1]
    have kb := k.isLt
    omega)
  have revBefore : (rev j).val + 1 < (gaps q).val := by
    rw [atIndex, index]
    have jb := j.isLt
    omega
  have revDistinct (k : Fin v.length) (outside : k.val < (gaps q).val) (ne : k ≠ rev j) :
      xs (markerPoint k) ≠ xs (markerPoint (rev j)) := by
    obtain ⟨k, rfl⟩ := rev.surjective k
    intro eq
    rw [marker, marker, (pointData _).2, (pointData _).2] at eq
    have kb := within (markerPoint k)
    have jb := within (markerPoint j)
    have i := atIndex k
    have qi := index q
    have kl := k.isLt
    apply distinct k (by omega) (fun same => ne (congrArg rev same))
    cases mirror <;> simp at eq <;> omega
  have revNoThrough (p : Gap v) (outside : p.val < (gaps q).val) :
      ¬ InGap xs (markerPoint (rev j)) p := by
    obtain ⟨p, rfl⟩ := gaps.surjective p
    rw [marker]
    intro inside
    have pi := index p
    have qi := index q
    exact noThrough p (show q.val < p.val by omega)
      ((inGap_iff_of_reversal_geometry order inj ord inj' gaps bound mirror gapData
        (pointData (markerPoint j)).2 (within (markerPoint j)) p).mp inside)
  let newBound := Finset.univ.sup xs
  have newWithin (p : WordPoint v) : xs p ≤ newBound := Finset.le_sup (Finset.mem_univ p)
  obtain ⟨e, _, _, _, empty | ⟨_, _, _, exterior⟩⟩ :=
    revCut.exists_doubled_shortcut ord inj' valid revLow revBelow revInvisible shorter newWithin
  · exact (revSeparated empty.2).elim
  · suffices ∃ layout : TunnelWallOrder first v.get, RespectsTunnelNesting layout xs hs by
      obtain ⟨layout, nested⟩ := this
      exact exists_layout_of_reversed_nesting read gaps index levels
        (fun p r ov => (spans.overlap p r).mpr ov) layout nested first
    rcases paths with turns | ⟨nearPaths, farPaths⟩
    · have revTurns (k : Fin v.length) (later : rev j < k) (outside : k.val < (gaps q).val) :
          (v.get k).switchWalls = false := by
        obtain ⟨k, rfl⟩ := rev.surjective k
        rw [label]
        have atK := atIndex k
        have atJ := atIndex j
        have gq := index q
        have kl := k.isLt
        have jl := j.isLt
        exact turns k (by omega) (show k.val < j.val by have : (rev j).val < (rev k).val := later; omega)
      have reverseShape := HasClippedExteriorPrefix.of_separating_ray revCut.swap ord inj' valid revTerminal
        (show (gaps q).val < (gaps g).val by rw [index, revTerminal, len]; omega)
        revLow revBelow revBefore ((label j).trans ray) revTurns revDistinct revNoThrough
      exact revCut.exists_layout_of_final_ceiling_with_prefix_shortcut ord inj' valid
        revLow revBelow shorter ⟨e, _, exterior⟩ revSeparated reverseShape first
    · have revRise {p r : Gap w} (path : Rising x h p r) : Rising xs hs (gaps p) (gaps r) :=
        Relation.TransGen.lift gaps (fun a b edge =>
          ⟨(spans.overlap a b).mpr edge.1, by rw [levels, levels]; exact edge.2⟩) p r path
      have atNear : (rev j).succ = gaps j.castSucc := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_castSucc, index, atIndex]
        have jb := j.isLt
        omega)
      have atFar : (rev j).castSucc = gaps j.succ := Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_succ, index, atIndex])
      have revRooted : HasRootedExteriorPrefix xs hs (gaps g) (gaps q) := by
        refine ⟨revTerminal, rev j, revBefore, (label j).trans ray, revDistinct, revNoThrough, ?_, ?_⟩
        · intro p near earlier
          obtain ⟨p, rfl⟩ := gaps.surjective p
          rw [atNear] at near
          have n : (gaps j.castSucc).val ≤ (gaps p).val := near
          have l : (gaps p).val < (gaps q).val := earlier
          rw [index, index, Fin.val_castSucc] at n
          rw [index, index] at l
          exact revRise (nearPaths p (show q.val < p.val by omega) (show p.val ≤ j.val by omega))
        · intro p earlier
          obtain ⟨p, rfl⟩ := gaps.surjective p
          rw [atFar] at earlier ⊢
          have l : (gaps p).val < (gaps j.succ).val := earlier
          rw [index, index, Fin.val_succ] at l
          exact revRise (farPaths p (show j.val + 1 < p.val by omega))
      exact revCut.exists_layout_of_final_ceiling_with_rooted_shortcut ord inj' revLow revBelow
        ⟨e, _, exterior⟩ revSeparated revRooted first

end MapFolding.ComponentAssembly.TwoCeilingCut
