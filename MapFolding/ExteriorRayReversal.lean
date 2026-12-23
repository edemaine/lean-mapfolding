import MapFolding.ExteriorRayGeometry
import MapFolding.TwoCeilingReversal

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram TunnelInsertion

variable {w v : List Junction} {x : WordPoint w → Nat} {xs : WordPoint v → Nat}

/-- Reversing traversal preserves the exterior ray and its separation
of the private columns. -/
theorem ExteriorSingleSeparatingRay.reversed {g q : Gap w} {gaps : Gap w ≃ Gap v}
    {bound : Nat} {mirror : Bool} (shape : ExteriorSingleSeparatingRay x g q)
    (read : v = reverseWord w) (index : ∀ p, (gaps p).val = w.length - p.val)
    (points : WordPoint w ≃ WordPoint v)
    (pointData : ∀ p, (points p).val = w.length + 1 - p.val ∧
      xs (points p) = if mirror then bound - x p else x p)
    (spans : ReversedSpans x xs gaps bound mirror) :
    ExteriorSingleSeparatingRay xs (gaps g) (gaps q) := by
  let len := (congrArg List.length read).trans (reverseWord_length w)
  let rev := reverseIndex len
  have label (k : Fin w.length) : (v.get (rev k)).switchWalls = (w.get k).switchWalls := by
    have atK := reverseIndex_val len k
    have eq : w.length - 1 - (rev k).val = k.val := by
      have := k.isLt
      unfold rev
      omega
    have readK : v.get (rev k) = (w.get k).reverseTurn := by
      change v[(rev k).val] = _
      rw [List.getElem_of_eq read]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      exact congrArg Junction.reverseTurn (congrArg w.get (Fin.ext eq))
    rw [readK, Junction.switchWalls_reverseTurn]
  have gb := g.isLt
  have qb := q.isLt
  have outside (k : Fin w.length) :
      ((rev k).val < min (gaps g).val (gaps q).val ∨ max (gaps g).val (gaps q).val ≤ (rev k).val) ↔
        (k.val < min g.val q.val ∨ max g.val q.val ≤ k.val) := by
    have kb := k.isLt
    rw [show (rev k).val = w.length - (k.val + 1) from reverseIndex_val len k, index g, index q]
    omega
  obtain ⟨j, atJ, ray, notIncident, onlyTurns, noThrough⟩ := shape
  have jb := j.isLt
  refine ⟨rev j, (outside j).mpr atJ, (label j).trans ray, ?_, ?_, ?_⟩
  · have left : (rev j).castSucc = gaps j.succ := Fin.ext (by
      simp only [rev, Fin.val_castSucc, reverseIndex_val, index, Fin.val_succ])
    have right : (rev j).succ = gaps j.castSucc := Fin.ext (by
      simp only [rev, Fin.val_succ, reverseIndex_val, index, Fin.val_castSucc]
      omega)
    intro face
    exact notIncident ((face.imp (fun eq => gaps.injective (eq.trans left))
      (fun eq => gaps.injective (eq.trans right))).symm)
  · intro k hk ne
    obtain ⟨k, rfl⟩ := rev.surjective k
    exact (label k).trans (onlyTurns k ((outside k).mp hk) (fun eq => ne (congrArg rev eq)))
  · intro p hp through
    obtain ⟨p, rfl⟩ := gaps.surjective p
    have pb := p.isLt
    rw [index g, index q, index p] at hp
    have atP : p.val < min g.val q.val ∨ max g.val q.val < p.val := by omega
    have marker : markerPoint (rev j) = points (markerPoint j) := Fin.ext (by
      simp only [markerPoint, Fin.val_castSucc, Fin.val_succ, rev, reverseIndex_val, (pointData _).1]
      omega)
    rw [marker] at through
    have point := (pointData (markerPoint j)).2
    obtain ⟨lo, hi, ends⟩ := spans p
    apply noThrough p atP
    unfold InGap at through ⊢
    cases mirror <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at ends point <;> omega

end MapFolding.ComponentAssembly.TwoCeilingCut
