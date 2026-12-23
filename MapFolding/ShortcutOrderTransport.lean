import MapFolding.ShortcutWord
import MapFolding.WordReversal

/-! Transport retained wall ranks through reversal of a shortcut. -/

namespace MapFolding.TunnelWallOrder

private theorem reverseWord_get (w : List Junction) (i : Fin (reverseWord w).length) :
    (reverseWord w).get i = (w.get (i.cast (reverseWord_length w)).rev).reverseTurn := by
  let j := i.cast (reverseWord_length w)
  change (reverseWord w).get (j.cast (reverseWord_length w).symm) = (w.get j.rev).reverseTurn
  simp only [reverseWord,List.get_eq_getElem,List.getElem_map,List.getElem_reverse,Fin.val_rev]
  congr 2
  change w.length - 1 - j.val = w.length - (j.val + 1)
  omega

private theorem exists_reverseWord_order
    {w : List Junction} {first : Bool} (layout : TunnelWallOrder first w.get) :
    ∃ rev : TunnelWallOrder (tunnelPhase first w.get (Fin.last w.length)) (reverseWord w).get,
      ∀ p, (rev.wallRank p).val =
        (layout.wallRank (p.1,(p.2.cast (congrArg (·+1) (reverseWord_length w))).rev)).val := by
  have read := funext (reverseWord_get w)
  let rev := read ▸ castLength (reverseWord_length w) layout.reverse
  refine ⟨rev,?_⟩
  intro ⟨side,p⟩
  dsimp only [rev]
  generalize h : (reverseWord w).get = word at read ⊢
  cases read
  exact wallRank_val_castLength _ layout.reverse side p

/-- Reversing a shortcut obtained by reading backwards retains exactly the
original columns before its first cut and after its last cut. -/
theorem reverse_shortcut_order {w : List Junction} {first backFirst : Bool}
    (layout : TunnelWallOrder first w.get) {lo hi : Fin w.length} (ordered : lo < hi)
    (shortcut : Junction)
    {back : List Junction}
    (backRead : back = (reverseWord w).take hi.rev.val ++ shortcut :: (reverseWord w).drop (lo.rev.val+1))
    (backOrder : TunnelWallOrder backFirst back.get)
    (backCol : Fin (back.length+1) → Fin (w.length+1))
    (backLocation : ∀ p, (backCol p).val =
      if p.val ≤ hi.rev.val then p.val else p.val + (lo.rev.val-hi.rev.val))
    (backRank : ∀ a b, backOrder.wallRank a < backOrder.wallRank b ↔
      layout.wallRank (a.1,(backCol a.2).rev) < layout.wallRank (b.1,(backCol b.2).rev)) :
    let reduced := w.take lo.val ++ shortcut.reverseTurn :: w.drop (hi.val+1)
    ∃ newFirst : Bool, ∃ shorter : TunnelWallOrder newFirst reduced.get,
      ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
        (∀ p, (col p).val = if p.val ≤ lo.val then p.val else p.val + (hi.val-lo.val)) ∧
        ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
          layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2) := by
  let reduced := w.take lo.val ++ shortcut.reverseTurn :: w.drop (hi.val+1)
  have read : reverseWord back = reduced := backRead ▸ reverseWord_take_shortcut w lo hi shortcut
  have size : reduced.length + (hi.val-lo.val) = w.length := by
    have := hi.isLt
    have : lo.val < hi.val := ordered
    simp only [reduced,List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  have backwardsSize : lo.rev.val-hi.rev.val = hi.val-lo.val := by
    have := hi.isLt
    have := lo.isLt
    simp only [Fin.val_rev]
    omega
  obtain ⟨rev,revRank⟩ := exists_reverseWord_order backOrder
  have revSize : (reverseWord back).length = back.length := reverseWord_length back
  let reflected := tunnelPhase backFirst back.get (Fin.last back.length)
  have transport (v : List Junction) (eq : reverseWord back = v)
      (size : v.length+(hi.val-lo.val) = w.length) :
      ∃ shorter : TunnelWallOrder reflected v.get,
        ∃ col : Fin (v.length+1) → Fin (w.length+1),
          (∀ p, (col p).val = if p.val ≤ lo.val then p.val else p.val + (hi.val-lo.val)) ∧
          ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
            layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2) := by
    subst v
    let mirror (p : Fin ((reverseWord back).length+1)) := (p.cast (congrArg (·+1) revSize)).rev
    refine ⟨rev,fun p => (backCol (mirror p)).rev,?_,?_⟩
    · intro p
      have h := p.isLt
      have loFits := lo.isLt
      have hiFits := hi.isLt
      change ((backCol (mirror p)).rev).val = _
      rw [Fin.val_rev,backLocation,backwardsSize]
      simp only [mirror,Fin.val_rev,Fin.val_cast] at *
      split_ifs <;> omega
    · intro a b
      change (rev.wallRank a).val < (rev.wallRank b).val ↔ _
      rw [revRank,revRank]
      exact backRank (a.1,mirror a.2) (b.1,mirror b.2)
  exact ⟨reflected,transport reduced read size⟩

end MapFolding.TunnelWallOrder
