import MapFolding.OpeningReturnShortcut
import MapFolding.ShortcutWord

/-! From an exposed return in the original indexing to a shorter folded word. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

private theorem wallRank_val_castLength
    {m n : Nat} {first : Bool} {word : Fin n → Junction} (eq : m = n)
    (layout : TunnelWallOrder first word) (a : Bool) (p : Fin (m+1)) :
    ((castLength eq layout).wallRank (a,p)).val =
      (layout.wallRank (a,p.cast (congrArg (·+1) eq))).val := by
  subst m
  rfl

/-- A nested, unobstructed opening return can be shortened in the indexing
of the input word. Only retained cuts on the return page that join the
departure tunnels and have an endpoint inside the larger retained
tunnel need a crossing check. -/
theorem flatFoldable_of_opening_return_word
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {border entry exit : Fin n}
    (ordered : entry < exit)
    (entryPage : border.val%2 = entry.val%2) (exitPage : border.val%2 = exit.val%2)
    (borderRay : (word border).switchWalls = true)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (starts : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank border.castSucc))
    (ends : InsideTunnel (wallInterval layout.wallRank exit.castSucc)
      (wallInterval layout.wallRank border.castSucc))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank border.succ))
    (nested : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank exit.castSucc))
    (endPhase : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.succ)
    (clearBridge : ∀ j : Fin n, (j < entry ∨ exit < j) → j.val%2 = entry.val%2 →
      ((InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank border.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank border.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank border.succ) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank border.castSucc))) →
      (InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank exit.succ) ∨
        InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank exit.succ)) →
      ∀ a b, let e := link word j a
        ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b,exit.succ)).val) :
    FlatFoldable (Assignment.fromJunctions first
      ((List.ofFn word).take entry.val ++ Junction.west :: (List.ofFn word).drop (exit.val+1)).get) := by
  let d := exit.val-entry.val
  let m := n-d
  have size : m+d = n := by
    have := exit.isLt
    dsimp only [m,d]
    omega
  let placed := castLength size layout
  let oldEntry := entry.cast size.symm
  let oldExit := exit.cast size.symm
  let oldBorder := border.cast size.symm
  let seam : Fin m := ⟨entry.val,by
    have := exit.isLt
    have : entry.val < exit.val := ordered
    dsimp only [m,d]
    omega⟩
  have endIndex : oldExit = eraseBlockCut seam seam d := Fin.ext (by
    change exit.val = (if seam.val < seam.val then seam.val else seam.val+d)
    simp only [lt_irrefl,ite_false]
    change exit.val = entry.val+d
    have : entry.val < exit.val := ordered
    dsimp only [d]
    omega)
  have interval (p : Fin (m+d+1)) :
      wallInterval placed.wallRank p = wallInterval layout.wallRank (p.cast (congrArg (·+1) size)) := by
    unfold wallInterval
    rw [wallRank_val_castLength,wallRank_val_castLength]
  have castPre (i : Fin n) : (i.cast size.symm).castSucc.cast (congrArg (·+1) size) = i.castSucc :=
    Fin.ext rfl
  have castPost (i : Fin n) : (i.cast size.symm).succ.cast (congrArg (·+1) size) = i.succ :=
    Fin.ext rfl
  have phasePre (i : Fin n) : tunnelPhase first (fun j => word (j.cast size)) (i.cast size.symm).castSucc =
      tunnelPhase first word i.castSucc := by rw [phase_castLength,castPre]
  have phasePost (i : Fin n) : tunnelPhase first (fun j => word (j.cast size)) (i.cast size.symm).succ =
      tunnelPhase first word i.succ := by rw [phase_castLength,castPost]
  have contraction := exists_wall_order_of_opening_return_shortcut placed seam
    (border := oldBorder) (entry := oldEntry) (exit := oldExit) rfl endIndex ordered entryPage exitPage
    (by simpa only [oldBorder,Fin.cast_cast,Fin.cast_eq_self] using borderRay)
    (by simpa only [oldEntry,Fin.cast_cast,Fin.cast_eq_self] using entryRay)
    (by simpa only [oldExit,Fin.cast_cast,Fin.cast_eq_self] using exitRay)
    (by simpa only [interval,oldEntry,oldBorder,castPre,castPost] using before)
    (by simpa only [interval,oldEntry,oldBorder,castPre,castPost] using starts)
    (by simpa only [interval,oldExit,oldBorder,castPre,castPost] using ends)
    (by simpa only [interval,oldExit,oldBorder,castPre,castPost] using after)
    (by simpa only [interval,oldEntry,oldExit,castPre,castPost] using nested)
    (by simpa only [oldEntry,oldExit,phasePre,phasePost] using endPhase)
  obtain ⟨shorter,_⟩ := contraction (by
    intro j ne same
    dsimp only
    intro bridge insideEnd a b
    let kept := eraseBlockCut seam j d
    let original := kept.cast size
    have retained : original < entry ∨ exit < original := by
      have other := Fin.val_injective.ne ne
      change (if j.val < seam.val then j.val else j.val+d) < entry.val ∨
        exit.val < (if j.val < seam.val then j.val else j.val+d)
      have index : seam.val = entry.val := rfl
      have last : exit.val = seam.val+d := by
        simpa only [oldExit,Fin.val_cast,eraseBlockCut,lt_irrefl,ite_false] using congrArg Fin.val endIndex
      split_ifs <;> omega
    have retainedPage : original.val%2 = entry.val%2 :=
      (eraseBlockCut_side seam j (by
        have : d%2 = 0 := by
          have : entry.val < exit.val := ordered
          dsimp only [d]
          omega
        exact Nat.even_iff.mpr this)).trans same
    have pre : kept.castSucc.cast (congrArg (·+1) size) = original.castSucc := Fin.ext rfl
    have post : kept.succ.cast (congrArg (·+1) size) = original.succ := Fin.ext rfl
    dsimp only [kept,original] at pre post
    have actualBridge := clearBridge original retained retainedPage
      (by simpa only [interval,oldBorder,castPre,castPost,pre,post] using bridge)
      (by simpa only [interval,oldExit,castPost,pre,post] using insideEnd) a b
    simpa only [link,placed,wallRank_val_castLength,oldEntry,oldExit,castPre,castPost,pre,post,original,kept]
      using actualBridge)
  have result := flatFoldable_of_layout_ofFn shorter
  rw [ofFn_shortcut_word] at result
  have reads : List.ofFn (fun j : Fin (m+d) => word (j.cast size)) = List.ofFn word := by
    apply List.ext_getElem
    · simp [size]
    · intro i li ri
      simp only [List.getElem_ofFn]
      apply congrArg word
      rfl
  rwa [reads,show seam.val+d+1 = exit.val+1 by
    have : entry.val < exit.val := ordered
    change entry.val+(exit.val-entry.val)+1 = _
    omega] at result

end MapFolding.TunnelWallOrder
