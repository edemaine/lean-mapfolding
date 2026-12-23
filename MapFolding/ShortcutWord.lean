import MapFolding.TunnelBlockContraction

/-! Read a contracted wall order as a compass word. -/

namespace MapFolding.TunnelWallOrder

/-- Erasing cuts at a seam and then replacing the seam letter reads as
a prefix, the new letter, and the unchanged suffix. -/
theorem ofFn_shortcut_word {n d : Nat} (seam : Fin n) (word : Fin (n+d) → Junction)
    (shortcut : Junction) :
    List.ofFn (fun j => if j = seam then shortcut else eraseBlockWord seam word j) =
      (List.ofFn word).take seam.val ++ shortcut :: (List.ofFn word).drop (seam.val+d+1) := by
  have width : seam.val+d+1 ≤ n+d := by have := seam.isLt; omega
  have beforeLen : ((List.ofFn word).take seam.val).length = seam.val := by
    rw [List.length_take,List.length_ofFn,Nat.min_eq_left (by omega)]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_cons,List.length_drop,beforeLen]
    omega
  · intro i left right
    let j : Fin n := ⟨i,by simpa only [List.length_ofFn] using left⟩
    have maps : (eraseBlockCut seam j d).val = if i < seam.val then i else i+d := rfl
    rw [List.getElem_ofFn]
    by_cases earlier : i < seam.val
    · have notSeam : j ≠ seam := fun eq => earlier.ne (congrArg Fin.val eq)
      rw [List.getElem_append_left (by rwa [beforeLen]),List.getElem_take,List.getElem_ofFn]
      simp only [show (⟨i,_⟩ : Fin n) = j from rfl,notSeam,ite_false,eraseBlockWord,Function.comp_apply]
      have same : eraseBlockCut seam j d = ⟨i,by have := j.isLt; omega⟩ :=
        Fin.ext (maps.trans (ite_eq_left earlier))
      exact congrArg word same
    · have after : ((List.ofFn word).take seam.val).length ≤ i := beforeLen.symm ▸ Nat.le_of_not_gt earlier
      rw [List.getElem_append_right after]
      by_cases atSeam : i = seam.val
      · simp only [ite_true,beforeLen,atSeam,Nat.sub_self,List.getElem_cons_zero]
      · have notSeam : j ≠ seam := fun eq => atSeam (congrArg Fin.val eq)
        have pos : 0 < i-seam.val := by omega
        have suffixAt : i-seam.val = (i-(seam.val+1))+1 := by omega
        simp only [show (⟨i,_⟩ : Fin n) = j from rfl,notSeam,ite_false,eraseBlockWord,Function.comp_apply,
          beforeLen,suffixAt,List.getElem_cons_succ,List.getElem_drop,List.getElem_ofFn]
        apply congrArg word
        apply Fin.ext
        rw [maps,ite_eq_right earlier]
        change i+d = seam.val+d+1+(i-(seam.val+1))
        omega

/-- A wall order is a fold of the list of its junction letters. -/
theorem flatFoldable_of_layout_ofFn {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) :
    FlatFoldable (Assignment.fromJunctions first (List.ofFn word).get) := by
  have length : (List.ofFn word).length = n := List.length_ofFn
  have reads : (List.ofFn word).get = fun j => word (j.cast length) := by
    funext j
    cases j
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  rw [reads]
  let order := castLength length layout
  exact ⟨order.toRank,order.toRank_valid⟩

end MapFolding.TunnelWallOrder
