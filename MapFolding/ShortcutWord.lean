import MapFolding.TunnelBlockContraction

/-! Read a contracted wall order as a compass word. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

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

theorem wallRank_val_castLength
    {m n : Nat} {first : Bool} {word : Fin n → Junction} (eq : m = n)
    (layout : TunnelWallOrder first word) (a : Bool) (p : Fin (m+1)) :
    ((castLength eq layout).wallRank (a,p)).val =
      (layout.wallRank (a,p.cast (congrArg (·+1) eq))).val := by
  subst m
  rfl

/-- Replace an indexed block with a junction whose phase and tunnel step agree
with the retained columns, when its new links clear the retained cuts. -/
theorem exists_order_of_indexed_shortcut
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {entry exit : Fin n}
    (ordered : entry < exit) (page : entry.val%2 = exit.val%2)
    (shortcut : Junction)
    (phase : (tunnelPhase first word entry.castSucc ^^ shortcut.switchWalls) =
      tunnelPhase first word exit.succ)
    (step : TunnelStep shortcut (tunnelPhase first word entry.castSucc)
      (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ))
    (clear : ∀ k : Fin n, (k < entry ∨ exit < k) → k.val%2 = entry.val%2 →
      ∀ a b, let e := link word k a
        ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b ^^ shortcut.switchWalls,exit.succ)).val) :
    let reduced := (List.ofFn word).take entry.val ++ shortcut :: (List.ofFn word).drop (exit.val+1)
    ∃ shorter : TunnelWallOrder first reduced.get,
      ∃ col : Fin (reduced.length+1) → Fin (n+1),
        (∀ p, (col p).val = if p.val ≤ entry.val then p.val else p.val + (exit.val-entry.val)) ∧
        ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
          layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2) := by
  let d := exit.val-entry.val
  let m := n-d
  have size : m+d = n := by
    have := exit.isLt
    dsimp only [m,d]
    omega
  let placed := castLength size layout
  let oldEntry := entry.cast size.symm
  let oldExit := exit.cast size.symm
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
  have phasePost (i : Fin n) : tunnelPhase first (fun j => word (j.cast size)) (i.cast size.symm).succ =
      tunnelPhase first word i.succ := by rw [phase_castLength,castPost]
  have phasePre (i : Fin n) : tunnelPhase first (fun j => word (j.cast size)) (i.cast size.symm).castSucc =
      tunnelPhase first word i.castSucc := by rw [phase_castLength,castPre]
  have firstCol : eraseBlockColumn seam d seam.castSucc = oldEntry.castSucc :=
    Fin.ext (by simp [eraseBlockColumn,seam,oldEntry])
  have lastCol : eraseBlockColumn seam d seam.succ = oldExit.succ := Fin.ext (by
    rw [endIndex]
    simp [eraseBlockColumn,eraseBlockCut,Nat.add_right_comm])
  have even : Even d := Nat.even_iff.mpr (by dsimp [d]; omega)
  obtain ⟨shorter,order⟩ := exists_wall_order_of_shortcut placed seam even shortcut
    (by simpa only [firstCol,lastCol,oldEntry,oldExit,phasePre,phasePost] using phase)
    (by simpa only [firstCol,lastCol,interval,oldEntry,oldExit,castPre,castPost,phasePre] using step) (by
    intro j ne same a b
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
      (eraseBlockCut_side seam j even).trans same
    have pre : kept.castSucc.cast (congrArg (·+1) size) = original.castSucc := Fin.ext rfl
    have post : kept.succ.cast (congrArg (·+1) size) = original.succ := Fin.ext rfl
    dsimp only [kept,original] at pre post
    simpa only [firstCol,lastCol,link,placed,wallRank_val_castLength,
      oldEntry,oldExit,castPre,castPost,pre,post,original,kept]
      using clear original retained retainedPage a b)
  let letters (j : Fin m) := if j = seam then shortcut else eraseBlockWord seam (fun k => word (k.cast size)) j
  let reduced := (List.ofFn word).take entry.val ++ shortcut :: (List.ofFn word).drop (exit.val+1)
  have reads : List.ofFn (fun j : Fin (m+d) => word (j.cast size)) = List.ofFn word := by
    apply List.ext_getElem
    · simp [size]
    · intro i li ri
      simp only [List.getElem_ofFn]
      apply congrArg word
      rfl
  have exitVal : seam.val+d+1 = exit.val+1 := by
    have : entry.val < exit.val := ordered
    change entry.val+(exit.val-entry.val)+1 = _
    omega
  have spells : List.ofFn letters = reduced := by
    rw [show List.ofFn letters = _ from ofFn_shortcut_word seam (fun k => word (k.cast size)) shortcut,
      reads,exitVal]
  have length : reduced.length = m := spells ▸ List.length_ofFn
  have readsShort : reduced.get = fun j => letters (j.cast length) := by
    subst reduced
    funext j
    have h : (List.ofFn letters)[j.val]'(by rw [List.length_ofFn]; exact (j.cast length).isLt) = letters (j.cast length) := by
      rw [List.getElem_ofFn]
      congr
    rw [← h]
    rw [List.get_eq_getElem]
    exact List.getElem_of_eq spells.symm j.isLt
  let outcome : TunnelWallOrder first reduced.get := readsShort ▸ castLength length shorter
  let oldCol (p : Fin (reduced.length+1)) :=
    (eraseBlockColumn seam d (p.cast (congrArg (·+1) length))).cast (congrArg (·+1) size)
  have outcomeRank (p : Wall reduced.length) :
      (outcome.wallRank p).val = (shorter.wallRank (p.1,p.2.cast (congrArg (·+1) length))).val := by
    dsimp only [outcome]
    generalize reduced.get = shortWord at readsShort ⊢
    cases readsShort
    exact wallRank_val_castLength length shorter p.1 p.2
  refine ⟨outcome,oldCol,?_,?_⟩
  · intro p
    rfl
  · intro a b
    change (outcome.wallRank a).val < (outcome.wallRank b).val ↔ _
    rw [outcomeRank,outcomeRank]
    exact (order _ _).trans (by simp only [eraseBlockCoord,placed,wallRank_val_castLength,oldCol,Fin.lt_def])

/-- A shortcut preserving the retained wall order gives a flat fold of its
shortened compass word. -/
theorem flatFoldable_of_indexed_shortcut
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {entry exit : Fin n}
    (ordered : entry < exit) (page : entry.val%2 = exit.val%2)
    (shortcut : Junction)
    (phase : (tunnelPhase first word entry.castSucc ^^ shortcut.switchWalls) =
      tunnelPhase first word exit.succ)
    (step : TunnelStep shortcut (tunnelPhase first word entry.castSucc)
      (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ))
    (clear : ∀ k : Fin n, (k < entry ∨ exit < k) → k.val%2 = entry.val%2 →
      ∀ a b, let e := link word k a
        ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b ^^ shortcut.switchWalls,exit.succ)).val) :
    FlatFoldable (Assignment.fromJunctions first
      ((List.ofFn word).take entry.val ++ shortcut :: (List.ofFn word).drop (exit.val+1)).get) := by
  obtain ⟨shorter,_,_,_⟩ := exists_order_of_indexed_shortcut layout ordered page shortcut phase step clear
  exact ⟨shorter.toRank,shorter.toRank_valid⟩

end MapFolding.TunnelWallOrder
