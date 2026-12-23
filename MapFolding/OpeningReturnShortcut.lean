import MapFolding.TerminalReturnShortcut

namespace MapFolding.TunnelWallOrder

open StackAssembly JunctionInterval

/-- Nesting is preserved across two noncrossing ray connections between
two disjoint tunnels. -/
theorem inside_across_return_rays
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {border entry exit : Fin n}
    (ordered : entry < exit) (page : entry.val%2 = exit.val%2)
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
      (wallInterval layout.wallRank exit.castSucc)) :
    InsideTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ) := by
  have different := ordered.ne
  have lower := layout.same_side_link_between different page false true
  have upper := layout.same_side_link_between different page true false
  simp only [link,entryRay,exitRay,Bool.false_xor,Bool.xor_self] at lower upper
  have distinct (a : Bool) : (layout.wallRank (a,entry.castSucc)).val ≠ (layout.wallRank (a,exit.succ)).val := by
    intro eq
    have walls := layout.distinct (Fin.ext eq)
    have slots := congrArg (fun p : Wall n => p.2.val) walls
    change entry.val = exit.val+1 at slots
    exact (Nat.ne_of_lt (Nat.lt_succ_of_lt ordered)) slots
  have low := distinct false
  have high := distinct true
  have entryOrdered := layout.ordered entry.castSucc
  have exitOrdered := layout.ordered exit.succ
  have startOrdered := layout.ordered entry.succ
  have finishOrdered := layout.ordered exit.castSucc
  rcases ray_tunnels_disjoint layout borderRay with lo | hi <;>
    simp only [InsideTunnel,BelowTunnel,BetweenWalls,wallInterval] at * <;> omega

/-- Replace an opening return by a west turn if its end tunnels are
nested in the turn's direction and the retained bridge rays clear the
shortcut. The retained columns keep their original wall order. -/
theorem exists_wall_order_of_opening_return_shortcut
    {n d : Nat} {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n)
    {border entry exit : Fin (n+d)}
    (entryIndex : entry.val = seam.val) (exitIndex : exit = eraseBlockCut seam seam d)
    (ordered : entry < exit) (entryPage : border.val%2 = entry.val%2) (exitPage : border.val%2 = exit.val%2)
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
    (clearBridge : ∀ j : Fin n, j ≠ seam → j.val%2 = seam.val%2 →
      let kept := eraseBlockCut seam j d
      ((InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.succ) ∧
          InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.castSucc))) →
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank exit.succ) ∨
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank exit.succ)) →
      ∀ a b, let e := link word kept a
        ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b,exit.succ)).val) :
    ∃ shortened : TunnelWallOrder first (fun j => if j = seam then Junction.west else eraseBlockWord seam word j),
      ∀ a b, shortened.wallRank a < shortened.wallRank b ↔
        layout.eraseBlockCoord seam a < layout.eraseBlockCoord seam b := by
  have extent : exit.val = seam.val+d := by simp [exitIndex,eraseBlockCut]
  have even : Even d := Nat.even_iff.mpr (by omega)
  have firstCol : eraseBlockColumn seam d seam.castSucc = entry.castSucc :=
    Fin.ext (by simp [eraseBlockColumn,entryIndex])
  have lastCol : eraseBlockColumn seam d seam.succ = exit.succ := Fin.ext (by
    change (if seam.val+1 ≤ seam.val then seam.val+1 else seam.val+1+d) = exit.val+1
    simp only [Nat.not_succ_le_self,ite_false]
    omega)
  have step := inside_across_return_rays layout ordered (entryPage.symm.trans exitPage)
    borderRay entryRay exitRay before starts ends after nested
  refine exists_wall_order_of_shortcut layout seam even Junction.west
    (by simpa only [firstCol,lastCol,Junction.switchWalls,Bool.xor_false] using endPhase)
    (by simpa only [firstCol,lastCol,TunnelStep] using step) ?_
  intro j ne same a b
  dsimp only
  intro crossing
  let kept := eraseBlockCut seam j d
  have removed : 0 < d := by
    have strict : entry.val < exit.val := ordered
    omega
  have notEntry : kept ≠ entry := by
    intro eq
    have vals : kept.val = seam.val := (congrArg Fin.val eq).trans entryIndex
    by_cases lt : j.val < seam.val
    · exact lt.ne (by simpa only [kept,eraseBlockCut,ite_eq_left lt] using vals)
    · have gt : seam.val < j.val+d :=
        (Nat.le_of_not_gt lt).trans_lt (Nat.lt_add_of_pos_right removed)
      exact gt.ne (by simpa only [kept,eraseBlockCut,ite_eq_right lt] using vals.symm)
  have notExit : kept ≠ exit := by
    intro eq
    have sameCut : eraseBlockCut seam j d = eraseBlockCut seam seam d := eq.trans exitIndex
    exact ne (eraseBlockCut_injective seam d sameCut)
  have keptPage : kept.val%2 = entry.val%2 :=
    (eraseBlockCut_side seam j even).trans (same.trans (congrArg (·%2) entryIndex).symm)
  have crosses : let e := link word kept a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (b,exit.succ)).val := by
    simpa only [firstCol,lastCol,Junction.switchWalls,Bool.xor_false] using crossing
  have bridge := (crossing_return_shortcut_requires_bridge layout notEntry notExit keptPage
    (keptPage.trans (entryPage.symm.trans exitPage)) borderRay entryRay exitRay before starts ends after crosses).2
  have leftDistinct : kept.castSucc ≠ exit.succ := by
    intro eq
    have idx : kept.val = exit.val+1 := congrArg Fin.val eq
    have page := keptPage.trans (entryPage.symm.trans exitPage)
    omega
  have rightDistinct : kept.succ ≠ exit.succ := fun eq => notExit (Fin.succ_injective _ eq)
  have insideEnd := crossing_shortcut_requires_endpoint_inside layout leftDistinct rightDistinct step crosses
  exact clearBridge j ne same bridge insideEnd a b crosses

end MapFolding.TunnelWallOrder
