import MapFolding.OpeningReturnDichotomy
import MapFolding.ShortcutWord

/-! Read the ray shortcut of a returning floor block in the input indexing. -/

namespace MapFolding.TunnelWallOrder

open JunctionInterval RayMatching StackAssembly

/-- A ray-only return determines a signed shortcut with the correct phase
and tunnel step even when its replacement links would cross retained cuts. -/
theorem indexed_terminal_return_step
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays block : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n block.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {border entry exit : Fin n}
    (outerEnd : outer.start+outerRays.length = border.val)
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+block.length = exit.val)
    (entryPage : border.val%2 = entry.val%2) (exitPage : border.val%2 = exit.val%2)
    (borderRay : (word border).switchWalls = true)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length)
    (finish : route.host (Fin.last block.length) = Fin.last outerRays.length)
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank border.succ)) :
    ∃ r : Ray, balance block = r.turn ∧
      (tunnelPhase first word entry.castSucc ^^ r.junction.switchWalls) =
        tunnelPhase first word exit.succ ∧
      TunnelStep r.junction (tunnelPhase first word entry.castSucc)
        (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ) := by
  obtain ⟨r,weight,step⟩ := terminal_return_block_shortcut outer middle layout outerReads middleReads
    outerEnd entryAt exitAt entryPage exitPage borderRay entryRay exitRay startPhase route start finish before after
  have odd : block.length%2 = 1 := by omega
  have firstGap : middle.gap 0 = entry.succ := Fin.ext entryAt
  have lastGap : middle.gap (Fin.last block.length) = exit.castSucc := Fin.ext exitAt
  have rays (j : Fin block.length) : (word (middle.junction j)).switchWalls = true := by
    rw [middleReads]
    cases block.get j <;> rfl
  have phaseAtExit : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.castSucc := by
    rw [← lastGap,RayProjection.phase_along_ray_run middle rays,firstGap,tunnelPhase_succ,entryRay]
    simp only [Fin.val_last,odd,decide_true,Bool.xor_true,Bool.not_not]
  have isRay : r.junction.switchWalls = true := by cases r <;> rfl
  have phase : (tunnelPhase first word entry.castSucc ^^ r.junction.switchWalls) =
      tunnelPhase first word exit.succ := by
    rw [phaseAtExit,tunnelPhase_succ,isRay,exitRay]
  exact ⟨r,weight,phase,step⟩

/-- A ray-only return has a shortcut label determined by its balance.
The shortcut retains the order of its surviving walls or has a crossing link. -/
theorem indexed_terminal_return_shortcut_or_crossing
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays block : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n block.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {border entry exit : Fin n}
    (outerEnd : outer.start+outerRays.length = border.val)
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+block.length = exit.val)
    (entryPage : border.val%2 = entry.val%2) (exitPage : border.val%2 = exit.val%2)
    (borderRay : (word border).switchWalls = true)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length)
    (finish : route.host (Fin.last block.length) = Fin.last outerRays.length)
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank border.succ)) :
    ∃ r : Ray, balance block = r.turn ∧
      ((let reduced := (List.ofFn word).take entry.val ++ r.junction :: (List.ofFn word).drop (exit.val+1)
        ∃ shorter : TunnelWallOrder first reduced.get,
          ∃ col : Fin (reduced.length+1) → Fin (n+1),
            (∀ p, (col p).val = if p.val ≤ entry.val then p.val else p.val + (exit.val-entry.val)) ∧
            ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
              layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) ∨
        ∃ k : Fin n, (k < entry ∨ exit < k) ∧ k.val%2 = entry.val%2 ∧
          layout.JoinsTunnelInteriors k border ∧
          ∃ a b, let e := link word k a
            Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
              (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (!b,exit.succ)).val) := by
  classical
  obtain ⟨r,weight,phase,step⟩ := indexed_terminal_return_step outer middle layout outerReads middleReads
    outerEnd entryAt exitAt entryPage exitPage borderRay entryRay exitRay startPhase route start finish before after
  refine ⟨r,weight,?_⟩
  by_cases obstructed : ∃ k : Fin n, (k < entry ∨ exit < k) ∧ k.val%2 = entry.val%2 ∧
      ∃ a b, let e := link word k a
        Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (!b,exit.succ)).val
  · obtain ⟨k,retained,page,a,b,crosses⟩ := obstructed
    have ordered : entry < exit := by change entry.val < exit.val; omega
    have notEntry : k ≠ entry := retained.elim (·.ne) (fun h => (ordered.trans h).ne')
    have notExit : k ≠ exit := retained.elim (fun h => (h.trans ordered).ne) (·.ne')
    have firstGap : middle.gap 0 = entry.succ := Fin.ext entryAt
    have lastGap : middle.gap (Fin.last block.length) = exit.castSucc := Fin.ext exitAt
    have port : outer.gap (Fin.last outerRays.length) = border.castSucc := Fin.ext outerEnd
    have bridge := (crossing_return_shortcut_requires_bridge layout notEntry notExit page
      (page.trans (entryPage.symm.trans exitPage)) borderRay entryRay exitRay before
      (by simpa only [ContainsGap,start,port,firstGap] using route.contains 0)
      (by simpa only [ContainsGap,finish,port,lastGap] using route.contains (Fin.last block.length))
      after crosses).2
    exact Or.inr ⟨k,retained,page,bridge,a,b,crosses⟩
  · have ordered : entry < exit := by change entry.val < exit.val; omega
    have isRay : r.junction.switchWalls = true := by cases r <;> rfl
    exact Or.inl (exists_order_of_indexed_shortcut layout ordered (entryPage.symm.trans exitPage)
      r.junction phase step
      (fun k retained page a b crosses => obstructed ⟨k,retained,page,a,b,by simpa only
        [isRay,Bool.xor_true] using crosses⟩))

end MapFolding.TunnelWallOrder
