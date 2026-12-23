import MapFolding.OpeningReturnShortcut
import MapFolding.ShortcutWord

/-! From an exposed return in the original indexing to a shorter folded word. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly

/-- Replace a return with a west turn when the entry tunnels are nested
inside the exit tunnels and the retained bridges clear the join. -/
theorem exists_order_of_nested_return_word
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {entry exit : Fin n}
    (ordered : entry < exit) (page : entry.val%2 = exit.val%2)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (nested : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank exit.castSucc))
    (step : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank exit.succ))
    (endPhase : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.succ)
    (clearBridge : ∀ j : Fin n, (j < entry ∨ exit < j) → j.val%2 = entry.val%2 →
      ((InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank exit.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank exit.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank exit.succ) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank exit.castSucc))) →
      InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank entry.castSucc) ∨
        InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank entry.castSucc)) :
    let reduced := (List.ofFn word).take entry.val ++ Junction.west :: (List.ofFn word).drop (exit.val+1)
    ∃ shorter : TunnelWallOrder first reduced.get,
      ∃ col : Fin (reduced.length+1) → Fin (n+1),
        (∀ p, (col p).val = if p.val ≤ entry.val then p.val else p.val + (exit.val-entry.val)) ∧
        ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
          layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2) := by
  refine exists_order_of_indexed_shortcut layout ordered page Junction.west
    (by simpa only [Junction.switchWalls,Bool.xor_false] using endPhase) step ?_
  intro k kept onPage a b
  dsimp only
  intro crosses
  simp only [Junction.switchWalls,Bool.xor_false] at crosses
  have notEntry : k ≠ entry := by
    rcases kept with h | h
    · exact h.ne
    · exact (ordered.trans h).ne'
  have notExit : k ≠ exit := by
    rcases kept with h | h
    · exact (h.trans ordered).ne
    · exact h.ne'
  have bridge := crossing_opening_shortcut_requires_nested_bridge layout notEntry notExit onPage
    (onPage.trans page) entryRay exitRay nested step crosses
  have clear := (opening_bridge_clear_iff_inside_entry layout notEntry onPage exitRay step bridge).mpr
    (clearBridge k kept onPage bridge)
  exact clear a b crosses

/-- A nested, unobstructed opening return can be shortened in the indexing
of the input word. Only retained cuts on the return page that join the
exit ray's two tunnels need a crossing check. -/
theorem exists_order_of_opening_return_word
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
      ((InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank exit.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank exit.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank exit.succ) ∧
          InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank exit.castSucc))) →
      InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank entry.castSucc) ∨
        InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank entry.castSucc)) :
    let reduced := (List.ofFn word).take entry.val ++ Junction.west :: (List.ofFn word).drop (exit.val+1)
    ∃ shorter : TunnelWallOrder first reduced.get,
      ∃ col : Fin (reduced.length+1) → Fin (n+1),
        (∀ p, (col p).val = if p.val ≤ entry.val then p.val else p.val + (exit.val-entry.val)) ∧
        ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
          layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2) := by
  have page := entryPage.symm.trans exitPage
  have step := inside_across_return_rays layout ordered page
    borderRay entryRay exitRay before starts ends after nested
  exact exists_order_of_nested_return_word layout ordered page entryRay exitRay nested step endPhase clearBridge

end MapFolding.TunnelWallOrder
