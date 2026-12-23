import MapFolding.FarTerminalFloorBoundary
import MapFolding.RetargetedTerminalFloor
import MapFolding.OpeningReturnWord
import MapFolding.ValleyCorrectness

/-! Shorten a matched floor exit and far re-entry to one west turn. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

private theorem UnmarkedAscentExteriorData.prefix_at_floor_ray
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {cut reentry : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry) :
    w.take cut.val = valleyLabels d.left ++ [Junction.east] ++
      valleyLabels (d.floor.take (cut.val-d.pos.b.start)) := by
  let opening := valleyLabels d.left ++ [Junction.east]
  let tail := [Junction.west,Junction.east] ++ valleyLabels (d.before ++ [d.last]) ++
    [Junction.east] ++ valleyLabels d.ending
  have split : w = opening ++ (valleyLabels d.floor ++ tail) := by
    simpa [opening,tail,List.append_assoc] using d.read
  have atFloor : opening.length = d.pos.b.start := by
    simp [opening,valleyLabels,d.pos.bStart]
  have throughOpening : opening.length ≤ cut.val := atFloor.symm ▸ pair.onFloor
  have withinFloor : cut.val-d.pos.b.start ≤ (valleyLabels d.floor).length := by
    have before : cut.val < d.pos.u.val := pair.beforeWest
    simp only [valleyLabels,List.length_map]
    have ends := d.pos.bEnd
    omega
  have head := congrArg (List.take cut.val) split
  rw [List.take_append,List.take_of_length_le throughOpening,atFloor,
    List.take_append_of_le_length withinFloor] at head
  simpa only [opening,valleyLabels,List.map_take] using head

/-- The nested return either proves acceptance, matches the remaining
terminal rays in the shorter valley, or meets a retained bridge. -/
def FarTerminalValleyOutcome {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (cut reentry : Fin w.length) : Prop :=
  solveWordCached w = true ∨
  (∃ net, Arrangable 0 net (d.ending.drop (reentry.val+1-d.terminal.start))
    (d.floor.take (cut.val-d.pos.b.start)).reverse) ∨
  ∃ kept : Fin w.length, (kept < cut ∨ reentry < kept) ∧ kept.val%2 = cut.val%2 ∧
    d.layout.JoinsTunnelInteriors kept reentry ∧
    ∃ a b, let e := link w.get kept a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,cut.castSucc)).val (d.layout.wallRank (b,reentry.succ)).val

/-- A clear shortcut gives a two-turn valley. A match of the opening run
in that valley extends to the original floor. If that match fails, the
retained terminal rays match the shortened floor from the west turn. -/
theorem FarTerminalFloorRay.valley_shortcut
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry) (after : d.finalEast < reentry)
    (side : reentry.val%2 = d.finalEast.val%2) (laterRay : (w.get reentry).switchWalls = true)
    (tailNonempty : reentry.val+1 < w.length) :
    FarTerminalValleyOutcome d cut reentry := by
  classical
  have before : cut < reentry := by
    have west := d.pos.cBeg
    have ascent := d.pos.cEnd
    have descent := d.pos.dBeg
    have outer := d.outerEnd
    have cutBefore : cut.val < d.pos.u.val := pair.beforeWest
    have afterVal : d.finalEast.val < reentry.val := after
    change cut.val < reentry.val
    omega
  have page := pair.page.trans side.symm
  by_cases crossed : ∃ kept : Fin w.length, (kept < cut ∨ reentry < kept) ∧ kept.val%2 = cut.val%2 ∧
    ∃ a b, let e := link w.get kept a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,cut.castSucc)).val (d.layout.wallRank (b,reentry.succ)).val
  · obtain ⟨kept,keptAt,keptPage,a,b,crosses⟩ := crossed
    have neCut : kept ≠ cut := keptAt.elim (·.ne) (fun h => (before.trans h).ne')
    have neReentry : kept ≠ reentry := keptAt.elim (fun h => (h.trans before).ne) (·.ne')
    have bridge := crossing_opening_shortcut_requires_nested_bridge d.layout neCut neReentry
      keptPage (keptPage.trans page) pair.ray laterRay pair.insideAfter pair.insideBefore crosses
    exact Or.inr (Or.inr ⟨kept,keptAt,keptPage,bridge,a,b,crosses⟩)
  · let middle := d.floor.take (cut.val-d.pos.b.start)
    let right := d.ending.drop (reentry.val+1-d.terminal.start)
    let reduced := w.take cut.val ++ Junction.west :: w.drop (reentry.val+1)
    have result := exists_order_of_indexed_shortcut d.layout before page .west
      (by simpa only [Junction.switchWalls,Bool.xor_false] using pair.phase)
      (show TunnelStep .west _ _ _ from pair.insideBefore)
      (fun kept order page a b crosses => crossed ⟨kept,order,page,a,b,
        by simpa only [Junction.switchWalls,Bool.xor_false] using crosses⟩)
    rw [List.ofFn_get] at result
    obtain ⟨layout,_,_,_⟩ := result
    have read : reduced = valleyLabels d.left ++ [Junction.east] ++ valleyLabels middle ++
        [Junction.west] ++ valleyLabels right := by
      simp only [reduced,d.prefix_at_floor_ray pair,d.retargeted_tail_word after,
        middle,right,List.append_assoc,List.singleton_append]
    have markedRight : right ≠ [] := by
      have eq := congrArg List.length (d.retargeted_tail_word after)
      simp only [List.length_drop,valleyLabels,List.length_map] at eq
      intro nil
      have empty : right.length = 0 := by rw [nil]; rfl
      simp only [right,List.length_drop] at empty
      omega
    have folded : FlatFoldable (Assignment.fromJunctions d.first reduced.get) :=
      (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨layout⟩
    have accepted := solveWordCached_complete_of_valley d.first d.left middle right
      d.markedOpening markedRight (read ▸ folded)
    rcases (solveWordCached_iff_arrangable_valley d.left middle right d.markedOpening markedRight).mp accepted
      with ⟨net,opening⟩ | ⟨net,closing⟩
    · let rest := d.floor.drop (cut.val-d.pos.b.start)
      have bottom : Arrangable (-net) (balance rest+net) [] rest := .done (by omega)
      have both := opening.append bottom
      have full : Arrangable 0 (balance rest+net) d.left.reverse d.floor := by
        simpa only [List.append_nil,middle,rest,List.take_append_drop] using both
      exact Or.inl ((show d.HasMatch from Or.inl ⟨_,full⟩).accepted)
    · exact Or.inr (Or.inl ⟨net,closing⟩)


/-- With no retained bridge, a terminal tail longer than the surviving
floor forces the two-turn shortcut to use an opening match. -/
theorem FarTerminalFloorRay.accepted_of_long_tail
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {cut reentry : Fin w.length}
    (pair : FarTerminalFloorRay d cut reentry) (after : d.finalEast < reentry)
    (side : reentry.val%2 = d.finalEast.val%2) (laterRay : (w.get reentry).switchWalls = true)
    (long : cut.val-d.pos.b.start < w.length-(reentry.val+1))
    (clear : ∀ kept : Fin w.length, (kept < cut ∨ reentry < kept) → kept.val%2 = cut.val%2 →
      ¬ d.layout.JoinsTunnelInteriors kept reentry) : solveWordCached w = true := by
  have nonempty : reentry.val+1 < w.length := by omega
  have matchBound {a b : Int} {top bottom : List Ray} (fit : Arrangable a b top bottom) :
      top.length ≤ bottom.length := by
    induction fit with
    | done => simp
    | matchRay _ _ ih =>
      simp only [List.length_cons,List.length_append]
      omega
  rcases pair.valley_shortcut after side laterRay nonempty with accepted | matched | crossing
  · exact accepted
  · obtain ⟨_,fit⟩ := matched
    have size := matchBound fit
    have tailSize := congrArg List.length (d.retargeted_tail_word after)
    simp only [List.length_reverse,List.length_take,List.length_drop] at size
    simp only [valleyLabels,List.length_map,List.length_drop] at tailSize
    omega
  · obtain ⟨k,retained,onPage,bridge,_⟩ := crossing
    exact (clear k retained onPage bridge).elim

end MapFolding.GluingCandidate
