import MapFolding.TerminalShortcutExpansion

/-! Restore a balanced block at a cut of the first valley's floor. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

/-- The shorter word removes a nonempty balanced block after the first
east turn and before the second turn. -/
def FloorShortcutExpansion (w reduced : List Junction) : Prop :=
  ∃ (left right : List Junction) (gap : List Ray),
    left.filter (fun j => !j.switchWalls) = [Junction.east] ∧
    gap ≠ [] ∧ balance gap = 0 ∧ w = left ++ valleyLabels gap ++ right ∧ reduced = left ++ right

/-- In a checked drawing of the shorter word, the insertion is in the
second run. On rejection the gap is covered, and any arranged placement
within it disturbs the balance of a higher covered segment. -/
def BlockedFloorPromotionAt (w reduced : List Junction)
    (opening r : Run) (future : List Run) (pre post : List Mark) (gap : List Ray) : Prop :=
    let base := opening :: r :: future
    let g := r.gapBetweenMarks pre post
    word base = reduced ∧ check base = true ∧ r.marks = pre ++ post ∧ gap ≠ [] ∧ balance gap = 0 ∧
    w = (word [opening,{r with marks := []}] ++ markWord pre) ++ valleyLabels gap ++
      (markWord post ++ nextTurn r future ++ word future) ∧
    constrained base r g.1 g.2 = true ∧
    ∀ added, added.map Prod.snd = gap → VisibleRayPlacement base r g.1 g.2 added →
      ∃ s ∈ base, r.height < s.height ∧ ∃ a b, (a,b) ∈ s.segments ∧
        constrained base s a b = true ∧
        balanceWhere (fun m => a < m.1 && m.1 < b && visible base r s m.1) added ≠ 0

def BlockedFloorPromotion (w reduced : List Junction) : Prop :=
  ∃ (opening r : Run) (future : List Run) (pre post : List Mark) (gap : List Ray),
    BlockedFloorPromotionAt w reduced opening r future pre post gap

theorem FloorShortcutExpansion.blocked_promotion_of_shorter_accepted
    {w reduced : List Junction} (expands : FloorShortcutExpansion w reduced)
    (rejected : solveWordCached w ≠ true) (accepted : solveWordCached reduced = true) :
    BlockedFloorPromotion w reduced := by
  obtain ⟨left,right,gap,turn,nonempty,balanced,read,short⟩ := expands
  obtain ⟨runs,spells,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  have runsNonempty : runs ≠ [] := by
    rintro rfl
    simp [RayDiagram.check,simpleCenterline] at checked
  obtain ⟨past,future,r,pre,post,split,marks,readLeft,readRight⟩ :=
    exists_gap_at_word_split runsNonempty (spells.trans short)
  have noMarks : (markWord pre).filter (fun j => !j.switchWalls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem
    rcases m with ⟨_,ray⟩
    cases ray <;> exact Bool.false_ne_true
  have len := congrArg List.length turn
  rw [readLeft,List.filter_append,noMarks,List.append_nil,word_filter_turns] at len
  simp only [List.length_map,List.length_zip,List.length_tail,List.length_append,List.length_singleton] at len
  have count : past.length = 1 := by omega
  obtain ⟨opening,rfl⟩ := List.length_eq_one_iff.mp count
  subst runs
  change left = word [opening,{r with marks := []}] ++ markWord pre at readLeft
  have expanded : w = (word [opening,{r with marks := []}] ++ markWord pre) ++ valleyLabels gap ++
      (markWord post ++ nextTurn r future ++ word future) := by
    rwa [← readLeft,← readRight]
  obtain ⟨covered,blocked⟩ := blocked_ray_placement_at_gap_of_rejected rejected
    [opening] future r pre post gap expanded nonempty balanced checked marks
  exact ⟨opening,r,future,pre,post,gap,spells,checked,marks,nonempty,balanced,expanded,covered,blocked⟩

end MapFolding.GluingCandidate
