import MapFolding.FiveRayCompleteness
import MapFolding.DiagramWordGap
import MapFolding.MatchedVisiblePromotion

/-! Expand a terminal ray shortcut at its cut in a checked drawing. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

/-- An arranged block of visible rays can be inserted when its new
contributions to covered segments above the insertion balance. -/
def HasInsertionOfVisibleRays (w : List Junction) : Prop :=
  ∃ (past future : List Run) (r : Run) (pre added post : List Mark),
    let base := past ++ r :: future
    let g := r.gapBetweenMarks pre post
    w = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++ markWord added ++
      (markWord post ++ nextTurn r future ++ word future) ∧
    check base = true ∧ r.marks = pre ++ post ∧
    VisibleRayPlacement base r g.1 g.2 added ∧ PromotionBalanceAbove base r added

theorem HasInsertionOfVisibleRays.accepted {w : List Junction} (shape : HasInsertionOfVisibleRays w) :
    solveWordCached w = true := by
  obtain ⟨past,future,r,pre,added,post,read,checked,readMarks,placed,above⟩ := shape
  have valid := check_promote_visible_ray_placement checked pre added post readMarks placed above
  apply (AcceptedGap.solveWordCached_iff_diagram _).mpr
  refine ⟨_,?_,valid⟩
  let extended := {r with marks := pre ++ added ++ post}
  change word (past ++ extended :: future) = w
  have emptyEq : {extended with marks := []} = {r with marks := []} := rfl
  have turnEq : nextTurn extended future = nextTurn r future := by cases future <;> rfl
  rw [word_through_run,emptyEq,turnEq,read]
  simp only [extended,markWord,List.map_append,List.append_assoc]

/-- An arrangement spanning a covered gap needs no extra balance
check when all higher endpoints lie outside the gap. -/
theorem HasInsertionOfVisibleRays.of_arrangable_in_clear_gap
    {w : List Junction} (past future : List Run) (r : Run) (pre post : List Mark) (rays : List Ray)
    (read : w = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++ valleyLabels rays ++
      (markWord post ++ nextTurn r future ++ word future))
    (checked : check (past ++ r :: future) = true) (readMarks : r.marks = pre ++ post)
    (covered : let g := r.gapBetweenMarks pre post
      constrained (past ++ r :: future) r g.1 g.2 = true)
    (nonempty : rays ≠ [])
    (fit : let g := r.gapBetweenMarks pre post
      Arrangable 0 0 rays ((visibleInTraversalOrder (past ++ r :: future) r g.1 g.2).map Prod.snd))
    (upperEnds : let g := r.gapBetweenMarks pre post
      ∀ s ∈ past ++ r :: future, r.height < s.height →
        ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2)) :
    HasInsertionOfVisibleRays w := by
  let base := past ++ r :: future
  let g := r.gapBetweenMarks pre post
  obtain ⟨added,labels,placed⟩ := exists_visible_ray_placement checked r g.1 g.2 nonempty fit
  have above := placed.balance_above_of_clear_gap checked pre added post readMarks covered
    (by rwa [labels]) upperEnds
  have markerRead : markWord added = valleyLabels rays := by
    rw [← labels]
    simp only [markWord,valleyLabels,List.map_map,Function.comp_def]
  exact ⟨past,future,r,pre,added,post,by rwa [markerRead],checked,readMarks,placed,above⟩

theorem HasInsertionOfVisibleRays.accepted_either_direction {w : List Junction}
    (shape : HasInsertionOfVisibleRays w ∨ HasInsertionOfVisibleRays (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with direct | reverse
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact reverse.accepted

/-- The original word restores a nonempty balanced ray block in the
terminal run. The insertion is after the specified unchanged prefix. -/
def TerminalWordExpansion (w reduced : List Junction) (unchanged : Nat) : Prop :=
  ∃ (left right : List Junction) (gap : List Ray), unchanged ≤ left.length ∧
    gap ≠ [] ∧ balance gap = 0 ∧ w = left ++ valleyLabels gap ++ right ∧
    reduced = left ++ right ∧ ∀ j ∈ right, j.switchWalls = true

/-- The expansion of an indexed terminal shortcut leaves all letters up to
its entry untouched. -/
abbrev TerminalShortcutExpansion {w : List Junction} (reentry anchor : Fin w.length) (label : Ray) : Prop :=
  TerminalWordExpansion w (w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)) reentry.val

/-- An edit wholly before the insertion preserves the same expansion. -/
theorem TerminalWordExpansion.shorten_prefix {w reduced : List Junction} {unchanged cut entry : Nat}
    (expands : TerminalWordExpansion w reduced unchanged) (ordered : cut < entry)
    (before : entry < unchanged) (label : Junction) :
    TerminalWordExpansion
      (w.take cut ++ label :: w.drop (entry+1))
      (reduced.take cut ++ label :: reduced.drop (entry+1))
      (unchanged-(entry-cut)) := by
  obtain ⟨left,right,gap,prefixLen,nonempty,balanced,read,shortRead,terminal⟩ := expands
  let shorter := left.take cut ++ label :: left.drop (entry+1)
  have reads (tail : List Junction) :
      (left ++ tail).take cut ++ label :: (left ++ tail).drop (entry+1) = shorter ++ tail := by
    rw [List.take_append_of_le_length (by omega),List.drop_append_of_le_length (by omega)]
    simp only [shorter,List.cons_append,List.append_assoc]
  have len : unchanged-(entry-cut) ≤ shorter.length := by
    simp only [shorter,List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  refine ⟨shorter,right,gap,len,nonempty,balanced,?_,?_,terminal⟩
  · rw [read,List.append_assoc left (valleyLabels gap) right,reads,List.append_assoc shorter (valleyLabels gap) right]
  · rw [shortRead,reads]

/-- In a rejected word, a balanced terminal expansion identifies the
cut where every checked drawing of the shortened word is constrained. -/
theorem TerminalWordExpansion.constrained_cut_of_rejected
    {w reduced : List Junction} {unchanged : Nat}
    (expands : TerminalWordExpansion w reduced unchanged) (rejected : solveWordCached w ≠ true) :
    ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
      w = left ++ valleyLabels gap ++ right ∧
      reduced = left ++ right ∧
      (∀ j ∈ right, j.switchWalls = true) ∧
      ∀ (past future : List Run) (r : Run) (pre post : List Mark),
        left = word (past ++ [{r with marks := []}]) ++ markWord pre →
        right = markWord post ++ nextTurn r future ++ word future →
        check (past ++ r :: future) = true → r.marks = pre ++ post →
        let g := r.gapBetweenMarks pre post
        constrained (past ++ r :: future) r g.1 g.2 = true := by
  obtain ⟨left,right,gap,_,nonempty,balanced,read,shortRead,terminal⟩ := expands
  refine ⟨left,right,gap,nonempty,balanced,read,shortRead,terminal,?_⟩
  intro past future r pre post readLeft readRight checked marks
  dsimp only
  by_contra wrong
  rw [Bool.not_eq_true] at wrong
  exact rejected (HasBalancedInsertionAtUnconstrainedGap.accepted
    ⟨past,future,r,pre,post,gap,by rwa [readLeft,readRight] at read,nonempty,balanced,checked,marks,wrong⟩)

/-- On a rejected word, every drawing at the cut of a clear terminal
shortcut either lacks the required match among its visible rays or has a
higher run beginning or ending in that gap. -/
theorem TerminalWordExpansion.blocked_visible_cut_of_rejected
    {w reduced : List Junction} {unchanged : Nat}
    (expands : TerminalWordExpansion w reduced unchanged) (rejected : solveWordCached w ≠ true) :
    ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
      w = left ++ valleyLabels gap ++ right ∧
      reduced = left ++ right ∧
      ∀ (past future : List Run) (r : Run) (pre post : List Mark),
        left = word (past ++ [{r with marks := []}]) ++ markWord pre →
        right = markWord post ++ nextTurn r future ++ word future →
        check (past ++ r :: future) = true → r.marks = pre ++ post →
        let base := past ++ r :: future
        let g := r.gapBetweenMarks pre post
        constrained base r g.1 g.2 = true ∧
        (¬ Arrangable 0 0 gap ((visibleInTraversalOrder base r g.1 g.2).map Prod.snd) ∨
          ∃ s ∈ base, r.height < s.height ∧
            ((g.1 < s.start ∧ s.start < g.2) ∨ (g.1 < s.finish ∧ s.finish < g.2))) := by
  classical
  obtain ⟨left,right,gap,nonempty,balanced,read,short,_,covered⟩ :=
    expands.constrained_cut_of_rejected rejected
  refine ⟨left,right,gap,nonempty,balanced,read,short,?_⟩
  intro past future r pre post readLeft readRight checked readMarks
  dsimp only
  have isCovered := covered past future r pre post readLeft readRight checked readMarks
  refine ⟨isCovered,?_⟩
  let base := past ++ r :: future
  let g := r.gapBetweenMarks pre post
  by_cases fit : Arrangable 0 0 gap ((visibleInTraversalOrder base r g.1 g.2).map Prod.snd)
  · right
    by_contra! clear
    have endpoints (s : Run) (sm : s ∈ base) (above : r.height < s.height) :
        ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2) := by
      exact ⟨fun left => ((clear s sm above).1 left.1).not_gt left.2,
        fun right => ((clear s sm above).2 right.1).not_gt right.2⟩
    exact rejected ((HasInsertionOfVisibleRays.of_arrangable_in_clear_gap past future r pre post gap
      (by rwa [readLeft,readRight] at read) checked readMarks isCovered nonempty fit endpoints).accepted)
  · exact Or.inl fit

/-- A checked drawing of a balanced insertion leaves the insertion gap
covered, and every valid placement changes a balance above it, if the
word with the insertion is rejected. -/
theorem blocked_ray_placement_at_gap_of_rejected {w : List Junction}
    (rejected : solveWordCached w ≠ true) (past future : List Run) (r : Run) (pre post : List Mark)
    (gap : List Ray)
    (read : w = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++ valleyLabels gap ++
      (markWord post ++ nextTurn r future ++ word future))
    (nonempty : gap ≠ []) (balanced : balance gap = 0)
    (checked : check (past ++ r :: future) = true) (readMarks : r.marks = pre ++ post) :
    let base := past ++ r :: future
    let g := r.gapBetweenMarks pre post
    constrained base r g.1 g.2 = true ∧
    ∀ added, added.map Prod.snd = gap → VisibleRayPlacement base r g.1 g.2 added →
      ∃ s ∈ base, r.height < s.height ∧ ∃ a b, (a,b) ∈ s.segments ∧
        constrained base s a b = true ∧
        balanceWhere (fun m => a < m.1 && m.1 < b && visible base r s m.1) added ≠ 0 := by
  classical
  dsimp only
  let base := past ++ r :: future
  have covered : constrained base r (r.gapBetweenMarks pre post).1 (r.gapBetweenMarks pre post).2 = true := by
    by_contra wrong
    rw [Bool.not_eq_true] at wrong
    exact rejected (HasBalancedInsertionAtUnconstrainedGap.accepted
      ⟨past,future,r,pre,post,gap,read,nonempty,balanced,checked,readMarks,wrong⟩)
  refine ⟨covered,?_⟩
  intro added labels placed
  by_contra blocked
  have balances : PromotionBalanceAbove base r added := by
    intro s sm _ a b segment covers
    by_cases above : r.height < s.height
    · by_contra wrong
      exact blocked ⟨s,sm,above,a,b,segment,covers,wrong⟩
    · simp [balanceWhere,visible,above,balance]
  have markerRead : markWord added = valleyLabels gap := by
    rw [← labels]
    simp only [markWord,valleyLabels,List.map_map,Function.comp_def]
  exact rejected (HasInsertionOfVisibleRays.accepted
    ⟨past,future,r,pre,added,post,by rwa [markerRead],checked,readMarks,placed,balances⟩)

/-- Promoting any arranged choice of visible markers would disturb the
balance of a covered segment above the gap in a rejected expansion. -/
theorem TerminalWordExpansion.unbalanced_placement_of_rejected
    {w reduced : List Junction} {unchanged : Nat}
    (expands : TerminalWordExpansion w reduced unchanged) (rejected : solveWordCached w ≠ true) :
    ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
      w = left ++ valleyLabels gap ++ right ∧
      reduced = left ++ right ∧
      (∀ j ∈ right, j.switchWalls = true) ∧
      ∀ (past future : List Run) (r : Run) (pre post : List Mark),
        left = word (past ++ [{r with marks := []}]) ++ markWord pre →
        right = markWord post ++ nextTurn r future ++ word future →
        check (past ++ r :: future) = true → r.marks = pre ++ post →
        let base := past ++ r :: future
        let g := r.gapBetweenMarks pre post
        constrained base r g.1 g.2 = true ∧
        ∀ added, added.map Prod.snd = gap → VisibleRayPlacement base r g.1 g.2 added →
          ∃ s ∈ base, r.height < s.height ∧ ∃ a b, (a,b) ∈ s.segments ∧
            constrained base s a b = true ∧
            balanceWhere (fun m => a < m.1 && m.1 < b && visible base r s m.1) added ≠ 0 := by
  obtain ⟨left,right,gap,_,nonempty,balanced,read,short,terminal⟩ := expands
  refine ⟨left,right,gap,nonempty,balanced,read,short,terminal,?_⟩
  intro past future r pre post readLeft readRight checked readMarks
  exact blocked_ray_placement_at_gap_of_rejected rejected past future r pre post gap
    (by rwa [← readLeft,← readRight]) nonempty balanced checked readMarks

/-- A checked drawing at the expansion cut of a shorter terminal
shortcut, with the balance obstruction for every possible placement. -/
def BlockedTerminalPromotionAt (w reduced : List Junction)
    (past : List Run) (r : Run) (pre post : List Mark) (gap : List Ray) : Prop :=
  let base := past ++ [r]
  let g := r.gapBetweenMarks pre post
  word base = reduced ∧ check base = true ∧ r.marks = pre ++ post ∧
  gap ≠ [] ∧ balance gap = 0 ∧
  w = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++ valleyLabels gap ++
    markWord post ∧ constrained base r g.1 g.2 = true ∧
  ∀ added, added.map Prod.snd = gap → VisibleRayPlacement base r g.1 g.2 added →
    ∃ s ∈ base, r.height < s.height ∧ ∃ a b, (a,b) ∈ s.segments ∧
      constrained base s a b = true ∧
      balanceWhere (fun m => a < m.1 && m.1 < b && visible base r s m.1) added ≠ 0

def BlockedTerminalPromotion (w reduced : List Junction) : Prop :=
  ∃ (past : List Run) (r : Run) (pre post : List Mark) (gap : List Ray),
    BlockedTerminalPromotionAt w reduced past r pre post gap

/-- Acceptance by the shorter-word induction supplies a drawing at the
specific cut needed for the expansion. -/
theorem TerminalWordExpansion.blocked_promotion_of_shorter_accepted
    {w reduced : List Junction} {unchanged : Nat}
    (expands : TerminalWordExpansion w reduced unchanged) (rejected : solveWordCached w ≠ true)
    (accepted : solveWordCached reduced = true) :
    BlockedTerminalPromotion w reduced := by
  obtain ⟨left,right,gap,nonempty,balanced,read,short,terminal,obstruction⟩ :=
    expands.unbalanced_placement_of_rejected rejected
  obtain ⟨runs,spells,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram _).mp accepted
  have runsNonempty : runs ≠ [] := by
    rintro rfl
    simp [RayDiagram.check,simpleCenterline] at checked
  obtain ⟨past,future,r,pre,post,split,marks,readLeft,readRight⟩ :=
    exists_gap_at_word_split runsNonempty (spells.trans short)
  have finalRun : future = [] := by
    cases future with
    | nil => rfl
    | cons next rest =>
      let turn := if next.height < r.height then Junction.east else Junction.west
      have mem : turn ∈ right := by
        rw [readRight]
        simp [nextTurn,turn]
      have ray := terminal turn mem
      dsimp only [turn] at ray
      split at ray <;> contradiction
  subst runs
  subst future
  obtain ⟨covered,unbalanced⟩ := obstruction past [] r pre post readLeft readRight checked marks
  exact ⟨past,r,pre,post,gap,spells,checked,marks,nonempty,balanced,
    by simpa only [readLeft,readRight,nextTurn,word,List.append_nil] using read,covered,unbalanced⟩

end MapFolding.GluingCandidate
