import MapFolding.FiveRayCompleteness
import MapFolding.MatchedVisiblePromotion

/-! Expand a terminal ray shortcut at its cut in a checked drawing. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

/-- A balanced ray block can be matched against the rays visible in
a covered gap of a shorter drawing with no higher endpoint inside. -/
def HasInsertionOfVisibleRays (w : List Junction) : Prop :=
  ∃ (past future : List Run) (r : Run) (pre post : List Mark) (rays : List Ray),
    let base := past ++ r :: future
    let g := r.gapBetweenMarks pre post
    let lower := visibleInTraversalOrder base r g.1 g.2
    w = (word (past ++ [{r with marks := []}]) ++ markWord pre) ++ valleyLabels rays ++
      (markWord post ++ nextTurn r future ++ word future) ∧
    check base = true ∧ r.marks = pre ++ post ∧ constrained base r g.1 g.2 = true ∧ rays ≠ [] ∧
    Arrangable 0 0 rays (lower.map Prod.snd) ∧
    ∀ s ∈ base, r.height < s.height →
      ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2)

theorem HasInsertionOfVisibleRays.accepted {w : List Junction} (shape : HasInsertionOfVisibleRays w) :
    solveWordCached w = true := by
  obtain ⟨past,future,r,pre,post,rays,read,checked,readMarks,covered,nonempty,fit,ends⟩ := shape
  obtain ⟨added,labels,valid⟩ := exists_check_promote_matching_visible_sequence
    checked pre post readMarks rays nonempty covered fit ends
  apply (AcceptedGap.solveWordCached_iff_diagram _).mpr
  refine ⟨_,?_,valid⟩
  let extended := {r with marks := pre ++ added ++ post}
  change word (past ++ extended :: future) = w
  have markerRead : markWord added = valleyLabels rays := by
    rw [← labels]
    simp only [markWord,valleyLabels,List.map_map,Function.comp_def]
  have emptyEq : {extended with marks := []} = {r with marks := []} := rfl
  have turnEq : nextTurn extended future = nextTurn r future := by cases future <;> rfl
  rw [word_through_run,emptyEq,turnEq,read]
  simp only [extended,markWord,List.map_append,List.append_assoc] at markerRead ⊢
  rw [markerRead]

theorem HasInsertionOfVisibleRays.accepted_either_direction {w : List Junction}
    (shape : HasInsertionOfVisibleRays w ∨ HasInsertionOfVisibleRays (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with direct | reverse
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact reverse.accepted

/-- The original word restores a nonempty balanced block immediately
beside the retained ray of the shortcut. -/
def TerminalShortcutExpansion {w : List Junction} (reentry anchor : Fin w.length) (label : Ray) : Prop :=
  ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
    w = left ++ valleyLabels gap ++ right ∧
    (w.take reentry.val ++ label.junction :: w.drop (anchor.val+1)) = left ++ right

/-- In a rejected word, a balanced terminal expansion identifies the
cut where every checked drawing of the shortened word is constrained. -/
theorem TerminalShortcutExpansion.constrained_cut_of_rejected
    {w : List Junction} {reentry anchor : Fin w.length} {label : Ray}
    (expands : TerminalShortcutExpansion reentry anchor label) (rejected : solveWordCached w ≠ true) :
    ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
      w = left ++ valleyLabels gap ++ right ∧
      w.take reentry.val ++ label.junction :: w.drop (anchor.val+1) = left ++ right ∧
      ∀ (past future : List Run) (r : Run) (pre post : List Mark),
        left = word (past ++ [{r with marks := []}]) ++ markWord pre →
        right = markWord post ++ nextTurn r future ++ word future →
        check (past ++ r :: future) = true → r.marks = pre ++ post →
        let g := r.gapBetweenMarks pre post
        constrained (past ++ r :: future) r g.1 g.2 = true := by
  obtain ⟨left,right,gap,nonempty,balanced,read,shortRead⟩ := expands
  refine ⟨left,right,gap,nonempty,balanced,read,shortRead,?_⟩
  intro past future r pre post readLeft readRight checked marks
  dsimp only
  by_contra wrong
  rw [Bool.not_eq_true] at wrong
  exact rejected (HasBalancedInsertionAtUnconstrainedGap.accepted
    ⟨past,future,r,pre,post,gap,by rwa [readLeft,readRight] at read,nonempty,balanced,checked,marks,wrong⟩)

/-- On a rejected word, every drawing at the cut of a clear terminal
shortcut either lacks the required match among its visible rays or has a
higher run beginning or ending in that gap. -/
theorem TerminalShortcutExpansion.blocked_visible_cut_of_rejected
    {w : List Junction} {reentry anchor : Fin w.length} {label : Ray}
    (expands : TerminalShortcutExpansion reentry anchor label) (rejected : solveWordCached w ≠ true) :
    ∃ (left right : List Junction) (gap : List Ray), gap ≠ [] ∧ balance gap = 0 ∧
      w = left ++ valleyLabels gap ++ right ∧
      w.take reentry.val ++ label.junction :: w.drop (anchor.val+1) = left ++ right ∧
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
  obtain ⟨left,right,gap,nonempty,balanced,read,short,covered⟩ :=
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
    exact rejected (HasInsertionOfVisibleRays.accepted
      ⟨past,future,r,pre,post,gap,by rwa [readLeft,readRight] at read,
        checked,readMarks,isCovered,nonempty,fit,endpoints⟩)
  · exact Or.inl fit

end MapFolding.GluingCandidate
