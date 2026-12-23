import MapFolding.FiveRayCompleteness

/-! Expand a terminal ray shortcut at its cut in a checked drawing. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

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

end MapFolding.GluingCandidate
