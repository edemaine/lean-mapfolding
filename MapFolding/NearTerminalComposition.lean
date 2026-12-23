import MapFolding.NearTerminalReturn
import MapFolding.ShortcutComposition

/-! Contract two distinct returns through the near descent. -/

namespace MapFolding.GluingCandidate

open RayMatching TunnelWallOrder StackAssembly

/-- Either the later return is blocked, an earlier crossing survives,
or both replacement rays preserve the retained wall order. -/
def NearTerminalCompositionOutcome {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (p q u v : Fin w.length) : Prop :=
    RetainedNearTerminalCrossing d u v ∨
      (∃ k : Fin w.length, NearTerminalCrossingAt d p q k ∧ (k < u ∨ v < k)) ∨
      ∃ earlyLabel lateLabel, TerminalShortcutExpansion p q earlyLabel ∧
        TerminalShortcutExpansion u v lateLabel ∧
        let late := w.take u.val ++ lateLabel.junction :: w.drop (v.val+1)
        let reduced := late.take p.val ++ earlyLabel.junction :: late.drop (q.val+1)
        reduced.length < w.length ∧
        ∃ order : TunnelWallOrder d.first reduced.get,
          ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
            (∀ x, (col x).val =
              if x.val ≤ p.val then x.val
              else if x.val+(q.val-p.val) ≤ u.val then x.val+(q.val-p.val)
              else x.val+(q.val-p.val)+(v.val-u.val)) ∧
            ∀ a b, order.wallRank a < order.wallRank b ↔
              d.layout.wallRank (a.1,col a.2) < d.layout.wallRank (b.1,col b.2)

/-- A clear later return can remove the retained cuts blocking an earlier
return. When it does, both shortcuts can be made in the same wall order. -/
theorem NearTerminalReturn.compose_earlier_return
    {w : List Junction} {d : UnmarkedAscentExteriorData w}
    {p q u v : Fin w.length} (first : NearTerminalReturn d p q) (second : NearTerminalReturn d u v)
    (ordered : p < u) :
    NearTerminalCompositionOutcome d p q u v := by
  have firstReturn := first
  have secondReturn := second
  obtain ⟨_,_,insideFirst,earlyLabel,expandEarly,earlyStep,_⟩ := first
  obtain ⟨_,_,_,lateLabel,expandLate,lateStep,⟨⟨lateOrder,cols,locations,ranks⟩,clearEarlier,_⟩ | crossing⟩ := second
  · classical
    by_cases survives : ∃ k : Fin w.length, NearTerminalCrossingAt d p q k ∧ (k < u ∨ v < k)
    · exact Or.inr (Or.inl survives)
    have apart : q < u := by
      rcases firstReturn.same_bounds_or_disjoint secondReturn earlyStep.ordered.le lateStep.ordered.le with same | early | late
      · exact (ordered.ne same.1).elim
      · exact early
      · exact ((ordered.trans lateStep.ordered).asymm late).elim
    have apartGap : q.succ < u.castSucc := by
      have gap : q.val < u.val := apart
      have samePage := earlyStep.exitPage.trans lateStep.entryPage.symm
      change q.val+1 < u.val
      omega
    have earlyStart := insideFirst p.succ (Nat.lt_succ_self _) earlyStep.ordered
    have pq : p.val < q.val := earlyStep.ordered
    have earlyEnd := insideFirst q.castSucc pq le_rfl
    have earlyRay : earlyLabel.junction.switchWalls = true := by cases earlyLabel <;> rfl
    have lateRay : lateLabel.junction.switchWalls = true := by cases lateLabel <;> rfl
    have composed := exists_order_after_later_shortcut d.layout earlyStep.ordered apart lateStep.ordered
      (earlyStep.entryPage.trans earlyStep.exitPage.symm) (lateStep.entryPage.trans lateStep.exitPage.symm)
      earlyLabel.junction lateLabel.junction earlyStep.phase earlyStep.step
      (by
        intro k kept stays side a b
        dsimp only
        intro crosses
        have actual : NearTerminalCrossingAt d p q k := by
          refine ⟨kept,side.trans earlyStep.entryPage,a,b,?_⟩
          simpa only [earlyRay,Bool.xor_true] using crosses
        exact survives ⟨k,actual,stays⟩)
      (fun _ a b => by
        simpa only [lateRay,earlyRay,Bool.xor_true] using
          clearEarlier p q earlyStep.ordered apartGap earlyStep.entryPage earlyStep.exitPage
            earlyStep.entryRay earlyStep.exitRay earlyStart earlyEnd a b (!b))
      lateOrder cols locations ranks
    refine Or.inr (Or.inr ⟨earlyLabel,lateLabel,expandEarly,expandLate,?_,composed⟩)
    have qu : q.val < u.val := apart
    have uv : u.val < v.val := lateStep.ordered
    have := v.isLt
    have := u.isLt
    simp only [List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  · exact Or.inl crossing

end MapFolding.GluingCandidate
