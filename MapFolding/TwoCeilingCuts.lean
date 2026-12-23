import MapFolding.CeilingCutChains

/-! A cut crossed by only the two highest gaps fixes the three traversal pieces. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting

/-- The unit interval just to the right of `left` is crossed by exactly
the two indicated gaps. -/
structure TwoCeilingCut {w : List Junction} (x : WordPoint w → Nat) (g q : Gap w) where
  different : g ≠ q
  left : Nat
  insideFirst : x (gapLeft w g) ≤ left ∧ left < x (gapRight w g)
  insideSecond : x (gapLeft w q) ≤ left ∧ left < x (gapRight w q)
  excludes : ∀ p : Gap w, p ≠ g → p ≠ q → x (gapRight w p) ≤ left ∨ left < x (gapLeft w p)

namespace TwoCeilingCut

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

def swap (cut : TwoCeilingCut x g q) : TwoCeilingCut x q g :=
  ⟨cut.different.symm,cut.left,cut.insideSecond,cut.insideFirst,fun p pq pg => cut.excludes p pg pq⟩

theorem overlap (cut : TwoCeilingCut x g q) : GapOverlap x g q :=
  ⟨cut.insideFirst.1.trans_lt cut.insideSecond.2, cut.insideSecond.1.trans_lt cut.insideFirst.2⟩

private theorem same_side_between (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (a b : WordPoint w) (ab : a ≤ b)
    (avoid : ∀ j : Gap w, a.val ≤ j.val → j.val < b.val → j ≠ g ∧ j ≠ q) :
    x a ≤ cut.left ↔ x b ≤ cut.left := by
  have step (j : Gap w) (jg : j ≠ g) (jq : j ≠ q) :
      x j.castSucc ≤ cut.left ↔ x j.succ ≤ cut.left := by
    have width := order.gaps j
    have out := cut.excludes j jg jq
    cases dir : goingRight w j.val <;>
      simp only [gapLeft,gapRight,dir,Bool.false_eq_true,ite_false,ite_true] at width out <;> omega
  induction b using Fin.induction with
  | zero =>
    have eq : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ab)
    rw [eq]
  | succ j ih =>
    by_cases eq : a = j.succ
    · rw [eq]
    · have before : a ≤ j.castSucc := by
        change a.val ≤ j.val+1 at ab
        change a.val ≤ j.val
        have ne : a.val ≠ j.val+1 := fun e => eq (Fin.ext e)
        omega
      have away := avoid j before (Nat.lt_succ_self _)
      exact (ih before (fun k ak kj => avoid k ak (kj.trans (Nat.lt_succ_self _)))).trans
        (step j away.1 away.2)

private theorem middle_sides (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (before : g < q) :
    x g.succ ≤ cut.left ↔ x q.castSucc ≤ cut.left :=
  cut.same_side_between order g.succ q.castSucc before (fun _ low high =>
    ⟨fun eq => (Nat.not_succ_le_self g.val) (eq ▸ low),
      fun eq => (Nat.lt_irrefl _) (eq ▸ high)⟩)

/-- On a line met only twice, the two passages have opposite directions. -/
theorem opposite_directions (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h) : goingRight w g.val ≠ goingRight w q.val := by
  have orderedCase {a b : Gap w} (cut : TwoCeilingCut x a b) (ab : a < b) :
      goingRight w a.val ≠ goingRight w b.val := by
    have connected := cut.middle_sides order ab
    have atA := cut.insideFirst
    have atB := cut.insideSecond
    cases da : goingRight w a.val <;> cases db : goingRight w b.val <;>
      simp only [gapLeft,gapRight,da,db,Bool.false_eq_true,ite_false,ite_true] at atA atB
    · exact fun _ => atB.2.not_ge (connected.mp atA.1)
    · decide
    · decide
    · exact fun _ => atA.2.not_ge (connected.mpr atB.1)
  exact (lt_or_gt_of_ne cut.different).elim (orderedCase cut) (fun h => (orderedCase cut.swap h).symm)

/-- The excursion between the two gaps lies on one side of the cut.
The prefix and suffix lie on the other side. -/
theorem word_point_le_iff (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (before : g < q) (s : WordPoint w) :
    x s ≤ cut.left ↔ if goingRight w g.val then s.val ≤ g.val ∨ q.val < s.val
      else g.val < s.val ∧ s.val ≤ q.val := by
  have across (a b : WordPoint w) (ab : a ≤ b) (avoidG : b.val ≤ g.val ∨ g.val < a.val)
      (avoidQ : b.val ≤ q.val ∨ q.val < a.val) :
      x a ≤ cut.left ↔ x b ≤ cut.left := by
    apply cut.same_side_between order a b ab
    intro j lo hi
    obtain left | right := avoidG <;> obtain first | last := avoidQ <;>
      exact ⟨fun eq => by subst j; omega,fun eq => by subst j; omega⟩
  have gq : g.val < q.val := before
  have atG := cut.insideFirst
  have atQ := cut.insideSecond
  have diff := cut.opposite_directions order
  by_cases early : s.val ≤ g.val
  · have related := across s g.castSucc early (Or.inl le_rfl) (Or.inl before.le)
    cases dir : goingRight w g.val <;>
      simp only [gapLeft,gapRight,dir,Bool.false_eq_true,ite_false,ite_true] at atG ⊢ <;> omega
  by_cases late : q.val < s.val
  · have related := across q.succ s late (Or.inr (gq.trans (Nat.lt_succ_self _)))
        (Or.inr (Nat.lt_succ_self _))
    cases dir : goingRight w g.val <;> cases other : goingRight w q.val <;>
      simp [dir,other] at diff <;>
      simp only [gapLeft,gapRight,other,Bool.false_eq_true,ite_false,ite_true] at atQ ⊢ <;>
      omega
  · have related := across g.succ s (Nat.lt_of_not_ge early) (Or.inr (Nat.lt_succ_self _))
      (Or.inl (Nat.le_of_not_gt late))
    cases dir : goingRight w g.val <;>
      simp only [gapLeft,gapRight,dir,Bool.false_eq_true,ite_false,ite_true] at atG ⊢ <;> omega

end TwoCeilingCut

/-- If the second-highest interior gap is uncovered, the missing
coverage can only occur on a cut also crossed by the highest gap. -/
theorem covered_or_two_ceiling_cut
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {g q : Gap w}
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (noCut : ¬ Nonempty (CeilingCut x q)) :
    GapCovered x h q ∨ Nonempty (TwoCeilingCut x g q) := by
  classical
  by_cases covered : GapCovered x h q
  · exact Or.inl covered
  obtain ⟨s, left, right, absent⟩ := exists_lower_cut_of_not_covered order covered
  have outside (p : Gap w) (pg : p ≠ g) (pq : p ≠ q) :
      x (gapRight w p) ≤ x s ∨ x s < x (gapLeft w p) := absent p (below p pg pq)
  have distinct : g ≠ q := fun eq => (lt_irrefl _) (eq ▸ low)
  have inRoof : x (gapLeft w g) ≤ x s ∧ x s < x (gapRight w g) := by
    by_contra! misses
    apply noCut
    refine ⟨⟨x s,⟨left,right⟩,fun p pq => ?_⟩⟩
    by_cases pg : p = g
    · subst p
      omega
    · exact outside p pg pq
  exact Or.inr ⟨⟨distinct,x s,inRoof,⟨left,right⟩,outside⟩⟩

end MapFolding.ComponentAssembly
