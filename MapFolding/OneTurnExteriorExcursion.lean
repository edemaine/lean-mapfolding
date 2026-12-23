import MapFolding.AnchorGeometry
import MapFolding.TwoCeilingCuts
import MapFolding.VerticalCrossingParity

/-! Ray constraints in an excursion with one turn. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting RayParity TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}

private theorem no_separator_ray
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {j : Fin w.length} (ray : (w.get j).switchWalls = true)
    (separator : DiagramSeparator x (x (markerPoint j))) : False := by
  have mem : j ∈ raysAt x (x (markerPoint j)) := mem_raysAt.mpr ⟨ray, rfl⟩
  exact Finset.notMem_empty _ ((noRays _ separator) ▸ mem)

/-- An isolated retained maximum cannot be incident to a ray.
A ray there would require a higher through gap to overlap the maximum. -/
theorem RetainedGapLocalMaximum.incident_turn_of_disjoint_ceilings
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g q p : Gap w} (peak : RetainedGapLocalMaximum x h g q p)
    (apartG : ¬ GapOverlap x p g) (apartQ : ¬ GapOverlap x p q)
    {j : Fin w.length} (incident : GapIncident p j) : (w.get j).switchWalls = false := by
  apply Bool.eq_false_iff.mpr
  intro ray
  have point : markerPoint j = p.castSucc ∨ markerPoint j = p.succ :=
    incident.elim (fun eq => Or.inr (eq ▸ rfl)) (fun eq => Or.inl (eq ▸ rfl))
  have same : gapRun w j.castSucc = gapRun w p :=
    incident.elim (fun eq => congrArg (gapRun w) eq.symm)
      (fun eq => (ray_same_run j ray).trans (congrArg (gapRun w) eq.symm))
  apply no_separator_ray noRays ray
  refine ⟨order.gaps, fun r => ?_⟩
  by_contra cross
  have passes : InGap x (markerPoint j) r := by unfold InGap; omega
  have meets := (gap_overlap_at_end passes (order.gaps p) point).symm
  have rg : r ≠ g := fun eq => apartG (eq ▸ meets)
  have rq : r ≠ q := fun eq => apartQ (eq ▸ meets)
  have higher := RayStationStack.through_higher order injective (RunConditions.of_check checked).matched ray passes
  exact ((same ▸ higher).not_ge (peak.2.2 r rg rq meets))

namespace TwoCeilingCut

private theorem same_run_on_ray_interval {a b : Gap w} (before : a ≤ b)
    (rays : ∀ j : Fin w.length, a.val ≤ j.val → j.val < b.val → (w.get j).switchWalls = true) :
    gapRun w a = gapRun w b := by
  induction b using Fin.induction with
  | zero =>
    have eq : a = 0 := le_antisymm before (Fin.zero_le _)
    rw [eq]
  | succ j ih =>
    by_cases ends : a = j.succ
    · rw [ends]
    · have earlier : a ≤ j.castSucc := by
        have bound : a.val ≤ j.val + 1 := before
        have different : a.val ≠ j.val + 1 := fun eq => ends (Fin.ext eq)
        change a.val ≤ j.val
        omega
      exact (ih earlier (fun k lo hi => rays k lo (hi.trans (Nat.lt_succ_self _)))).trans
        (ray_same_run j (rays j earlier (Nat.lt_succ_self _)))

private theorem through_gap_of_interior_marker {a b : Gap w} (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (before : a < b)
    {k : Fin w.length} (lo : a.val ≤ k.val) (hi : k.val < b.val)
    {p : Gap w} (through : InGap x (markerPoint k) p) : a.val ≤ p.val ∧ p.val ≤ b.val := by
  have marker := cut.word_point_le_iff order before (markerPoint k)
  have start := cut.word_point_le_iff order before p.castSucc
  have finish := cut.word_point_le_iff order before p.succ
  cases da : goingRight w a.val <;> cases dp : goingRight w p.val <;>
    simp only [markerPoint, Fin.val_succ, Fin.val_castSucc, da, dp, gapLeft, gapRight, InGap,
      Bool.false_eq_true, ite_true, ite_false] at marker start finish through <;> omega

/-- In a two-crossing excursion with at most one turn, every
intermediate gap rises to the higher port. A ray on the upper branch
would lie on a separator. -/
theorem interior_rises_of_single_excursion_turn {a b : Gap w} (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {j : Fin w.length} (aj : a.val ≤ j.val) (jb : j.val < b.val)
    (only : ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → k ≠ j →
      (w.get k).switchWalls = true)
    {m : Gap w} (am : a.val < m.val) (mb : m.val < b.val) :
    RisingOverlap x h m a ∨ RisingOverlap x h m b := by
  have before : a < b := Nat.lt_of_le_of_lt aj jb
  have leftRun (p : Gap w) (ap : a.val ≤ p.val) (pj : p.val ≤ j.val) :
      gapRun w a = gapRun w p :=
    same_run_on_ray_interval ap (fun k ak kp => only k ak (kp.trans_le pj |>.trans jb)
      (fun eq => (eq ▸ kp).not_ge pj))
  have rightRun (p : Gap w) (jp : j.val < p.val) (pb : p.val ≤ b.val) :
      gapRun w p = gapRun w b :=
    same_run_on_ray_interval pb (fun k pk kb => only k (aj.trans (jp.le.trans pk)) kb
      (fun eq => (eq ▸ jp).not_ge pk))
  have upperFree {k : Fin w.length} (ak : a.val ≤ k.val) (kb : k.val < b.val)
      (ha : h (gapRun w a) ≤ h (gapRun w k.castSucc))
      (hb : h (gapRun w b) ≤ h (gapRun w k.castSucc)) :
      (w.get k).switchWalls = false := by
    apply Bool.eq_false_iff.mpr
    intro ray
    apply no_separator_ray noRays ray
    refine ⟨order.gaps, fun p => ?_⟩
    by_contra split
    have pass : InGap x (markerPoint k) p := by unfold InGap; omega
    obtain ⟨ap, pb⟩ := cut.through_gap_of_interior_marker order before ak kb pass
    have higher := RayStationStack.through_higher order injective (RunConditions.of_check checked).matched ray pass
    by_cases pj : p.val ≤ j.val
    · exact higher.not_ge ((leftRun p ap pj) ▸ ha)
    · exact higher.not_ge ((rightRun p (Nat.lt_of_not_ge pj) pb).symm ▸ hb)
  have levels : h (gapRun w a) ≠ h (gapRun w b) :=
    injective.ne (DiagramCut.gap_run_ne_of_overlap order.gaps cut.different cut.overlap)
  have directions := cut.opposite_directions order
  have start := cut.insideFirst
  have finish := cut.insideSecond
  have width := order.gaps m
  have leftM := cut.word_point_le_iff order before m.castSucc
  have rightM := cut.word_point_le_iff order before m.succ
  rcases lt_or_gt_of_ne levels with ab | ba
  · have jEnd : j.succ = b := by
      by_contra other
      let k : Fin w.length := ⟨b.val - 1, by have := b.isLt; omega⟩
      have beforeB : k.val < b.val := by change b.val - 1 < b.val; omega
      have jk : j.val < k.val := by
        have neq : j.val + 1 ≠ b.val := fun eq => other (Fin.ext eq)
        change j.val < b.val - 1
        omega
      have run := rightRun k.castSucc jk beforeB.le
      have noRay := upperFree (aj.trans jk.le) beforeB (run.symm ▸ ab.le) (run.symm ▸ le_rfl)
      exact Bool.noConfusion ((only k (aj.trans jk.le) beforeB
        (fun eq => (eq ▸ jk).false)).symm.trans noRay)
    have jm : m.val ≤ j.val := by have value := congrArg Fin.val jEnd; change j.val + 1 = b.val at value; omega
    have same := leftRun m am.le jm
    have directs : goingRight w a.val = goingRight w m.val :=
      congrArg (fun r : RunIndex w => r.val % 2 == 0) same
    have turnPoint : j.castSucc.succ = b.castSucc := Fin.ext (congrArg (fun i : Gap w => i.val) jEnd)
    have reach := Horizontal.weak_order_on_run_of_gaps order.gaps
      (congrArg Fin.val (leftRun j.castSucc aj le_rfl))
      (s := m.succ) (u := j.castSucc.succ) (by change a.val ≤ m.val + 1; omega) le_rfl
      (by change m.val + 1 ≤ j.val + 1; omega)
    rw [turnPoint] at reach
    have overlap : GapOverlap x m b := by
      cases da : goingRight w a.val <;> cases db : goingRight w b.val <;>
        simp [da, db] at directions
      all_goals
        simp only [GapOverlap, gapLeft, gapRight, da, db, ← directs, Fin.val_succ, Fin.val_castSucc,
          Bool.false_eq_true, ite_true, ite_false] at start finish width leftM rightM reach ⊢
        omega
    exact Or.inr ⟨overlap, same ▸ ab⟩
  · have jStart : j.castSucc = a := by
      by_contra other
      let k : Fin w.length := ⟨a.val, by omega⟩
      have kj : k.val < j.val := by
        have neq : j.val ≠ a.val := fun eq => other (Fin.ext eq)
        change a.val < j.val
        omega
      have noRay := upperFree (by exact le_rfl) (kj.trans jb) (by exact le_rfl) ba.le
      exact Bool.noConfusion ((only k (by exact le_rfl) (kj.trans jb)
        (fun eq => (eq ▸ kj).false)).symm.trans noRay)
    have jm : j.val < m.val := by have value := congrArg Fin.val jStart; change j.val = a.val at value; omega
    have same := rightRun m jm mb.le
    have directs : goingRight w m.val = goingRight w b.val :=
      congrArg (fun r : RunIndex w => r.val % 2 == 0) same
    have turnPoint : j.succ.castSucc = a.succ := Fin.ext (by
      have value := congrArg (fun i : Gap w => i.val) jStart
      exact congrArg (· + 1) value)
    have reach := Horizontal.weak_order_on_run_of_gaps order.gaps
      (congrArg Fin.val (rightRun j.succ (Nat.lt_succ_self _) (by exact jb)))
      (s := j.succ.castSucc) (u := m.castSucc) le_rfl
      (by change m.val ≤ b.val + 1; omega) (by exact jm)
    have branchDir : goingRight w j.succ.val = goingRight w b.val :=
      congrArg (fun r : RunIndex w => r.val % 2 == 0) (rightRun j.succ (Nat.lt_succ_self _) jb)
    rw [turnPoint, branchDir] at reach
    have overlap : GapOverlap x m a := by
      cases da : goingRight w a.val <;> cases db : goingRight w b.val <;>
        simp [da, db] at directions
      all_goals
        simp only [GapOverlap, gapLeft, gapRight, da, db, directs, Fin.val_succ, Fin.val_castSucc,
          Bool.false_eq_true, ite_true, ite_false] at start finish width leftM rightM reach ⊢
        omega
    exact Or.inl ⟨overlap, same.symm ▸ ba⟩

end TwoCeilingCut

/-- A cut crosses only the two ports of an excursion with one turn,
and the given gap is strictly between those ports in traversal order. -/
def InsideSingleTurnExcursion (x : WordPoint w → Nat) (p : Gap w) : Prop :=
  ∃ a b : Gap w, Nonempty (TwoCeilingCut x a b) ∧ a.val < p.val ∧ p.val < b.val ∧
    ∃ j : Fin w.length, a.val ≤ j.val ∧ j.val < b.val ∧ (w.get j).switchWalls = false ∧
      ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → k ≠ j → (w.get k).switchWalls = true

/-- An isolated retained maximum cannot lie in a one-turn excursion. -/
theorem RetainedGapLocalMaximum.not_inside_single_turn_excursion
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g q p : Gap w} (peak : RetainedGapLocalMaximum x h g q p)
    (apartG : ¬ GapOverlap x p g) (apartQ : ¬ GapOverlap x p q) :
    ¬ InsideSingleTurnExcursion x p := by
  rintro ⟨a, b, ⟨cut⟩, ap, pb, j, aj, jb, _, only⟩
  have impossible {r : Gap w} (rises : RisingOverlap x h p r) : False :=
    rises.2.not_ge (peak.2.2 r (fun eq => apartG (eq ▸ rises.1)) (fun eq => apartQ (eq ▸ rises.1)) rises.1)
  exact (cut.interior_rises_of_single_excursion_turn order injective checked noRays aj jb only ap pb).elim
    impossible impossible

end MapFolding.ComponentAssembly
