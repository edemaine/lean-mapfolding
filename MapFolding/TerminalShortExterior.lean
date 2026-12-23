import MapFolding.TwoCeilingFallingAssembly
import MapFolding.TurnPortExposure

/-! Short terminal exteriors admit rising paths to the upper ceiling.
An exterior gap missing both ceilings yields a cut through its neighbors. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

/-- With one intermediate gap between the two crossings, its ray
passes over the other port. The intermediate gap rises to that port. -/
theorem middle_gap_rises_at_two_crossings {a b m : Gap w} (cut : TwoCeilingCut x a b)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (left : a.val + 1 = m.val) (right : m.val + 1 = b.val) :
    Rising x h m a ∨ Rising x h m b := by
  let j : Fin w.length := ⟨a.val, by have := m.isLt; omega⟩
  let k : Fin w.length := ⟨m.val, by have := b.isLt; omega⟩
  have ja : j.castSucc = a := rfl
  have jm : j.succ = m := Fin.ext left
  have km : k.castSucc = m := rfl
  have kb : k.succ = b := Fin.ext right
  have firstPoint : a.succ = m.castSucc := Fin.ext left
  have lastPoint : m.succ = b.castSucc := Fin.ext right
  have opposite := cut.opposite_directions order
  have firstOrLast : (w.get j).switchWalls = true ∨ (w.get k).switchWalls = true := by
    by_contra neither
    have firstTurn : (w.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray => neither (Or.inl ray)
    have lastTurn : (w.get k).switchWalls = false := Bool.eq_false_iff.mpr fun ray => neither (Or.inr ray)
    have jStep := runNumber_step (word := w) j.isLt
    have kStep := runNumber_step (word := w) k.isLt
    have noRay (u : Fin w.length) (turn : (w.get u).switchWalls = false) :
        (toRay w[u.val]).isSome = false := (switchWalls_eq_isRay u).symm.trans turn
    rw [noRay j firstTurn] at jStep
    rw [noRay k lastTurn] at kStep
    change runNumber w (a.val + 1) = _ at jStep
    change runNumber w (m.val + 1) = _ at kStep
    have firstCount : runNumber w m.val = runNumber w a.val + 1 := by
      rw [← left]
      simpa only [j, Fin.val_mk, Bool.false_eq_true, ite_false] using jStep
    have twoTurns : runNumber w b.val = runNumber w a.val + 2 := by
      rw [← right]
      simpa only [k, Fin.val_mk, Bool.false_eq_true, ite_false, firstCount, Nat.add_assoc] using kStep
    apply opposite
    change (runNumber w a.val % 2 == 0) = (runNumber w b.val % 2 == 0)
    rw [twoTurns, show (runNumber w a.val + 2) % 2 = runNumber w a.val % 2 by omega]
  have matched := (RunConditions.of_check checked).matched
  have first := cut.insideFirst
  have last := cut.insideSecond
  have width := order.gaps m
  rcases firstOrLast with ray | ray
  · have sameRun : gapRun w a = gapRun w m := ja ▸ jm ▸ ray_same_run j ray
    have direction : goingRight w a.val = goingRight w m.val :=
      congrArg (fun u : RunIndex w => u.val % 2 == 0) sameRun
    have through : InGap x m.castSucc b := by
      cases da : goingRight w a.val <;> cases db : goingRight w b.val <;>
        simp [da, db] at opposite
      all_goals
        simp only [InGap, gapLeft, gapRight, da, db, ← direction, Bool.false_eq_true,
          ite_false, ite_true, firstPoint, lastPoint] at first last width ⊢
        omega
    have atRay : markerPoint j = m.castSucc := firstPoint
    have rises := RayStationStack.through_higher order injective matched ray (atRay.symm ▸ through)
    have overlap := gap_overlap_at_end through (order.gaps m) (Or.inl rfl)
    exact Or.inr (.single ⟨overlap.symm, sameRun ▸ (ja ▸ rises)⟩)
  · have sameRun : gapRun w m = gapRun w b := km ▸ kb ▸ ray_same_run k ray
    have direction : goingRight w m.val = goingRight w b.val :=
      congrArg (fun u : RunIndex w => u.val % 2 == 0) sameRun
    have through : InGap x m.succ a := by
      cases da : goingRight w a.val <;> cases db : goingRight w b.val <;>
        simp [da, db] at opposite
      all_goals
        simp only [InGap, gapLeft, gapRight, da, db, direction, Bool.false_eq_true,
          ite_false, ite_true, firstPoint, ← lastPoint] at first last width ⊢
        omega
    have rises := RayStationStack.through_higher order injective matched ray (show InGap x (markerPoint k) a from through)
    exact Or.inl (.single ⟨(gap_overlap_at_end through (order.gaps m) (Or.inr rfl)).symm, rises⟩)

private theorem stations_of_no_shared_run (p : Gap w)
    (unique : ∀ r : Gap w, r ≠ p → gapRun w r ≠ gapRun w p) :
    IsStation w (gapLeft w p) ∧ IsStation w (gapRight w p) := by
  have left : IsStation w p.castSucc := by
    by_cases atStart : p.val = 0
    · exact Or.inl (Fin.ext atStart)
    let j : Fin w.length := ⟨p.val - 1, by have := p.isLt; omega⟩
    have atP : j.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
    rw [← atP]
    exact station_of_turn (Bool.eq_false_iff.mpr fun ray =>
      unique j.castSucc (atP ▸ (Fin.castSucc_lt_succ (i := j)).ne)
        (atP ▸ ray_same_run j ray))
  have right : IsStation w p.succ := by
    by_cases atEnd : p.val = w.length
    · exact Or.inr (Or.inl (by change p.val + 1 = w.length + 1; omega))
    let j : Fin w.length := ⟨p.val, by have := p.isLt; omega⟩
    have atP : j.castSucc = p := rfl
    exact station_of_turn (Bool.eq_false_iff.mpr fun ray =>
      unique j.succ (atP ▸ (Fin.castSucc_lt_succ (i := j)).ne.symm)
        (atP ▸ (ray_same_run j ray).symm))
  cases dir : goingRight w p.val <;> simp [gapLeft, gapRight, dir, left, right]

/-- Each of the two highest gaps is the only gap on its run. -/
theorem ceiling_runs_unique (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q)) :
    (∀ p : Gap w, p ≠ g → gapRun w p ≠ gapRun w g) ∧
      (∀ p : Gap w, p ≠ q → gapRun w p ≠ gapRun w q) := by
  constructor
  · intro p pg eq
    by_cases pq : p = q
    · exact low.ne (pq ▸ congrArg h eq)
    · exact ((below p pg pq).trans low).ne (congrArg h eq)
  · intro p pq eq
    by_cases pg : p = g
    · exact low.ne.symm (pg ▸ congrArg h eq)
    · exact (below p pg pq).ne (congrArg h eq)

private theorem exterior_side_at_cut {p : Gap w} (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (outside : p.val < min g.val q.val ∨ max g.val q.val < p.val) :
    ∃ side : Bool,
      DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) side p ∧
      ∀ r : Gap w, DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) side r →
        r = g ∨ r = q ∨ r.val < min g.val q.val ∨ max g.val q.val < r.val := by
  have onOutside {a b : Gap w} (line : TwoCeilingCut x a b) (before : a < b)
      (outside : p.val < a.val ∨ b.val < p.val) :
      ∃ side : Bool,
        DiagramCut.HasGap (fun z => 2 * x z) (2 * line.left + 1) side p ∧
        ∀ r : Gap w, DiagramCut.HasGap (fun z => 2 * x z) (2 * line.left + 1) side r →
          r = a ∨ r = b ∨ r.val < a.val ∨ b.val < r.val := by
    let side := !goingRight w a.val
    have different : side ≠ goingRight w a.val := by unfold side; cases goingRight w a.val <;> decide
    have means (r : Gap w) :
        DiagramCut.HasGap (fun z => 2 * x z) (2 * line.left + 1) side r ↔
          r.val ≤ a.val ∨ b.val ≤ r.val := by
      rw [line.doubled_hasGap_iff order before, ite_eq_right different]
    refine ⟨side, (means p).mpr (outside.imp Nat.le_of_lt Nat.le_of_lt), ?_⟩
    intro r mem
    by_cases ra : r = a
    · exact Or.inl ra
    by_cases rb : r = b
    · exact Or.inr (Or.inl rb)
    have ra' : r.val ≠ a.val := fun eq => ra (Fin.ext eq)
    have rb' : r.val ≠ b.val := fun eq => rb (Fin.ext eq)
    have place := (means r).mp mem
    exact Or.inr (Or.inr (by omega))
  rcases lt_or_gt_of_ne cut.different with forward | backward
  · have le := Fin.le_def.mp forward.le
    simpa only [min_eq_left le, max_eq_right le] using
      onOutside cut forward (by simpa only [min_eq_left le, max_eq_right le] using outside)
  · have le := Fin.le_def.mp backward.le
    obtain ⟨side, mem, keeps⟩ := onOutside cut.swap backward
      (by simpa only [min_eq_right le, max_eq_left le] using outside)
    refine ⟨side, mem, fun r there => ?_⟩
    rcases keeps r there with eq | eq | out
    · exact Or.inr (Or.inl eq)
    · exact Or.inl eq
    · simpa only [min_eq_right le, max_eq_left le] using Or.inr (Or.inr out)

/-- The gap crosses the unit interval just to the right of the cut. -/
def CrossesLine (edge : Nat) (p : Gap w) : Prop :=
  x (gapLeft w p) ≤ edge ∧ edge < x (gapRight w p)

/-- A crossing has traversal endpoints on opposite sides of the cut. -/
theorem crossesLine_iff (order : WordDrawingOrder x h) (edge : Nat) (p : Gap w) :
    CrossesLine (x := x) edge p ↔ decide (x p.castSucc ≤ edge) ≠ decide (x p.succ ≤ edge) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [CrossesLine, gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢ <;>
    by_cases a : x p.castSucc ≤ edge <;> by_cases b : x p.succ ≤ edge <;>
    simp [a, b] <;> omega

/-- A gap that does not cross lies entirely on one side of the cut. -/
theorem excludes_of_not_crossesLine {edge : Nat} {p : Gap w}
    (absent : ¬ CrossesLine (x := x) edge p) :
    x (gapRight w p) ≤ edge ∨ edge < x (gapLeft w p) := by
  unfold CrossesLine at absent
  omega

/-- An exterior gap missing both ceilings can be separated from them
by a cut crossed only by gaps on the exterior. -/
theorem separates_far_exterior_gap (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h)
    (stations : ∀ {i j}, IsStation w i → x i = x j → i = j)
    (uniqueG : ∀ r : Gap w, r ≠ g → gapRun w r ≠ gapRun w g)
    (uniqueQ : ∀ r : Gap w, r ≠ q → gapRun w r ≠ gapRun w q)
    {p v : Gap w}
    (far : p.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < p.val)
    (pg : p ≠ g) (pq : p ≠ q)
    (noG : ¬ GapOverlap x p g) (noQ : ¬ GapOverlap x p q)
    (span : x (gapLeft w q) ≤ x (gapLeft w v) ∧ x (gapRight w v) ≤ x (gapRight w q)) :
    ∃ (edge : Nat) (side : Bool),
      let left (t : WordPoint w) := decide (x t ≤ edge)
      (left p.castSucc = side ∧ left p.succ = side) ∧
      (left v.castSucc = !side ∧ left v.succ = !side) ∧
      (if side then edge < x (gapLeft w q) else x (gapRight w q) ≤ edge) ∧
      ∀ r : Gap w, CrossesLine (x := x) edge r →
        r.val < min g.val q.val ∨ max g.val q.val < r.val := by
  have outward : p.val < min g.val q.val ∨ max g.val q.val < p.val := far.imp (fun dist => by omega) (fun dist => by omega)
  obtain ⟨side, place, columns⟩ := cut.exterior_side_at_cut order outward
  have precise {r : Gap w} (which : r = g ∨ r = q) {a b : WordPoint w}
      (pr : a = p.castSucc ∨ a = p.succ) (rr : b = r.castSucc ∨ b = r.succ)
      (station : IsStation w b) : x a ≠ x b := by
    intro eq
    have read := congrArg Fin.val (stations station eq.symm)
    have rg : min g.val q.val ≤ r.val ∧ r.val ≤ max g.val q.val := by
      rcases which with rfl | rfl
      · exact ⟨min_le_left .., le_max_left ..⟩
      · exact ⟨min_le_right .., le_max_right ..⟩
    rcases pr with rfl | rfl <;> rcases rr with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at read <;> omega
  have pointLeft (r : Gap w) : gapLeft w r = r.castSucc ∨ gapLeft w r = r.succ := by
    cases dir : goingRight w r.val <;> simp [gapLeft, dir]
  have pointRight (r : Gap w) : gapRight w r = r.castSucc ∨ gapRight w r = r.succ := by
    cases dir : goingRight w r.val <;> simp [gapRight, dir]
  have stationsG := stations_of_no_shared_run g uniqueG
  have stationsQ := stations_of_no_shared_run q uniqueQ
  have sharesG := cut.insideFirst
  have sharesQ := cut.insideSecond
  have notAcross := cut.excludes p pg pq
  have pointBounds (i : Gap w) :
      (x (gapLeft w i) ≤ x i.castSucc ∧ x i.castSucc ≤ x (gapRight w i)) ∧
      (x (gapLeft w i) ≤ x i.succ ∧ x i.succ ≤ x (gapRight w i)) := by
    have width := order.gaps i
    cases dir : goingRight w i.val <;> simp [gapLeft, gapRight, dir] at width ⊢ <;> omega
  unfold GapOverlap at noG noQ
  cases side
  · change 2 * x (gapLeft w p) < 2 * cut.left + 1 at place
    have before : x (gapRight w p) ≤ cut.left := by omega
    have beforeG : x (gapRight w p) < x (gapLeft w g) := by
      have distinct := precise (Or.inl rfl) (pointRight p) (pointLeft g) stationsG.1
      omega
    have beforeQ : x (gapRight w p) < x (gapLeft w q) := by
      have distinct := precise (Or.inr rfl) (pointRight p) (pointLeft q) stationsQ.1
      omega
    refine ⟨x (gapRight w p), true,
      ⟨decide_eq_true (pointBounds p).1.2, decide_eq_true (pointBounds p).2.2⟩,
      ⟨decide_eq_false (beforeQ.trans_le (span.1.trans (pointBounds v).1.1)).not_ge,
        decide_eq_false (beforeQ.trans_le (span.1.trans (pointBounds v).2.1)).not_ge⟩, beforeQ, ?_⟩
    intro r crosses
    have oldSide : DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) false r := by
      change 2 * x (gapLeft w r) < 2 * cut.left + 1
      have bound := crosses.1.trans before
      omega
    rcases columns r oldSide with rfl | rfl | out
    · exact (crosses.1.not_gt beforeG).elim
    · exact (crosses.1.not_gt beforeQ).elim
    · exact out
  · change 2 * cut.left + 1 < 2 * x (gapRight w p) at place
    have after : cut.left < x (gapLeft w p) := by omega
    have afterG : x (gapRight w g) < x (gapLeft w p) := by
      have distinct := precise (Or.inl rfl) (pointLeft p) (pointRight g) stationsG.2
      omega
    have afterQ : x (gapRight w q) < x (gapLeft w p) := by
      have distinct := precise (Or.inr rfl) (pointLeft p) (pointRight q) stationsQ.2
      omega
    let edge := max (x (gapRight w g)) (x (gapRight w q))
    have ends : edge < x (gapLeft w p) := max_lt_iff.mpr ⟨afterG, afterQ⟩
    refine ⟨edge, false,
      ⟨decide_eq_false (ends.trans_le (pointBounds p).1.1).not_ge,
        decide_eq_false (ends.trans_le (pointBounds p).2.1).not_ge⟩,
      ⟨decide_eq_true ((pointBounds v).1.2.trans (span.2.trans (le_max_right ..))),
        decide_eq_true ((pointBounds v).2.2.trans (span.2.trans (le_max_right ..)))⟩, le_max_right .., ?_⟩
    intro r crosses
    have oldSide : DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) true r := by
      change 2 * cut.left + 1 < 2 * x (gapRight w r)
      have bound := sharesQ.2.trans_le (le_max_right (x (gapRight w g)) (x (gapRight w q)))
      have := bound.trans crosses.2
      omega
    rcases columns r oldSide with rfl | rfl | out
    · exact (crosses.2.not_ge (le_max_left ..)).elim
    · exact (crosses.2.not_ge (le_max_right ..)).elim
    · exact out

private theorem far_terminal_gap_overlaps_a_ceiling (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h)
    (stations : ∀ {i j}, IsStation w i → x i = x j → i = j)
    (uniqueG : ∀ r : Gap w, r ≠ g → gapRun w r ≠ gapRun w g)
    (uniqueQ : ∀ r : Gap w, r ≠ q → gapRun w r ≠ gapRun w q)
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    {p u v : Gap w}
    (far : p.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < p.val)
    (pg : p ≠ g) (pq : p ≠ q)
    (uMiddle : 0 < u.val ∧ u.val < w.length)
    (others : ∀ r : Gap w, r.val < min g.val q.val ∨ max g.val q.val < r.val →
      r = p ∨ r = u ∨ r = v)
    (span : x (gapLeft w q) ≤ x (gapLeft w v) ∧ x (gapRight w v) ≤ x (gapRight w q))
    (shape : (p.succ = u.castSucc ∧ u.succ = v.castSucc) ∨
      (v.succ = u.castSucc ∧ u.succ = p.castSucc)) :
    GapOverlap x p g ∨ GapOverlap x p q := by
  by_contra neither
  have noG : ¬ GapOverlap x p g := fun ov => neither (Or.inl ov)
  have noQ : ¬ GapOverlap x p q := fun ov => neither (Or.inr ov)
  obtain ⟨edge, side, ⟨pl, pr⟩, ⟨vl, vr⟩, _, classify⟩ :=
    cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ far pg pq noG noQ span
  have diff : side ≠ !side := by cases side <;> decide
  have across : CrossesLine (x := x) edge u := by
    apply (crossesLine_iff order edge u).mpr
    rcases shape with ⟨pu, uv⟩ | ⟨vu, up⟩
    · simpa only [← pu, uv, pr, vl] using diff
    · simpa only [← vu, up, vr, pl] using diff.symm
  refine noCut u uMiddle.1 uMiddle.2 ⟨⟨edge, across, ?_⟩⟩
  intro r ru
  apply excludes_of_not_crossesLine
  intro cross
  have diff := (crossesLine_iff order edge r).mp cross
  rcases others r (classify r cross) with rfl | rfl | rfl
  · exact diff (pl.trans pr.symm)
  · exact ru rfl
  · exact diff (vl.trans vr.symm)

/-- The two exterior gaps next to the lower ceiling overlap it.
The adjacent gap lies within its horizontal span. -/
theorem nearest_two_exterior_gaps_overlap (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) {u v : Gap w} (vg : v ≠ g) (vq : v ≠ q)
    (levels : h (gapRun w v) ≠ h (gapRun w q))
    (adjacent : (u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨
      (q.val + 1 = v.val ∧ v.val + 1 = u.val)) :
    GapOverlap x u q ∧ GapOverlap x v q ∧
      (x (gapLeft w q) ≤ x (gapLeft w v) ∧ x (gapRight w v) ≤ x (gapRight w q)) := by
  rcases adjacent with ⟨uv, vqNext⟩ | ⟨qv, vu⟩
  · have vOverlap := overlap_of_adjacent_distinct_heights order vqNext levels
    have vAt : v.succ = q.castSucc := Fin.ext vqNext
    have uAt : u.succ = v.castSucc := Fin.ext uv
    obtain ⟨span, inside⟩ := cut.span_of_adjacent_at_cut vg vq vOverlap
      (Or.inr ⟨rfl, rfl⟩) (Or.inl vAt)
    exact ⟨(gap_overlap_at_end inside (order.gaps u) (Or.inr uAt.symm)).symm, vOverlap, span⟩
  · have vOverlap := (overlap_of_adjacent_distinct_heights order qv levels.symm).symm
    have vAt : v.castSucc = q.succ := Fin.ext qv.symm
    have uAt : u.castSucc = v.succ := Fin.ext vu.symm
    obtain ⟨span, inside⟩ := cut.span_of_adjacent_at_cut vg vq vOverlap
      (Or.inl ⟨rfl, rfl⟩) (Or.inr vAt)
    exact ⟨(gap_overlap_at_end inside (order.gaps u) (Or.inl uAt.symm)).symm, vOverlap, span⟩

private theorem no_two_gap_bridge (order : WordDrawingOrder x h)
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    {a b : Gap w} (edge : Nat) (join : a.succ = b.castSucc)
    (innerA : 0 < a.val ∧ a.val < w.length) (innerB : 0 < b.val ∧ b.val < w.length)
    (separates : decide (x a.castSucc ≤ edge) ≠ decide (x b.succ ≤ edge))
    (crosses : ∀ r, CrossesLine (x := x) edge r → r = a ∨ r = b) : False := by
  let left (p : WordPoint w) := decide (x p ≤ edge)
  have sameAtJoin : left a.succ = left b.castSucc := congrArg left join
  by_cases atA : CrossesLine (x := x) edge a
  · have aSide : left a.castSucc ≠ left a.succ := (crossesLine_iff order edge a).mp atA
    have notB : ¬ CrossesLine (x := x) edge b := by
      intro atB
      have bSide : left b.succ ≠ left b.castSucc := ((crossesLine_iff order edge b).mp atB).symm
      exact separates ((Bool.eq_not_iff.mpr aSide).trans
        ((congrArg Bool.not sameAtJoin).trans (Bool.eq_not_iff.mpr bSide).symm))
    refine noCut a innerA.1 innerA.2 ⟨⟨edge, atA, fun r ne => excludes_of_not_crossesLine ?_⟩⟩
    intro there
    exact (crosses r there).elim ne (fun eq => notB (eq ▸ there))
  · have aSide : left a.castSucc = left a.succ :=
      not_ne_iff.mp fun ne => atA ((crossesLine_iff order edge a).mpr ne)
    have atB : CrossesLine (x := x) edge b := (crossesLine_iff order edge b).mpr
      fun same => separates ((aSide.trans sameAtJoin).trans same)
    refine noCut b innerB.1 innerB.2 ⟨⟨edge, atB, fun r ne => excludes_of_not_crossesLine ?_⟩⟩
    intro there
    exact (crosses r there).elim (fun eq => atA (eq ▸ there)) ne

/-- Three exterior junctions at a terminal upper ceiling suffice for
rising paths to that ceiling. The far gap either overlaps a ceiling or
leaves a forbidden single-ceiling cut through its neighbor. -/
theorem exterior_paths_of_three_terminal_junctions (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h)
    (stations : ∀ {i j}, IsStation w i → x i = x j → i = j)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (size : w.length + min g.val q.val = max g.val q.val + 3)
    (r : Gap w) (exterior : r.val < min g.val q.val ∨ max g.val q.val < r.val) : Rising x h r g := by
  have awayG {p : Gap w} (out : p.val < min g.val q.val ∨ max g.val q.val < p.val) : p ≠ g :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
  have awayQ {p : Gap w} (out : p.val < min g.val q.val ∨ max g.val q.val < p.val) : p ≠ q :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
  obtain ⟨uniqueG, uniqueQ⟩ := ceiling_runs_unique low below
  have arrange {p u v : Gap w} (far : p.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < p.val)
      (uMiddle : 0 < u.val ∧ u.val < w.length)
      (uo : u.val < min g.val q.val ∨ max g.val q.val < u.val)
      (vo : v.val < min g.val q.val ∨ max g.val q.val < v.val)
      (classify : ∀ r : Gap w, r.val < min g.val q.val ∨ max g.val q.val < r.val →
        r = p ∨ r = u ∨ r = v)
      (shape : (p.val + 1 = u.val ∧ u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨
        (q.val + 1 = v.val ∧ v.val + 1 = u.val ∧ u.val + 1 = p.val)) :
      Rising x h r g := by
    have po : p.val < min g.val q.val ∨ max g.val q.val < p.val :=
      far.imp (fun dist => by omega) (fun dist => by omega)
    have pLow := below p (awayG po) (awayQ po)
    have uLow := below u (awayG uo) (awayQ uo)
    have vLow := below v (awayG vo) (awayQ vo)
    have climbs {i : Gap w} (lt : h (gapRun w i) < h (gapRun w q))
        (toQ : GapOverlap x i q) : Rising x h i g :=
      Relation.TransGen.tail (.single ⟨toQ, lt⟩) ⟨cut.overlap.symm, low⟩
    obtain ⟨uOverlap, vOverlap, span⟩ := cut.nearest_two_exterior_gaps_overlap order (awayG vo) (awayQ vo)
      vLow.ne (shape.imp And.right (fun h => ⟨h.1, h.2.1⟩))
    have joined : (p.succ = u.castSucc ∧ u.succ = v.castSucc) ∨
        (v.succ = u.castSucc ∧ u.succ = p.castSucc) :=
      shape.imp (fun h => ⟨Fin.ext h.1, Fin.ext h.2.1⟩) (fun h => ⟨Fin.ext h.2.1, Fin.ext h.2.2⟩)
    rcases classify r exterior with rfl | rfl | rfl
    · rcases cut.far_terminal_gap_overlaps_a_ceiling order (fun {_ _} => stations) uniqueG uniqueQ
        noCut far (awayG po) (awayQ po) uMiddle classify span joined with meetsG | meetsQ
      · exact .single ⟨meetsG, pLow.trans low⟩
      · exact climbs pLow meetsQ
    · exact climbs uLow uOverlap
    · exact climbs vLow vOverlap
  rcases terminal with atStart | atEnd
  · have gq : g.val ≤ q.val := by omega
    have minEq := min_eq_left gq
    have maxEq := max_eq_right gq
    rw [minEq, maxEq] at size
    have exactSize : w.length = q.val + 3 := by omega
    let p : Gap w := Fin.last w.length
    let u : Gap w := ⟨q.val + 2, by omega⟩
    let v : Gap w := ⟨q.val + 1, by omega⟩
    have pv : p.val = w.length := rfl
    have uv : u.val = q.val + 2 := rfl
    have vv : v.val = q.val + 1 := rfl
    apply arrange (p := p) (u := u) (v := v)
    · rw [minEq, maxEq]; omega
    · omega
    · rw [minEq, maxEq]; omega
    · rw [minEq, maxEq]; omega
    · intro t out
      rw [minEq, maxEq] at out
      have bounds := t.isLt
      simp only [Fin.ext_iff]
      omega
    · exact Or.inr ⟨rfl, rfl, by omega⟩
  · have qg : q.val ≤ g.val := by have := q.isLt; omega
    have minEq := min_eq_right qg
    have maxEq := max_eq_left qg
    rw [minEq, maxEq] at size
    have qAt : q.val = 3 := by omega
    have width := q.isLt
    let p : Gap w := 0
    let u : Gap w := ⟨1, by omega⟩
    let v : Gap w := ⟨2, by omega⟩
    have pv : p.val = 0 := rfl
    have uv : u.val = 1 := rfl
    have vv : v.val = 2 := rfl
    apply arrange (p := p) (u := u) (v := v)
    · rw [minEq, maxEq]; omega
    · omega
    · rw [minEq, maxEq]; omega
    · rw [minEq, maxEq]; omega
    · intro t out
      rw [minEq, maxEq] at out
      have bounds := t.isLt
      simp only [Fin.ext_iff]
      omega
    · exact Or.inl ⟨rfl, rfl, qAt.symm⟩

/-- Four exterior junctions at a terminal upper ceiling still give
rising paths. An isolated far gap would leave just one crossing.
An isolated next gap instead gives a two-crossing excursion with one
intermediate gap, which itself rises to a port. -/
theorem exterior_paths_of_four_terminal_junctions (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (stations : ∀ {i j}, IsStation w i → x i = x j → i = j)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    (terminal : g.val = 0 ∨ g.val = w.length)
    (size : w.length + min g.val q.val = max g.val q.val + 4)
    (r : Gap w) (exterior : r.val < min g.val q.val ∨ max g.val q.val < r.val) : Rising x h r g := by
  let outside (p : Gap w) := p.val < min g.val q.val ∨ max g.val q.val < p.val
  let far (p : Gap w) := p.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < p.val
  have awayG {p : Gap w} (out : outside p) : p ≠ g :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
  have awayQ {p : Gap w} (out : outside p) : p ≠ q :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
  obtain ⟨uniqueG, uniqueQ⟩ := ceiling_runs_unique low below
  have viaCeiling {p : Gap w} (out : outside p) (covers : GapOverlap x p g ∨ GapOverlap x p q) :
      Rising x h p g := by
    have pLow := below p (awayG out) (awayQ out)
    exact covers.elim (fun meets => .single ⟨meets, pLow.trans low⟩)
      (fun meets => .tail (.single ⟨meets, pLow⟩) ⟨cut.overlap.symm, low⟩)
  have arrange {s t u v : Gap w} (sf : far s) (tf : far t)
      (tm : 0 < t.val ∧ t.val < w.length) (um : 0 < u.val ∧ u.val < w.length)
      (uo : outside u) (vo : outside v)
      (shape : (s.val + 1 = t.val ∧ t.val + 1 = u.val ∧ u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨
        (q.val + 1 = v.val ∧ v.val + 1 = u.val ∧ u.val + 1 = t.val ∧ t.val + 1 = s.val))
      (classify : ∀ r, outside r → r = s ∨ r = t ∨ r = u ∨ r = v) : Rising x h r g := by
    have so : outside s := sf.imp (fun d => by omega) (fun d => by omega)
    have toOutside : outside t := tf.imp (fun d => by omega) (fun d => by omega)
    obtain ⟨uOverlap, vOverlap, span⟩ := cut.nearest_two_exterior_gaps_overlap order (awayG vo) (awayQ vo)
      (below v (awayG vo) (awayQ vo)).ne
      (shape.imp (fun next => next.2.2) (fun next => ⟨next.1, next.2.1⟩))
    have uRises := viaCeiling uo (Or.inr uOverlap)
    have vRises := viaCeiling vo (Or.inr vOverlap)
    have sRises : Rising x h s g := by
      apply viaCeiling so
      by_contra neither
      obtain ⟨edge, side, ⟨sl, sr⟩, ⟨vl, vr⟩, _, outer⟩ :=
        cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ
          sf (awayG so) (awayQ so) (fun ov => neither (Or.inl ov)) (fun ov => neither (Or.inr ov)) span
      have only (p : Gap w) (cross : CrossesLine (x := x) edge p) : p = t ∨ p = u := by
        have diff := (crossesLine_iff order edge p).mp cross
        rcases classify p (outer p cross) with rfl | rfl | rfl | rfl
        · exact (diff (sl.trans sr.symm)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (diff (vl.trans vr.symm)).elim
      have diff : side ≠ !side := by cases side <;> decide
      rcases shape with ⟨st, tu, uv, _⟩ | ⟨_, vu, ut, ts⟩
      · have stPoint : s.succ = t.castSucc := Fin.ext st
        have uvPoint : u.succ = v.castSucc := Fin.ext uv
        exact no_two_gap_bridge order noCut edge (Fin.ext tu) tm um
          (by simpa only [← stPoint, uvPoint, sr, vl] using diff) only
      · have vuPoint : v.succ = u.castSucc := Fin.ext vu
        have tsPoint : t.succ = s.castSucc := Fin.ext ts
        exact no_two_gap_bridge order noCut edge (Fin.ext ut) um tm
          (by simpa only [← vuPoint, tsPoint, vr, sl] using diff.symm)
          (fun p cross => (only p cross).symm)
    have tRises : Rising x h t g := by
      by_cases covers : GapOverlap x t g ∨ GapOverlap x t q
      · exact viaCeiling toOutside covers
      obtain ⟨edge, side, ⟨tl, tr⟩, ⟨vl, vr⟩, _, outer⟩ :=
        cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ
          tf (awayG toOutside) (awayQ toOutside) (fun ov => covers (Or.inl ov)) (fun ov => covers (Or.inr ov)) span
      have only (p : Gap w) (cross : CrossesLine (x := x) edge p) : p = s ∨ p = u := by
        have diff := (crossesLine_iff order edge p).mp cross
        rcases classify p (outer p cross) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (diff (tl.trans tr.symm)).elim
        · exact Or.inr rfl
        · exact (diff (vl.trans vr.symm)).elim
      have uCross : CrossesLine (x := x) edge u := by
        apply (crossesLine_iff order edge u).mpr
        have diff : side ≠ !side := by cases side <;> decide
        rcases shape with ⟨_, tu, uv, _⟩ | ⟨_, vu, ut, _⟩
        · have tuPoint : t.succ = u.castSucc := Fin.ext tu
          have uvPoint : u.succ = v.castSucc := Fin.ext uv
          simpa only [← tuPoint, uvPoint, tr, vl] using diff
        · have vuPoint : v.succ = u.castSucc := Fin.ext vu
          have utPoint : u.succ = t.castSucc := Fin.ext ut
          simpa only [← vuPoint, utPoint, vr, tl] using diff.symm
      have sCross : CrossesLine (x := x) edge s := by
        by_contra absent
        refine noCut u um.1 um.2 ⟨⟨edge, uCross, fun p pu => excludes_of_not_crossesLine ?_⟩⟩
        intro cross
        exact (only p cross).elim (fun eq => absent (eq ▸ cross)) pu
      have distinct : s ≠ u := by
        intro same
        have value := congrArg Fin.val same
        rcases shape with ⟨st, tu, _, _⟩ | ⟨_, _, ut, ts⟩ <;> omega
      let other : TwoCeilingCut x s u := ⟨distinct, edge, sCross, uCross, fun p ps pu =>
        excludes_of_not_crossesLine (fun cross => (only p cross).elim ps pu)⟩
      have rises : Rising x h t s ∨ Rising x h t u := by
        rcases shape with ⟨st, tu, _, _⟩ | ⟨_, _, ut, ts⟩
        · exact other.middle_gap_rises_at_two_crossings order injective checked st tu
        · exact (other.swap.middle_gap_rises_at_two_crossings order injective checked ut ts).symm
      exact rises.elim (fun path => path.trans sRises) (fun path => path.trans uRises)
    rcases classify r exterior with rfl | rfl | rfl | rfl
    · exact sRises
    · exact tRises
    · exact uRises
    · exact vRises
  rcases terminal with atStart | atEnd
  · have gq : g.val ≤ q.val := by omega
    have minEq := min_eq_left gq
    have maxEq := max_eq_right gq
    rw [minEq, maxEq] at size
    have exactSize : w.length = q.val + 4 := by omega
    let s : Gap w := Fin.last w.length
    let t : Gap w := ⟨q.val + 3, by omega⟩
    let u : Gap w := ⟨q.val + 2, by omega⟩
    let v : Gap w := ⟨q.val + 1, by omega⟩
    have sv : s.val = w.length := rfl
    have tv : t.val = q.val + 3 := rfl
    have uv : u.val = q.val + 2 := rfl
    have vv : v.val = q.val + 1 := rfl
    apply arrange (s := s) (t := t) (u := u) (v := v)
    · change s.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < s.val
      rw [minEq, maxEq]; omega
    · change t.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < t.val
      rw [minEq, maxEq]; omega
    · omega
    · omega
    · dsimp [outside]; rw [minEq, maxEq]; omega
    · dsimp [outside]; rw [minEq, maxEq]; omega
    · exact Or.inr ⟨rfl, rfl, rfl, by omega⟩
    · intro p out
      dsimp [outside] at out
      rw [minEq, maxEq] at out
      have bounds := p.isLt
      simp only [Fin.ext_iff]
      omega
  · have qg : q.val ≤ g.val := by have := q.isLt; omega
    have minEq := min_eq_right qg
    have maxEq := max_eq_left qg
    rw [minEq, maxEq] at size
    have qAt : q.val = 4 := by omega
    have width := q.isLt
    let s : Gap w := 0
    let t : Gap w := ⟨1, by omega⟩
    let u : Gap w := ⟨2, by omega⟩
    let v : Gap w := ⟨3, by omega⟩
    have sv : s.val = 0 := rfl
    have tv : t.val = 1 := rfl
    have uv : u.val = 2 := rfl
    have vv : v.val = 3 := rfl
    apply arrange (s := s) (t := t) (u := u) (v := v)
    · dsimp [far]; rw [minEq, maxEq]; omega
    · dsimp [far]; rw [minEq, maxEq]; omega
    · omega
    · omega
    · dsimp [outside]; rw [minEq, maxEq]; omega
    · dsimp [outside]; rw [minEq, maxEq]; omega
    · exact Or.inl ⟨rfl, rfl, rfl, qAt.symm⟩
    · intro p out
      dsimp [outside] at out
      rw [minEq, maxEq] at out
      have bounds := p.isLt
      simp only [Fin.ext_iff]
      omega

end MapFolding.ComponentAssembly.TwoCeilingCut
