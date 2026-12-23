import MapFolding.TerminalShortExterior
import MapFolding.OneTurnExteriorExcursion

/-! A terminal cut with five exterior junctions has rising exterior
paths or an exterior consisting only of turns. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting RayParity TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

private theorem direction_step (j : Fin w.length) :
    goingRight w j.succ.val = (goingRight w j.val ^^ !(w.get j).switchWalls) := by
  have step := runNumber_step (word := w) j.isLt
  change (runNumber w (j.val + 1) % 2 == 0) =
    ((runNumber w j.val % 2 == 0) ^^ !(w.get j).switchWalls)
  have read : (toRay w[j.val]).isSome = (w.get j).switchWalls := (switchWalls_eq_isRay j).symm
  rw [step, read]
  cases mark : (w.get j).switchWalls
  · let i := runNumber w j.val
    by_cases even : i % 2 = 0
    · have odd : (i + 1) % 2 ≠ 0 := by omega
      simpa [mark, i] using (show ((i + 1) % 2 == 0) = !(i % 2 == 0) by simp [even, odd])
    · have odd : (i + 1) % 2 = 0 := by omega
      simpa [mark, i] using (show ((i + 1) % 2 == 0) = !(i % 2 == 0) by simp [even, odd])
  · simp

private theorem heading_at_crossing {edge : Nat} {p : Gap w}
    (cross : CrossesLine (x := x) edge p) :
    goingRight w p.val = decide (x p.castSucc ≤ edge) := by
  cases dir : goingRight w p.val <;>
    simp only [CrossesLine, gapLeft, gapRight, dir, Bool.false_eq_true, ite_true, ite_false] at cross
  · exact (decide_eq_false cross.2.not_ge).symm
  · exact (decide_eq_true cross.1).symm

private theorem directions_opposite_across_one_gap (order : WordDrawingOrder x h)
    {a m b : Gap w} {edge : Nat} (am : a.succ = m.castSucc) (mb : m.succ = b.castSucc)
    (aCross : CrossesLine (x := x) edge a) (bCross : CrossesLine (x := x) edge b)
    (middle : ¬ CrossesLine (x := x) edge m) :
    goingRight w a.val ≠ goingRight w b.val := by
  rw [heading_at_crossing aCross, heading_at_crossing bCross, ← mb]
  have same := not_ne_iff.mp (fun ne => middle ((crossesLine_iff order edge m).mpr ne))
  rw [← same, ← am]
  exact (crossesLine_iff order edge a).mp aCross

private theorem opposite_directions_of_near_bridge (cut : TwoCeilingCut x g q) (order : WordDrawingOrder x h)
    (terminal : g.val = 0 ∨ g.val = w.length)
    {u v : Gap w} {edge : Nat} {side : Bool} (cross : CrossesLine (x := x) edge u)
    (edgePosition : if side then edge < x (gapLeft w q) else x (gapRight w q) ≤ edge)
    (outside : u.val < min g.val q.val ∨ max g.val q.val < u.val)
    (vLeft : decide (x v.castSucc ≤ edge) = !side) (vRight : decide (x v.succ ≤ edge) = !side)
    (vLower : h (gapRun w v) < h (gapRun w q))
    (gapOrder : (u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨ (q.val + 1 = v.val ∧ v.val + 1 = u.val)) :
    goingRight w u.val ≠ goingRight w v.val := by
  let left (p : WordPoint w) := decide (x p ≤ edge)
  have oldSide (p : WordPoint w) (atFar : left p = side) : decide (x p ≤ cut.left) = side := by
    have inside := cut.insideSecond
    cases side
    · have past : edge < x p := by simpa [left] using atFar
      have bound : x (gapRight w q) ≤ edge := by simpa using edgePosition
      exact decide_eq_false ((inside.2.trans_le bound).trans past).not_ge
    · have before : x p ≤ edge := by simpa [left] using atFar
      have bound : edge < x (gapLeft w q) := by simpa using edgePosition
      exact decide_eq_true (before.trans (bound.le.trans inside.1))
  rcases gapOrder with ⟨uv, vq⟩ | ⟨qv, vu⟩
  · have gq : q < g := by
      rcases terminal with zero | last
      · exfalso
        have different := cut.different
        have qPositive : q.val ≠ g.val := Fin.val_injective.ne different.symm
        omega
      · have := q.isLt
        have qPositive : q.val ≠ g.val := Fin.val_injective.ne cut.different.symm
        exact show q.val < g.val by omega
    let k : Fin w.length := ⟨v.val, by have := q.isLt; omega⟩
    have kq : k.succ = q := Fin.ext vq
    have edgeFar : left u.castSucc = side := by
      have different := (crossesLine_iff order edge u).mp cross
      have next : u.succ = v.castSucc := Fin.ext uv
      rw [next, vLeft] at different
      simpa only [Bool.not_not] using Bool.eq_not_iff.mpr different
    have old := oldSide u.castSucc edgeFar
    have qRead := cut.swap.word_point_le_iff order gq u.castSucc
    change x u.castSucc ≤ cut.left ↔ _ at qRead
    have qDir : goingRight w q.val = side := by
      cases dir : goingRight w q.val
      · have no : ¬ x u.castSucc ≤ cut.left := by
          rw [qRead]
          simp only [dir, Bool.false_eq_true, ite_false, Fin.val_castSucc]
          omega
        rw [decide_eq_false no] at old
        exact old
      · have yes : x u.castSucc ≤ cut.left := by
          rw [qRead]
          simp only [dir, ite_true, Fin.val_castSucc]
          omega
        rw [decide_eq_true yes] at old
        exact old
    have uDir : goingRight w u.val = side := (heading_at_crossing cross).trans edgeFar
    have kTurn : (w.get k).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
      vLower.ne (congrArg h (kq ▸ ray_same_run k ray))
    have vDir := direction_step k
    rw [kq, kTurn, Bool.not_false, Bool.xor_true, qDir] at vDir
    change side = !goingRight w v.val at vDir
    intro equal
    rw [← equal, uDir] at vDir
    cases side <;> contradiction
  · have gq : g < q := by
      rcases terminal with zero | last
      · have qPositive : q.val ≠ g.val := Fin.val_injective.ne cut.different.symm
        exact show g.val < q.val by omega
      · have := q.isLt
        omega
    let k : Fin w.length := ⟨q.val, by have := v.isLt; omega⟩
    have kv : k.succ = v := Fin.ext qv
    have edgeFar : left u.succ = side := by
      have different := ((crossesLine_iff order edge u).mp cross).symm
      have next : u.castSucc = v.succ := Fin.ext vu.symm
      rw [next, vRight] at different
      simpa only [Bool.not_not] using Bool.eq_not_iff.mpr different
    have old := oldSide u.succ edgeFar
    have gRead := cut.word_point_le_iff order gq u.succ
    have gDir : goingRight w g.val = side := by
      cases dir : goingRight w g.val
      · have no : ¬ x u.succ ≤ cut.left := by rw [gRead]; simp [dir]; omega
        rw [decide_eq_false no] at old
        exact old
      · have yes : x u.succ ≤ cut.left := by rw [gRead]; simp [dir]; omega
        rw [decide_eq_true yes] at old
        exact old
    have qDir := Bool.eq_not_iff.mpr (cut.opposite_directions order).symm
    rw [gDir] at qDir
    have uStart := Bool.eq_not_iff.mpr ((crossesLine_iff order edge u).mp cross)
    rw [show decide (x u.succ ≤ edge) = side from edgeFar] at uStart
    have uDir : goingRight w u.val = !side := (heading_at_crossing cross).trans uStart
    have kTurn : (w.get k).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
      vLower.ne.symm (congrArg h (kv ▸ ray_same_run k ray))
    have vDir := direction_step k
    rw [kv, kTurn, Bool.not_false, Bool.xor_true] at vDir
    change goingRight w v.val = !goingRight w q.val at vDir
    rw [qDir, Bool.not_not] at vDir
    intro equal
    have impossible := uDir.symm.trans (equal.trans vDir)
    cases side <;> contradiction

private theorem no_sole_exterior_crossing {edge : Nat} {p : Gap w}
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    (mid : 0 < p.val ∧ p.val < w.length) (cross : CrossesLine (x := x) edge p)
    (alone : ∀ r, CrossesLine (x := x) edge r → r = p) : False :=
  noCut p mid.1 mid.2 ⟨⟨edge, cross, fun r ne => excludes_of_not_crossesLine (fun h => ne (alone r h))⟩⟩

private theorem three_bridge_crossings (order : WordDrawingOrder x h)
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    {a b c : Gap w} {edge : Nat} (ab : a.succ = b.castSucc) (bc : b.succ = c.castSucc)
    (split : decide (x a.castSucc ≤ edge) ≠ decide (x c.succ ≤ edge))
    (am : 0 < a.val ∧ a.val < w.length) (bm : 0 < b.val ∧ b.val < w.length)
    (cm : 0 < c.val ∧ c.val < w.length)
    (only : ∀ p, CrossesLine (x := x) edge p → p = a ∨ p = b ∨ p = c) :
    CrossesLine (x := x) edge a ∧ CrossesLine (x := x) edge b ∧ CrossesLine (x := x) edge c := by
  have counts (i j k l : Bool) : i ≠ l →
    (i ≠ j ∧ j ≠ k ∧ k ≠ l) ∨ (i ≠ j ∧ j = k ∧ k = l) ∨
      (i = j ∧ j ≠ k ∧ k = l) ∨ (i = j ∧ j = k ∧ k ≠ l) := by
    cases i <;> cases j <;> cases k <;> cases l <;> decide
  have possibilities :
      (CrossesLine (x := x) edge a ∧ CrossesLine (x := x) edge b ∧ CrossesLine (x := x) edge c) ∨
        (CrossesLine (x := x) edge a ∧ ¬ CrossesLine (x := x) edge b ∧ ¬ CrossesLine (x := x) edge c) ∨
        (¬ CrossesLine (x := x) edge a ∧ CrossesLine (x := x) edge b ∧ ¬ CrossesLine (x := x) edge c) ∨
        (¬ CrossesLine (x := x) edge a ∧ ¬ CrossesLine (x := x) edge b ∧ CrossesLine (x := x) edge c) := by
    simpa only [crossesLine_iff order, ab, bc, not_ne_iff] using
      counts (decide (x a.castSucc ≤ edge)) (decide (x b.castSucc ≤ edge))
        (decide (x c.castSucc ≤ edge)) (decide (x c.succ ≤ edge)) split
  rcases possibilities with all | ⟨ac, bn, cn⟩ | ⟨an, bc, cn⟩ | ⟨an, bn, cc⟩
  · exact all
  · exact (no_sole_exterior_crossing noCut am ac (fun p cross => by
      rcases only p cross with rfl | rfl | rfl
      · rfl
      · exact (bn cross).elim
      · exact (cn cross).elim)).elim
  · exact (no_sole_exterior_crossing noCut bm bc (fun p cross => by
      rcases only p cross with rfl | rfl | rfl
      · exact (an cross).elim
      · rfl
      · exact (cn cross).elim)).elim
  · exact (no_sole_exterior_crossing noCut cm cc (fun p cross => by
      rcases only p cross with rfl | rfl | rfl
      · exact (an cross).elim
      · exact (bn cross).elim
      · rfl)).elim

private theorem directions_of_incident_turn {j : Fin w.length} (turn : (w.get j).switchWalls = false) :
    goingRight w j.castSucc.val ≠ goingRight w j.succ.val := by
  rw [direction_step j, turn, Bool.not_false, Bool.xor_true]
  change goingRight w j.val ≠ !goingRight w j.val
  cases goingRight w j.val <;> decide

private theorem turn_of_incident_directions {j : Fin w.length}
    (different : goingRight w j.castSucc.val ≠ goingRight w j.succ.val) :
    (w.get j).switchWalls = false := by
  apply Bool.eq_false_iff.mpr
  intro ray
  apply different
  rw [direction_step j, ray, Bool.not_true, Bool.xor_false]
  rfl

private theorem same_direction_after_two_turns {a b c : Gap w}
    (ab : goingRight w a.val ≠ goingRight w b.val)
    (bc : goingRight w b.val ≠ goingRight w c.val) :
    goingRight w a.val = goingRight w c.val :=
  (Bool.eq_not_iff.mpr ab).trans (Bool.eq_not_iff.mpr bc.symm).symm

private theorem directions_at_adjacent_crossings (order : WordDrawingOrder x h)
    {edge : Nat} {a b : Gap w} (join : a.succ = b.castSucc)
    (ac : CrossesLine (x := x) edge a) (bc : CrossesLine (x := x) edge b) :
    goingRight w a.val ≠ goingRight w b.val := by
  rw [heading_at_crossing ac, heading_at_crossing bc, ← join]
  exact (crossesLine_iff order edge a).mp ac

private theorem missing_direction_of_three_steps (a b c d : Bool) (ad : a ≠ d) :
    (a ≠ b → b ≠ c → c ≠ d) ∧ (b ≠ c → c ≠ d → a ≠ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem two_crossings_alternate (order : WordDrawingOrder x h) {a b : Gap w} {edge : Nat}
    (ab : a.succ = b.castSucc) (split : decide (x a.castSucc ≤ edge) ≠ decide (x b.succ ≤ edge)) :
    (CrossesLine (x := x) edge a ∧ ¬ CrossesLine (x := x) edge b) ∨
      (¬ CrossesLine (x := x) edge a ∧ CrossesLine (x := x) edge b) := by
  have two (i j k : Bool) : i ≠ k → (i ≠ j ∧ j = k) ∨ (i = j ∧ j ≠ k) := by
    cases i <;> cases j <;> cases k <;> decide
  simpa only [crossesLine_iff order, ab, not_ne_iff] using
    two (decide (x a.castSucc ≤ edge)) (decide (x b.castSucc ≤ edge)) (decide (x b.succ ≤ edge)) split

/-- With five exterior junctions, any isolated exterior maximum forces
all exterior junctions to be turns. Otherwise every private exterior
gap rises to the upper ceiling. -/
theorem exterior_turns_or_paths_of_five_terminal_junctions (cut : TwoCeilingCut x g q)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (stations : ∀ {i j}, IsStation w i → x i = x j → i = j)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (noCut : ∀ r : Gap w, 0 < r.val → r.val < w.length → ¬ Nonempty (CeilingCut x r))
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    (terminal : g.val = 0 ∨ g.val = w.length)
    (size : w.length + min g.val q.val = max g.val q.val + 5) :
    ExteriorTurnsOnly g q ∨
      ∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p g := by
  let outside (p : Gap w) := p.val < min g.val q.val ∨ max g.val q.val < p.val
  let far (p : Gap w) := p.val + 1 < min g.val q.val ∨ max g.val q.val + 1 < p.val
  let D (p : Gap w) := goingRight w p.val
  let Adj (p r : Gap w) := p.val + 1 = r.val ∨ r.val + 1 = p.val
  let At (j : Fin w.length) (p r : Gap w) :=
    (j.castSucc = p ∧ j.succ = r) ∨ (j.castSucc = r ∧ j.succ = p)
  obtain ⟨uniqueG, uniqueQ⟩ := ceiling_runs_unique low below
  have awayG {p : Gap w} (out : outside p) : p ≠ g :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
  have awayQ {p : Gap w} (out : outside p) : p ≠ q :=
    fun eq => (eq ▸ out).elim (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
  have dirAt {j : Fin w.length} {p r : Gap w} (atJ : At j p r) (different : D p ≠ D r) :
      (w.get j).switchWalls = false := by
    apply turn_of_incident_directions
    rcases atJ with ⟨l, r⟩ | ⟨l, r⟩
    · simpa only [l, r] using different
    · simpa only [l, r] using different.symm
  have dirPeak {p r : Gap w} (peak : RetainedGapLocalMaximum x h g q p)
      (noG : ¬ GapOverlap x p g) (noQ : ¬ GapOverlap x p q) (adj : Adj p r) : D p ≠ D r := by
    rcases adj with pr | rp
    · let j : Fin w.length := ⟨p.val, by have := r.isLt; omega⟩
      have first : j.castSucc = p := rfl
      have last : j.succ = r := Fin.ext pr
      have turn := peak.incident_turn_of_disjoint_ceilings order injective checked noRays noG noQ (Or.inl first.symm)
      exact first ▸ last ▸ directions_of_incident_turn turn
    · let j : Fin w.length := ⟨r.val, by have := p.isLt; omega⟩
      have first : j.castSucc = r := rfl
      have last : j.succ = p := Fin.ext rp
      have turn := peak.incident_turn_of_disjoint_ceilings order injective checked noRays noG noQ (Or.inr last.symm)
      exact (first ▸ last ▸ directions_of_incident_turn turn).symm
  by_cases yes : ExteriorTurnsOnly g q
  · exact Or.inl yes
  apply Or.inr
  intro r ro
  obtain ⟨p, peak, reaches⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) (awayG ro) (awayQ ro)
  have pLow := below p peak.1 peak.2.1
  have po : outside p := reaches.elim (fun eq => eq ▸ ro)
    (fun path => cut.exterior_of_rising_below order path ro (pLow.trans low) pLow)
  suffices Rising x h p g from reaches.elim (fun eq => eq.symm ▸ this) (fun path => path.trans this)
  by_cases yesG : GapOverlap x p g
  · exact .single ⟨yesG, pLow.trans low⟩
  by_cases yesQ : GapOverlap x p q
  · exact .tail (.single ⟨yesQ, pLow⟩) ⟨cut.overlap.symm, low⟩
  exfalso
  apply yes
  have arrange {s t z u v : Gap w} (sf : far s) (tf : far t) (zf : far z)
      (tm : 0 < t.val ∧ t.val < w.length) (zm : 0 < z.val ∧ z.val < w.length)
      (um : 0 < u.val ∧ u.val < w.length) (uo : outside u) (vo : outside v)
      (shape : (s.val + 1 = t.val ∧ t.val + 1 = z.val ∧ z.val + 1 = u.val ∧
          u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨
        (q.val + 1 = v.val ∧ v.val + 1 = u.val ∧ u.val + 1 = z.val ∧
          z.val + 1 = t.val ∧ t.val + 1 = s.val))
      (classify : ∀ r, outside r → r = s ∨ r = t ∨ r = z ∨ r = u ∨ r = v)
      (classifyJ : ∀ j : Fin w.length, j.val < min g.val q.val ∨ max g.val q.val ≤ j.val →
        At j s t ∨ At j t z ∨ At j z u ∨ At j u v ∨ At j v q) : ExteriorTurnsOnly g q := by
    have vLow := below v (awayG vo) (awayQ vo)
    have adjUVQ : (u.val + 1 = v.val ∧ v.val + 1 = q.val) ∨
        (q.val + 1 = v.val ∧ v.val + 1 = u.val) :=
      shape.imp (fun h => h.2.2.2) (fun h => ⟨h.1, h.2.1⟩)
    obtain ⟨uOverlap, vOverlap, span⟩ := cut.nearest_two_exterior_gaps_overlap order (awayG vo) (awayQ vo)
      vLow.ne adjUVQ
    have dvq : D v ≠ D q := by
      rcases adjUVQ with ⟨_, vq⟩ | ⟨qv, _⟩
      · let j : Fin w.length := ⟨v.val, by have := q.isLt; omega⟩
        have toQ : j.succ = q := Fin.ext vq
        have turn : (w.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
          vLow.ne (congrArg h (toQ ▸ ray_same_run j ray))
        exact toQ ▸ directions_of_incident_turn turn
      · let j : Fin w.length := ⟨q.val, by have := v.isLt; omega⟩
        have toV : j.succ = v := Fin.ext qv
        have turn : (w.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
          vLow.ne.symm (congrArg h (toV ▸ ray_same_run j ray))
        exact (toV ▸ directions_of_incident_turn turn).symm
    have build (dst : D s ≠ D t) (dtz : D t ≠ D z) (dzu : D z ≠ D u) (duv : D u ≠ D v) :
        ExteriorTurnsOnly g q := by
      intro j out
      rcases classifyJ j out with atJ | atJ | atJ | atJ | atJ
      · exact dirAt atJ dst
      · exact dirAt atJ dtz
      · exact dirAt atJ dzu
      · exact dirAt atJ duv
      · exact dirAt atJ dvq
    have fullFromPorts {edge : Nat} {side : Bool}
        (atEdge : if side then edge < x (gapLeft w q) else x (gapRight w q) ≤ edge)
        (vl : decide (x v.castSucc ≤ edge) = !side) (vr : decide (x v.succ ≤ edge) = !side)
        (sc : CrossesLine (x := x) edge s) (uc : CrossesLine (x := x) edge u)
        (only : ∀ r, CrossesLine (x := x) edge r → r = s ∨ r = u)
        (two : (D s ≠ D t ∧ D t ≠ D z) ∨ (D t ≠ D z ∧ D z ≠ D u)) : ExteriorTurnsOnly g q := by
      have ne : s ≠ u := by
        intro eq
        have val := congrArg Fin.val eq
        rcases shape with ⟨st, tz, zu, _⟩ | ⟨_, _, uz, zt, ts⟩ <;> omega
      let outerCut : TwoCeilingCut x s u := ⟨ne, edge, sc, uc, fun r rs ru =>
        excludes_of_not_crossesLine (fun atR => (only r atR).elim rs ru)⟩
      have heads := missing_direction_of_three_steps (D s) (D t) (D z) (D u) (outerCut.opposite_directions order)
      have duv := cut.opposite_directions_of_near_bridge order terminal uc atEdge uo vl vr vLow adjUVQ
      rcases two with ⟨dst, dtz⟩ | ⟨dtz, dzu⟩
      · exact build dst dtz (heads.1 dst dtz) duv
      · exact build (heads.2 dtz dzu) dtz dzu duv
    rcases classify p po with atS | atT | atZ | atU | atV
    · have sOutside : outside s := atS ▸ po
      obtain ⟨edge, side, ⟨sl, sr⟩, ⟨vl, vr⟩, zone, others⟩ :=
        cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ sf
          (awayG sOutside) (awayQ sOutside) (atS ▸ yesG) (atS ▸ yesQ) span
      have only (r : Gap w) (cross : CrossesLine (x := x) edge r) : r = t ∨ r = z ∨ r = u := by
        have ne := (crossesLine_iff order edge r).mp cross
        rcases classify r (others r cross) with rfl | rfl | rfl | rfl | rfl
        · exact (ne (sl.trans sr.symm)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (ne (vl.trans vr.symm)).elim
      have relative : side ≠ !side := by cases side <;> decide
      have nxt : Adj s t := shape.imp And.left (fun h => h.2.2.2.2)
      have dst := dirPeak (atS ▸ peak) (atS ▸ yesG) (atS ▸ yesQ) nxt
      rcases shape with ⟨st, tz, zu, uv, vq⟩ | ⟨qv, vu, uz, zt, ts⟩
      · have stPoint : s.succ = t.castSucc := Fin.ext st
        have uvPoint : u.succ = v.castSucc := Fin.ext uv
        obtain ⟨tc, zc, uc⟩ := three_bridge_crossings order noCut (Fin.ext tz) (Fin.ext zu)
          (by simpa only [← stPoint, uvPoint, sr, vl] using relative) tm zm um only
        exact build dst (directions_at_adjacent_crossings order (Fin.ext tz) tc zc)
          (directions_at_adjacent_crossings order (Fin.ext zu) zc uc)
          (cut.opposite_directions_of_near_bridge order terminal uc zone uo vl vr vLow (Or.inl ⟨uv, vq⟩))
      · have vuPoint : v.succ = u.castSucc := Fin.ext vu
        have tsPoint : t.succ = s.castSucc := Fin.ext ts
        have onlyBack r (cross : CrossesLine (x := x) edge r) : r = u ∨ r = z ∨ r = t := by
          rcases only r cross with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        obtain ⟨uc, zc, tc⟩ := three_bridge_crossings order noCut (Fin.ext uz) (Fin.ext zt)
          (by simpa only [← vuPoint, tsPoint, vr, sl] using relative.symm) um zm tm onlyBack
        exact build dst (directions_at_adjacent_crossings order (Fin.ext zt) zc tc).symm
          (directions_at_adjacent_crossings order (Fin.ext uz) uc zc).symm
          (cut.opposite_directions_of_near_bridge order terminal uc zone uo vl vr vLow (Or.inr ⟨qv, vu⟩))
    · have tOutside : outside t := atT ▸ po
      obtain ⟨edge, side, ⟨tl, tr⟩, ⟨vl, vr⟩, zone, others⟩ :=
        cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ tf
          (awayG tOutside) (awayQ tOutside) (atT ▸ yesG) (atT ▸ yesQ) span
      have only (r : Gap w) (cross : CrossesLine (x := x) edge r) : r = s ∨ r = z ∨ r = u := by
        have ne := (crossesLine_iff order edge r).mp cross
        rcases classify r (others r cross) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (ne (tl.trans tr.symm)).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (ne (vl.trans vr.symm)).elim
      have tn : ¬ CrossesLine (x := x) edge t := fun cross =>
        (crossesLine_iff order edge t).mp cross (tl.trans tr.symm)
      have relative : side ≠ !side := by cases side <;> decide
      have alternatives : (CrossesLine (x := x) edge z ∧ ¬ CrossesLine (x := x) edge u) ∨
          (¬ CrossesLine (x := x) edge z ∧ CrossesLine (x := x) edge u) := by
        rcases shape with ⟨_, tz, zu, uv, _⟩ | ⟨_, vu, uz, zt, _⟩
        · have tzPoint : t.succ = z.castSucc := Fin.ext tz
          have uvPoint : u.succ = v.castSucc := Fin.ext uv
          exact two_crossings_alternate order (Fin.ext zu)
            (by simpa only [← tzPoint, uvPoint, tr, vl] using relative)
        · have vuPoint : v.succ = u.castSucc := Fin.ext vu
          have ztPoint : z.succ = t.castSucc := Fin.ext zt
          exact (two_crossings_alternate order (Fin.ext uz)
            (by simpa only [← vuPoint, ztPoint, vr, tl] using relative.symm)).elim
            (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
      have st : Adj t s := shape.elim (fun h => Or.inr h.1) (fun h => Or.inl h.2.2.2.2)
      have tz : Adj t z := shape.elim (fun h => Or.inl h.2.1) (fun h => Or.inr h.2.2.2.1)
      have dst := (dirPeak (atT ▸ peak) (atT ▸ yesG) (atT ▸ yesQ) st).symm
      have dtz := dirPeak (atT ▸ peak) (atT ▸ yesG) (atT ▸ yesQ) tz
      rcases alternatives with ⟨zc, un⟩ | ⟨zn, uc⟩
      · have sc : CrossesLine (x := x) edge s := by
          by_contra sn
          refine no_sole_exterior_crossing noCut zm zc (fun r cross => ?_)
          rcases only r cross with rfl | rfl | rfl
          · exact (sn cross).elim
          · rfl
          · exact (un cross).elim
        have disjoint : D s ≠ D z := by
          rcases shape with ⟨st, tz, _⟩ | ⟨_, _, _, zt, ts⟩
          · exact directions_opposite_across_one_gap order (Fin.ext st) (Fin.ext tz) sc zc tn
          · exact (directions_opposite_across_one_gap order (Fin.ext zt) (Fin.ext ts) zc sc tn).symm
        exact (disjoint (same_direction_after_two_turns dst dtz)).elim
      · have onlySU (r : Gap w) (cross : CrossesLine (x := x) edge r) : r = s ∨ r = u :=
          (only r cross).elim Or.inl (fun h => Or.inr (h.resolve_left (fun eq => zn (eq ▸ cross))))
        have sc : CrossesLine (x := x) edge s := by
          by_contra sn
          exact no_sole_exterior_crossing noCut um uc
            (fun r cross => (onlySU r cross).resolve_left (fun eq => sn (eq ▸ cross)))
        exact fullFromPorts zone vl vr sc uc onlySU (Or.inl ⟨dst, dtz⟩)
    · have zOutside : outside z := atZ ▸ po
      obtain ⟨edge, side, ⟨zl, zr⟩, ⟨vl, vr⟩, zone, others⟩ :=
        cut.separates_far_exterior_gap order (fun {_ _} => stations) uniqueG uniqueQ zf
          (awayG zOutside) (awayQ zOutside) (atZ ▸ yesG) (atZ ▸ yesQ) span
      have only (r : Gap w) (cross : CrossesLine (x := x) edge r) : r = s ∨ r = t ∨ r = u := by
        have ne := (crossesLine_iff order edge r).mp cross
        rcases classify r (others r cross) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (ne (zl.trans zr.symm)).elim
        · exact Or.inr (Or.inr rfl)
        · exact (ne (vl.trans vr.symm)).elim
      have zn : ¬ CrossesLine (x := x) edge z := fun cross =>
        (crossesLine_iff order edge z).mp cross (zl.trans zr.symm)
      have relative : side ≠ !side := by cases side <;> decide
      have uc : CrossesLine (x := x) edge u := (crossesLine_iff order edge u).mpr (by
        rcases shape with ⟨_, _, zu, uv, _⟩ | ⟨_, vu, uz, _, _⟩
        · have zuPoint : z.succ = u.castSucc := Fin.ext zu
          have uvPoint : u.succ = v.castSucc := Fin.ext uv
          simpa only [← zuPoint, uvPoint, zr, vl] using relative
        · have vuPoint : v.succ = u.castSucc := Fin.ext vu
          have uzPoint : u.succ = z.castSucc := Fin.ext uz
          simpa only [← vuPoint, uzPoint, vr, zl] using relative.symm)
      have tz : Adj z t := shape.elim (fun h => Or.inr h.2.1) (fun h => Or.inl h.2.2.2.1)
      have zu : Adj z u := shape.elim (fun h => Or.inl h.2.2.1) (fun h => Or.inr h.2.2.1)
      have dtz := (dirPeak (atZ ▸ peak) (atZ ▸ yesG) (atZ ▸ yesQ) tz).symm
      have dzu := dirPeak (atZ ▸ peak) (atZ ▸ yesG) (atZ ▸ yesQ) zu
      have tn : ¬ CrossesLine (x := x) edge t := by
        intro tc
        have opposites : D t ≠ D u := by
          rcases shape with ⟨_, tz, zu, _⟩ | ⟨_, _, uz, zt, _⟩
          · exact directions_opposite_across_one_gap order (Fin.ext tz) (Fin.ext zu) tc uc zn
          · exact (directions_opposite_across_one_gap order (Fin.ext uz) (Fin.ext zt) uc tc zn).symm
        exact opposites (same_direction_after_two_turns dtz dzu)
      have onlySU (r : Gap w) (cross : CrossesLine (x := x) edge r) : r = s ∨ r = u :=
        (only r cross).elim Or.inl (fun h => Or.inr (h.resolve_left (fun eq => tn (eq ▸ cross))))
      have sc : CrossesLine (x := x) edge s := by
        by_contra sn
        exact no_sole_exterior_crossing noCut um uc
          (fun r cross => (onlySU r cross).resolve_left (fun eq => sn (eq ▸ cross)))
      exact fullFromPorts zone vl vr sc uc onlySU (Or.inr ⟨dtz, dzu⟩)
    · exact (yesQ (atU.symm ▸ uOverlap)).elim
    · exact (yesQ (atV.symm ▸ vOverlap)).elim

  rcases terminal with atStart | atEnd
  · have gq : g.val ≤ q.val := by omega
    have minEq := min_eq_left gq
    have maxEq := max_eq_right gq
    rw [minEq, maxEq] at size
    have exactSize : w.length = q.val + 5 := by omega
    let s : Gap w := Fin.last w.length
    let t : Gap w := ⟨q.val + 4, by omega⟩
    let z : Gap w := ⟨q.val + 3, by omega⟩
    let u : Gap w := ⟨q.val + 2, by omega⟩
    let v : Gap w := ⟨q.val + 1, by omega⟩
    have sv : s.val = w.length := rfl
    have tv : t.val = q.val + 4 := rfl
    have zv : z.val = q.val + 3 := rfl
    have uv : u.val = q.val + 2 := rfl
    have vv : v.val = q.val + 1 := rfl
    apply arrange (s := s) (t := t) (z := z) (u := u) (v := v)
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · omega
    · omega
    · omega
    · dsimp only [outside]; rw [minEq, maxEq]; omega
    · dsimp only [outside]; rw [minEq, maxEq]; omega
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, by omega⟩
    · intro r bounds
      dsimp only [outside] at bounds
      rw [minEq, maxEq] at bounds
      have bound := r.isLt
      simp only [Fin.ext_iff]
      omega
    · intro j out
      rw [minEq, maxEq] at out
      have bound := j.isLt
      have index : j.val = q.val + 4 ∨ j.val = q.val + 3 ∨ j.val = q.val + 2 ∨
          j.val = q.val + 1 ∨ j.val = q.val := by omega
      rcases index with atT | atZ | atU | atV | atQ
      · exact Or.inl (Or.inr ⟨Fin.ext atT, Fin.ext (by change j.val + 1 = s.val; omega)⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨Fin.ext atZ, Fin.ext (by change j.val + 1 = t.val; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨Fin.ext atU,
          Fin.ext (by change j.val + 1 = z.val; omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨Fin.ext atV,
          Fin.ext (by change j.val + 1 = u.val; omega)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext atQ,
          Fin.ext (by change j.val + 1 = v.val; omega)⟩))))
  · have qg : q.val ≤ g.val := by have := q.isLt; omega
    have minEq := min_eq_right qg
    have maxEq := max_eq_left qg
    rw [minEq, maxEq] at size
    have qAt : q.val = 5 := by omega
    have width := q.isLt
    let s : Gap w := 0
    let t : Gap w := ⟨1, by omega⟩
    let z : Gap w := ⟨2, by omega⟩
    let u : Gap w := ⟨3, by omega⟩
    let v : Gap w := ⟨4, by omega⟩
    have sv : s.val = 0 := rfl
    have tv : t.val = 1 := rfl
    have zv : z.val = 2 := rfl
    have uv : u.val = 3 := rfl
    have vv : v.val = 4 := rfl
    apply arrange (s := s) (t := t) (z := z) (u := u) (v := v)
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · dsimp only [far]; rw [minEq, maxEq]; omega
    · omega
    · omega
    · omega
    · dsimp only [outside]; rw [minEq, maxEq]; omega
    · dsimp only [outside]; rw [minEq, maxEq]; omega
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, qAt.symm⟩
    · intro r bounds
      dsimp only [outside] at bounds
      rw [minEq, maxEq] at bounds
      have bound := r.isLt
      simp only [Fin.ext_iff]
      omega
    · intro j out
      rw [minEq, maxEq] at out
      have bound := j.isLt
      have index : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
      rcases index with atS | atT | atZ | atU | atV
      · exact Or.inl (Or.inl ⟨Fin.ext atS, Fin.ext (by change j.val + 1 = t.val; omega)⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨Fin.ext atT, Fin.ext (by change j.val + 1 = z.val; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨Fin.ext atZ,
          Fin.ext (by change j.val + 1 = u.val; omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨Fin.ext atU,
          Fin.ext (by change j.val + 1 = v.val; omega)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext atV,
          Fin.ext (by change j.val + 1 = q.val; omega)⟩))))

end MapFolding.ComponentAssembly.TwoCeilingCut
