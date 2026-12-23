import MapFolding.TwoCeilingFallingAssembly
import MapFolding.TurnPortExposure

/-! A short terminal exterior whose far gap misses both ceilings
would force a cut through its middle gap alone. -/

namespace MapFolding.ComponentAssembly.TwoCeilingCut

open GluingCandidate RayDiagram RayFaceAccounting TunnelWallOrder

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {g q : Gap w}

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
    (near : GapOverlap x u q)
    (joined : ∃ t : WordPoint w,
      (t = p.castSucc ∨ t = p.succ) ∧ (t = u.castSucc ∨ t = u.succ)) :
    GapOverlap x p g ∨ GapOverlap x p q := by
  by_contra neither
  have noG : ¬ GapOverlap x p g := fun ov => neither (Or.inl ov)
  have noQ : ¬ GapOverlap x p q := fun ov => neither (Or.inr ov)
  have outward : p.val < min g.val q.val ∨ max g.val q.val < p.val := far.imp (fun dist => by omega) (fun dist => by omega)
  obtain ⟨side, place, columns⟩ := cut.exterior_side_at_cut order outward
  obtain ⟨t, atP, atU⟩ := joined
  have bounds {r : Gap w} (atR : t = r.castSucc ∨ t = r.succ) :
      x (gapLeft w r) ≤ x t ∧ x t ≤ x (gapRight w r) := by
    have width := order.gaps r
    rcases atR with rfl | rfl <;> cases dir : goingRight w r.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_true, ite_false] at width ⊢ <;> omega
  have pBounds := bounds atP
  have uBounds := bounds atU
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
  unfold GapOverlap at noG noQ near
  cases side
  · change 2 * x (gapLeft w p) < 2 * cut.left + 1 at place
    have before : x (gapRight w p) ≤ cut.left := by omega
    have beforeG : x (gapRight w p) < x (gapLeft w g) := by
      have distinct := precise (Or.inl rfl) (pointRight p) (pointLeft g) stationsG.1
      omega
    have beforeQ : x (gapRight w p) < x (gapLeft w q) := by
      have distinct := precise (Or.inr rfl) (pointRight p) (pointLeft q) stationsQ.1
      omega
    let newCut : CeilingCut x u :=
      ⟨x (gapRight w p), ⟨uBounds.1.trans pBounds.2, beforeQ.trans near.2⟩, by
        intro r ru
        by_cases side : DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) false r
        · rcases columns r side with rfl | rfl | out
          · exact Or.inr beforeG
          · exact Or.inr beforeQ
          · rcases others r out with rfl | rfl | rfl
            · exact Or.inl le_rfl
            · exact (ru rfl).elim
            · exact Or.inr (beforeQ.trans_le span.1)
        · right
          change ¬ 2 * x (gapLeft w r) < 2 * cut.left + 1 at side
          omega⟩
    exact noCut u uMiddle.1 uMiddle.2 ⟨newCut⟩
  · change 2 * cut.left + 1 < 2 * x (gapRight w p) at place
    have after : cut.left < x (gapLeft w p) := by omega
    have afterG : x (gapRight w g) < x (gapLeft w p) := by
      have distinct := precise (Or.inl rfl) (pointLeft p) (pointRight g) stationsG.2
      omega
    have afterQ : x (gapRight w q) < x (gapLeft w p) := by
      have distinct := precise (Or.inr rfl) (pointLeft p) (pointRight q) stationsQ.2
      omega
    let edge := max (x (gapRight w g)) (x (gapRight w q))
    have start : x (gapLeft w u) ≤ edge := near.1.le.trans (le_max_right ..)
    have ends : edge < x (gapRight w u) := (max_lt_iff.mpr ⟨afterG, afterQ⟩).trans_le
      (pBounds.1.trans uBounds.2)
    let newCut : CeilingCut x u :=
      ⟨edge, ⟨start, ends⟩, by
        intro r ru
        by_cases side : DiagramCut.HasGap (fun z => 2 * x z) (2 * cut.left + 1) true r
        · rcases columns r side with rfl | rfl | out
          · exact Or.inl (le_max_left ..)
          · exact Or.inl (le_max_right ..)
          · rcases others r out with rfl | rfl | rfl
            · exact Or.inr (max_lt_iff.mpr ⟨afterG, afterQ⟩)
            · exact (ru rfl).elim
            · exact Or.inl (span.2.trans (le_max_right ..))
        · left
          change ¬ 2 * cut.left + 1 < 2 * x (gapRight w r) at side
          have bound : x (gapRight w r) ≤ cut.left := by omega
          exact bound.trans (sharesQ.2.le.trans (le_max_right ..))⟩
    exact noCut u uMiddle.1 uMiddle.2 ⟨newCut⟩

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
  have uniqueG (p : Gap w) (pg : p ≠ g) : gapRun w p ≠ gapRun w g := by
    intro eq
    by_cases pq : p = q
    · exact low.ne (pq ▸ congrArg h eq)
    · exact ((below p pg pq).trans low).ne (congrArg h eq)
  have uniqueQ (p : Gap w) (pq : p ≠ q) : gapRun w p ≠ gapRun w q := by
    intro eq
    by_cases pg : p = g
    · exact low.ne.symm (pg ▸ congrArg h eq)
    · exact (below p pg pq).ne (congrArg h eq)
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
    have data : GapOverlap x v q ∧ GapOverlap x u q ∧
        (x (gapLeft w q) ≤ x (gapLeft w v) ∧ x (gapRight w v) ≤ x (gapRight w q)) ∧
        ∃ t : WordPoint w, (t = p.castSucc ∨ t = p.succ) ∧ (t = u.castSucc ∨ t = u.succ) := by
      rcases shape with ⟨pu, uv, vq⟩ | ⟨qv, vu, up⟩
      · have vOverlap := overlap_of_adjacent_distinct_heights order vq vLow.ne
        have vAt : v.succ = q.castSucc := Fin.ext vq
        have uAt : u.succ = v.castSucc := Fin.ext uv
        have pAt : p.succ = u.castSucc := Fin.ext pu
        obtain ⟨bounds, inside⟩ := cut.span_of_adjacent_at_cut (awayG vo) (awayQ vo) vOverlap
          (Or.inr ⟨rfl, rfl⟩) (Or.inl vAt)
        exact ⟨vOverlap, (gap_overlap_at_end inside (order.gaps u) (Or.inr uAt.symm)).symm,
          bounds, p.succ, Or.inr rfl, Or.inl pAt⟩
      · have vOverlap := (overlap_of_adjacent_distinct_heights order qv vLow.ne.symm).symm
        have vAt : v.castSucc = q.succ := Fin.ext qv.symm
        have uAt : u.castSucc = v.succ := Fin.ext vu.symm
        have pAt : p.castSucc = u.succ := Fin.ext up.symm
        obtain ⟨bounds, inside⟩ := cut.span_of_adjacent_at_cut (awayG vo) (awayQ vo) vOverlap
          (Or.inl ⟨rfl, rfl⟩) (Or.inr vAt)
        exact ⟨vOverlap, (gap_overlap_at_end inside (order.gaps u) (Or.inl uAt.symm)).symm,
          bounds, p.castSucc, Or.inl rfl, Or.inr pAt⟩
    obtain ⟨vOverlap, uOverlap, span, joined⟩ := data
    rcases classify r exterior with rfl | rfl | rfl
    · rcases cut.far_terminal_gap_overlaps_a_ceiling order (fun {_ _} => stations) uniqueG uniqueQ
        noCut far (awayG po) (awayQ po) uMiddle classify span uOverlap joined with meetsG | meetsQ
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

end MapFolding.ComponentAssembly.TwoCeilingCut
