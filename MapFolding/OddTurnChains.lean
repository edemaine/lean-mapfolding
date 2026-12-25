import MapFolding.ValleyObstruction
import MapFolding.OddTurnValley

/-! A ray-bounded valley with an odd number of descents and an odd
number of ascents cannot fold. -/

namespace MapFolding.GluingCandidate

open List TunnelWallOrder OddTurnChains.Internal

namespace OddTurnChains.Internal.Valley

variable {w : List Junction} (v : Valley w)

private def gap (i : Nat) (hi : i ≤ v.a + v.b) : Fin (w.length + 1) :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

private def point (i : Nat) (hi : i ≤ v.a + v.b + 1) : WordPoint w :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

private def cut (i : Nat) (hi : i < v.a + v.b) : Fin w.length :=
  ⟨v.start + 1 + i, by have := v.bound; omega⟩

@[simp] private theorem cut_before (i : Nat) (hi : i < v.a + v.b) :
    (v.cut i hi).castSucc = v.gap i hi.le := rfl
@[simp] private theorem cut_after (i : Nat) (hi : i < v.a + v.b) :
    (v.cut i hi).succ = v.gap (i + 1) hi := Fin.ext (by simp [cut, gap, Nat.add_assoc])
@[simp] private theorem cut_marker (i : Nat) (hi : i < v.a + v.b) :
    markerPoint (v.cut i hi) = v.point (i + 1) (by omega) :=
  Fin.ext (by simp [cut, point, markerPoint, Nat.add_assoc])
@[simp] private theorem gap_start (i : Nat) (hi : i ≤ v.a + v.b) :
    (v.gap i hi).castSucc = v.point i (by omega) := rfl
@[simp] private theorem gap_finish (i : Nat) (hi : i ≤ v.a + v.b) :
    (v.gap i hi).succ = v.point (i + 1) (by omega) := Fin.ext (by simp [gap, point, Nat.add_assoc])

private theorem cut_east (i : Nat) (hi : i < v.a + v.b) (descent : i < v.a) :
    w.get (v.cut i hi) = .east := v.east ⟨i, descent⟩
private theorem cut_west (i : Nat) (hi : i < v.a + v.b) (ascent : v.a ≤ i) :
    w.get (v.cut i hi) = .west := by
  let j : Fin v.b := ⟨i - v.a, by omega⟩
  have atJ : v.rCut j.val j.isLt = v.cut i hi := Fin.ext (by
    simp only [rCut, cut, j]
    omega)
  exact atJ ▸ v.r_west j.val j.isLt
private theorem cut_turn (i : Nat) (hi : i < v.a + v.b) : (w.get (v.cut i hi)).switchWalls = false := by
  by_cases descent : i < v.a
  · rw [v.cut_east i hi descent]; rfl
  · rw [v.cut_west i hi (Nat.le_of_not_gt descent)]; rfl

private theorem run_number (i : Nat) (hi : i ≤ v.a + v.b) :
    runNumber w (v.start + 1 + i) = runNumber w (v.start + 1) + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have bound : v.start + 1 + i < w.length := by have := v.bound; omega
    have before := ih (by omega)
    have turn := (switchWalls_eq_isRay (v.cut i hi)).symm.trans (v.cut_turn i hi)
    change (toRay w[v.start + 1 + i]).isSome = false at turn
    have s := runNumber_step (word := w) bound
    simp only [turn, Bool.false_eq_true, ite_false, before] at s
    simpa only [Nat.add_assoc] using s

include v in
private theorem not_checked {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) : False := by
  classical
  let top := v.a + v.b
  let X (i : Nat) := if h : i ≤ top + 1 then x (v.point i h) else 0
  let Y (i : Nat) := if h : i ≤ top then height (gapRun w (v.gap i h)) else 0
  have xeq (i : Nat) (hi : i ≤ top + 1) : X i = x (v.point i hi) := dite_eq_left hi
  have yeq (i : Nat) (hi : i ≤ top) : Y i = height (gapRun w (v.gap i hi)) := dite_eq_left hi
  have down (i : Nat) (hi : i < v.a) : Y (i + 1) < Y i := by
    have h : i < top := by omega
    rw [yeq _ h, yeq _ h.le, ← v.cut_before i h, ← v.cut_after i h]
    exact order.east (v.cut i h) (v.cut_east i h hi)
  have up (i : Nat) (hi : i < top) (after : v.a ≤ i) : Y i < Y (i + 1) := by
    rw [yeq _ hi, yeq _ hi.le, ← v.cut_before i hi, ← v.cut_after i hi]
    exact order.west (v.cut i hi) (v.cut_west i hi after)
  have different {i j : Nat} (hi : i ≤ top) (hj : j ≤ top) (ne : i ≠ j) : Y i ≠ Y j := by
    intro same
    rw [yeq i hi, yeq j hj] at same
    have sameRun := congrArg Fin.val (injective same)
    change runNumber w (v.start + 1 + i) = runNumber w (v.start + 1 + j) at sameRun
    rw [v.run_number i hi, v.run_number j hj] at sameRun
    exact ne (Nat.add_left_cancel sameRun)
  let start := runNumber w (v.start + 1)
  have direction (i : Nat) (hi : i ≤ top) :
      Before (decide ((start + i) % 2 = 0)) (X i) (X (i + 1)) := by
    have gapOrder := order.gaps (v.gap i hi)
    have heading : goingRight w (v.gap i hi).val = decide ((start + i) % 2 = 0) := by
      change (runNumber w (v.start + 1 + i) % 2 == 0) = _
      rw [v.run_number i hi]
      exact Bool.eq_iff_iff.mpr (by simp [start])
    rw [xeq _ (by omega), xeq _ (by omega)]
    by_cases even : (start + i) % 2 = 0 <;>
      simpa [Before, gapLeft, gapRight, heading, even] using gapOrder
  let runs := RayDiagram.drawWord x height
  have runAt (i : Nat) (hi : i ≤ top) :
      ∃ r ∈ runs, r.height = Y i ∧ ∀ z ∈ Set.uIcc (X i) (X (i + 1)), r.covers z = true := by
    let g := v.gap i hi
    obtain ⟨r, mem, level, left, right⟩ :=
      RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
    refine ⟨r, mem, level.trans (yeq i hi).symm, ?_⟩
    intro z inside
    have bounds := Horizontal.gap_in_run_span_of_gaps order.gaps g
    rw [← left, ← right] at bounds
    have span := order.gaps g
    rw [xeq i (by omega), xeq (i + 1) (by omega), ← v.gap_start i hi, ← v.gap_finish i hi] at inside
    change z ∈ Set.uIcc (x g.castSucc) (x g.succ) at inside
    simp only [Set.mem_uIcc] at inside
    have cover : r.left ≤ z ∧ z ≤ r.right := by
      cases dir : goingRight w g.val <;>
        simp [gapLeft, gapRight, dir] at bounds span <;> omega
    simp [RayDiagram.Run.covers, cover.1, cover.2]
  have clear (i : Nat) (hi : i < top) (j : Nat) (hj : j ≤ top)
      (between : min (Y i) (Y (i + 1)) < Y j ∧ Y j < max (Y i) (Y (i + 1))) :
      X (i + 1) ∉ Set.uIcc (X j) (X (j + 1)) := by
    intro bounds
    obtain ⟨pair, mem, before, after, atCut⟩ := RayDiagram.turn_pair_at_station order stations (v.cut i hi)
      (v.cut_turn i hi)
    obtain ⟨r, hr, rh, covers⟩ := runAt j hj
    have avoids := RayDiagram.avoids_connector_of_between (RayDiagram.joins_of_check checked mem) hr
      (by simpa only [before, after, rh, v.cut_before, v.cut_after, ← yeq] using between)
    rw [atCut, v.cut_marker, ← xeq] at avoids
    exact avoids (by simpa [RayDiagram.Run.covers] using covers _ bounds)
  have noMarks (i : Nat) (positive : 0 < i) (hi : i < top) {r : RayDiagram.Run}
      (mem : r ∈ runs) (rh : r.height = Y i) (m : RayMatching.Mark) (hm : m ∈ r.marks) : False := by
    have prior : i - 1 < top := by omega
    have next : i - 1 + 1 = i := by omega
    have after : r.height = height (gapRun w (v.cut (i - 1) prior).succ) := by
      simpa only [v.cut_after, next] using rh.trans (yeq i hi.le)
    have before : r.height = height (gapRun w (v.cut i hi).castSucc) := by
      rw [v.cut_before, rh, yeq]
    obtain ⟨j, _, lo, high, _, _⟩ := RayDiagram.mark_between_turns order injective mem
      (v.cut_turn _ prior) (v.cut_turn i hi) after before hm
    change v.start + 1 + (i - 1) < j.val at lo
    change j.val < v.start + 1 + i at high
    omega
  have unmatched {cut : Fin w.length} (ray : (w.get cut).switchWalls = true)
      (i : Nat) (hi : i ≤ top) (sameRun : gapRun w cut.castSucc = gapRun w (v.gap i hi))
      (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y i) :
      x (markerPoint cut) ∉ Set.uIcc (X j) (X (j + 1)) := by
    intro within
    obtain ⟨lower, mem, level, covers⟩ := runAt j hj.le
    have read : (toRay w[cut.val]).isSome = true := (switchWalls_eq_isRay cut).symm.trans ray
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨r, hr, rh, marked⟩ := RayDiagram.drawWord_mark_of_order order read
    have h : lower.height < r.height := by rw [level, rh, sameRun, ← yeq]; exact below
    have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
    exact noMarks j positive hj mem level _ (RayDiagram.match_of_matchingRays matched hr mem marked h (covers _ within))
  have noLeft (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y 0) :
      X 0 ∉ Set.uIcc (X j) (X (j + 1)) := by
    rw [xeq 0 (by omega)]
    have mark : v.point 0 (by omega) = markerPoint v.firstCut := rfl
    rw [mark]
    exact unmatched v.first_ray 0 (by omega) (ray_same_run v.firstCut v.first_ray) j positive hj below
  have noRight (j : Nat) (positive : 0 < j) (hj : j < top) (below : Y j < Y top) :
      X (top + 1) ∉ Set.uIcc (X j) (X (j + 1)) := by
    rw [xeq (top + 1) le_rfl]
    have mark : v.point (top + 1) le_rfl = markerPoint v.lastCut := Fin.ext (by
      simp [point, lastCut, markerPoint, top]; omega)
    rw [mark]
    have col : v.lastCut.castSucc = v.gap top le_rfl := Fin.ext (by simp [lastCut, gap, top]; omega)
    exact unmatched v.last_ray top le_rfl (congrArg (gapRun w) col) j positive hj below
  have falls {i j : Nat} (ij : i < j) (hj : j ≤ v.a) : Y j < Y i := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := down j (by omega)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ij) with h | rfl
      · exact step.trans (ih h (by omega))
      · exact step
  have rises {i j : Nat} (hi : v.a ≤ i) (ij : i ≤ j) (hj : j ≤ top) : Y i ≤ Y j := by
    induction j with
    | zero => exact (congrArg Y (Nat.eq_zero_of_le_zero ij)).le
    | succ j ih =>
      by_cases eq : i = j + 1
      · rw [eq]
      · exact (ih (by omega) (by omega)).trans (up j (by omega) (by omega)).le
  have aOdd := v.oddA
  have bOdd := v.oddB
  have pa : 0 < v.a := by omega
  have pb : 0 < v.b := by omega
  let forward := decide ((start + v.a) % 2 = 0)
  have lIn : Before forward (X (v.a - (v.a - 1))) (X (v.a - v.a)) := by
    have shape : v.a - (v.a - 1) = 1 := by omega
    rw [shape, Nat.sub_self]
    have reads := direction 0 (by omega)
    by_cases dir : (start + v.a) % 2 = 0
    · have back : start % 2 ≠ 0 := by omega
      simpa [Before, forward, dir, back] using reads
    · have front : start % 2 = 0 := by omega
      simpa [Before, forward, dir, front] using reads
  have rIn : Before forward (X (v.a + v.b + 1)) (X (v.a + (v.b - 1) + 1)) := by
    have shape : v.a + (v.b - 1) + 1 = top := by omega
    rw [shape]
    have reads := direction top le_rfl
    by_cases dir : (start + v.a) % 2 = 0
    · have back : (start + top) % 2 ≠ 0 := by omega
      simpa [Before, forward, dir, back, top] using reads
    · have front : (start + top) % 2 = 0 := by omega
      simpa [Before, forward, dir, front, top] using reads
  let drawing : ChainDrawing v.a v.b :=
    { forward
      lx := fun i => X (v.a - i)
      rx := fun j => X (v.a + j + 1)
      ly := fun i => Y (v.a - i)
      ry := fun j => Y (v.a + j)
      bottom := by simp
      order := by simpa only [Nat.sub_zero, Nat.add_zero] using direction v.a (by omega)
      lStep := fun _ bound => falls (by omega) (by omega)
      rStep := by
        intro j hj
        exact up (v.a + j) (by omega) (by omega)
      different := by
        intro i hi j hj
        exact different (by omega) (by omega) (by omega)
      lClear := by
        intro i hi j hj lower upper
        have risesAt := up (v.a + j) (by omega) (by omega)
        have shape : v.a - (i + 1) + 1 = v.a - i := by omega
        have between := clear (v.a + j) (by omega) (v.a - (i + 1)) (by omega)
          (by rw [min_eq_left risesAt.le, max_eq_right risesAt.le]; exact ⟨lower, upper⟩)
        simpa only [shape, Set.uIcc_comm] using between
      rClear := by
        intro i hi j hj lower upper
        have shape : v.a - (i + 1) + 1 = v.a - i := by omega
        have fallsAt := down (v.a - (i + 1)) (by omega)
        have between := clear (v.a - (i + 1)) (by omega) (v.a + j + 1) (by omega)
          (by rw [min_eq_right fallsAt.le, max_eq_left fallsAt.le, shape]; exact ⟨lower, upper⟩)
        simpa only [shape, Nat.add_assoc] using between
      lInward := by simpa only [Nat.sub_self] using lIn
      rInward := rIn
      lUnmatched := by
        intro i hi j hj lower
        refine ⟨?_, ?_, ?_⟩
        · simpa only [Nat.sub_self, Nat.sub_zero, Nat.add_zero] using
            noLeft v.a pa (by omega) (falls pa le_rfl)
        · intro p hp
          have shape : v.a - (p + 1) + 1 = v.a - p := by omega
          simpa only [Nat.sub_self, shape, Set.uIcc_comm] using
            noLeft (v.a - (p + 1)) (by omega) (by omega) (falls (by omega) (by omega))
        · intro q hq
          have heightBound := rises (i := v.a + q + 1) (j := v.a + j) (by omega) (by omega) (by omega)
          simpa only [Nat.sub_self, Nat.add_assoc] using
            noLeft (v.a + q + 1) (by omega) (by omega) (heightBound.trans_lt (by simpa only [Nat.sub_self] using lower))
      rUnmatched := by
        intro i hi j hj lower
        refine ⟨?_, ?_, ?_⟩
        · have higher := up v.a (by omega) le_rfl
          exact noRight v.a pa (by omega) (higher.trans_le (rises (by omega) (by omega) le_rfl))
        · intro p hp
          have shape : v.a - (p + 1) + 1 = v.a - p := by omega
          have bound : Y (v.a - (p + 1)) ≤ Y (v.a - i) := by
            rcases lt_or_eq_of_le (show v.a - i ≤ v.a - (p + 1) by omega) with lt | eq
            · exact (falls lt (by omega)).le
            · rw [eq]
          simpa only [shape, Set.uIcc_comm] using
            noRight (v.a - (p + 1)) (by omega) (by omega) (bound.trans_lt lower)
        · intro q hq
          have higher := up (v.a + q + 1) (by omega) (by omega)
          simpa only [top, Nat.add_assoc] using noRight (v.a + q + 1) (by omega) (by omega)
            (higher.trans_le (rises (by omega) (by omega) le_rfl)) }
  exact drawing.impossible pa pb

end OddTurnChains.Internal.Valley

/-- A valley whose two chains have odd length is nonfoldable in any context. -/
theorem OddTurnChains.not_flatFoldable {w : List Junction} (bad : OddTurnChains w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨valley⟩ := OddTurnChains.Internal.indices bad
  exact valley.not_flatFoldable first

/-- The cached solver rules out a valley whose descent and ascent
chains both have odd length. -/
theorem OddTurnChains.solveWordCached_eq_false {w : List Junction} (bad : OddTurnChains w) :
    solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨v⟩ := OddTurnChains.Internal.indices bad
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram w).mp accepted
  exact v.not_checked order injective stations checked

end MapFolding.GluingCandidate
