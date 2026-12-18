import MapFolding.ValleyObstruction

/-! With a ray at each end, an E W valley cannot be followed by a
nonempty chain of descents before the last ray. -/

namespace MapFolding.GluingCandidate

open List TunnelWallOrder

private structure DescentsAfterValleyAt (w : List Junction) where
  offset : Nat
  count : Nat
  positive : 0 < count
  bound : offset + 3 + count < w.length
  firstRay : (w[offset]'(by omega)).switchWalls = true
  eastKind : w[offset + 1]'(by omega) = .east
  westKind : w[offset + 2]'(by omega) = .west
  descents : ∀ j : Fin count, w[offset + 3 + j.val]'(by have := j.isLt; omega) = .east
  lastRay : w[offset + 3 + count].switchWalls = true

/-- A ray, E W, one or more E turns, and a ray, in either traversal direction. -/
def DescentsAfterValley (w : List Junction) : Prop :=
  Nonempty (DescentsAfterValleyAt w) ∨ Nonempty (DescentsAfterValleyAt (reverseWord w))

namespace DescentsAfterValleyAt

variable {w : List Junction} (v : DescentsAfterValleyAt w)

private def left : Fin w.length := ⟨v.offset, by have := v.bound; omega⟩
private def east : Fin w.length := ⟨v.offset + 1, by have := v.bound; omega⟩
private def west : Fin w.length := ⟨v.offset + 2, by have := v.bound; omega⟩
private def right : Fin w.length := ⟨v.offset + 3 + v.count, v.bound⟩
private def cut (j : Fin v.count) : Fin w.length :=
  ⟨v.offset + 3 + j.val, by have := v.bound; have := j.isLt; omega⟩
private def gap (j : Fin (v.count + 1)) : Fin (w.length + 1) :=
  ⟨v.offset + 3 + j.val, by have := v.bound; have := j.isLt; omega⟩

private theorem first_kind : w.get v.east = .east := v.eastKind
private theorem up_kind : w.get v.west = .west := v.westKind
private theorem cut_kind (j : Fin v.count) : w.get (v.cut j) = .east := v.descents j
private theorem first_turn : (w.get v.east).switchWalls = false := by rw [v.first_kind]; rfl
private theorem up_turn : (w.get v.west).switchWalls = false := by rw [v.up_kind]; rfl
private theorem cut_turn (j : Fin v.count) : (w.get (v.cut j)).switchWalls = false := by rw [v.cut_kind]; rfl
private theorem left_col : v.left.succ = v.east.castSucc := rfl
private theorem center_col : v.east.succ = v.west.castSucc := rfl
private theorem first_gap : v.west.succ = v.gap 0 := rfl
private theorem last_gap : v.right.castSucc = v.gap (Fin.last v.count) := rfl
private theorem cut_before (j : Fin v.count) : (v.cut j).castSucc = v.gap j.castSucc := rfl
private theorem cut_after (j : Fin v.count) : (v.cut j).succ = v.gap j.succ :=
  Fin.ext (by simp [cut, gap, Nat.add_assoc])

include v in
private theorem static_impossible (first : Bool) (layout : TunnelWallOrder first w.get) : False := by
  let t := wallInterval layout.wallRank
  let a := t v.east.castSucc
  let b := t v.east.succ
  let c (j : Fin (v.count + 1)) := t (v.gap j)
  have bInA : InsideTunnel b a := by
    simpa only [turnInner, turnOuter, v.first_kind, ite_true] using
      layout.turn_inner_inside v.east v.first_turn
  have bInC : InsideTunnel b (c 0) := by
    simpa only [turnInner, turnOuter, v.up_kind, show Junction.west ≠ .east by decide,
      ite_false, ← v.center_col, v.first_gap] using layout.turn_inner_inside v.west v.up_turn
  have cInA : InsideTunnel (c 0) a := by
    have different : v.left ≠ v.west := by
      intro eq
      have same := congrArg Fin.val eq
      change v.offset = v.offset + 2 at same
      omega
    have parity : v.left.val % 2 = v.west.val % 2 := by
      change v.offset % 2 = (v.offset + 2) % 2
      omega
    have force := layout.same_side_ray_turn_force_inside different parity v.firstRay v.up_turn
      (g := v.left.succ) (Or.inr rfl)
    simp only [turnInner, turnOuter, v.up_kind, show Junction.west ≠ .east by decide,
      ite_false, ← v.center_col, v.left_col, v.first_gap] at force
    exact force bInA
  have nested (j : Fin v.count) : InsideTunnel (c j.succ) (c j.castSucc) := by
    simpa only [turnInner, turnOuter, v.cut_kind, ite_true, v.cut_before, v.cut_after] using
      layout.turn_inner_inside (v.cut j) (v.cut_turn j)
  have all (j : Fin (v.count + 1)) :
      InsideTunnel (c j) a ∧ (j = 0 ∨ InsideTunnel (c j) (c 0)) ∧ InsideTunnel b (c j) := by
    induction j using Fin.induction with
    | zero => exact ⟨cInA, Or.inl rfl, bInC⟩
    | succ j ih =>
      obtain ⟨inA, inFirst, bIn⟩ := ih
      have step := nested j
      have deep : InsideTunnel (c j.succ) (c 0) := by
        rcases inFirst with equal | inside
        · rw [← equal]; exact step
        · exact ⟨inside.1.trans step.1, step.2.trans inside.2⟩
      refine ⟨⟨inA.1.trans step.1, step.2.trans inA.2⟩, Or.inr deep, ?_⟩
      by_cases side : v.east.val % 2 = (v.cut j).val % 2
      · have ne : v.east ≠ v.cut j := by
          intro eq
          have same := congrArg Fin.val eq
          change v.offset + 1 = v.offset + 3 + j.val at same
          omega
        have force := layout.same_side_turns_force_inside ne side v.first_turn (v.cut_turn j)
        simp only [turnInner, turnOuter, v.first_kind, v.cut_kind, ite_true, v.cut_before, v.cut_after] at force
        exact force inA bIn
      · have same : v.west.val % 2 = (v.cut j).val % 2 := by
          change (v.offset + 1) % 2 ≠ (v.offset + 3 + j.val) % 2 at side
          change (v.offset + 2) % 2 = (v.offset + 3 + j.val) % 2
          omega
        have ne : v.west ≠ v.cut j := by
          intro eq
          have same := congrArg Fin.val eq
          change v.offset + 2 = v.offset + 3 + j.val at same
          omega
        have strict : InsideTunnel (c j.castSucc) (c 0) := by
          refine inFirst.resolve_left fun equal => side ?_
          have zero := congrArg Fin.val equal
          change j.val = 0 at zero
          change (v.offset + 1) % 2 = (v.offset + 3 + j.val) % 2
          omega
        have force := layout.same_side_turns_force_inside ne same v.up_turn (v.cut_turn j)
        simp only [turnInner, turnOuter, v.up_kind, v.cut_kind, show Junction.west ≠ .east by decide,
          ite_false, ite_true, ← v.center_col, v.first_gap, v.cut_before, v.cut_after] at force
        exact force strict bIn
  obtain ⟨lastInA, inFirst, bInLast⟩ := all (Fin.last v.count)
  have lastInFirst : InsideTunnel (c (Fin.last _)) (c 0) := by
    refine inFirst.resolve_left fun equal => ?_
    have zero := congrArg Fin.val equal
    change v.count = 0 at zero
    have := v.positive
    omega
  by_cases side : v.right.val % 2 = v.east.val % 2
  · have different : v.right ≠ v.east := by
      intro eq
      have same := congrArg Fin.val eq
      change v.offset + 3 + v.count = v.offset + 1 at same
      omega
    have force := layout.same_side_ray_turn_force_inside different side v.lastRay v.first_turn
      (g := v.right.castSucc) (Or.inl rfl)
    simp only [turnInner, turnOuter, v.first_kind, ite_true, v.last_gap] at force
    exact Nat.lt_asymm (force bInLast).1 lastInA.1
  · have same : v.right.val % 2 = v.west.val % 2 := by
      change (v.offset + 3 + v.count) % 2 ≠ (v.offset + 1) % 2 at side
      change (v.offset + 3 + v.count) % 2 = (v.offset + 2) % 2
      omega
    have different : v.right ≠ v.west := by
      intro eq
      have same := congrArg Fin.val eq
      change v.offset + 3 + v.count = v.offset + 2 at same
      omega
    have force := layout.same_side_ray_turn_force_inside different same v.lastRay v.up_turn
      (g := v.right.castSucc) (Or.inl rfl)
    simp only [turnInner, turnOuter, v.up_kind, show Junction.west ≠ .east by decide,
      ite_false, ← v.center_col, v.first_gap, v.last_gap] at force
    exact Nat.lt_asymm (force bInLast).1 lastInFirst.1

open RayDiagram

private theorem connection_start {runs : List Run} {a b : Run}
    (joined : joins runs a b = true) : a.finish = b.start :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1

include v in
private theorem not_checked {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : False := by
  classical
  let runs := drawWord x height
  have runExists (g : Fin (w.length + 1)) : ∃ r ∈ runs, r.height = height (gapRun w g) := by
    obtain ⟨r, mem, level, _, _⟩ := drawWord_run_of_gap_of_order order.gaps injective g
    exact ⟨r, mem, level⟩
  let run (g : Fin (w.length + 1)) := Classical.choose (runExists g)
  have mem (g : Fin (w.length + 1)) : run g ∈ runs := (Classical.choose_spec (runExists g)).1
  have level (g : Fin (w.length + 1)) : (run g).height = height (gapRun w g) :=
    (Classical.choose_spec (runExists g)).2
  have pair (j : Fin w.length) (turn : (w.get j).switchWalls = false) :
      (run j.castSucc, run j.succ) ∈ runs.zip runs.tail := by
    obtain ⟨ab, present, before, after, _⟩ := turn_pair_at_station order stations j turn
    have equalA := drawWord_run_eq_of_height injective (List.of_mem_zip present).1 (mem j.castSucc)
      (before.trans (level _).symm)
    have equalB := drawWord_run_eq_of_height injective (List.mem_of_mem_tail (List.of_mem_zip present).2)
      (mem j.succ) (after.trans (level _).symm)
    have eq : ab = (run j.castSucc, run j.succ) := Prod.ext equalA equalB
    exact eq ▸ present
  let a := run v.east.castSucc
  let b := run v.east.succ
  let c (j : Fin (v.count + 1)) := run (v.gap j)
  have ab : (a, b) ∈ runs.zip runs.tail := pair v.east v.first_turn
  have bc : (b, c 0) ∈ runs.zip runs.tail := by
    simpa only [← v.center_col, v.first_gap] using pair v.west v.up_turn
  have abJoin := joins_of_check checked ab
  have bcJoin := joins_of_check checked bc
  have down : b.height < a.height := by
    simpa only [← level] using order.east v.east v.first_kind
  have up : b.height < (c 0).height := by
    simpa only [← level, ← v.center_col, v.first_gap] using order.west v.west v.up_kind
  have diffHeight {g h : Fin (w.length + 1)} (different : (gapRun w g).val ≠ (gapRun w h).val) :
      (run g).height ≠ (run h).height :=
    fun eq => different (congrArg Fin.val (injective ((level _).symm.trans (eq.trans (level _)))))
  have eStep := turn_run_step v.east v.first_turn
  have wStep := turn_run_step v.west v.up_turn
  rw [← v.center_col, v.first_gap] at wStep
  have distinct : a.height ≠ (c 0).height := diffHeight (by omega)
  have bDifferent (j : Fin (v.count + 1)) : b.height ≠ (c j).height := by
    have order := runNumber_mono w (show (v.gap 0).val ≤ (v.gap j).val from by simp [gap])
    change (gapRun w (v.gap 0)).val ≤ (gapRun w (v.gap j)).val at order
    exact diffHeight (by omega)
  have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have noMark (m : Nat × RayMatching.Ray) (present : m ∈ b.marks) : False := by
    obtain ⟨j, _, before, after, _, _⟩ := mark_between_turns order injective (mem v.east.succ)
      v.first_turn v.up_turn (level _) (by rw [← v.center_col]; exact level _) present
    change v.offset + 1 < j.val at before
    change j.val < v.offset + 2 at after
    omega
  have reject (j : Fin w.length) (ray : (w.get j).switchWalls = true) (g : Fin (w.length + 1))
      (sameRun : gapRun w g = gapRun w j.castSucc) (lower : b.height < (run g).height)
      (inside : b.left ≤ (run g).left ∧ (run g).right ≤ b.right) : False := by
    obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
    have onRun := marked_on_run order injective (mem g) j read ((level g).trans (congrArg height sameRun))
    have ⟨lo, hi⟩ := (run g).mark_inside (List.all_eq_true.mp (ordered_of_check checked) _ (mem g)) onRun
    exact noMark _ (match_of_matchingRays matched (mem g) (mem v.east.succ) onRun lower
      (by simpa [Run.covers] using And.intro (inside.1.trans lo.le) (hi.le.trans inside.2)))
  obtain ⟨spanA, spanC⟩ := outer_span_inside_middle abJoin bcJoin
  have cLower : (c 0).height < a.height := by
    rcases lt_or_gt_of_ne distinct with less | less
    · exact (reject v.left v.firstRay v.east.castSucc
        ((congrArg (gapRun w) v.left_col.symm).trans (ray_same_run v.left v.firstRay).symm)
        down (spanA (mem v.east.castSucc)
          (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨down, less⟩))).elim
    · exact less
  have cInside := spanC (mem (v.gap 0))
    (by simpa [min_eq_right down.le, max_eq_left down.le] using ⟨up, cLower⟩)
  have decreases (j : Fin v.count) : (c j.succ).height < (c j.castSucc).height := by
    simpa only [← level, v.cut_before, v.cut_after] using order.east (v.cut j) (v.cut_kind j)
  have belowFirst (j : Fin (v.count + 1)) : (c j).height ≤ (c 0).height := by
    induction j using Fin.induction with
    | zero => exact le_rfl
    | succ j ih => exact (decreases j).le.trans ih
  have all (j : Fin (v.count + 1)) :
      b.height < (c j).height ∧ (c j).height < a.height ∧
        b.left ≤ (c j).left ∧ (c j).right ≤ b.right := by
    induction j using Fin.induction with
    | zero => exact ⟨up, cLower, cInside⟩
    | succ j ih =>
      obtain ⟨high, low, inL, inR⟩ := ih
      have fall := decreases j
      have cd : (c j.castSucc, c j.succ) ∈ runs.zip runs.tail := by
        simpa only [v.cut_before, v.cut_after] using pair (v.cut j) (v.cut_turn j)
      have cdJoin := joins_of_check checked cd
      have next := connection_start cdJoin
      have oldFinishL : (c j.castSucc).left ≤ (c j.castSucc).finish := min_le_right _ _
      have oldFinishR : (c j.castSucc).finish ≤ (c j.castSucc).right := le_max_right _ _
      have nextHigher : b.height < (c j.succ).height := by
        rcases lt_or_gt_of_ne (bDifferent j.succ) with okay | small
        · exact okay
        · have clear := avoids_connector_of_between cdJoin (mem v.east.succ)
            (by simpa [min_eq_right fall.le, max_eq_left fall.le] using ⟨small, high⟩)
          exact (clear ⟨inL.trans oldFinishL, oldFinishR.trans inR⟩).elim
      have nextLower := fall.trans low
      have avoidLeft := avoids_connector_of_between abJoin (mem (v.gap j.succ))
        (by simpa [min_eq_right down.le, max_eq_left down.le] using ⟨nextHigher, nextLower⟩)
      have avoidRight := avoids_connector_of_between bcJoin (mem (v.gap j.succ))
        (by simpa [min_eq_left up.le, max_eq_right up.le] using ⟨nextHigher, fall.trans_le (belowFirst j.castSucc)⟩)
      rw [connection_start abJoin] at avoidLeft
      have startInside : b.left ≤ (c j.succ).start ∧ (c j.succ).start ≤ b.right :=
        ⟨next ▸ (inL.trans oldFinishL), next ▸ (oldFinishR.trans inR)⟩
      have startLow : (c j.succ).left ≤ (c j.succ).start := min_le_left _ _
      have startHigh : (c j.succ).start ≤ (c j.succ).right := le_max_left _ _
      refine ⟨nextHigher, nextLower, ?_⟩
      simp only [Run.left, Run.right, c] at avoidLeft avoidRight startInside startLow startHigh ⊢
      omega
  exact reject v.right v.lastRay (v.gap (Fin.last v.count))
    (congrArg (gapRun w) v.last_gap.symm) (all _).1 (all _).2.2

end DescentsAfterValleyAt

/-- The turn sequence forces crossing links in any static stack. -/
theorem DescentsAfterValley.not_flatFoldable {w : List Junction} (bad : DescentsAfterValley w)
    (first : Bool) : ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have reject (u : List Junction) (bad : Nonempty (DescentsAfterValleyAt u)) :
      ¬ FlatFoldable (Assignment.fromJunctions first u.get) := by
    obtain ⟨v⟩ := bad
    rw [flatFoldable_iff_tunnelWallOrder]
    rintro ⟨layout⟩
    exact v.static_impossible first layout
  exact bad.elim (reject w) (fun rev folded => reject (reverseWord w) rev
    ((flatFoldable_iff_reverseWord first w).mp folded))

/-- The cached solver rejects the same sequence in either direction. -/
theorem DescentsAfterValley.solveWordCached_eq_false {w : List Junction} (bad : DescentsAfterValley w) :
    solveWordCached w = false := by
  have reject (u : List Junction) (bad : Nonempty (DescentsAfterValleyAt u)) : solveWordCached u = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨v⟩ := bad
    obtain ⟨x, height, order, injective, stations, checked⟩ :=
      (AcceptedGap.solveWordCached_iff_indexed_diagram u).mp yes
    exact v.not_checked order injective stations checked
  rcases bad with forward | backward
  · exact reject w forward
  · rw [← solveWordCached_reverseWord w]
    exact reject (reverseWord w) backward

/-- A ray-bounded E W valley followed by any nonempty descent chain
is an obstruction, even inside a larger word. -/
theorem DescentsAfterValley.of_factor {w : List Junction} {left right : Junction} {count : Nat}
    (positive : 0 < count) (leftRay : left.switchWalls = true) (rightRay : right.switchWalls = true)
    (factor : (left :: .east :: .west :: (List.replicate count .east ++ [right])) <:+: w) :
    DescentsAfterValley w := by
  let core := left :: Junction.east :: Junction.west :: (List.replicate count .east ++ [right])
  obtain ⟨offset, enough, reads⟩ := List.infix_iff_getElem?.mp factor
  have size : core.length = count + 4 := by simp [core]
  change core.length + offset ≤ w.length at enough
  have read (j : Nat) (within : j < core.length) :
      w[offset + j]'(by omega) = core[j] := by
    have eq := reads j within
    rw [Nat.add_comm j offset, List.getElem?_eq_getElem (by omega)] at eq
    exact Option.some.inj eq
  refine Or.inl ⟨⟨offset, count, positive, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have eq : w[offset] = left := by simpa [core] using read 0 (by omega)
    exact (congrArg Junction.switchWalls eq).trans leftRay
  · simpa [core] using read 1 (by omega)
  · simpa [core] using read 2 (by omega)
  · intro j
    have before := j.isLt
    have eq := read (3 + j.val) (by omega)
    have letter : core[3 + j.val]'(by omega) = .east := by
      simp only [core, Nat.add_comm 3 j.val, List.getElem_cons_succ]
      simp [List.getElem_append_left (by simpa using before : j.val < (List.replicate count Junction.east).length)]
    have atJ : w[offset + (3 + j.val)] = .east := eq.trans letter
    simpa only [Nat.add_assoc] using atJ
  · have eq := read (3 + count) (by omega)
    have letter : core[3 + count]'(by omega) = right := by
      simp only [core, Nat.add_comm 3 count, List.getElem_cons_succ]
      simp [List.getElem_append_right (by simp : count ≥ (List.replicate count Junction.east).length)]
    have last : w[offset + 3 + count] = right := by simpa only [Nat.add_assoc] using eq.trans letter
    exact (congrArg Junction.switchWalls last).trans rightRay

end MapFolding.GluingCandidate
