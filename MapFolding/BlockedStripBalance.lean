import MapFolding.DiagramStrip
import MapFolding.VerticalContact
import MapFolding.RaySplice
import Mathlib.Tactic

/-! If an unmarked run hides rays inside a covered gap, its own
balance can account for those rays. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem Run.start_station_of_check {runs : List Run} (checked : check runs = true)
    {r : Run} (mem : r ∈ runs) : r.start ∈ stationAbscissas runs := by
  obtain ⟨pre, after, shape⟩ := List.append_of_mem mem
  cases pre with
  | nil => simp [shape, stationAbscissas]
  | cons h tl =>
    let prior := (h :: tl).getLast (by simp)
    have split : h :: tl = (h::tl).dropLast ++ [prior] := (List.dropLast_append_getLast (by simp)).symm
    have edge : (prior,r) ∈ runs.zip runs.tail := (adjacent_iff runs prior r).mpr
      ⟨(h::tl).dropLast, after, by rw [shape, split]; simp [List.append_assoc]⟩
    have atStart : prior.finish = r.start :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (joins_of_check checked edge)).1).1
    rw [← atStart, stationAbscissas]
    apply List.mem_append_right
    apply List.mem_map_of_mem
    rw [shape]
    exact List.mem_append_left _ (List.getLast_mem _)

private theorem Run.mark_inside_cover_of_check {runs : List Run} (checked : check runs = true)
    {r s : Run} (rMem : r ∈ runs) (sMem : s ∈ runs)
    {mark : Mark} (marked : mark ∈ r.marks) (cover : s.covers mark.1 = true) :
    s.left < mark.1 ∧ mark.1 < s.right := by
  have avoid := (RunConnections.of_check checked).marks r rMem mark marked
  have low : s.left ∈ stationAbscissas runs := by
    have finish : s.finish ∈ stationAbscissas runs := List.mem_append_right _ (List.mem_map_of_mem sMem)
    by_cases asc : s.start ≤ s.finish
    · simpa only [Run.left, Nat.min_eq_left asc] using s.start_station_of_check checked sMem
    · simpa only [Run.left, Nat.min_eq_right (Nat.le_of_not_ge asc)] using finish
  have high : s.right ∈ stationAbscissas runs := by
    have finish : s.finish ∈ stationAbscissas runs := List.mem_append_right _ (List.mem_map_of_mem sMem)
    by_cases asc : s.start ≤ s.finish
    · simpa only [Run.right, Nat.max_eq_right asc] using finish
    · simpa only [Run.right, Nat.max_eq_left (Nat.le_of_not_ge asc)] using s.start_station_of_check checked sMem
  have lower : s.left ≠ mark.1 := fun eq => avoid (eq ▸ low)
  have upper : mark.1 ≠ s.right := fun eq => avoid (eq.symm ▸ high)
  simp only [Run.covers, Bool.and_eq_true, decide_eq_true_eq] at cover
  exact ⟨lt_of_le_of_ne cover.1 lower, lt_of_le_of_ne cover.2 upper⟩

private theorem existsUnique_visible_above {runs : List Run} (checked : check runs = true)
    {bottom top : Run} (topMem : top ∈ runs) (below : bottom.height < top.height)
    {x : Nat} (topCover : top.covers x = true) :
    ∃ u ∈ runs, u.height ≤ top.height ∧ visible runs bottom u x = true ∧
      ∀ r ∈ runs, visible runs bottom r x = true → r = u := by
  let site := Site.finish {bottom with finish := x}
  have spec := site.above_spec runs
  cases eq : site.above runs with
  | none =>
    rw [eq] at spec
    exact False.elim (Bool.false_ne_true ((spec top topMem below).symm.trans topCover))
  | some u =>
    rw [eq] at spec
    obtain ⟨mem, low, cover, best⟩ := spec
    have high : u.height ≤ top.height := best top topMem below topCover
    have seen : visible runs bottom u x = true := by
      have noBetween :
          (runs.any fun r => bottom.height < r.height && r.height < u.height && r.covers x) = false := by
        apply List.any_eq_false.mpr
        intro r rm hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2.not_ge (best r rm hc.1.1 hc.2)
      have low' : bottom.height < u.height := low
      have cover' : u.covers x = true := cover
      simp [visible, low', cover', noBetween]
    refine ⟨u, mem, high, seen, ?_⟩
    intro r rm rv
    have props := rv
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at props
    have notBelow := best r rm props.1.1 props.1.2
    have notAbove : r.height ≤ u.height := by
      by_contra above
      have witness :
          (runs.any fun s => bottom.height < s.height && s.height < r.height && s.covers x) = true := by
        apply List.any_eq_true.mpr
        refine ⟨u, mem, ?_⟩
        have low' : bottom.height < u.height := low
        have cover' : u.covers x = true := cover
        simp [low', Nat.lt_of_not_ge above, cover']
      rw [witness] at props
      simp at props
    exact List.inj_on_of_nodup_map (heights_nodup_of_check checked) rm mem (Nat.le_antisymm notAbove notBelow)

private theorem sum_balanceWhere {marks : List Mark} (unique : marks.Nodup) (read : Mark → Bool) :
    balanceWhere read marks = ∑ m ∈ marks.toFinset, if read m then m.2.turn else 0 := by
  have list : balanceWhere read marks = (marks.map (fun m => if read m then m.2.turn else 0)).sum := by
    induction marks with
    | nil => rfl
    | cons a rest ih =>
      rw [List.map_cons, List.sum_cons, ← ih (List.nodup_cons.mp unique).2]
      by_cases seen : read a <;> simp [balanceWhere, seen, balance]
  rw [list, List.sum_toFinset _ unique]

private theorem sole_run_segment {r : Run} (noMarks : r.marks = []) :
    (r.left,r.right) ∈ r.segments := by
  have defn : r.points = [r.start,r.finish] := by simp [Run.points,noMarks]
  by_cases order : r.start < r.finish
  · simp [Run.segments, defn, Run.forward, order, Run.left, Run.right, Nat.min_eq_left order.le, Nat.max_eq_right order.le]
  · have le := Nat.le_of_not_gt order
    simp [Run.segments, defn, Run.forward, order, Run.left, Run.right, Nat.min_eq_right le, Nat.max_eq_left le]


/-- The bottom markers over a checked gap balance even if unmarked
runs hide some of them, provided each hiding run is contained in the
gap and the bottom run spans the gap. The hidden markers then belong
to other covered gaps whose balances are also zero. -/
theorem gapBalance_eq_zero_of_contained_unmarked_blockers {runs : List Run} (checked : check runs = true)
    {top bottom : Run} (topMem : top ∈ runs) (bottomMem : bottom ∈ runs)
    (below : bottom.height < top.height) {lo hi : Nat} (seg : (lo,hi) ∈ top.segments)
    (topLeft : top.left ≤ lo) (topRight : hi ≤ top.right)
    (bottomLeft : bottom.left ≤ lo) (bottomRight : hi ≤ bottom.right)
    (otherUnmarked : ∀ u ∈ runs, u.height < top.height → u ≠ bottom → u.marks = [])
    (contained : ∀ u ∈ runs, bottom.height < u.height → u.height < top.height →
      ∀ m ∈ bottom.marks, lo < m.1 → m.1 < hi → u.covers m.1 = true → lo ≤ u.left ∧ u.right ≤ hi) :
    gapBalance lo hi bottom.marks = 0 := by
  classical
  let read (u : Run) (m : Mark) : Bool :=
    lo < m.1 && m.1 < hi && u.height ≤ top.height && visible runs bottom u m.1
  have runNodup := (heights_nodup_of_check checked).of_map Run.height
  have sorted := bottom.marks_increasing (List.all_eq_true.mp (ordered_of_check checked) bottom bottomMem)
  have markNodup : bottom.marks.Nodup := by
    have nd := (sorted.imp (fun lt => fun eq => lt.ne (congrArg Prod.fst eq))).nodup
    cases dir : bottom.forward <;> simpa [Run.marksLeftToRight, dir] using nd
  have single {u : Run} (bound : u.height ≤ top.height) {a b : Nat} :
      visibleBalance runs u a b =
        balanceWhere (fun m => a < m.1 && m.1 < b && visible runs bottom u m.1) bottom.marks := by
    unfold visibleBalance
    rw [← List.sum_toFinset _ runNodup]
    rw [Finset.sum_eq_single_of_mem bottom (List.mem_toFinset.mpr bottomMem)]
    intro v vm diff
    by_cases lower : v.height < u.height
    · rw [otherUnmarked v (List.mem_toFinset.mp vm) (lower.trans_le bound) diff]
      rfl
    · simp [visible, lower, balanceWhere, balance]
  have group (u : Run) (inRuns : u ∈ runs) : balanceWhere (read u) bottom.marks = 0 := by
    by_cases reaches : ∃ m ∈ bottom.marks, read u m = true
    · obtain ⟨m, marked, seen⟩ := reaches
      have parts := seen
      simp only [read, Bool.and_eq_true, decide_eq_true_eq] at parts
      have ub := parts.1.2
      have vis := parts.2
      simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at vis
      have mid : lo < m.1 ∧ m.1 < hi := parts.1.1
      by_cases same : u = top
      · subst u
        have covered : constrained runs top lo hi = true := (constrained_iff runs top lo hi).mpr
          (fun x low high => ⟨bottom, bottomMem, below, bottomLeft.trans low, high.trans_le bottomRight⟩)
        simpa only [read, Nat.le_refl, decide_true, Bool.and_true, single (Nat.le_refl top.height)]
          using balance_of_check checked topMem seg covered
      · have low : u.height < top.height := lt_of_le_of_ne ub
          (fun eq => same (List.inj_on_of_nodup_map (heights_nodup_of_check checked) inRuns topMem eq))
        have inside := contained u inRuns vis.1.1 low m marked mid.1 mid.2 vis.1.2
        have covered : constrained runs u u.left u.right = true := (constrained_iff runs u _ _).mpr
          (fun x lowX highX => ⟨bottom, bottomMem, vis.1.1, bottomLeft.trans (inside.1.trans lowX),
            highX.trans_le (inside.2.trans bottomRight)⟩)
        have equation := balance_of_check checked inRuns
          (sole_run_segment (otherUnmarked u inRuns low (fun eq => vis.1.1.ne (congrArg Run.height eq).symm))) covered
        rw [single ub] at equation
        have sameFilter : bottom.marks.filter (read u) = bottom.marks.filter
            (fun m => u.left < m.1 && m.1 < u.right && visible runs bottom u m.1) := by
          apply List.filter_congr
          intro p pm
          by_cases visible : visible runs bottom u p.1 = true
          · have see := visible
            simp only [RayDiagram.visible, Bool.and_eq_true, decide_eq_true_eq] at see
            have strict := bottom.mark_inside_cover_of_check checked bottomMem inRuns pm see.1.2
            simp [read, visible, ub, strict.1, strict.2, inside.1.trans_lt strict.1, strict.2.trans_le inside.2]
          · have no := Bool.eq_false_iff.mpr visible
            simp [read, no]
        change balance ((bottom.marks.filter (read u)).map Prod.snd) = 0
        rw [sameFilter]
        exact equation
    · have empty : bottom.marks.filter (read u) = [] :=
        List.filter_eq_nil_iff.mpr (fun m mem seen => reaches ⟨m,mem,seen⟩)
      simp [balanceWhere, empty, balance]
  have allocated (m : Mark) :
      (∑ u ∈ runs.toFinset, if read u m then m.2.turn else 0) =
        if lo < m.1 && m.1 < hi then m.2.turn else 0 := by
    by_cases here : lo < m.1 ∧ m.1 < hi
    · have cover : top.covers m.1 = true := by
        simp [Run.covers, topLeft.trans here.1.le, here.2.le.trans topRight]
      obtain ⟨hit, mem, high, vis, only⟩ := existsUnique_visible_above checked topMem below cover
      rw [Finset.sum_eq_single_of_mem hit (List.mem_toFinset.mpr mem)]
      · simp [read, here.1, here.2, high, vis]
      · intro u um diff
        have invisible : visible runs bottom u m.1 = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => diff (only u (List.mem_toFinset.mp um) h)
        simp [read, invisible]
    · have no : (lo < m.1 && m.1 < hi) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        apply here
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using yes
      have erased : ∀ u, read u m = false := by intro u; simp [read, no]
      simp [no, erased]
  calc
    gapBalance lo hi bottom.marks =
        ∑ m ∈ bottom.marks.toFinset, if (lo < m.1 && m.1 < hi) then m.2.turn else 0 :=
      sum_balanceWhere markNodup _
    _ = ∑ m ∈ bottom.marks.toFinset, ∑ u ∈ runs.toFinset, if read u m then m.2.turn else 0 :=
      Finset.sum_congr rfl fun m _ => (allocated m).symm
    _ = ∑ u ∈ runs.toFinset, ∑ m ∈ bottom.marks.toFinset, if read u m then m.2.turn else 0 := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun u um =>
      (sum_balanceWhere markNodup (read u)).symm.trans (group u (List.mem_toFinset.mp um))

end MapFolding.RayDiagram
