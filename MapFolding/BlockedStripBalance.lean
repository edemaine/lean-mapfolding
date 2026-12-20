import MapFolding.DiagramStrip
import MapFolding.DiagramSlice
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

/-- A marker covered by a run is strictly between that run’s stations. -/
theorem Run.mark_inside_cover_of_check {runs : List Run} (checked : check runs = true)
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

private theorem visible_height_covers {runs : List Run} {low high : Run} {x : Nat}
    (seen : visible runs low high x = true) : low.height < high.height ∧ high.covers x = true := by
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at seen
  exact seen.1

private theorem absent_between_visible {runs : List Run} {low high r : Run} {x : Nat}
    (seen : visible runs low high x = true) (mem : r ∈ runs) (higher : low.height < r.height)
    (under : r.height < high.height) : r.covers x = false := by
  apply Bool.eq_false_iff.mpr
  intro cover
  have blocked : (runs.any fun u => low.height < u.height && u.height < high.height && u.covers x) = true :=
    List.any_eq_true.mpr ⟨r, mem, by simp [higher, under, cover]⟩
  simp [visible, blocked] at seen

private theorem Run.marks_x_nodup_of_check {runs : List Run} {r : Run}
    (checked : check runs = true) (mem : r ∈ runs) : (r.marks.map Prod.fst).Nodup := by
  have ordered := r.marks_increasing (List.all_eq_true.mp (ordered_of_check checked) r mem)
  have nd : (r.marksLeftToRight.map Prod.fst).Nodup := by
    have sorted : (r.marksLeftToRight.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr ordered
    exact sorted.nodup
  cases side : r.forward <;> simpa [Run.marksLeftToRight, side, List.map_reverse, List.nodup_reverse] using nd

/-- If the intervening segments that meet a covered gap lie entirely
in that gap, its balance can be read on a single lower run spanning
the gap. At each abscissa the highest matched marker contributes to
the first ceiling above it. -/
theorem gapBalance_eq_zero_of_contained_segments {runs : List Run} (checked : check runs = true)
    {top bottom : Run} (topMem : top ∈ runs) (bottomMem : bottom ∈ runs)
    (below : bottom.height < top.height) {lo hi : Nat} (seg : (lo,hi) ∈ top.segments)
    (bottomLeft : bottom.left ≤ lo) (bottomRight : hi ≤ bottom.right)
    (contained : ∀ u ∈ runs, bottom.height < u.height → u.height < top.height →
      ∀ a b, (a,b) ∈ u.segments → (∃ x, lo < x ∧ x < hi ∧ a < x ∧ x < b) → lo ≤ a ∧ b ≤ hi) :
    gapBalance lo hi bottom.marks = 0 := by
  classical
  let pieces := (runs.toFinset.sigma fun u => u.segments.toFinset).filter
    fun p => bottom.height < p.1.height ∧ p.1.height ≤ top.height ∧ lo ≤ p.2.1 ∧ p.2.2 ≤ hi
  let receives (p : Σ _u : Run, Nat × Nat) (m : Mark) (r : Run) : Prop :=
    m ∈ r.marks ∧ p.2.1 < m.1 ∧ m.1 < p.2.2 ∧ visible runs r p.1 m.1 = true
  have belongs {u : Run} {a b : Nat} :
      (⟨u,(a,b)⟩ : Σ _u : Run, Nat × Nat) ∈ pieces ↔
        u ∈ runs ∧ (a,b) ∈ u.segments ∧ bottom.height < u.height ∧ u.height ≤ top.height ∧ lo ≤ a ∧ b ≤ hi := by
    simp only [pieces, Finset.mem_filter, Finset.mem_sigma, List.mem_toFinset, and_assoc]
  have ordered (u : Run) (mem : u ∈ runs) := List.all_eq_true.mp (ordered_of_check checked) u mem
  have marksNodup (u : Run) (mem : u ∈ runs) : u.marks.Nodup :=
    (u.marks_x_nodup_of_check checked mem).of_map Prod.fst
  have topBounds := top.segment_endpoints_mem seg
  have cover {x : Nat} (left : lo ≤ x) (right : x ≤ hi) : top.covers x = true := by
    simp [Run.covers, (top.point_between_edges (ordered top topMem) topBounds.1).1.trans left,
      right.trans (top.point_between_edges (ordered top topMem) topBounds.2).2]
  have bottomCover {x : Nat} (left : lo ≤ x) (right : x ≤ hi) : bottom.covers x = true := by
    simp [Run.covers, bottomLeft.trans left, right.trans bottomRight]
  have memberBottom {p : Σ _u : Run, Nat × Nat} (pm : p ∈ pieces) {m : Mark} {r : Run}
      (rm : r ∈ runs) (seen : receives p m r) : m ∈ bottom.marks := by
    rcases p with ⟨u,a,b⟩
    obtain ⟨um, _, upper, _, low, high⟩ := belongs.mp pm
    obtain ⟨marked, left, right, visible⟩ := seen
    have inside := bottomCover (low.trans left.le) (right.le.trans high)
    rcases lt_trichotomy r.height bottom.height with earlier | same | later
    · exact False.elim (Bool.false_ne_true ((absent_between_visible visible bottomMem earlier upper).symm.trans inside))
    · have eq := List.inj_on_of_nodup_map (heights_nodup_of_check checked) rm bottomMem same
      exact eq ▸ marked
    · exact match_of_check checked rm bottomMem marked later inside
  let value (p : Σ _u : Run, Nat × Nat) (m : Mark) (r : Run) : Int :=
    if receives p m r then m.2.turn else 0
  have balanced (p : Σ _u : Run, Nat × Nat) (pm : p ∈ pieces) :
      (∑ m ∈ bottom.marks.toFinset, ∑ r ∈ runs.toFinset, value p m r) = 0 := by
    rcases p with ⟨u,a,b⟩
    obtain ⟨um, segment, under, _, low, high⟩ := belongs.mp pm
    have constrained : constrained runs u a b = true := (constrained_iff runs u a b).mpr
      (fun x left right => ⟨bottom, bottomMem, under, bottomLeft.trans (low.trans left), right.trans_le (high.trans bottomRight)⟩)
    have proof := balance_of_check checked um segment constrained
    rw [Finset.sum_comm]
    refine (Finset.sum_congr (g := fun r => balanceWhere
      (fun m => a < m.1 && m.1 < b && visible runs r u m.1) r.marks) rfl (fun r rm => ?_)).trans ?_
    · have share :
          bottom.marks.toFinset.filter (fun m => receives ⟨u,(a,b)⟩ m r) =
            r.marks.toFinset.filter (fun m => a < m.1 && m.1 < b && visible runs r u m.1) := by
        ext m
        simp only [Finset.mem_filter, List.mem_toFinset, receives, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, marked, l, h, v⟩
          exact ⟨marked, ⟨l,h⟩,v⟩
        · rintro ⟨marked, ⟨l,h⟩, v⟩
          exact ⟨memberBottom pm (List.mem_toFinset.mp rm) ⟨marked,l,h,v⟩, marked,l,h,v⟩
      dsimp only [value]
      rw [← Finset.sum_filter, share, Finset.sum_filter]
      exact (sum_balanceWhere (marksNodup r (List.mem_toFinset.mp rm)) _).symm
    · rwa [visibleBalance, ← List.sum_toFinset _ ((heights_nodup_of_check checked).of_map Run.height)] at proof
  have allocation (m : Mark) (mm : m ∈ bottom.marks) :
      (∑ p ∈ pieces, ∑ r ∈ runs.toFinset, value p m r) =
        if (lo < m.1 && m.1 < hi) then m.2.turn else 0 := by
    by_cases here : lo < m.1 ∧ m.1 < hi
    · let sources := runs.toFinset.filter fun r => r.height < top.height ∧ m ∈ r.marks
      have present : bottom ∈ sources :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr bottomMem, below, mm⟩
      obtain ⟨source, sourceMem, highest⟩ := Finset.exists_max_image sources Run.height ⟨bottom,present⟩
      obtain ⟨sm, sourceLow, marked⟩ := Finset.mem_filter.mp sourceMem
      have inRuns := List.mem_toFinset.mp sm
      have sourceAbove : bottom.height ≤ source.height := highest bottom present
      obtain ⟨hit, hitMem, hitHigh, sourceSeen, uniqueHit⟩ := existsUnique_visible_above checked
        topMem sourceLow (cover here.1.le here.2.le)
      have hitCovers := (visible_height_covers sourceSeen).2
      have xInside := source.mark_inside_cover_of_check checked inRuns hitMem marked hitCovers
      have absentPoint : m.1 ∉ hit.points := by
        intro point
        by_cases topHit : hit = top
        · exact (top.no_point_inside_segment (ordered top topMem) seg (topHit ▸ point)) here
        · obtain ⟨other, om, sameX⟩ := hit.marker_of_interior_point point xInside.1 xInside.2
          have high : hit.height < top.height := lt_of_le_of_ne hitHigh (fun eq =>
            topHit (List.inj_on_of_nodup_map (heights_nodup_of_check checked) hitMem topMem eq))
          have aboveB := sourceAbove.trans_lt (visible_height_covers sourceSeen).1
          have otherBottom := match_of_check checked hitMem bottomMem om aboveB
            (sameX.symm ▸ bottomCover here.1.le here.2.le)
          have eq := List.inj_on_of_nodup_map (bottom.marks_x_nodup_of_check checked bottomMem)
            otherBottom mm sameX
          have hitSource : hit ∈ sources := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hitMem, high, eq ▸ om⟩
          exact (visible_height_covers sourceSeen).1.not_ge (highest hit hitSource)
      obtain ⟨a,b,segment,left,right⟩ := hit.segment_covering_unit xInside.1.le xInside.2
      have strict : a < m.1 := lt_of_le_of_ne left
        (fun eq => absentPoint (eq ▸ (hit.segment_endpoints_mem segment).1))
      have range : lo ≤ a ∧ b ≤ hi := by
        by_cases topHit : hit = top
        · subst hit
          by_contra outside
          have different : (a,b) ≠ (lo,hi) := by
            rintro ⟨rfl,rfl⟩
            exact outside ⟨le_rfl,le_rfl⟩
          have apart := top.segments_separated (ordered top topMem) segment seg different
          rcases apart with small | large <;> omega
        · have high : hit.height < top.height := lt_of_le_of_ne hitHigh
            (fun eq => topHit (List.inj_on_of_nodup_map (heights_nodup_of_check checked) hitMem topMem eq))
          exact contained hit hitMem (sourceAbove.trans_lt (visible_height_covers sourceSeen).1) high a b
            segment ⟨m.1, here.1, here.2, strict, right⟩
      let chosen : Σ _u : Run, Nat × Nat := ⟨hit,(a,b)⟩
      have chosenMem : chosen ∈ pieces := belongs.mpr
        ⟨hitMem,segment,sourceAbove.trans_lt (visible_height_covers sourceSeen).1,hitHigh,range.1,range.2⟩
      have receivesChosen : receives chosen m source := ⟨marked,strict,right,sourceSeen⟩
      have only {p : Σ _u : Run, Nat × Nat} {r : Run} (pm : p ∈ pieces) (rm : r ∈ runs)
          (seen : receives p m r) : p = chosen ∧ r = source := by
        rcases p with ⟨u,l,h⟩
        obtain ⟨um, interval, _, hu, _, _⟩ := belongs.mp pm
        obtain ⟨ray, loM, hiM, vis⟩ := seen
        have rBelow := (visible_height_covers vis).1.trans_le hu
        have rs : r ∈ sources := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr rm, rBelow, ray⟩
        have sourceCovers : source.covers m.1 = true := by
          have inside := source.mark_inside (ordered source inRuns) marked
          simp [Run.covers, inside.1.le, inside.2.le]
        have cannotHaveMark : m ∉ u.marks := fun hm =>
          u.no_point_inside_segment (ordered u um) interval
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hm))) ⟨loM,hiM⟩
        have eqSource : r = source := by
          have le := highest r rs
          apply List.inj_on_of_nodup_map (heights_nodup_of_check checked) rm inRuns
          refine le.antisymm (Nat.le_of_not_gt fun lt => ?_)
          rcases lt_trichotomy source.height u.height with lower | equal | greater
          · exact Bool.false_ne_true ((absent_between_visible vis inRuns lt lower).symm.trans sourceCovers)
          · exact cannotHaveMark ((List.inj_on_of_nodup_map (heights_nodup_of_check checked) inRuns um equal) ▸ marked)
          · exact cannotHaveMark (match_of_check checked inRuns um marked greater (visible_height_covers vis).2)
        have eqRun : u = hit := uniqueHit u um (eqSource ▸ vis)
        subst u
        have sameSeg : (l,h) = (a,b) := by
          change l < m.1 at loM
          change m.1 < h at hiM
          by_contra different
          have apart := hit.segments_separated (ordered hit hitMem) interval segment different
          rcases apart with small | large <;> omega
        exact ⟨congrArg (fun s => (⟨hit,s⟩ : Σ _u : Run, Nat × Nat)) sameSeg, eqSource⟩
      rw [Finset.sum_eq_single_of_mem chosen chosenMem]
      · rw [Finset.sum_eq_single_of_mem source sm]
        · simp [value, receivesChosen, here.1, here.2]
        · intro r rm different
          exact ite_eq_right (fun received => different (only chosenMem (List.mem_toFinset.mp rm) received).2)
      · intro p pm different
        apply Finset.sum_eq_zero
        intro r rm
        exact ite_eq_right (fun received => different (only pm (List.mem_toFinset.mp rm) received).1)
    · have no : (lo < m.1 && m.1 < hi) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        exact here (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using yes)
      simp only [no, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero
      rintro ⟨u,a,b⟩ pm
      obtain ⟨_,_,_,_,left,right⟩ := belongs.mp pm
      apply Finset.sum_eq_zero
      intro r _
      exact ite_eq_right (fun received => here ⟨left.trans_lt received.2.1, received.2.2.1.trans_le right⟩)
  calc
    gapBalance lo hi bottom.marks =
        ∑ m ∈ bottom.marks.toFinset, if (lo < m.1 && m.1 < hi) then m.2.turn else 0 :=
      sum_balanceWhere (marksNodup bottom bottomMem) _
    _ = ∑ m ∈ bottom.marks.toFinset, ∑ p ∈ pieces, ∑ r ∈ runs.toFinset, value p m r :=
      Finset.sum_congr rfl fun m mm => (allocation m (List.mem_toFinset.mp mm)).symm
    _ = ∑ p ∈ pieces, ∑ m ∈ bottom.marks.toFinset, ∑ r ∈ runs.toFinset, value p m r := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero balanced

end MapFolding.RayDiagram
