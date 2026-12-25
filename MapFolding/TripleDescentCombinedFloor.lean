import MapFolding.ValleyThirdTurn
import MapFolding.ValleyCorrectness

/-! Construct checked drawings when an outer arm matches the visible rays from
two runs in a three-descent valley. -/

namespace MapFolding.RayDiagram
open RayMatching GluingCandidate

private theorem covers_of_inside_right {b c : Run}
    (span : b.left ≤ c.left ∧ c.right ≤ b.right) {x : Nat}
    (inner : c.covers x = true) : b.covers x = true := by
  have coord : c.left ≤ x ∧ x ≤ c.right := by simpa [Run.covers] using inner
  simp [Run.covers, span.1.trans coord.1, coord.2.trans span.2]

/-- A higher run hides a middle run and the part of the bottom run that
it covers. The visible balance adds the higher marks and uncovered lower marks. -/
private theorem visibleBalance_of_two_floors {b c d added : Run} {a z : Nat}
    (levels : d.height < c.height ∧ c.height < b.height ∧ b.height < added.height)
    (middle : b.left ≤ c.left ∧ c.right ≤ b.right)
    (orderedC : c.wellOrdered = true)
    (span : added.left ≤ a ∧ z ≤ added.right) :
    visibleBalance [b,c,d] added a z =
      gapBalance a z (b.marks ++ d.marks.filter (fun m => !b.covers m.1)) := by
  have seen (m : Mark) (left : a < m.1) (right : m.1 < z) : added.covers m.1 = true := by
    simp [Run.covers, span.1.trans left.le, right.le.trans span.2]
  let keep := fun m : Mark => a < m.1 && m.1 < z
  have visibleB : balanceWhere (fun m => keep m && visible [b,c,d] b added m.1) b.marks =
      balanceWhere keep b.marks := by
    unfold balanceWhere
    congr 2
    apply List.filter_congr
    intro m _
    by_cases ha : a < m.1 <;> by_cases hz : m.1 < z <;>
      simp [keep, ha, hz, visible, levels.2.1.not_gt, (levels.1.trans levels.2.1).not_gt, levels.2.2, seen]
  have invisibleC : balanceWhere (fun m => keep m && visible [b,c,d] c added m.1) c.marks = 0 := by
    unfold balanceWhere
    have none : c.marks.filter (fun m => keep m && visible [b,c,d] c added m.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      have inside := c.mark_inside orderedC hm
      have covered : b.covers m.1 = true :=
        covers_of_inside_right middle (by simp [Run.covers, inside.1.le, inside.2.le])
      simp [visible, levels.2.1, levels.2.2, covered]
    simp [none, balance]
  have visibleD : balanceWhere (fun m => keep m && visible [b,c,d] d added m.1) d.marks =
      balanceWhere keep (d.marks.filter (fun m => !b.covers m.1)) := by
    unfold balanceWhere
    rw [List.filter_filter]
    congr 2
    apply List.filter_congr
    intro m _
    by_cases covers : b.covers m.1 = true
    · simp [covers, visible, levels.1.trans levels.2.1, levels.2.2]
    · have noB : b.covers m.1 = false := Bool.eq_false_iff.mpr covers
      have noC : c.covers m.1 = false :=
        Bool.eq_false_iff.mpr fun hc => covers (covers_of_inside_right middle hc)
      by_cases ha : a < m.1 <;> by_cases hz : m.1 < z <;>
        simp [keep, ha, hz, visible, noB, noC, seen, (levels.1.trans levels.2.1).trans levels.2.2]
  have appendBalance : gapBalance a z (b.marks ++ d.marks.filter (fun m => !b.covers m.1)) =
      balanceWhere keep b.marks + balanceWhere keep (d.marks.filter (fun m => !b.covers m.1)) := by
    simp [gapBalance, balanceWhere, keep, List.filter_append, balance_append]
  rw [appendBalance]
  simp only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  change balanceWhere (fun m => keep m && visible [b,c,d] b added m.1) b.marks +
    (balanceWhere (fun m => keep m && visible [b,c,d] c added m.1) c.marks +
      balanceWhere (fun m => keep m && visible [b,c,d] d added m.1) d.marks) = _
  rw [visibleB, invisibleC, visibleD, Int.zero_add]

/-- Matching a visible mark on the highest lower run also matches it
on every lower run that covers it. Outside that span, only the bottom
run can supply a match. -/
private theorem checksAgainst_of_matching_two_floors {b c d added : Run}
    (valid : check [b,c,d] = true)
    (levels : d.height < c.height ∧ c.height < b.height ∧ b.height < added.height)
    (middle : b.left ≤ c.left ∧ c.right ≤ b.right)
    (ordered : added.wellOrdered = true)
    (matched : ∀ m ∈ added.marks, m ∈ b.marks ++ d.marks.filter (fun m => !b.covers m.1))
    (gaps : ∀ a z, (a,z) ∈ added.segments →
      gapBalance a z (b.marks ++ d.marks.filter (fun m => !b.covers m.1)) = 0) :
    ChecksAgainst added [b,c,d] := by
  have matchedOld := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  refine ⟨ordered, ?_, ?_⟩
  · intro m hm s hs covers
    rcases List.mem_append.mp (matched m hm) with onB | onD
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact onB
      · rcases List.mem_pair.mp hs with rfl | rfl
        · exact match_of_matchingRays matchedOld (by simp) (by simp) onB levels.2.1 covers
        · exact match_of_matchingRays matchedOld (by simp) (by simp) onB (levels.1.trans levels.2.1) covers
    · have ⟨md, absent⟩ := List.mem_filter.mp onD
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [covers] at absent
      · rcases List.mem_pair.mp hs with rfl | rfl
        · simp [covers_of_inside_right middle covers] at absent
        · exact md
  · intro a z gap _
    obtain ⟨ha, hz⟩ := Run.segment_endpoints_mem gap
    have orderedC := List.all_eq_true.mp (RunConditions.of_check valid).ordered c (by simp)
    rw [visibleBalance_of_two_floors levels middle orderedC
      ⟨(added.point_between_edges ordered ha).1, (added.point_between_edges ordered hz).2⟩]
    exact gaps a z gap

private theorem ordered_of_sorted_mark_bounds {r : Run}
    (wide : r.left < r.right)
    (sorted : r.marksLeftToRight.Pairwise (fun m p => m.1 < p.1))
    (bounds : ∀ m ∈ r.marksLeftToRight, r.left < m.1 ∧ m.1 < r.right) :
    r.wellOrdered = true := by
  have points : r.pointsLeftToRight.Pairwise (· < ·) := by
    rw [Run.pointsLeftToRight_eq, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, List.pairwise_map.mpr sorted, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with mark | endpoint
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mark
        exact (bounds m hm).1
      · exact (List.mem_singleton.mp endpoint).symm ▸ wide
    · intro x hx y hy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact (List.mem_singleton.mp hy).symm ▸ (bounds m hm).2
  apply List.all_eq_true.mpr
  intro p hp
  cases direction : r.forward
  · have rev : r.points.Pairwise (fun a b => b < a) :=
      List.pairwise_reverse.mp (by simpa [Run.pointsLeftToRight, direction] using points)
    simpa only [direction, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using
      rel_of_adjacent rev hp
  · have forward : r.points.Pairwise (· < ·) := by simpa [Run.pointsLeftToRight, direction] using points
    simpa only [direction, ↓reduceIte, decide_eq_true_eq] using rel_of_adjacent forward hp


private theorem exists_backwards_run_matching_prefix {lo hi height : Nat}
    {floor : List Mark} {rays retained : List Ray}
    (width : lo + 1 < hi) (startGrid : lo % 3 = 0) (endGrid : hi % 3 = 0)
    (sorted : floor.Pairwise (fun m p => m.1 < p.1))
    (bounds : ∀ m ∈ floor, lo < m.1 ∧ m.1 < hi ∧ m.1 % 3 = 0)
    (part : retained <+: floor.map Prod.snd) (fit : Arrangable 0 0 rays retained) :
    ∃ (start : Nat) (marks : List Mark),
      let added : Run := ⟨start, lo, height, marks⟩
      lo < start ∧ start < hi ∧ start % 3 ≠ 0 ∧ added.wellOrdered = true ∧
      marks.Sublist floor.reverse ∧ marks.map Prod.snd = rays.reverse ∧
      ∀ a b, (a,b) ∈ added.segments → gapBalance a b floor = 0 := by
  obtain ⟨skipped, parts⟩ := part
  obtain ⟨kept, discarded, splits, keptRead, _⟩ := List.map_eq_append_iff.mp parts.symm
  have pieces := List.pairwise_append.mp (splits ▸ sorted)
  obtain ⟨marks, read, sub, ends, between⟩ := fit.positioned kept keptRead pieces.1
  let cut := (discarded.head?.map Prod.fst).getD hi
  have boundsKeep (m : Mark) (mem : m ∈ kept) := bounds m (splits.symm ▸ List.mem_append_left _ mem)
  have limits : lo + 1 < cut ∧ cut ≤ hi ∧ cut % 3 = 0 ∧
      (∀ m ∈ kept, m.1 < cut - 1) ∧ ∀ m ∈ discarded, cut ≤ m.1 := by
    cases discarded with
    | nil =>
      have eq : cut = hi := by simp [cut]
      rw [eq]
      refine ⟨width, le_rfl, endGrid, ?_, by simp⟩
      intro m hm
      obtain ⟨_, below, grid⟩ := boundsKeep m hm
      omega
    | cons p following =>
      have eq : cut = p.1 := by simp [cut]
      rw [eq]
      have mem : p ∈ floor := splits.symm ▸ List.mem_append_right _ (by simp)
      obtain ⟨lower, upper, grid⟩ := bounds p mem
      refine ⟨by omega, upper.le, grid, ?_, ?_⟩
      · intro m hm
        have below := pieces.2.2 m hm p (by simp)
        have onGrid := (boundsKeep m hm).2.2
        omega
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | later
        · exact le_rfl
        · exact ((List.pairwise_cons.mp pieces.2.1).1 m later).le
  let added : Run := ⟨cut - 1, lo, height, marks.reverse⟩
  have wide : lo < cut - 1 := by have := limits.1; omega
  have back : added.forward = false := decide_eq_false wide.not_gt
  have left : added.left = lo := min_eq_right wide.le
  have right : added.right = cut - 1 := max_eq_left wide.le
  have orderedMarks : added.marksLeftToRight = marks := by
    simp [Run.marksLeftToRight, back, added]
  have inside (m : Mark) (mem : m ∈ kept) : added.left < m.1 ∧ m.1 < added.right := by
    rw [left, right]
    exact ⟨(boundsKeep m mem).1, limits.2.2.2.1 m mem⟩
  have ordered : added.wellOrdered = true :=
    ordered_of_sorted_mark_bounds (by simpa only [left, right] using wide)
      (orderedMarks.symm ▸ pieces.1.sublist sub)
      (fun m hm => inside m (sub.subset (orderedMarks ▸ hm)))
  have gaps (a b : Nat) (gap : (a,b) ∈ added.segments) :
      gapBalance a b floor = 0 := by
    have limit := (added.point_between_edges ordered (Run.segment_endpoints_mem gap).2).2
    have omitted : discarded.filter (fun m => a < m.1 && m.1 < b) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      have bound := limits.2.2.2.2 m hm
      rw [right] at limit
      simp [show ¬ m.1 < b by omega]
    have same : gapBalance a b floor = gapBalance a b kept := by
      rw [gapBalance, gapBalance, balanceWhere, balanceWhere, splits, List.filter_append, omitted, List.append_nil]
    rw [same]
    change (a,b) ∈ added.pointsLeftToRight.zip added.pointsLeftToRight.tail at gap
    rw [Run.pointsLeftToRight_eq, orderedMarks] at gap
    exact gapBalance_with_endpoints inside ends between (a,b) gap
  refine ⟨cut - 1, marks.reverse, wide, by have := limits.2.1; omega, ?_, ordered,
    (splits.symm ▸ List.sublist_append_of_sublist_left sub).reverse, ?_, gaps⟩
  · have := limits.2.2.1
    omega
  · simpa only [List.map_reverse] using congrArg List.reverse read

/-- The starting roof has all its rays before the lower turn.
The bottom run starts beneath the middle run, then extends beyond both. -/
private theorem check_three_run_floor {v u t : Nat} (vPositive : 0 < v)
    (inside : v < u) (beyond : u < t)
    (earlier upper lower tail : List Mark)
    (sortE : earlier.Pairwise (fun m n => m.1 < n.1))
    (sortL : lower.Pairwise (fun m n => m.1 < n.1))
    (sortT : tail.Pairwise (fun m n => m.1 < n.1))
    (early : ∀ m ∈ earlier, 0 < m.1 ∧ m.1 < v)
    (low : ∀ m ∈ lower, v < m.1 ∧ m.1 < u)
    (late : ∀ m ∈ tail, u < m.1 ∧ m.1 < t)
    (sub : upper.Sublist lower)
    (ends : BoundaryBalances 0 0 upper lower)
    (gaps : ∀ p ∈ upper.zip upper.tail, gapBalance p.1.1 p.2.1 lower = 0) :
    check [⟨0, u, 2, earlier⟩, ⟨u, v, 1, upper.reverse⟩, ⟨v, t, 0, lower ++ tail⟩] = true := by
  let b : Run := ⟨0, u, 2, earlier⟩
  let c : Run := ⟨u, v, 1, upper.reverse⟩
  let d : Run := ⟨v, t, 0, lower ++ tail⟩
  let runs := [b,c,d]
  change check runs = true
  have bt : 0 < u := vPositive.trans inside
  have dt : v < t := inside.trans beyond
  have dirB : b.forward = true := decide_eq_true bt
  have dirC : c.forward = false := decide_eq_false inside.not_gt
  have dirD : d.forward = true := decide_eq_true dt
  have bL : b.left = 0 := min_eq_left bt.le
  have bR : b.right = u := max_eq_right bt.le
  have cL : c.left = v := min_eq_right inside.le
  have cR : c.right = u := max_eq_left inside.le
  have dL : d.left = v := min_eq_left dt.le
  have dR : d.right = t := max_eq_right dt.le
  have cMarks : c.marksLeftToRight = upper := by simp [Run.marksLeftToRight, dirC, c]
  have orderB : b.wellOrdered = true := by
    apply ordered_of_sorted_mark_bounds
    · simpa only [bL, bR] using bt
    · simpa only [Run.marksLeftToRight, dirB, ↓reduceIte] using sortE
    · intro m hm
      rw [bL,bR]
      have pt := early m (by simpa [Run.marksLeftToRight, dirB, b] using hm)
      exact ⟨pt.1, pt.2.trans inside⟩
  have orderC : c.wellOrdered = true := by
    apply ordered_of_sorted_mark_bounds
    · simpa only [cL, cR] using inside
    · rw [cMarks]
      exact sortL.sublist sub
    · intro m hm
      rw [cL,cR]
      exact low m (sub.subset (cMarks ▸ hm))
  have orderD : d.wellOrdered = true := by
    apply ordered_of_sorted_mark_bounds
    · simpa only [dL,dR] using dt
    · simp only [Run.marksLeftToRight, dirD, ↓reduceIte, d]
      exact List.pairwise_append.mpr
        ⟨sortL, sortT, fun m hm n hn => (low m hm).2.trans (late n hn).1⟩
    · intro m hm
      rw [dL,dR]
      have mem : m ∈ lower ++ tail := by simpa [Run.marksLeftToRight, dirD, d] using hm
      rcases List.mem_append.mp mem with onL | onT
      · exact ⟨(low m onL).1, (low m onL).2.trans beyond⟩
      · exact ⟨inside.trans (late m onT).1, (late m onT).2⟩
  have bEmptyGap (a z : Nat) (gap : (a,z) ∈ b.segments) : a < v := by
    have member := (Run.segment_endpoints_mem gap).1
    change a ∈ (0 :: earlier.map Prod.fst) ++ [u] at member
    rcases List.mem_append.mp member with mark | terminal
    · rcases List.mem_cons.mp mark with rfl | found
      · exact vPositive
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp found
        exact (early m hm).2
    · have eq := List.mem_singleton.mp terminal
      have rising := b.segment_lt orderB gap
      have bound := (b.point_between_edges orderB (Run.segment_endpoints_mem gap).2).2
      rw [bR] at bound
      omega
  have balancedC (a z : Nat) (gap : (a,z) ∈ c.segments) : visibleBalance [d] c a z = 0 := by
    have limits : c.left ≤ a ∧ z ≤ c.right := ⟨(c.point_between_edges orderC (Run.segment_endpoints_mem gap).1).1,
      (c.point_between_edges orderC (Run.segment_endpoints_mem gap).2).2⟩
    have included (m : Mark) (left : a < m.1) (right : m.1 < z) : c.covers m.1 = true := by
      exact by simp [Run.covers, limits.1.trans left.le, right.le.trans limits.2]
    have seen : visibleBalance [d] c a z = gapBalance a z (lower ++ tail) := by
      simp only [visibleBalance, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      unfold balanceWhere gapBalance
      simp only [balanceWhere,d]
      congr 2
      apply List.filter_congr
      intro m _
      by_cases lo : a < m.1 <;> by_cases hi : m.1 < z <;>
        simp [lo, hi, visible, c, included]
    rw [seen]
    have none : tail.filter (fun m => a < m.1 && m.1 < z) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      have below := limits.2
      rw [cR] at below
      have after := (late m hm).1
      simp [show ¬ m.1 < z by omega]
    rw [gapBalance, balanceWhere, List.filter_append, none, List.append_nil]
    change (a,z) ∈ c.pointsLeftToRight.zip c.pointsLeftToRight.tail at gap
    rw [Run.pointsLeftToRight_eq, cMarks, cL, cR] at gap
    exact gapBalance_with_endpoints low ends gaps (a,z) gap
  have conditions : RunConditions runs := by
    apply (RunConditions.iff_checks_against_lower _).mpr
    refine ⟨by change ([2,1,0] : List Nat).Nodup; decide, ?_⟩
    intro r mem
    change r ∈ [b,c,d] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · change ChecksAgainst b [c,d]
      refine ⟨orderB, ?_, ?_⟩
      · intro m hm s sm covers
        have near := (early m hm).2
        rcases List.mem_pair.mp sm with rfl | rfl
        · simp [Run.covers, cL, near.not_ge] at covers
        · simp [Run.covers, dL, near.not_ge] at covers
      · intro a z gap covered
        obtain ⟨s, sm, _, left, _⟩ :=
          (constrained_iff [c,d] b a z).mp covered a le_rfl (b.segment_lt orderB gap)
        have near := bEmptyGap a z gap
        rcases List.mem_pair.mp sm with rfl | rfl
        · exact (near.not_ge (cL ▸ left)).elim
        · exact (near.not_ge (dL ▸ left)).elim
    · rcases List.mem_pair.mp mem with rfl | rfl
      · change ChecksAgainst c [d]
        refine ⟨orderC, ?_, fun a z gap _ => balancedC a z gap⟩
        intro m hm s sm _
        obtain rfl := List.mem_singleton.mp sm
        exact List.mem_append_left _ (sub.subset (List.mem_reverse.mp hm))
      · change ChecksAgainst d []
        exact ⟨orderD, by simp, by simp [visibleBalance]⟩
  have path : RunConnections runs := by
    refine ⟨?_, ?_, ?_⟩
    · change ([0,u,v,t] : List Nat).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨bt.ne, vPositive.ne, (bt.trans beyond).ne⟩, ⟨inside.ne.symm, beyond.ne⟩, dt.ne, by simp⟩
    · intro a z mem
      change (a,z) ∈ [(b,c),(c,d)] at mem
      rcases List.mem_pair.mp mem with same | same
      · cases same
        simp [runs, joins, b, c, d, dirB, dirC]
      · cases same
        simp [runs, joins, b, c, d, dirC, dirD]
    · intro r rm m hm station
      change m.1 ∈ [0,u,v,t] at station
      simp only [List.mem_cons, List.not_mem_nil, or_false] at station
      change r ∈ [b,c,d] at rm
      rcases List.mem_cons.mp rm with rfl | rm
      · have near := early m hm
        omega
      · rcases List.mem_pair.mp rm with rfl | rfl
        · have near := low m (sub.subset (List.mem_reverse.mp hm))
          omega
        · rcases List.mem_append.mp hm with base | extra
          · have near := low m base
            omega
          · have near := late m extra
            omega
  exact path.check conditions dirB

private theorem mark_point (s : Run) (m : Mark) (mem : m ∈ s.marks) : m.1 ∈ s.points :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mem))

private theorem positioned_combined_floor {b c d : Run}
    (valid : check [b,c,d] = true) (forwardB : b.forward = true) (forwardD : d.forward = true)
    (bottom : b.left ≤ d.left) (endBeyond : b.right < d.finish)
    (grid : ∀ s ∈ [b,c,d], ∀ x ∈ s.points, x % 3 = 0) :
    let floor := b.marks ++ d.marks.filter (fun m => !b.covers m.1)
    floor.Pairwise (fun m q => m.1 < q.1) ∧
    (∀ m ∈ floor, b.start < m.1 ∧ m.1 < d.finish ∧ m.1 % 3 = 0) ∧
    b.start % 3 = 0 ∧ d.finish % 3 = 0 ∧ b.start + 1 < d.finish := by
  let visibleBottom := d.marks.filter (fun m => !b.covers m.1)
  have beforeB : b.left = b.start := Nat.min_eq_left (of_decide_eq_true forwardB).le
  have endD : d.right = d.finish := Nat.max_eq_right (of_decide_eq_true forwardD).le
  have oldOrdered := List.all_eq_true.mp (RunConditions.of_check valid).ordered
  have orderB := oldOrdered b (by simp)
  have orderD := oldOrdered d (by simp)
  have bottomBeyond (m : Mark) (mem : m ∈ visibleBottom) : b.right < m.1 := by
    have ⟨md, hidden⟩ := List.mem_filter.mp mem
    have inside := d.mark_inside orderD md
    have start := bottom.trans inside.1.le
    simp [Run.covers, start] at hidden
    exact hidden
  have sortB : b.marks.Pairwise (fun m q => m.1 < q.1) := by
    simpa [Run.marksLeftToRight, forwardB] using b.marks_increasing orderB
  have sortD : d.marks.Pairwise (fun m q => m.1 < q.1) := by
    simpa [Run.marksLeftToRight, forwardD] using d.marks_increasing orderD
  have sorted : (b.marks ++ visibleBottom).Pairwise (fun m q => m.1 < q.1) := by
    apply List.pairwise_append.mpr
    exact ⟨sortB, sortD.sublist List.filter_sublist, fun m hm q hq =>
      ((b.mark_inside orderB hm).2.trans (bottomBeyond q hq))⟩
  have loGrid := grid b (by simp) b.start (by simp [Run.points])
  have hiGrid := grid d (by simp) d.finish (by simp [Run.points])
  have width : b.start + 1 < d.finish := by
    have lo : b.start ≤ b.right := Nat.le_max_left _ _
    omega
  have bounds (m : Mark) (mem : m ∈ b.marks ++ visibleBottom) :
      b.start < m.1 ∧ m.1 < d.finish ∧ m.1 % 3 = 0 := by
    rcases List.mem_append.mp mem with inB | inD
    · have inside := b.mark_inside orderB inB
      exact ⟨beforeB ▸ inside.1, inside.2.trans endBeyond, grid b (by simp) m.1 (mark_point b m inB)⟩
    · have atD := (List.mem_filter.mp inD).1
      have inside := d.mark_inside orderD atD
      exact ⟨(Nat.le_max_left b.start b.finish).trans_lt (bottomBeyond m inD),
        endD ▸ inside.2, grid d (by simp) m.1 (mark_point d m atD)⟩
  exact ⟨sorted, bounds, loGrid, hiGrid, width⟩

/-- After three descending runs, a final ascent can match the first
run and the rays on the bottom run beyond the first run's span. -/
private theorem exists_check_append_over_two_floors {b c d : Run}
    (valid : check [b,c,d] = true) (levels : d.height < c.height ∧ c.height < b.height)
    (forwardB : b.forward = true) (forwardD : d.forward = true)
    (middle : b.left ≤ c.left ∧ c.right ≤ b.right) (bottom : b.left ≤ d.left)
    (endBeyond : b.right < d.finish)
    (grid : ∀ s ∈ [b,c,d], ∀ x ∈ s.points, x % 3 = 0)
    {rays suffix : List Ray}
    (part : suffix <:+ (b.marks ++ d.marks.filter (fun m => !b.covers m.1)).map Prod.snd)
    (fit : Arrangable 0 0 rays suffix) :
    ∃ added : Run, check ([b,c,d] ++ [added]) = true ∧
      word ([b,c,d] ++ [added]) = word [b,c,d] ++ [Junction.west] ++
        rays.reverse.map (fun r => if r = .north then Junction.north else .south) ∧
      b.start < added.left := by
  let visibleBottom := d.marks.filter (fun m => !b.covers m.1)
  obtain ⟨sorted, bounds, loGrid, hiGrid, width⟩ :=
    positioned_combined_floor valid forwardB forwardD bottom endBeyond grid
  obtain ⟨stop, marks, lo, hi, offGrid, addedOrdered, sub, labels, gaps⟩ :=
    exists_reversed_run_matching_suffix (height := b.height + 1)
      width loGrid hiGrid sorted bounds part fit
  let added : Run := ⟨d.finish, stop, b.height + 1, marks⟩
  have addedBack : added.forward = false := decide_eq_false hi.not_gt
  have addedLeft : added.left = stop := Nat.min_eq_right hi.le
  have finishOffGrid : added.finish % 3 ≠ 0 := offGrid
  have checks := checksAgainst_of_matching_two_floors valid
    ⟨levels.1, levels.2, Nat.lt_succ_self b.height⟩ middle addedOrdered
    (fun m hm => List.mem_reverse.mp (sub.subset hm)) gaps
  have highest (s : Run) (mem : s ∈ [b,c,d]) : s.height < added.height := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Nat.lt_succ_self _
    · exact levels.2.trans (Nat.lt_succ_self _)
    · exact (levels.1.trans levels.2).trans (Nat.lt_succ_self _)
  have clear (s : Run) (mem : s ∈ [b,c,d]) (above : d.height < s.height) : s.covers d.finish = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · simp [Run.covers, endBeyond.not_ge]
    · simp [Run.covers, (middle.2.trans_lt endBeyond).not_ge]
    · exact ((lt_irrefl _) above).elim
  have fresh : added.finish ∉ stationAbscissas [b,c,d] := by
    intro mem
    apply finishOffGrid
    simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.map_cons, List.map_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with eq | eq | eq | eq
    · exact eq.symm ▸ loGrid
    · exact eq.symm ▸ grid b (by simp) b.finish (by simp [Run.points])
    · exact eq.symm ▸ grid c (by simp) c.finish (by simp [Run.points])
    · exact eq.symm ▸ hiGrid
  have clearMarks (s : Run) (mem : s ∈ [b,c,d]) (m : Mark) (hm : m ∈ s.marks) :
      m.1 ≠ added.finish := fun eq => finishOffGrid (eq ▸ grid s mem m.1 (mark_point s m hm))
  have origin (m : Mark) (hm : m ∈ added.marks) : ∃ s ∈ [b,c,d], m ∈ s.marks := by
    rcases List.mem_append.mp (List.mem_reverse.mp (sub.subset hm)) with onB | onD
    · exact ⟨b, by simp, onB⟩
    · exact ⟨d, by simp, (List.mem_filter.mp onD).1⟩
  have checked := check_snoc_above_all_of_clear_join (past := [b,c]) valid highest clear
    rfl (by simp [addedBack, forwardD]) fresh clearMarks origin checks
  refine ⟨added, checked, ?_, by rw [addedLeft]; exact lo⟩
  rw [show [b,c,d] = [b,c] ++ [d] from rfl, word_snoc_run]
  have higher : ¬ added.height < d.height := (highest d (by simp)).not_gt
  have spelled := congrArg (List.map (fun r => if r = .north then Junction.north else Junction.south))
    labels
  simpa only [higher, ↓reduceIte, added, List.map_map, Function.comp_def, List.append_assoc,
    List.cons_append, List.nil_append] using
    congrArg (fun labels => word [b,c,d] ++ Junction.west :: labels) spelled

private theorem spaced_mark_positions (start : Nat) (rays : List Ray) :
    ∃ marks : List Mark, marks.map Prod.snd = rays ∧
      marks.Pairwise (fun p q => p.1 < q.1) ∧
      ∀ m ∈ marks, 3 * start ≤ m.1 ∧ m.1 < 3 * (start + rays.length) ∧ m.1 % 3 = 0 := by
  obtain ⟨read, sorted, bounds⟩ := ascendingValleyMarks_data start rays
  let liftMark := fun m : Mark => (3 * m.1, m.2)
  refine ⟨(ascendingValleyMarks start rays).map liftMark, ?_, ?_, ?_⟩
  · simpa only [List.map_map, liftMark, Function.comp_def] using read
  · apply List.pairwise_map.mpr
    exact sorted.imp (fun h => by change 3 * _ < 3 * _; omega)
  · intro m hm
    obtain ⟨k, here, rfl⟩ := List.mem_map.mp hm
    have loc := bounds k here
    dsimp [liftMark]
    omega

open GluingCandidate in
/-- A three-run descent followed by an ascent can use a combined
floor, consisting of the outer descent and the exposed tail of the
bottom run. Its initial endpoint stays at the left extreme. -/
private structure ThreeRunFloor (earlier middle lower tail : List Ray) where
  b : Run
  c : Run
  d : Run
  checked : check [b,c,d] = true
  levels : d.height < c.height ∧ c.height < b.height
  forwardB : b.forward = true
  forwardD : d.forward = true
  middleInside : b.left ≤ c.left ∧ c.right ≤ b.right
  bottomStartsLater : b.start < d.left
  middleStartsLater : b.start < c.left
  bottomFinishesBeyond : b.right < d.finish
  grid : ∀ s ∈ [b,c,d], ∀ x ∈ s.points, x % 3 = 0
  combined : (b.marks ++ d.marks.filter (fun m => !b.covers m.1)).map Prod.snd = earlier ++ tail
  read : word [b,c,d] = valleyLabels earlier ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
    valleyLabels (lower ++ tail)

private theorem exists_checked_three_run_floor (earlier middle lower tail : List Ray)
    (centerMatch : Arrangable 0 0 middle.reverse lower) :
    Nonempty (ThreeRunFloor earlier middle lower tail) := by
  let v := 3 * (earlier.length + 1)
  let u := 3 * (earlier.length + lower.length + 2)
  let t := 3 * (earlier.length + lower.length + tail.length + 3)
  have positive : 0 < v := by dsimp [v]; omega
  have vu : v < u := by dsimp [v,u]; omega
  have ut : u < t := by dsimp [u,t]; omega
  obtain ⟨earlierMarks, earlierRead, earlierOrder, earlierBounds⟩ := spaced_mark_positions 1 earlier
  obtain ⟨lowerMarks, lowerRead, lowerOrder, lowerBounds⟩ :=
    spaced_mark_positions (earlier.length + 2) lower
  obtain ⟨tailMarks, tailRead, tailOrder, tailBounds⟩ :=
    spaced_mark_positions (earlier.length + lower.length + 3) tail
  obtain ⟨middleMarks, middleRead, sub, start, gaps⟩ := centerMatch.positioned lowerMarks lowerRead lowerOrder
  have early (p : Mark) (mem : p ∈ earlierMarks) : 0 < p.1 ∧ p.1 < v := by
    have b := earlierBounds p mem
    dsimp [v]
    omega
  have under (p : Mark) (mem : p ∈ lowerMarks) : v < p.1 ∧ p.1 < u := by
    have b := lowerBounds p mem
    dsimp [v,u]
    omega
  have late (p : Mark) (mem : p ∈ tailMarks) : u < p.1 ∧ p.1 < t := by
    have b := tailBounds p mem
    dsimp [u,t]
    omega
  let b : Run := ⟨0, u, 2, earlierMarks⟩
  let c : Run := ⟨u, v, 1, middleMarks.reverse⟩
  let d : Run := ⟨v, t, 0, lowerMarks ++ tailMarks⟩
  have checked : check [b,c,d] = true :=
    check_three_run_floor positive vu ut _ _ _ _ earlierOrder lowerOrder tailOrder early under late sub start gaps
  have bt : 0 < u := positive.trans vu
  have dt : v < t := vu.trans ut
  have bL : b.left = 0 := min_eq_left bt.le
  have bR : b.right = u := max_eq_right bt.le
  have cL : c.left = v := min_eq_right vu.le
  have cR : c.right = u := max_eq_left vu.le
  have dL : d.left = v := min_eq_left dt.le
  have gridMark (s : Run) (mem : s ∈ [b,c,d]) (m : Mark) (hm : m ∈ s.marks) : m.1 % 3 = 0 := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (earlierBounds m hm).2.2
    · rcases List.mem_pair.mp mem with rfl | rfl
      · exact (lowerBounds m (sub.subset (List.mem_reverse.mp hm))).2.2
      · rcases List.mem_append.mp hm with lower | tail
        · exact (lowerBounds m lower).2.2
        · exact (tailBounds m tail).2.2
  have grid (s : Run) (mem : s ∈ [b,c,d]) (x : Nat) (atPoint : x ∈ s.points) : x % 3 = 0 := by
    change x ∈ (s.start :: s.marks.map Prod.fst) ++ [s.finish] at atPoint
    rcases List.mem_append.mp atPoint with first | last
    · rcases List.mem_cons.mp first with rfl | marker
      · rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · rcases List.mem_pair.mp mem with rfl | rfl <;> simp [c,d,v,u]
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp marker
        exact gridMark s mem m hm
    · obtain rfl := List.mem_singleton.mp last
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [b,u]
      · rcases List.mem_pair.mp mem with rfl | rfl <;> simp [c,d,v,t]
  have exposed : d.marks.filter (fun m => !b.covers m.1) = tailMarks := by
    change (lowerMarks ++ tailMarks).filter _ = _
    rw [List.filter_append,
      List.filter_eq_nil_iff.mpr (fun m hm => by
        have loc := under m hm
        simp [Run.covers, bL,bR, loc.2.le]),
      List.filter_eq_self.mpr (fun m hm => by
        have loc := late m hm
        simp [Run.covers, bL,bR, loc.1.not_ge]), List.nil_append]
  have combined : (b.marks ++ d.marks.filter (fun m => !b.covers m.1)).map Prod.snd = earlier ++ tail := by
    rw [exposed, List.map_append, show b.marks = earlierMarks from rfl, earlierRead, tailRead]
  have cRead : c.marks.map Prod.snd = middle := by
    change middleMarks.reverse.map Prod.snd = middle
    rw [List.map_reverse,middleRead,List.reverse_reverse]
  have dRead : d.marks.map Prod.snd = lower ++ tail := by
    change (lowerMarks ++ tailMarks).map Prod.snd = _
    rw [List.map_append, lowerRead, tailRead]
  have old : word [b,c,d] =
      valleyLabels earlier ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) := by
    let spelling := fun m : Mark => if m.2 = Ray.north then Junction.north else Junction.south
    change earlierMarks.map spelling ++ [Junction.east] ++
      (c.marks.map spelling ++ [Junction.east] ++ (d.marks.map spelling ++ [] ++ [])) = _
    simp only [List.append_nil]
    simpa only [spelling, valleyLabels, List.map_map, Function.comp_def, List.append_assoc] using
      congrArg₂ (fun l r => l ++ [Junction.east] ++ r)
        (congrArg (List.map (fun m => if m = Ray.north then Junction.north else .south)) earlierRead)
        (congrArg₂ (fun l r => l ++ [Junction.east] ++ r)
          (congrArg (List.map (fun m => if m = Ray.north then Junction.north else .south)) cRead)
          (congrArg (List.map (fun m => if m = Ray.north then Junction.north else .south)) dRead))
  exact ⟨⟨b, c, d, checked, by change 0 < (1 : Nat) ∧ 1 < 2; decide, decide_eq_true bt, decide_eq_true dt,
    ⟨by rw [bL,cL]; exact Nat.zero_le _, by rw [cR,bR]⟩,
    by simpa only [dL,b] using positive, by simpa only [cL,b] using positive,
    by simpa only [bR] using ut, grid, combined, old⟩⟩

private theorem exists_checked_two_floor_valley
    (earlier middle lower tail final : List Ray)
    (centerMatch : Arrangable 0 0 middle.reverse lower)
    {kept : List Ray} (part : kept <:+ earlier ++ tail)
    (endMatch : Arrangable 0 0 final.reverse kept) :
    ∃ (head : Run) (rest : List Run), check (head :: rest) = true ∧
      word (head :: rest) = valleyLabels earlier ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
        valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final ∧
      ∀ s ∈ rest, head.start < s.left := by
  obtain ⟨floor⟩ := exists_checked_three_run_floor earlier middle lower tail centerMatch
  obtain ⟨b, c, d, checked, levels, forwardB, forwardD, middleInside, bottomStartsLater,
    middleStartsLater, bottomFinishesBeyond, grid, combined, old⟩ := floor
  have bL : b.left = b.start := min_eq_left (of_decide_eq_true forwardB).le
  obtain ⟨added, ready, wordRead, left⟩ := exists_check_append_over_two_floors checked
    levels forwardB forwardD middleInside (bL.symm ▸ bottomStartsLater.le)
    bottomFinishesBeyond grid (combined.symm ▸ part) endMatch
  refine ⟨b, [c,d,added], ready, ?_, ?_⟩
  · rw [show b :: [c,d,added] = [b,c,d] ++ [added] from rfl, wordRead, old]
    simp only [List.reverse_reverse, valleyLabels, List.append_assoc]
  · intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact middleStartsLater
    · exact bottomStartsLater
    · exact left

private theorem conditions_cons_highest {floor : List Run} {added : Run}
    (old : RunConditions floor) (higher : ∀ s ∈ floor, s.height < added.height)
    (checks : ChecksAgainst added floor) : RunConditions (added :: floor) := by
  obtain ⟨distinct, known⟩ := (RunConditions.iff_checks_against_lower _).mp old
  apply (RunConditions.iff_checks_against_lower _).mpr
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, distinct⟩
    intro mem
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp mem
    exact (higher s hs).ne eq
  · intro s mem
    rcases List.mem_cons.mp mem with same | hs
    · subst s
      have lower : belowHeight (added :: floor) added.height = floor := by
        simp only [belowHeight, List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr (fun r hr => decide_eq_true (higher r hr))
      exact lower.symm ▸ checks
    · have lower : belowHeight (added :: floor) s.height = belowHeight floor s.height := by
        simp [belowHeight, (higher s hs).not_gt]
      exact lower.symm ▸ known s hs

private theorem connections_cons_highest {first added : Run} {rest : List Run}
    (old : RunConnections (first :: rest))
    (highest : ∀ s ∈ rest, s.height < first.height)
    (higher : first.height < added.height)
    (joined : added.finish = first.start) (opposite : added.forward = !first.forward)
    (fresh : added.start ∉ stationAbscissas (first :: rest))
    (distinct : ∀ s ∈ first :: rest, ∀ m ∈ s.marks, m.1 ≠ added.start)
    (origin : ∀ m ∈ added.marks, ∃ s ∈ first :: rest, m ∈ s.marks) :
    RunConnections (added :: first :: rest) := by
  have top (s : Run) (mem : s ∈ first :: rest) : s.height < added.height := by
    rcases List.mem_cons.mp mem with rfl | hs
    · exact higher
    · exact (highest s hs).trans higher
  have stations : stationAbscissas (added :: first :: rest) =
      added.start :: stationAbscissas (first :: rest) := by
    simp [stationAbscissas, joined]
  refine ⟨by rw [stations, List.nodup_cons]; exact ⟨fresh, old.stations⟩, ?_, ?_⟩
  · intro a b edge
    change (a,b) ∈ (added,first) :: ((first :: rest).zip (first :: rest).tail) at edge
    rcases List.mem_cons.mp edge with same | former
    · cases same
      simp only [joins, joined, opposite, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
      constructor
      · cases first.forward <;> rfl
      · apply List.all_eq_true.mpr
        intro s mem
        have noBetween : ¬ (first.height < s.height ∧ s.height < added.height) := by
          rcases List.mem_cons.mp mem with rfl | mem
          · simp
          · rcases List.mem_cons.mp mem with rfl | tail
            · simp
            · exact fun h => (highest s tail).not_gt h.1
        simp [min_eq_right higher.le, max_eq_left higher.le, noBetween]
    · have bounds := List.of_mem_zip former
      have lowA := top a bounds.1
      have lowB := top b (List.mem_of_mem_tail bounds.2)
      have high : ¬ added.height < max a.height b.height := (max_lt lowA lowB).not_gt
      simpa only [joins, List.all_cons, high, and_false, decide_false, Bool.false_and, Bool.not_false,
        Bool.true_and] using old.connectors a b former
  · intro s mem m marker
    rw [stations, List.mem_cons]
    rcases List.mem_cons.mp mem with rfl | keep
    · obtain ⟨host, hs, atHost⟩ := origin m marker
      exact not_or.mpr ⟨distinct host hs m atHost, old.marks host hs m atHost⟩
    · exact not_or.mpr ⟨distinct s keep m marker, old.marks s keep m marker⟩

private theorem exists_checked_three_descents_with_matched_opening
    (left earlier middle lower tail : List Ray)
    (centerMatch : Arrangable 0 0 middle.reverse lower)
    {retained : List Ray} (part : retained <+: earlier ++ tail)
    (opening : Arrangable 0 0 left.reverse retained) :
    ∃ (before : List Run) (last : Run), check (before ++ [last]) = true ∧
      word (before ++ [last]) = valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
        valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ∧
      ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨floor⟩ := exists_checked_three_run_floor earlier middle lower tail centerMatch
  obtain ⟨b, c, d, checked, levels, forwardB, forwardD, middleInside, bottomStartsLater,
    _, bottomFinishesBeyond, grid, combined, read⟩ := floor
  have bL : b.left = b.start := min_eq_left (of_decide_eq_true forwardB).le
  have dR : d.right = d.finish := max_eq_right (of_decide_eq_true forwardD).le
  obtain ⟨sorted, bounds, loGrid, hiGrid, width⟩ := positioned_combined_floor
    checked forwardB forwardD (bL.symm ▸ bottomStartsLater.le) bottomFinishesBeyond grid
  obtain ⟨start, marks, lo, hi, offGrid, ordered, subset, labels, gaps⟩ :=
    exists_backwards_run_matching_prefix (height := b.height + 1)
      width loGrid hiGrid sorted bounds (combined.symm ▸ part) opening
  let added : Run := ⟨start, b.start, b.height + 1, marks⟩
  have addedBack : added.forward = false := decide_eq_false lo.not_gt
  have addedRight : added.right = start := max_eq_left lo.le
  have bottomCover (s : Run) (mem : s ∈ [added,b,c]) : s.right < d.finish := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact addedRight.symm ▸ hi
    · rcases List.mem_pair.mp mem with rfl | rfl
      · exact bottomFinishesBeyond
      · exact middleInside.2.trans_lt bottomFinishesBeyond
  have origin (m : Mark) (mem : m ∈ added.marks) : ∃ s ∈ [b,c,d], m ∈ s.marks := by
    rcases List.mem_append.mp (List.mem_reverse.mp (subset.subset mem)) with inB | inD
    · exact ⟨b, by simp, inB⟩
    · exact ⟨d, by simp, (List.mem_filter.mp inD).1⟩
  have startOffGrid : added.start % 3 ≠ 0 := offGrid
  have fresh : added.start ∉ stationAbscissas [b,c,d] := by
    intro mem
    apply startOffGrid
    simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.map_cons, List.map_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with eq | eq | eq | eq
    · exact eq.symm ▸ loGrid
    · exact eq.symm ▸ grid b (by simp) b.finish (by simp [Run.points])
    · exact eq.symm ▸ grid c (by simp) c.finish (by simp [Run.points])
    · exact eq.symm ▸ hiGrid
  have clearMarks (s : Run) (mem : s ∈ [b,c,d]) (m : Mark) (hm : m ∈ s.marks) :
      m.1 ≠ added.start := fun eq => startOffGrid (eq ▸ grid s mem m.1 (mark_point s m hm))
  have highest (s : Run) (mem : s ∈ [c,d]) : s.height < b.height := by
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact levels.2
    · exact levels.1.trans levels.2
  have top (s : Run) (mem : s ∈ [b,c,d]) : s.height < added.height := by
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact Nat.lt_succ_self _
    · exact (highest s inTail).trans (Nat.lt_succ_self _)
  have checks := checksAgainst_of_matching_two_floors checked
    ⟨levels.1, levels.2, Nat.lt_succ_self b.height⟩ middleInside ordered
    (fun m hm => List.mem_reverse.mp (subset.subset hm)) gaps
  have path := connections_cons_highest (RunConnections.of_check checked) highest
    (Nat.lt_succ_self b.height) rfl (by simp [addedBack, forwardB]) fresh clearMarks origin
  have conditions := conditions_cons_highest (RunConditions.of_check checked) top checks
  have ends (s : Run) (mem : s ∈ [added,b,c,d]) : s.right ≤ d.finish := by
    rcases List.mem_append.mp (show s ∈ [added,b,c] ++ [d] from mem) with early | late
    · exact (bottomCover s early).le
    · obtain rfl := List.mem_singleton.mp late
      exact dR.le
  have within (s : Run) (mem : s ∈ [added,b,c,d]) (x : Nat) (point : x ∈ s.points) : x ≤ d.finish :=
    ((s.point_between_edges (List.all_eq_true.mp conditions.ordered s mem) point).2).trans (ends s mem)
  let reflect := Run.reindex (fun x => d.finish - x) id
  have valid : check ([added,b,c,d].map reflect) = true :=
    check_reflect_horizontal_of_left_heading within path conditions (by simp) addedBack
  refine ⟨[added,b,c].map reflect, reflect d, valid, ?_, ?_⟩
  · rw [show List.map reflect [added,b,c] ++ [reflect d] = [added,b,c,d].map reflect from rfl,
      word_reflect_horizontal [added,b,c,d] d.finish]
    have tag : added.marks.map (fun m => if m.2 = Ray.north then Junction.north else .south) =
        valleyLabels left := by
      have lbl : added.marks.map Prod.snd = left := by simpa only [List.reverse_reverse] using labels
      simpa only [valleyLabels, List.map_map, Function.comp_def] using
        congrArg (List.map (fun (r : Ray) => if r = .north then Junction.north else .south)) lbl
    change added.marks.map _ ++ [if b.height < added.height then Junction.east else .west] ++ word [b,c,d] = _
    simp only [tag, show b.height < added.height from Nat.lt_succ_self b.height, ↓reduceIte, read, List.append_assoc]
  · have back : (reflect d).forward = false := by
      change decide (d.finish - d.start < d.finish - d.finish) = false
      simp
    intro s mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    simp only [back, Bool.false_eq_true, ↓reduceIte]
    change d.finish - d.finish < min (d.finish - r.start) (d.finish - r.finish)
    have inside := bottomCover r hr
    have a : r.start < d.finish := (Nat.le_max_left _ _).trans_lt inside
    have b : r.finish < d.finish := (Nat.le_max_right _ _).trans_lt inside
    exact lt_min (by omega) (by omega)

end MapFolding.RayDiagram

namespace MapFolding.GluingCandidate
open RayMatching RayDiagram

private theorem reverseWord_valleyLabels (rays : List Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro r _
  cases r <;> rfl

theorem solveWordCached_of_combined_triple_descent_floor
    (left earlier middle lower tail final : List Ray)
    (centerMatch : Arrangable 0 0 middle.reverse lower)
    {net : Int} (endMatch : Arrangable 0 net final (tail.reverse ++ earlier.reverse)) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
      valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final) = true := by
  let suffix := valleyLabels earlier ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
    valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final
  let target := (valleyLabels left ++ [Junction.east]) ++ suffix
  suffices solveWordCached target = true by
    simpa only [target,suffix,List.append_assoc] using this
  obtain ⟨kept, reversePart, bounded⟩ := endMatch.reverse_matches_suffix
  have part : kept <:+ earlier ++ tail := by
    simpa only [List.reverse_append, List.reverse_reverse] using reversePart
  obtain ⟨head, rest, checked, wordRead, leftmost⟩ :=
    exists_checked_two_floor_valley earlier middle lower tail final centerMatch part bounded
  have shape : word (head :: rest) = suffix := wordRead
  have heading : head.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true, List.head?_cons, Option.map_some, Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  obtain ⟨pre, tip, valid, read, outside⟩ :=
    exists_check_reverseWord_of_extreme_start (RunConnections.of_check checked)
      (RunConditions.of_check checked) (by simpa only [heading, ↓reduceIte] using leftmost)
  let continuation := [Junction.west] ++ valleyLabels left.reverse
  have noEast : .east ∉ continuation := by
    intro mem
    rcases List.mem_cons.mp mem with eq | atRay
    · cases eq
    · obtain ⟨r, _, eq⟩ := List.mem_map.mp atRay
      cases r <;> cases eq
  obtain ⟨past, stop, good, read', _⟩ :=
    check_append_no_east_of_extreme_finish valid outside continuation noEast
  have finalRead : word (past ++ [stop]) = reverseWord target := by
    rw [read', read, shape]
    simp only [target, continuation, reverseWord_append, reverseWord_valleyLabels,
      show reverseWord [Junction.east] = [Junction.west] from rfl, List.append_assoc]
  rw [← solveWordCached_reverseWord target]
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨past ++ [stop], finalRead, good⟩


/-- The opening ray run can match across the two visible runs in the
descending prefix, leaving its bottom endpoint available for an ascent. -/
theorem solveWordCached_of_combined_triple_descent_opening
    (left earlier middle lower tail final : List Ray)
    (centerMatch : Arrangable 0 0 middle.reverse lower)
    {net : Int} (opening : Arrangable 0 net left.reverse (earlier ++ tail)) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
      valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final) = true := by
  have cut : ∃ retained, retained <+: earlier ++ tail ∧ Arrangable 0 0 left.reverse retained := by
    by_cases empty : left = []
    · exact ⟨[], ⟨earlier ++ tail, by simp⟩, by simp [empty]; exact .done rfl⟩
    · obtain ⟨before, ray, after, split, fit⟩ := opening.prefix_ending_at_match (by simpa using empty)
      exact ⟨before ++ [ray], ⟨after, split.symm⟩, fit⟩
  obtain ⟨retained, part, fit⟩ := cut
  obtain ⟨pre, last, checked, read, outside⟩ :=
    exists_checked_three_descents_with_matched_opening left earlier middle lower tail centerMatch part fit
  have noEast : .east ∉ [Junction.west] ++ valleyLabels final := by
    simp only [List.singleton_append, List.mem_cons, reduceCtorEq, false_or, valleyLabels]
    rintro mem
    obtain ⟨r, _, eq⟩ := List.mem_map.mp mem
    cases r <;> cases eq
  obtain ⟨before, ending, good, wordRead, _⟩ :=
    check_append_no_east_of_extreme_finish checked outside ([Junction.west] ++ valleyLabels final) noEast
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨before ++ [ending], by simpa only [read, List.append_assoc] using wordRead, good⟩

/-- Three descents followed by an ascent, with one outer arm matching the
exposed rays of the first and third runs of the valley. The middle run
matches the prefix of the third run. -/
def CombinedTripleDescentFloor (w : List Junction) : Prop :=
  ∃ left earlier middle lower tail final : List Ray,
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
      valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final ∧
    Arrangable 0 0 middle.reverse lower ∧
    ((∃ net, Arrangable 0 net left.reverse (earlier ++ tail)) ∨
      ∃ net, Arrangable 0 net final (tail.reverse ++ earlier.reverse))

theorem CombinedTripleDescentFloor.accepted {w : List Junction}
    (floor : CombinedTripleDescentFloor w) : solveWordCached w = true := by
  obtain ⟨left, earlier, middle, lower, tail, final, rfl, center, ⟨_, opening⟩ | ⟨_, closing⟩⟩ := floor
  · exact solveWordCached_of_combined_triple_descent_opening left earlier middle lower tail final center opening
  · exact solveWordCached_of_combined_triple_descent_floor left earlier middle lower tail final center closing

/-- One way to obtain the combined match is to contract the middle run
and the prefix it matches into a shorter, foldable two-turn valley. -/
theorem solveWordCached_of_contracted_triple_descent_valley (first : Bool)
    (left earlier middle lower tail final : List Ray)
    (hasLeft : left ≠ []) (hasFinal : final ≠ [])
    (center : Arrangable 0 0 middle.reverse lower)
    (folded : FlatFoldable (Assignment.fromJunctions first
      (valleyLabels left ++ [Junction.east] ++ valleyLabels (earlier ++ tail) ++
        [Junction.west] ++ valleyLabels final).get)) :
    solveWordCached (valleyLabels left ++ [Junction.east] ++ valleyLabels earlier ++ [Junction.east] ++
      valleyLabels middle ++ [Junction.east] ++ valleyLabels (lower ++ tail) ++ [Junction.west] ++ valleyLabels final) = true := by
  have accepted := solveWordCached_complete_of_valley first left (earlier ++ tail) final hasLeft hasFinal folded
  rcases (solveWordCached_iff_arrangable_valley left (earlier ++ tail) final hasLeft hasFinal).mp accepted with
    ⟨_, opening⟩ | ⟨_, closing⟩
  · exact solveWordCached_of_combined_triple_descent_opening left earlier middle lower tail final center opening
  · apply solveWordCached_of_combined_triple_descent_floor left earlier middle lower tail final center
    simpa only [List.reverse_append] using closing

theorem CombinedTripleDescentFloor.accepted_either_direction {w : List Junction}
    (floor : CombinedTripleDescentFloor w ∨ CombinedTripleDescentFloor (reverseWord w)) :
    solveWordCached w = true := by
  rcases floor with direct | reverse
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact reverse.accepted

end MapFolding.GluingCandidate
