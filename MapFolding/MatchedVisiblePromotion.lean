import MapFolding.VisibleRaySequence

/-! Restore rays matched against the visible sequence of a covered gap. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem gapBalance_visible_perm {runs : List Run} {r : Run} {lo hi : Nat}
    {bottom : List Mark} (represents : bottom.Perm (visibleMarks runs r lo hi))
    {a b : Nat} (left : lo ≤ a) (right : b ≤ hi) :
    gapBalance a b bottom = visibleBalance runs r a b := by
  have weigh (marks : List Mark) : balance (marks.map Prod.snd) = (marks.map fun m => m.2.turn).sum := by
    induction marks with
    | nil => rfl
    | cons m tail ih => simp only [List.map_cons,List.sum_cons,balance,ih]
  let keep := fun m : Mark => a < m.1 && m.1 < b
  have restricted : (visibleMarks runs r lo hi).filter keep = visibleMarks runs r a b := by
    simp only [visibleMarks,List.filter_flatMap,List.filter_filter]
    apply List.flatMap_congr
    intro s _
    apply List.filter_congr
    intro m _
    apply Bool.eq_iff_iff.mpr
    simp only [keep,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨bounds,_,sees⟩ => ⟨bounds,sees⟩,fun ⟨⟨aLt,bGt⟩,sees⟩ =>
      ⟨⟨aLt,bGt⟩,⟨left.trans_lt aLt,bGt.trans_le right⟩,sees⟩⟩
  rw [← balance_visibleMarks]
  change balance ((bottom.filter keep).map Prod.snd) = _
  rw [weigh,weigh]
  exact (((represents.filter keep).trans (List.Perm.of_eq restricted)).map (fun m => m.2.turn)).sum_eq

private theorem adjacent_mark_pair_of_clear {marks : List Mark}
    (sorted : marks.Pairwise fun m n => m.1 < n.1)
    {m n : Mark} (memM : m ∈ marks) (memN : n ∈ marks) (order : m.1 < n.1)
    (clear : ∀ p ∈ marks, ¬ (m.1 < p.1 ∧ p.1 < n.1)) :
    (m,n) ∈ marks.zip marks.tail := by
  induction marks with
  | nil => simp at memM
  | cons head tail ih =>
    cases tail with
    | nil => simp_all
    | cons next rest =>
      obtain ⟨first,tailOrder⟩ := List.pairwise_cons.mp sorted
      have nTail := (List.mem_cons.mp memN).resolve_left (fun eq => by
        subst n
        rcases List.mem_cons.mp memM with rfl | later
        · exact (Nat.lt_irrefl _) order
        · exact order.not_gt (first _ later))
      change (m,n) ∈ (head,next) :: (next :: rest).zip rest
      rcases List.mem_cons.mp memM with rfl | mTail
      · rcases List.mem_cons.mp nTail with rfl | nRest
        · exact List.mem_cons_self
        · exact (clear next (by simp) ⟨first _ List.mem_cons_self,
            (List.pairwise_cons.mp tailOrder).1 _ nRest⟩).elim
      · exact List.mem_cons_of_mem _ (ih tailOrder mTail nTail (fun p mem => clear p (List.mem_cons_of_mem _ mem)))

/-- A chosen subsequence, in traversal order, whose omitted visible
rays balance before, after and between the chosen rays. -/
def VisibleRayPlacement (runs : List Run) (r : Run) (lo hi : Nat) (added : List Mark) : Prop :=
  let visible := visibleInTraversalOrder runs r lo hi
  let bottom := if r.forward then visible else visible.reverse
  let chosen := if r.forward then added else added.reverse
  added ≠ [] ∧ added.Sublist visible ∧ BoundaryBalances 0 0 chosen bottom ∧
    ∀ pair ∈ chosen.zip chosen.tail, gapBalance pair.1.1 pair.2.1 bottom = 0

/-- Realize an arranged ray word by choosing visible markers. -/
theorem exists_visible_ray_placement {runs : List Run} (checked : check runs = true)
    (r : Run) (lo hi : Nat) {rays : List Ray} (nonempty : rays ≠ [])
    (fit : Arrangable 0 0 rays ((visibleInTraversalOrder runs r lo hi).map Prod.snd)) :
    ∃ added : List Mark, added.map Prod.snd = rays ∧ VisibleRayPlacement runs r lo hi added := by
  let visible := visibleInTraversalOrder runs r lo hi
  let bottom := if r.forward then visible else visible.reverse
  let top := if r.forward then rays else rays.reverse
  have visibleSorted := sorted_visibleInTraversalOrder checked r lo hi
  have sorted : bottom.Pairwise fun m n => m.1 < n.1 := by
    cases dir : r.forward <;>
      simpa only [bottom,dir,ite_true,ite_false,Bool.false_eq_true,List.pairwise_reverse] using visibleSorted
  have matched : Arrangable 0 0 top (bottom.map Prod.snd) := by
    cases dir : r.forward
    · simpa only [bottom,top,dir,ite_false,Bool.false_eq_true,List.map_reverse,Int.neg_zero] using fit.reverse
    · simpa only [bottom,top,dir,ite_true] using fit
  obtain ⟨chosen,colors,sub,ends,internal⟩ := matched.positioned bottom rfl sorted
  let added := if r.forward then chosen else chosen.reverse
  have addedColors : added.map Prod.snd = rays := by
    cases dir : r.forward
    · simp only [added,top,dir,Bool.false_eq_true,ite_false,List.map_reverse] at colors ⊢
      rw [colors,List.reverse_reverse]
    · simpa only [added,top,dir,ite_true] using colors
  have addedNonempty : added ≠ [] := by
    intro empty
    exact nonempty (by simpa only [empty,List.map_nil] using addedColors.symm)
  refine ⟨added,addedColors,addedNonempty,?_,?_,?_⟩
  · cases dir : r.forward
    · simpa only [added,bottom,dir,Bool.false_eq_true,ite_false,List.reverse_reverse] using sub.reverse
    · simpa only [added,bottom,dir,ite_true] using sub
  · change BoundaryBalances 0 0 (if r.forward then added else added.reverse) bottom
    cases dir : r.forward <;>
      simpa only [added,dir,Bool.false_eq_true,ite_true,ite_false,List.reverse_reverse] using ends
  · change ∀ pair ∈ (if r.forward then added else added.reverse).zip
      (if r.forward then added else added.reverse).tail, gapBalance pair.1.1 pair.2.1 bottom = 0
    cases dir : r.forward <;>
      simpa only [added,dir,Bool.false_eq_true,ite_true,ite_false,List.reverse_reverse] using internal

/-- A chosen balanced placement preserves the checker exactly when
its contributions to other covered segments balance. -/
theorem check_promote_visible_ray_placement_iff {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true) (pre added post : List Mark)
    (read : r.marks = pre ++ post)
    (placed : let g := r.gapBetweenMarks pre post
      VisibleRayPlacement (past ++ r :: future) r g.1 g.2 added) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true ↔
      PromotionBalanceAbove (past ++ r :: future) r added := by
  let runs := past ++ r :: future
  let g := r.gapBetweenMarks pre post
  let visible := visibleInTraversalOrder runs r g.1 g.2
  let bottom := if r.forward then visible else visible.reverse
  let chosen := if r.forward then added else added.reverse
  obtain ⟨nonempty,addedSub,ends,internal⟩ := placed
  change added.Sublist visible at addedSub
  change BoundaryBalances 0 0 chosen bottom at ends
  change ∀ pair ∈ chosen.zip chosen.tail, gapBalance pair.1.1 pair.2.1 bottom = 0 at internal
  have sub : chosen.Sublist bottom := by
    cases dir : r.forward
    · simpa only [chosen,bottom,dir,Bool.false_eq_true,ite_false] using addedSub.reverse
    · simpa only [chosen,bottom,dir,ite_true] using addedSub
  have chosenNonempty : chosen ≠ [] := by
    intro empty
    apply nonempty
    cases dir : r.forward
    · simpa only [chosen,dir,Bool.false_eq_true,ite_false,List.reverse_reverse,List.reverse_nil] using
        congrArg List.reverse empty
    · simpa only [chosen,dir,ite_true] using empty
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  have visibleSorted := sorted_visibleInTraversalOrder checked r g.1 g.2
  have sorted : bottom.Pairwise fun m n => m.1 < n.1 := by
    cases dir : r.forward <;>
      simpa only [bottom,dir,ite_true,ite_false,Bool.false_eq_true,List.pairwise_reverse] using visibleSorted
  have visiblePerm : visible.Perm (visibleMarks runs r g.1 g.2) := List.mergeSort_perm _ _
  have represents : bottom.Perm (visibleMarks runs r g.1 g.2) := by
    cases dir : r.forward
    · simpa only [bottom,dir,Bool.false_eq_true,ite_false] using (List.reverse_perm visible).trans visiblePerm
    · simpa only [bottom,dir,ite_true] using visiblePerm
  have chosenSorted := sorted.sublist sub
  have addedSorted := visibleSorted.sublist addedSub
  have inside (m : Mark) (mem : m ∈ added) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨s,sm,mark,left,right,sees⟩ := mem_visibleInTraversalOrder.mp (addedSub.subset mem)
    exact ⟨left,right⟩
  obtain ⟨oldGap,newOrder⟩ := r.insert_betweenMarks_order pre added post read ordered inside addedSorted
  refine check_promote_visible_marks_in_gap_iff_balance_above checked pre added post read newOrder oldGap inside
    (fun m mem => mem_visibleInTraversalOrder.mp (addedSub.subset mem)) ?_
  dsimp only
  intro a b seg loA bHi _
  change g.1 ≤ a at loA
  change b ≤ g.2 at bHi
  let extended := {r with marks := pre ++ added ++ post}
  have width := extended.segment_lt newOrder seg
  have atChosen (m : Mark) (mem : m ∈ chosen) : m.1 ∈ extended.points := by
    have keep : m ∈ added := by
      cases dir : r.forward <;> simpa only [chosen,dir,ite_true,ite_false,Bool.false_eq_true,List.mem_reverse] using mem
    unfold extended Run.points
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ keep))))
  have inBottom {m : Mark} (mem : m ∈ bottom) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨s,sm,mark,left,right,sees⟩ := mem_visibleInTraversalOrder.mp
      (visiblePerm.mem_iff.mpr (represents.mem_iff.mp mem))
    exact ⟨left,right⟩
  have mayUse {p : Nat} (mem : p ∈ extended.points) (l : g.1 ≤ p) (h : p ≤ g.2) :
      p = g.1 ∨ p = g.2 ∨ ∃ m ∈ chosen, m.1 = p := by
    by_cases addedPoint : p ∈ added.map Prod.fst
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp addedPoint
      have take : m ∈ chosen := by
        cases dir : r.forward <;> simpa only [chosen,dir,ite_true,ite_false,Bool.false_eq_true,List.mem_reverse] using hm
      exact Or.inr (Or.inr ⟨m,take,rfl⟩)
    · have oldPoint : p ∈ r.points := by
        simp only [extended,Run.points,read,List.mem_append,List.mem_cons,List.map_append] at mem ⊢
        tauto
      exact (or_iff_not_imp_left.mpr fun ne => Or.inl (by
        have outside : ¬ (g.1 < p ∧ p < g.2) := r.no_point_inside_segment ordered oldGap oldPoint
        omega))
  have endpoints := Run.segment_endpoints_mem seg
  have atA : a = g.1 ∨ ∃ m ∈ chosen, m.1 = a :=
    (mayUse endpoints.1 loA (width.le.trans bHi)).elim Or.inl
      (fun casesA => Or.inr (casesA.resolve_left (fun eq => by omega)))
  have atB : b = g.2 ∨ ∃ m ∈ chosen, m.1 = b :=
    ((mayUse endpoints.2 (loA.trans width.le) bHi).resolve_left (fun eq => by omega))
  rw [← gapBalance_visible_perm represents loA bHi]
  rcases atA with rfl | ⟨m,hm,rfl⟩
  · rcases atB with rfl | ⟨n,hn,rfl⟩
    · obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ chosenNonempty
      exact (extended.no_point_inside_segment newOrder seg (atChosen m hm) (inBottom (sub.subset hm))).elim
    · cases spell : chosen with
      | nil => exact (chosenNonempty spell).elim
      | cons first tail =>
        have firstMem : first ∈ chosen := by simp [spell]
        have firstIn := inBottom (sub.subset firstMem)
        have firstAt : first.1 = n.1 := by
          rw [spell] at hn chosenSorted
          rcases List.mem_cons.mp hn with rfl | later
          · rfl
          · exact (extended.no_point_inside_segment newOrder seg (atChosen first firstMem)
              ⟨firstIn.1,(List.pairwise_cons.mp chosenSorted).1 _ later⟩).elim
        have leadingZero : leading chosen bottom = 0 := by
          rw [spell] at ends ⊢
          exact ends.1
        rw [spell] at leadingZero
        rw [leading,firstAt] at leadingZero
        have filterEq : bottom.filter (fun p => g.1 < p.1 && p.1 < n.1) =
            bottom.filter (fun p => p.1 < n.1) := by
          apply List.filter_congr
          intro p pm
          simp only [(inBottom pm).1,decide_true,Bool.true_and]
        simpa only [gapBalance,balanceWhere,filterEq] using leadingZero
  · rcases atB with rfl | ⟨n,hn,rfl⟩
    · let last := chosen.getLast chosenNonempty
      have lastMem : last ∈ chosen := List.getLast_mem chosenNonempty
      have lastIn := inBottom (sub.subset lastMem)
      have spell : chosen = chosen.dropLast ++ [last] := (List.dropLast_append_getLast chosenNonempty).symm
      have lastAt : m.1 = last.1 := by
        rw [spell] at hm chosenSorted
        rcases List.mem_append.mp hm with before | lastHit
        · exact (extended.no_point_inside_segment newOrder seg (atChosen last lastMem)
            ⟨(List.pairwise_append.mp chosenSorted).2.2 m before last (by simp),lastIn.2⟩).elim
        · rw [List.mem_singleton.mp lastHit]
      have trailingZero : trailing chosen bottom = 0 := by
        have notEmpty : chosen.isEmpty = false := List.isEmpty_eq_false_iff.mpr chosenNonempty
        simp only [BoundaryBalances,notEmpty,Bool.false_eq_true,ite_false] at ends
        exact ends.2
      unfold trailing at trailingZero
      have atLast : chosen.getLast? = some last := List.getLast?_eq_some_getLast chosenNonempty
      rw [atLast] at trailingZero
      dsimp only at trailingZero
      rw [← lastAt] at trailingZero
      have filterEq : bottom.filter (fun p => m.1 < p.1 && p.1 < g.2) =
          bottom.filter (fun p => m.1 < p.1) := by
        apply List.filter_congr
        intro p pm
        simp only [(inBottom pm).2,decide_true,Bool.and_true]
      simpa only [gapBalance,balanceWhere,filterEq] using trailingZero
    · exact internal (m,n) (adjacent_mark_pair_of_clear chosenSorted hm hn width
        (fun p pm => extended.no_point_inside_segment newOrder seg (atChosen p pm)))

/-- An arranged sequence of chosen visible markers can be promoted
whenever its contributions to other covered segments balance. -/
theorem check_promote_visible_ray_placement {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true) (pre added post : List Mark)
    (read : r.marks = pre ++ post)
    (placed : let g := r.gapBetweenMarks pre post
      VisibleRayPlacement (past ++ r :: future) r g.1 g.2 added)
    (balanceAbove : PromotionBalanceAbove (past ++ r :: future) r added) :
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  exact (check_promote_visible_ray_placement_iff checked pre added post read placed).mpr balanceAbove

/-- In an endpoint-free gap, an arranged subset of a balanced
covered gap preserves the balances above it. -/
theorem VisibleRayPlacement.balance_above_of_clear_gap {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true) (pre added post : List Mark)
    (read : r.marks = pre ++ post)
    (placed : let g := r.gapBetweenMarks pre post
      VisibleRayPlacement (past ++ r :: future) r g.1 g.2 added)
    (covered : let g := r.gapBetweenMarks pre post
      constrained (past ++ r :: future) r g.1 g.2 = true)
    (fit : let g := r.gapBetweenMarks pre post
      Arrangable 0 0 (added.map Prod.snd) ((visibleInTraversalOrder (past ++ r :: future) r g.1 g.2).map Prod.snd))
    (upperEnds : let g := r.gapBetweenMarks pre post
      ∀ s ∈ past ++ r :: future, r.height < s.height →
        ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2)) :
    PromotionBalanceAbove (past ++ r :: future) r added := by
  let runs := past ++ r :: future
  let g := r.gapBetweenMarks pre post
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  have addedSub : added.Sublist (visibleInTraversalOrder runs r g.1 g.2) := placed.2.1
  have inside (m : Mark) (mem : m ∈ added) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨s,sm,mark,left,right,sees⟩ := mem_visibleInTraversalOrder.mp (addedSub.subset mem)
    exact ⟨left,right⟩
  have addedSorted := (sorted_visibleInTraversalOrder checked r g.1 g.2).sublist addedSub
  have oldGap := (r.insert_betweenMarks_order pre added post read ordered inside addedSorted).1
  have zero := (balance_visibleInTraversalOrder runs r g.1 g.2).trans (balance_of_check checked rMem oldGap covered)
  have balanced : balance (added.map Prod.snd) = 0 := by
    have total : balance ((visibleInTraversalOrder runs r g.1 g.2).map Prod.snd) =
        0 + balance (added.map Prod.snd) + 0 := fit.total_balance
    rw [zero,Int.zero_add,Int.add_zero] at total
    exact total.symm
  exact promotion_balance_above_of_clear_gap checked rMem oldGap inside balanced upperEnds

/-- A subset matched with zero balance between the markers of a covered
gap can be promoted to its run. No higher run may start or end inside
the gap. -/
theorem exists_check_promote_matching_visible_sequence {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (read : r.marks = pre ++ post)
    (rays : List Ray) (nonempty : rays ≠ [])
    (covered : let g := r.gapBetweenMarks pre post
      constrained (past ++ r :: future) r g.1 g.2 = true)
    (fit : let g := r.gapBetweenMarks pre post
      Arrangable 0 0 rays ((visibleInTraversalOrder (past ++ r :: future) r g.1 g.2).map Prod.snd))
    (upperEnds : let g := r.gapBetweenMarks pre post
      ∀ s ∈ past ++ r :: future, r.height < s.height →
        ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2)) :
    ∃ added : List Mark, added.map Prod.snd = rays ∧
      check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  let g := r.gapBetweenMarks pre post
  obtain ⟨added,colors,placed⟩ := exists_visible_ray_placement checked r g.1 g.2 nonempty fit
  have above := placed.balance_above_of_clear_gap checked pre added post read covered
    (by rwa [colors]) upperEnds
  exact ⟨added,colors,check_promote_visible_ray_placement checked pre added post read placed above⟩

end MapFolding.RayDiagram
