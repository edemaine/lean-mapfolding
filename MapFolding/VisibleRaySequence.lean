import MapFolding.RayMarkerPromotion
import MapFolding.DiagramTunnels
import Init.Data.List.Sort.Lemmas

/-! Read all rays visible in a gap in the traversal order of its run. -/

namespace MapFolding.RayDiagram

open RayMatching

private theorem visibleMarks_distinct_positions {runs : List Run} (checked : check runs = true)
    (r : Run) (lo hi : Nat) : ((visibleMarks runs r lo hi).map Prod.fst).Nodup := by
  simp only [visibleMarks,List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun s sm => ?_,?_⟩
  · have sorted := s.marks_in_traversal_order (List.all_eq_true.mp (ordered_of_check checked) s sm)
    have distinct : (s.marks.map Prod.fst).Nodup := by
      apply List.pairwise_map.mpr
      apply sorted.imp
      intro a b order
      cases dir : s.forward
      · exact (by simpa only [dir,Bool.false_eq_true,ite_false] using order : b.1 < a.1).ne'
      · exact (by simpa only [dir,ite_true] using order : a.1 < b.1).ne
    exact distinct.sublist (List.filter_sublist.map _)
  · have markCover {t : Run} (tm : t ∈ runs) {m : Mark} (mem : m ∈ t.marks) : t.covers m.1 = true := by
      obtain ⟨left,right⟩ := t.mark_inside (List.all_eq_true.mp (ordered_of_check checked) t tm) mem
      simp [Run.covers,left.le,right.le]
    have levels := List.pairwise_map.mp (heights_nodup_of_check checked)
    apply levels.imp_of_mem
    intro s t sm tm ne x fromS fromT
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp fromS
    obtain ⟨n,hn,sameX⟩ := List.mem_map.mp fromT
    have seesS := (List.mem_filter.mp hm).2
    have seesT := (List.mem_filter.mp hn).2
    simp only [Bool.and_eq_true,decide_eq_true_eq,visible,Bool.not_eq_true'] at seesS seesT
    rcases lt_or_gt_of_ne ne with below | above
    · have hits : (runs.any fun low => s.height < low.height && low.height < r.height && low.covers m.1) = true :=
        List.any_eq_true.mpr ⟨t,tm,by rw [← sameX]; simp [below,seesT.2.1.1,markCover tm (List.mem_of_mem_filter hn)]⟩
      exact Bool.false_ne_true (seesS.2.2.symm.trans hits)
    · have hits : (runs.any fun low => t.height < low.height && low.height < r.height && low.covers n.1) = true :=
        List.any_eq_true.mpr ⟨s,sm,by rw [sameX]; simp [above,seesS.2.1.1,markCover sm (List.mem_of_mem_filter hm)]⟩
      exact Bool.false_ne_true (seesT.2.2.symm.trans hits)

/-- Visible rays sorted from the beginning of the gap to its end. -/
def visibleInTraversalOrder (runs : List Run) (r : Run) (lo hi : Nat) : List Mark :=
  (visibleMarks runs r lo hi).mergeSort (fun a b => if r.forward then decide (a.1 ≤ b.1) else decide (b.1 ≤ a.1))

theorem mem_visibleInTraversalOrder {runs : List Run} {r : Run} {lo hi : Nat} {m : Mark} :
    m ∈ visibleInTraversalOrder runs r lo hi ↔
      ∃ s ∈ runs, m ∈ s.marks ∧ lo < m.1 ∧ m.1 < hi ∧ visible runs s r m.1 = true := by
  simp only [visibleInTraversalOrder,List.mem_mergeSort,visibleMarks,List.mem_flatMap,
    List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

private theorem sorted_visibleInTraversalOrder {runs : List Run} (checked : check runs = true)
    (r : Run) (lo hi : Nat) :
    (visibleInTraversalOrder runs r lo hi).Pairwise
      (fun a b => if r.forward then a.1 < b.1 else b.1 < a.1) := by
  let ordered (a b : Mark) := if r.forward then decide (a.1 ≤ b.1) else decide (b.1 ≤ a.1)
  have increasing := List.pairwise_mergeSort (le := ordered)
    (fun a b c ab bc => by
      cases dir : r.forward <;> simp only [ordered,dir,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] at * <;> omega)
    (fun a b => by
      cases dir : r.forward <;> simp only [ordered,dir,Bool.false_eq_true,ite_false,ite_true,
        Bool.or_eq_true,decide_eq_true_eq] <;> omega)
    (visibleMarks runs r lo hi)
  have keep : (visibleInTraversalOrder runs r lo hi).Perm (visibleMarks runs r lo hi) :=
    List.mergeSort_perm _ _
  have distinct := List.pairwise_map.mp ((keep.map Prod.fst).nodup_iff.mpr
    (visibleMarks_distinct_positions checked r lo hi))
  apply List.Pairwise.imp₂ _ increasing distinct
  intro a b weak ne
  cases dir : r.forward <;> simp only [ordered,dir,Bool.false_eq_true,ite_false,ite_true,
    decide_eq_true_eq] at weak ⊢ <;> omega

theorem balance_visibleInTraversalOrder (runs : List Run) (r : Run) (lo hi : Nat) :
    balance ((visibleInTraversalOrder runs r lo hi).map Prod.snd) = visibleBalance runs r lo hi := by
  rw [← balance_visibleMarks]
  have weigh (xs : List Ray) : balance xs = (xs.map Ray.turn).sum := by
    induction xs with
    | nil => rfl
    | cons a tail ih => simp only [List.map_cons,List.sum_cons,balance,ih]
  simp only [weigh]
  have same : (visibleInTraversalOrder runs r lo hi).Perm (visibleMarks runs r lo hi) := List.mergeSort_perm _ _
  exact ((same.map Prod.snd).map Ray.turn).sum_eq

/-- The visible sequence of a covered gap can be promoted whenever
no higher run starts or ends in the gap. Its balance and order are
inherited from the shorter drawing. -/
theorem check_promote_visible_sequence {past future : List Run} {r : Run}
    (checked : check (past ++ r :: future) = true)
    (pre post : List Mark) (read : r.marks = pre ++ post)
    (covered : let g := r.gapBetweenMarks pre post
      constrained (past ++ r :: future) r g.1 g.2 = true)
    (upperEnds : let g := r.gapBetweenMarks pre post
      ∀ s ∈ past ++ r :: future, r.height < s.height →
        ¬ (g.1 < s.start ∧ s.start < g.2) ∧ ¬ (g.1 < s.finish ∧ s.finish < g.2)) :
    let g := r.gapBetweenMarks pre post
    let added := visibleInTraversalOrder (past ++ r :: future) r g.1 g.2
    check (past ++ {r with marks := pre ++ added ++ post} :: future) = true := by
  dsimp only
  let g := r.gapBetweenMarks pre post
  let runs := past ++ r :: future
  let added := visibleInTraversalOrder runs r g.1 g.2
  have rMem : r ∈ runs := List.mem_append_right _ List.mem_cons_self
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  have inside (m : Mark) (mem : m ∈ added) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨s,sm,mark,left,right,sees⟩ := mem_visibleInTraversalOrder.mp mem
    exact ⟨left,right⟩
  obtain ⟨seg,newOrdered⟩ := r.insert_betweenMarks_order pre added post read ordered inside
    (sorted_visibleInTraversalOrder checked r g.1 g.2)
  have zero : balance (added.map Prod.snd) = 0 :=
    (balance_visibleInTraversalOrder _ _ _ _).trans (balance_of_check checked rMem seg covered)
  exact check_promote_all_visible_marks_in_gap checked pre added post read newOrdered seg inside
    (fun _ => mem_visibleInTraversalOrder) zero upperEnds

end MapFolding.RayDiagram
