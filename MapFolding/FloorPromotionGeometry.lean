import MapFolding.FloorShortcutExpansion
import MapFolding.TerminalPromotionGeometry

/-! Only the opening and ascent can split visibility above a covered floor gap. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

/-- The terminal run is below the floor. A matched insertion can affect a
higher segment only if the opening start or the top of a higher descent
is inside the insertion gap. -/
def BlockedFourTurnFloorPromotion (w reduced : List Junction) : Prop :=
  ∃ (opening floor ascent descent terminal : Run) (pre post : List Mark) (rays : List Ray),
    BlockedFloorPromotionAt w reduced opening floor [ascent,descent,terminal] pre post rays ∧
    terminal.height < floor.height ∧
    let g := floor.gapBetweenMarks pre post
    let base := [opening,floor,ascent,descent,terminal]
    (¬ Arrangable 0 0 rays ((visibleInTraversalOrder base floor g.1 g.2).map Prod.snd) ∨
      (g.1 < opening.start ∧ opening.start < g.2) ∨
      (floor.height < descent.height ∧ g.1 < ascent.finish ∧ ascent.finish < g.2)) ∧
    ∀ added, added.map Prod.snd = rays → VisibleRayPlacement base floor g.1 g.2 added →
      MarkerSupportSpans added opening.start ∨
        (floor.height < descent.height ∧ MarkerSupportSpans added ascent.finish)

theorem BlockedFloorPromotion.with_four_turn_geometry {w reduced : List Junction}
    (blocked : BlockedFloorPromotion w reduced)
    (turns : reduced.filter (fun j => !j.switchWalls) = [.east,.west,.east,.east]) :
    BlockedFourTurnFloorPromotion w reduced := by
  obtain ⟨a,b,future,pre,post,rays,witness⟩ := blocked
  have spellTurns : (word (a :: b :: future)).filter (fun j => !j.switchWalls) =
      [.east,.west,.east,.east] := by rw [witness.1,turns]
  obtain ⟨spells,checked,marks,nonempty,balanced,read,covered,obstruction⟩ := witness
  have futureLen : future.length = 3 := by
    rw [word_filter_turns] at spellTurns
    have count := congrArg List.length spellTurns
    simp only [List.length_map,List.length_zip,List.length_tail,Nat.min_eq_right (Nat.sub_le _ _),
      List.length_cons,List.length_nil] at count
    omega
  rcases future with _ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩
  all_goals simp only [List.length_nil,List.length_cons] at futureLen
  all_goals try omega
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  let base := [a,b,c,d,e]
  let g := b.gapBetweenMarks pre post
  obtain ⟨aa,bb,cc,dd,runs,ba,bc,dc,ed⟩ :=
    read_four_turn_run_heights (past := [a,b,c,d]) (r := e) checked spellTurns
  simp only [List.cons.injEq,and_true] at runs
  obtain ⟨rfl,rfl,rfl,rfl⟩ := runs
  have path := RunConnections.of_check checked
  have ab := path.connectors a b (by simp)
  have bcJoin := path.connectors b c (by simp)
  have cd := path.connectors c d (by simp)
  have de := path.connectors d e (by simp)
  simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ab bcJoin cd de
  have aForward : a.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have bBackward : b.forward = false :=
    Bool.eq_false_iff.mpr fun h => ab.1.2 (aForward.trans h.symm)
  have bOrder : b.finish ≤ b.start := Nat.le_of_not_gt (decide_eq_false_iff_not.mp bBackward)
  have bMem : b ∈ base := by simp [base]
  have ordered := List.all_eq_true.mp (ordered_of_check checked) b bMem
  have seg := (b.insert_betweenMarks_order pre [] post marks ordered (by simp) (by simp)).1
  have width : g.1 < g.2 := b.segment_lt ordered seg
  have left := (b.point_between_edges ordered (Run.segment_endpoints_mem seg).1).1
  have right := (b.point_between_edges ordered (Run.segment_endpoints_mem seg).2).2
  change b.left ≤ g.1 at left
  change g.2 ≤ b.right at right
  rw [Run.left,min_eq_right bOrder] at left
  rw [Run.right,max_eq_left bOrder] at right
  have coveredAt := (constrained_iff base b g.1 g.2).mp covered
  have terminalBelow : e.height < b.height := by
    obtain ⟨low,mem,below,_,_⟩ := coveredAt g.1 le_rfl width
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact (not_lt_of_ge ba.le below).elim
    · exact ((Nat.lt_irrefl _) below).elim
    · exact (not_lt_of_ge bc.le below).elim
    · exact ed.trans below
    · exact below
  have hasFloor (x : Nat) (lo : g.1 < x) (hi : x < g.2) : b.covers x = true := by
    simp only [Run.covers,Run.left,Run.right,min_eq_right bOrder,max_eq_left bOrder,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨left.trans lo.le,hi.le.trans right⟩
  have noBottom (higher : b.height < d.height) : ¬ (g.1 < d.finish ∧ d.finish < g.2) := by
    intro ⟨lo,hi⟩
    have passes := List.all_eq_true.mp de.2 b bMem
    simp [min_eq_right ed.le,max_eq_left ed.le,terminalBelow,higher,hasFloor _ lo hi] at passes
  have highIfTop (lo : g.1 < c.finish) (hi : c.finish < g.2) : b.height < d.height := by
    have distinct : d.height ≠ b.height := by
      have heights := heights_nodup_of_check checked
      simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at heights
      exact fun eq => heights.2.1 (Or.inr (Or.inl eq.symm))
    by_contra wrong
    have below := lt_of_le_of_ne (Nat.le_of_not_gt wrong) distinct
    have passes := List.all_eq_true.mp cd.2 b bMem
    simp [min_eq_right dc.le,max_eq_left dc.le,below,bc,hasFloor _ lo hi] at passes
  have source (added : List Mark) (placed : VisibleRayPlacement base b g.1 g.2 added)
      (m : Mark) (member : m ∈ added) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨_,_,_,lo,hi,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset member)
    exact ⟨lo,hi⟩
  have spans (added : List Mark) (labels : added.map Prod.snd = rays)
      (placed : VisibleRayPlacement base b g.1 g.2 added) :
      MarkerSupportSpans added a.start ∨ (b.height < d.height ∧ MarkerSupportSpans added c.finish) := by
    classical
    by_contra! avoided
    have topClear : ¬ MarkerSupportSpans added c.finish := by
      intro spans
      obtain ⟨lo,hi⟩ := spans.inside_gap (source added placed)
      exact avoided.2 (highIfTop lo hi) spans
    have ends (s : Run) (mem : s ∈ base) (above : b.height < s.height) :
        ¬ MarkerSupportSpans added s.start ∧ ¬ MarkerSupportSpans added s.finish := by
      simp only [base,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · refine ⟨avoided.1,fun spans => ?_⟩
        have mid := (spans.inside_gap (source added placed)).2
        rw [ab.1.1] at mid
        omega
      · exact ((Nat.lt_irrefl _) above).elim
      · refine ⟨fun spans => ?_,topClear⟩
        have mid := (spans.inside_gap (source added placed)).1
        rw [← bcJoin.1.1] at mid
        omega
      · exact ⟨by simpa only [← cd.1.1] using topClear,
          fun spans => noBottom above (spans.inside_gap (source added placed))⟩
      · exact ((Nat.lt_irrefl _) (terminalBelow.trans above)).elim
    obtain ⟨s,mem,above,x,y,segment,affected,wrong⟩ := obstruction added labels placed
    have addedZero : balance (added.map Prod.snd) = 0 := labels ▸ balanced
    exact wrong (promotion_balance_above_of_clear_support checked bMem seg (source added placed) addedZero ends
      s mem (fun eq => above.ne' (congrArg Run.height eq)) x y segment affected)
  refine ⟨a,b,c,d,e,pre,post,rays,⟨spells,checked,marks,nonempty,balanced,read,covered,obstruction⟩,
    terminalBelow,?_,spans⟩
  classical
  by_cases fit : Arrangable 0 0 rays ((visibleInTraversalOrder base b g.1 g.2).map Prod.snd)
  · obtain ⟨added,labels,placed⟩ := exists_visible_ray_placement checked b g.1 g.2 nonempty fit
    exact Or.inr ((spans added labels placed).imp
      (fun h => h.inside_gap (source added placed))
      (fun h => ⟨h.1,h.2.inside_gap (source added placed)⟩))
  · exact Or.inl fit

end MapFolding.GluingCandidate
