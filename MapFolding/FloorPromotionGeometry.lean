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
    (∀ added, added.map Prod.snd = rays → VisibleRayPlacement base floor g.1 g.2 added →
      (MarkerSupportSpans added opening.start ∧ balanceWhere (fun m => m.1 < opening.start) added ≠ 0) ∨
        (floor.height < descent.height ∧ MarkerSupportSpans added ascent.finish ∧
          balanceWhere (fun m => m.1 < ascent.finish) added ≠ 0)) ∧
    ¬ StationCutMatch base floor g.1 g.2 opening.start ascent.finish rays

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
  have actual (x : Nat) (mem : x ∈ [a.start,c.finish]) : x ∈ stationAbscissas base := by
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [base,stationAbscissas]
    · obtain rfl := List.mem_singleton.mp tail
      simp [base,stationAbscissas]
  have spans (added : List Mark) (labels : added.map Prod.snd = rays)
      (placed : VisibleRayPlacement base b g.1 g.2 added) :
      (MarkerSupportSpans added a.start ∧ balanceWhere (fun m => m.1 < a.start) added ≠ 0) ∨
        (b.height < d.height ∧ MarkerSupportSpans added c.finish ∧
          balanceWhere (fun m => m.1 < c.finish) added ≠ 0) := by
    classical
    by_contra avoided
    have addedZero : balance (added.map Prod.snd) = 0 := labels ▸ balanced
    have zero (x : Nat) (mem : x ∈ [a.start,c.finish]) : balanceWhere (fun m => m.1 < x) added = 0 := by
      by_contra unequal
      have span := MarkerSupportSpans.of_nonzero_prefix addedZero unequal
      rcases List.mem_cons.mp mem with rfl | tail
      · exact avoided (Or.inl ⟨span,unequal⟩)
      · obtain rfl := List.mem_singleton.mp tail
        obtain ⟨lo,hi⟩ := span.inside_gap (source added placed)
        exact avoided (Or.inr ⟨highIfTop lo hi,span,unequal⟩)
    have fresh (x : Nat) (mem : x ∈ [a.start,c.finish]) (m : Mark) (hm : m ∈ added) : m.1 ≠ x := by
      obtain ⟨s,sm,mark,_,_,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset hm)
      exact mark_avoids_station_of_check checked sm mark (actual x mem)
    have ends (s : Run) (mem : s ∈ base) (above : b.height < s.height) :
        (MarkerSupportSpans added s.start → s.start ∈ [a.start,c.finish]) ∧
        (MarkerSupportSpans added s.finish → s.finish ∈ [a.start,c.finish]) := by
      simp only [base,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun _ => List.mem_cons_self,fun span => ?_⟩
        have mid := (span.inside_gap (source added placed)).2
        rw [ab.1.1] at mid
        omega
      · exact ((Nat.lt_irrefl _) above).elim
      · refine ⟨fun span => ?_,fun _ => by simp⟩
        have mid := (span.inside_gap (source added placed)).1
        rw [← bcJoin.1.1] at mid
        omega
      · exact ⟨fun _ => by simp [← cd.1.1],
          fun span => (noBottom above (span.inside_gap (source added placed))).elim⟩
      · exact ((Nat.lt_irrefl _) (terminalBelow.trans above)).elim
    obtain ⟨s,mem,above,x,y,segment,affected,wrong⟩ := obstruction added labels placed
    exact wrong (promotion_balance_above_of_zero_station_prefixes checked bMem seg [a.start,c.finish]
      added (source added placed) addedZero fresh zero ends
      s mem (fun eq => above.ne' (congrArg Run.height eq)) x y segment affected)
  have noStationMatch : ¬ StationCutMatch base b g.1 g.2 a.start c.finish rays := by
    intro fit
    obtain ⟨added,labels,placed,zeroA,zeroC⟩ :=
      fit.exists_placement checked width.le nonempty (actual _ List.mem_cons_self) (actual _ (by simp))
    exact (spans added labels placed).elim (fun h => h.2 zeroA) (fun h => h.2.2 zeroC)
  refine ⟨a,b,c,d,e,pre,post,rays,⟨spells,checked,marks,nonempty,balanced,read,covered,obstruction⟩,
    terminalBelow,?_,spans,noStationMatch⟩
  classical
  by_cases fit : Arrangable 0 0 rays ((visibleInTraversalOrder base b g.1 g.2).map Prod.snd)
  · obtain ⟨added,labels,placed⟩ := exists_visible_ray_placement checked b g.1 g.2 nonempty fit
    exact Or.inr ((spans added labels placed).imp
      (fun h => h.1.inside_gap (source added placed))
      (fun h => ⟨h.1,h.2.1.inside_gap (source added placed)⟩))
  · exact Or.inl fit

end MapFolding.GluingCandidate
