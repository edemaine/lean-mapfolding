import MapFolding.TerminalShortcutExpansion
import MapFolding.StationRayPlacement

/-! In a four-turn valley, only two stations can split visibility above
the insertion gap of a shortened terminal run. -/

namespace MapFolding.GluingCandidate

open RayMatching RayDiagram IsolatedRayPair

private theorem BlockedTerminalPromotionAt.turns
    {w reduced : List Junction} {past : List Run} {r : Run} {pre post gap}
    (blocked : BlockedTerminalPromotionAt w reduced past r pre post gap) :
    (word (past ++ [r])).filter (fun j => !j.switchWalls) =
      w.filter (fun j => !j.switchWalls) := by
  obtain ⟨_,_,marks,_,_,read,_,_⟩ := blocked
  have raysOnly : (valleyLabels gap).filter (fun j => !j.switchWalls) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    cases a <;> decide
  rw [read,List.filter_append,List.filter_append,raysOnly,List.append_nil,word_through_run,marks]
  simp only [markWord,List.map_append,nextTurn,word,List.append_nil,List.filter_append,List.append_assoc]

/-- The four turns of the compass word locate the five runs and their
successive height comparisons in any checked drawing. -/
theorem read_four_turn_run_heights {past : List Run} {r : Run}
    (checked : RayDiagram.check (past ++ [r]) = true)
    (turns : (word (past ++ [r])).filter (fun j => !j.switchWalls) =
      [Junction.east,Junction.west,Junction.east,Junction.east]) :
    ∃ a b c d : Run, past = [a,b,c,d] ∧ b.height < a.height ∧
      b.height < c.height ∧ d.height < c.height ∧ r.height < d.height := by
  rw [word_filter_turns] at turns
  have count := congrArg List.length turns
  simp only [List.length_map,List.length_zip,List.length_tail,Nat.min_eq_right (Nat.sub_le _ _),
    List.length_append,List.length_cons,List.length_nil] at count
  rcases past with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  all_goals simp only [List.length_nil,List.length_cons] at count
  all_goals try omega
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  simp only [List.cons_append,List.nil_append,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,
    List.map_cons,List.map_nil,List.cons.injEq,and_true] at turns
  have different : b.height ≠ c.height := by
    have heights := heights_nodup_of_check checked
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false] at heights
    exact fun eq => heights.2.1 (Or.inl eq)
  refine ⟨a,b,c,d,rfl,?_,?_,?_,?_⟩
  · by_contra wrong
    simp [wrong] at turns
  · by_contra wrong
    have below : c.height < b.height := lt_of_le_of_ne (Nat.le_of_not_gt wrong) different.symm
    simp [below] at turns
  · by_contra wrong
    simp [wrong] at turns
  · by_contra wrong
    simp [wrong] at turns

/-- Geometry at a covered cut in the terminal run of a four-turn
valley. Two stations can change which higher segment sees the rays. -/
def FourTurnPromotionGeometry (past : List Run) (r : Run) (pre post : List Mark) (gap : List Ray) : Prop :=
  ∃ a b c d : Run, past = [a,b,c,d] ∧ b.height < r.height ∧
    let g := r.gapBetweenMarks pre post
    let station := if a.height < r.height then b.finish else a.start
    g.2 ≤ a.finish ∧
    (¬ Arrangable 0 0 gap ((visibleInTraversalOrder (past ++ [r]) r g.1 g.2).map Prod.snd) ∨
      (g.1 < c.finish ∧ c.finish < g.2) ∨ (g.1 < station ∧ station < g.2)) ∧
    (∀ added, added.map Prod.snd = gap → VisibleRayPlacement (past ++ [r]) r g.1 g.2 added →
      (MarkerSupportSpans added c.finish ∧ balanceWhere (fun m => m.1 < c.finish) added ≠ 0) ∨
        (MarkerSupportSpans added station ∧ balanceWhere (fun m => m.1 < station) added ≠ 0)) ∧
    ¬ StationCutMatch (past ++ [r]) r g.1 g.2 c.finish station gap

/-- In a checked four-turn valley at a blocked terminal cut, the floor
is lower than the terminal run. If a placement exists, a change in the
rays seen above it can occur only at the ascent finish or at one of
the left endpoints of the two opening runs. -/
theorem BlockedTerminalPromotionAt.four_turn_geometry
    {w reduced : List Junction} {past : List Run} {r : Run} {pre post gap}
    (blocked : BlockedTerminalPromotionAt w reduced past r pre post gap)
    (turns : w.filter (fun j => !j.switchWalls) = [Junction.east,Junction.west,Junction.east,Junction.east]) :
    FourTurnPromotionGeometry past r pre post gap := by
  have spellTurns := blocked.turns.trans turns
  obtain ⟨spells,checked,marks,nonempty,balanced,_,covered,obstruction⟩ := blocked
  obtain ⟨a,b,c,d,rfl,ba,bc,dc,rd⟩ := read_four_turn_run_heights checked spellTurns
  let base := [a,b,c,d,r]
  let g := r.gapBetweenMarks pre post
  have path := RunConnections.of_check checked
  have nearAB : a.finish = b.start ∧ a.forward ≠ b.forward := by
    have h := path.connectors a b (by simp)
    simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    exact h.1
  have nearBC : b.finish = c.start ∧ b.forward ≠ c.forward := by
    have h := path.connectors b c (by simp)
    simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    exact h.1
  have nearCD : c.finish = d.start ∧ c.forward ≠ d.forward := by
    have h := path.connectors c d (by simp)
    simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    exact h.1
  have nearDR : d.finish = r.start ∧ d.forward ≠ r.forward := by
    have h := path.connectors d r (by simp)
    simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    exact h.1
  have aForward : a.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline,Bool.and_eq_true] at simple
    exact simple.1.1.1.1.1.2
  have bBackward : b.forward = false :=
    Bool.eq_false_iff.mpr fun h => nearAB.2 (aForward.trans h.symm)
  have cForward : c.forward = true := by
    cases h : c.forward
    · exact False.elim (nearBC.2 (bBackward.trans h.symm))
    · rfl
  have dBackward : d.forward = false :=
    Bool.eq_false_iff.mpr fun h => nearCD.2 (cForward.trans h.symm)
  have rForward : r.forward = true := by
    cases h : r.forward
    · exact False.elim (nearDR.2 (dBackward.trans h.symm))
    · rfl
  have aOrder : a.start < a.finish := decide_eq_true_eq.mp aForward
  have bOrder : b.finish ≤ b.start := Nat.le_of_not_gt (decide_eq_false_iff_not.mp bBackward)
  have rOrder : r.start < r.finish := decide_eq_true_eq.mp rForward
  have rMem : r ∈ base := by simp [base]
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r rMem
  have seg := (r.insert_betweenMarks_order pre [] post marks ordered (by simp) (by simp)).1
  have width : g.1 < g.2 := r.segment_lt ordered seg
  have startBefore : r.start ≤ g.1 := by
    have left := (r.point_between_edges ordered (Run.segment_endpoints_mem seg).1).1
    change r.left ≤ g.1 at left
    simpa only [Run.left,min_eq_left rOrder.le] using left
  have coverAt := (constrained_iff base r g.1 g.2).mp covered
  have lowerRun {low : Run} (mem : low ∈ base) (below : low.height < r.height) : low = a ∨ low = b := by
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (not_lt_of_ge (rd.trans dc).le below).elim
    · exact (not_lt_of_ge rd.le below).elim
    · exact ((Nat.lt_irrefl _) below).elim
  have floorBelow : b.height < r.height := by
    obtain ⟨low,mem,below,_,_⟩ := coverAt g.1 le_rfl width
    rcases lowerRun mem below with rfl | rfl
    · exact ba.trans below
    · exact below
  have hiBound : g.2 ≤ a.finish := by
    obtain ⟨low,mem,below,_,covers⟩ := coverAt (g.2-1) (by omega) (by omega)
    rcases lowerRun mem below with rfl | rfl
    · rw [Run.right,max_eq_right aOrder.le] at covers
      omega
    · rw [Run.right,max_eq_left bOrder,← nearAB.1] at covers
      omega
  let station := if a.height < r.height then b.finish else a.start
  have source (added : List Mark) (placed : VisibleRayPlacement base r g.1 g.2 added)
      (m : Mark) (member : m ∈ added) : g.1 < m.1 ∧ m.1 < g.2 := by
    obtain ⟨_,_,_,lo,hi,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset member)
    exact ⟨lo,hi⟩
  have actual (x : Nat) (mem : x ∈ [c.finish,station]) : x ∈ stationAbscissas base := by
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [base,stationAbscissas]
    · obtain rfl := List.mem_singleton.mp tail
      by_cases below : a.height < r.height <;> simp [station,below,base,stationAbscissas]
  have spans (added : List Mark) (labels : added.map Prod.snd = gap)
      (placed : VisibleRayPlacement base r g.1 g.2 added) :
      (MarkerSupportSpans added c.finish ∧ balanceWhere (fun m => m.1 < c.finish) added ≠ 0) ∨
        (MarkerSupportSpans added station ∧ balanceWhere (fun m => m.1 < station) added ≠ 0) := by
    classical
    by_contra avoided
    have addedZero : balance (added.map Prod.snd) = 0 := labels ▸ balanced
    have zero (x : Nat) (mem : x ∈ [c.finish,station]) : balanceWhere (fun m => m.1 < x) added = 0 := by
      by_contra unequal
      have span := MarkerSupportSpans.of_nonzero_prefix addedZero unequal
      rcases List.mem_cons.mp mem with rfl | tail
      · exact avoided (Or.inl ⟨span,unequal⟩)
      · obtain rfl := List.mem_singleton.mp tail
        exact avoided (Or.inr ⟨span,unequal⟩)
    have fresh (x : Nat) (mem : x ∈ [c.finish,station]) (m : Mark) (hm : m ∈ added) : m.1 ≠ x := by
      obtain ⟨s,sm,mark,_,_,_⟩ := mem_visibleInTraversalOrder.mp (placed.2.1.subset hm)
      exact mark_avoids_station_of_check checked sm mark (actual x mem)
    have west (span : MarkerSupportSpans added c.start) : c.start ∈ [c.finish,station] := by
      by_cases below : a.height < r.height
      · simp [station,below,nearBC.1]
      · obtain ⟨low,mem,sub,lo,_⟩ := coverAt g.1 le_rfl width
        have eq := (lowerRun mem sub).resolve_left (fun h => below (h ▸ sub))
        rw [eq,Run.left,min_eq_right bOrder,nearBC.1] at lo
        exact ((not_lt_of_ge lo) (span.inside_gap (source added placed)).1).elim
    have ends (s : Run) (mem : s ∈ base) (above : r.height < s.height) :
        (MarkerSupportSpans added s.start → s.start ∈ [c.finish,station]) ∧
        (MarkerSupportSpans added s.finish → s.finish ∈ [c.finish,station]) := by
      simp only [base,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun _ => ?_,fun span => ((not_lt_of_ge hiBound) (span.inside_gap (source added placed)).2).elim⟩
        simp [station,ite_eq_right (not_lt_of_ge above.le)]
      · exact (not_lt_of_ge floorBelow.le above).elim
      · exact ⟨west,fun _ => List.mem_cons_self⟩
      · refine ⟨fun _ => by simp [← nearCD.1],fun span => ?_⟩
        have mid := (span.inside_gap (source added placed)).1
        rw [nearDR.1] at mid
        omega
      · exact ((Nat.lt_irrefl _) above).elim
    obtain ⟨s,mem,above,x,y,segment,affected,wrong⟩ := obstruction added labels placed
    exact wrong (promotion_balance_above_of_zero_station_prefixes checked rMem seg [c.finish,station]
      added (source added placed) addedZero fresh zero ends
      s mem (fun eq => above.ne' (congrArg Run.height eq)) x y segment affected)
  have noStationMatch : ¬ StationCutMatch base r g.1 g.2 c.finish station gap := by
    intro fit
    obtain ⟨added,labels,placed,zeroC,zeroOther⟩ :=
      fit.exists_placement checked width.le nonempty (actual _ List.mem_cons_self) (actual _ (by simp))
    exact (spans added labels placed).elim (fun h => h.2 zeroC) (fun h => h.2 zeroOther)
  refine ⟨a,b,c,d,rfl,floorBelow,hiBound,?_,spans,noStationMatch⟩
  classical
  by_cases fit : Arrangable 0 0 gap ((visibleInTraversalOrder base r g.1 g.2).map Prod.snd)
  · obtain ⟨added,labels,placed⟩ := exists_visible_ray_placement checked r g.1 g.2 nonempty fit
    exact Or.inr ((spans added labels placed).imp
      (fun h => h.1.inside_gap (source added placed)) (fun h => h.1.inside_gap (source added placed)))
  · exact Or.inl fit

/-- In a common drawing, at most two distinct terminal gaps can block
balanced insertions that have ordered visible matches. Each such gap
contains one of the same two stations. -/
theorem card_of_distinct_blocked_terminal_gaps {ι : Type*} [Fintype ι]
    {past : List Run} {r : Run} {w : ι → List Junction}
    {pre post : ι → List Mark} {rays : ι → List Ray}
    (checked : check (past ++ [r]) = true)
    (turns : (word (past ++ [r])).filter (fun j => !j.switchWalls) = [.east,.west,.east,.east])
    (blocked : ∀ i, BlockedTerminalPromotionAt (w i) (word (past ++ [r])) past r (pre i) (post i) (rays i))
    (fits : ∀ i, let g := r.gapBetweenMarks (pre i) (post i)
      Arrangable 0 0 (rays i) ((visibleInTraversalOrder (past ++ [r]) r g.1 g.2).map Prod.snd))
    (distinct : Function.Injective fun i => r.gapBetweenMarks (pre i) (post i)) :
    Fintype.card ι ≤ 2 := by
  obtain ⟨a,b,c,d,rfl,_,_,_,_⟩ := read_four_turn_run_heights checked turns
  let base := [a,b,c,d,r]
  let g := fun i => r.gapBetweenMarks (pre i) (post i)
  let station := if a.height < r.height then b.finish else a.start
  have hit (i : ι) : (g i).1 < c.finish ∧ c.finish < (g i).2 ∨
      (g i).1 < station ∧ station < (g i).2 := by
    have wordTurns := (blocked i).turns.symm.trans turns
    obtain ⟨aa,bb,cc,dd,read,_,_,located,_,_⟩ := (blocked i).four_turn_geometry wordTurns
    simp only [List.cons.injEq,and_true] at read
    obtain ⟨rfl,rfl,rfl,rfl⟩ := read
    exact located.resolve_left (fun absent => absent (fits i))
  have ordered := List.all_eq_true.mp (ordered_of_check checked) r (by simp)
  have segment (i : ι) : g i ∈ r.segments :=
    (r.insert_betweenMarks_order (pre i) [] (post i) (blocked i).2.2.1 ordered (by simp) (by simp)).1
  have unique {i j : ι} {x : Nat} (hi : (g i).1 < x ∧ x < (g i).2)
      (hj : (g j).1 < x ∧ x < (g j).2) : i = j := by
    by_contra different
    rcases r.segments_separated ordered (segment i) (segment j) (distinct.ne different) with left | right
    · change (g i).2 ≤ (g j).1 at left
      exact (hi.2.trans_le left).not_gt hj.1
    · change (g j).2 ≤ (g i).1 at right
      exact (hj.2.trans_le right).not_gt hi.1
  let pick := fun i => decide ((g i).1 < c.finish ∧ c.finish < (g i).2)
  have injective : Function.Injective pick := by
    intro i j equal
    by_cases here : (g i).1 < c.finish ∧ c.finish < (g i).2
    · have there : (g j).1 < c.finish ∧ c.finish < (g j).2 :=
        decide_eq_true_eq.mp (equal.symm.trans (decide_eq_true here))
      exact unique here there
    · have elsewhere : ¬ ((g j).1 < c.finish ∧ c.finish < (g j).2) :=
        decide_eq_false_iff_not.mp (equal.symm.trans (decide_eq_false here))
      exact unique ((hit i).resolve_left here) ((hit j).resolve_left elsewhere)
  simpa using Fintype.card_le_of_injective pick injective

/-- Three matched balanced insertions at distinct terminal gaps cannot
all fail to restore their words. -/
theorem some_arranged_terminal_insertion_accepted
    {past : List Run} {r : Run} {w : Fin 3 → List Junction}
    {pre post : Fin 3 → List Mark} {rays : Fin 3 → List Ray}
    (checked : check (past ++ [r]) = true)
    (turns : (word (past ++ [r])).filter (fun j => !j.switchWalls) = [.east,.west,.east,.east])
    (reads : ∀ i, w i = (word (past ++ [{r with marks := []}]) ++ markWord (pre i)) ++
      valleyLabels (rays i) ++ markWord (post i))
    (marks : ∀ i, r.marks = pre i ++ post i)
    (nonempty : ∀ i, rays i ≠ []) (balanced : ∀ i, balance (rays i) = 0)
    (fits : ∀ i, let g := r.gapBetweenMarks (pre i) (post i)
      Arrangable 0 0 (rays i) ((visibleInTraversalOrder (past ++ [r]) r g.1 g.2).map Prod.snd))
    (distinct : Function.Injective fun i => r.gapBetweenMarks (pre i) (post i)) :
    ∃ i, solveWordCached (w i) = true := by
  classical
  by_contra! rejected
  have blocked (i : Fin 3) :
      BlockedTerminalPromotionAt (w i) (word (past ++ [r])) past r (pre i) (post i) (rays i) := by
    have promotion := blocked_ray_placement_at_gap_of_rejected (rejected i)
      past [] r (pre i) (post i) (rays i) (by simpa only [nextTurn,word,List.append_nil] using reads i)
      (nonempty i) (balanced i) checked (marks i)
    exact ⟨rfl,checked,marks i,nonempty i,balanced i,reads i,promotion⟩
  have count := card_of_distinct_blocked_terminal_gaps checked turns blocked fits distinct
  simp only [Fintype.card_fin] at count
  omega

/-- A blocked promotion with the geometry of its four-turn drawing. -/
def BlockedFourTurnTerminalPromotion (w reduced : List Junction) : Prop :=
  ∃ (past : List Run) (r : Run) (pre post : List Mark) (gap : List Ray),
    BlockedTerminalPromotionAt w reduced past r pre post gap ∧
      FourTurnPromotionGeometry past r pre post gap

theorem BlockedTerminalPromotion.with_four_turn_geometry {w reduced : List Junction}
    (blocked : BlockedTerminalPromotion w reduced)
    (turns : w.filter (fun j => !j.switchWalls) = [Junction.east,Junction.west,Junction.east,Junction.east]) :
    BlockedFourTurnTerminalPromotion w reduced := by
  obtain ⟨past,r,pre,post,gap,witness⟩ := blocked
  exact ⟨past,r,pre,post,gap,witness,witness.four_turn_geometry turns⟩

end MapFolding.GluingCandidate
