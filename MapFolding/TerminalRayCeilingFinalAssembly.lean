import MapFolding.TerminalRayCeilingRemainingSpan

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

/-- The marked terminal gap is a covered maximum whose lower
exterior ports enter from the left. -/
structure Blocks.CoveredFinalRayWithLeftPorts {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  covered : GapCovered x height (Fin.last word.length)
  member : Fin.last word.length ∈ blocks.columns i
  highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
    height (gapRun word p) < height (gapRun word (Fin.last word.length))
  noLowerExit : ∀ {j : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ →
    leftTunnelColumn word j ∈ blocks.columns i → leftTunnelColumn word j = Fin.last word.length

theorem Blocks.CoveredFinalRayWithLeftPorts.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : blocks.CoveredFinalRayWithLeftPorts (height := height) i)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,keep,m,drawn,marks,covered,member,highest,noLowerExit⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  obtain ⟨_, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top member highest
  apply blocks.hasCheckedComponentOrder_of_covered_terminal_ray_with_left_ports stations checked top
    drawn marks chain columns covered _ smaller
  intro j cross low
  have atCeiling := noLowerExit cross (columns.symm ▸ Finset.mem_insert_of_mem low)
  have below := (chain.mem_lowerColumns_iff_within checked).mp low
  rw [atCeiling] at below
  exact (lt_irrefl _) below.1

/-- The two opposite span sides of each interior child determine an
alternating sequence of contact sides. -/
theorem CeilingSideChain.alternating_contact_phase
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {g : Gap word} {cut : CeilingCut x g} {b : Bool} {n : Nat}
    (chain : CeilingSideChain order injective cut b n)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite)
    (positive : 0 < n) (t : Fin n) :
    (chain.ray t).val.val % 2 = ((chain.ray ⟨0,positive⟩).val.val % 2 + t.val) % 2 := by
  let phase := (chain.ray ⟨0,positive⟩).val.val % 2
  have opposite (a c : Fin n) (next : a.val + 1 = c.val) :
      (chain.ray a).val.val % 2 ≠ (chain.ray c).val.val % 2 := by
    have neighbor : a.succ = c.castSucc := Fin.ext next
    have lo := chain.rightStart a
    have hi := chain.leftEnd c
    rw [← neighbor] at hi
    have diff := parity a.succ (markerPoint (chain.ray a).val) (markerPoint (chain.ray c).val)
      (lo.symm.trans (spans_ofBelowHeight (chain.component a.succ).lower.val).1.symm)
      (hi.symm.trans (spans_ofBelowHeight (chain.component a.succ).lower.val).2.symm)
    change ((chain.ray a).val.val + 1) % 2 ≠ ((chain.ray c).val.val + 1) % 2 at diff
    omega
  have step (k : Nat) (bound : k < n) :
      (chain.ray ⟨k,bound⟩).val.val % 2 = (phase + k) % 2 := by
    induction k with
    | zero => simp [phase]
    | succ k ih =>
      let l : Fin n := ⟨k,Nat.lt_of_succ_lt bound⟩
      let r : Fin n := ⟨k+1,bound⟩
      have ne := opposite l r rfl
      have prev : (chain.ray l).val.val % 2 = (phase + k) % 2 := ih l.isLt
      change (chain.ray r).val.val % 2 = (phase + (k + 1)) % 2
      omega
  exact step t.val t.isLt

/-- When the ceiling fixes both span endpoints, the open side chains
inherit their contact and exterior parities from the child spans. -/
theorem Blocks.phase_and_end_ports_of_span_parities
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {g : Gap word}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (cut : CeilingCut x g) {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (leftEdge : (gapSegment order injective g).spanLeft = x (gapLeft word g))
    (rightEdge : (gapSegment order injective g).spanRight = x (gapRight word g))
    (parity : ∀ k, (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      cut.EndPorts chain blocks i phase := by
  let emptyPhase := if b then (gapLeft word g).val % 2 else ((gapRight word g).val + 1) % 2
  have plan : ∃ phase : Nat, (∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      (n = 0 → phase = emptyPhase) := by
    by_cases nonempty : 0 < n
    · exact ⟨_,chain.alternating_contact_phase parity nonempty,fun h => (nonempty.ne' h).elim⟩
    · exact ⟨emptyPhase,fun k => (nonempty (Nat.zero_lt_of_lt k.isLt)).elim,fun _ => rfl⟩
  obtain ⟨phase,alternates,empty⟩ := plan
  have edges (k : Fin (n + 1)) :
      x (gapLeft word g) ≤ (chain.component k).spanLeft ∧
      (chain.component k).spanRight ≤ x (gapRight word g) := by
    let lower := (chain.component k).lower
    obtain ⟨p,atP⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
    have own : chain.Owns k p := by
      change (gapSegment order injective p).Within lower.val.ofBelowHeight
      rw [atP]
      exact Within.refl _
    have under := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,own⟩)
    have bounds := (atP ▸ under.2.1).span_nested
    simpa only [spans_ofBelowHeight, leftEdge, rightEdge] using bounds
  have leftInterface {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (enter : blocks.index (rightTunnelColumn word j) = i) : x (gapLeft word g) = x (markerPoint j) :=
    leftEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (fun {_} => highest _) cross).1 enter)
  have rightInterface {j : Fin word.length} (cross : blocks.index j.castSucc ≠ blocks.index j.succ)
      (exit : blocks.index (leftTunnelColumn word j) = i) : x (gapRight word g) = x (markerPoint j) :=
    rightEdge.symm.trans ((blocks.span_edges_at_interfaces checked top gm (fun {_} => highest _) cross).2 exit)
  have columns := chain.columns_eq_sideColumns cut checked top gm highest
  refine ⟨phase,alternates,?_⟩
  intro j p pm port leaving
  have locate := cut.lower_port_at_ceiling_end order highest (fun {_} => leftInterface)
    (fun {_} => rightInterface) pm port leaving
  obtain ⟨k,own⟩ := chain.mem_columns.mp (columns.symm ▸ pm)
  have reaches := chain.owner_at_ceiling_end checked own
  cases b
  · have atEnd := reaches.2 locate.1.symm.le
    refine ⟨atEnd ▸ own,?_⟩
    by_cases zero : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapRight word g).val % 2 = (j.val + 1) % 2 at same
      rw [empty zero,zero]
      change j.val % 2 = (((gapRight word g).val + 1) % 2 + 0) % 2
      omega
    · let t : Fin n := ⟨n-1,by omega⟩
      have next : t.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
      have start := chain.rightStart t
      rw [next] at start
      have edge : (chain.component (Fin.last n)).spanRight = x (markerPoint j) := by
        have bound := (chain.owner_bounds (atEnd ▸ own : chain.Owns (Fin.last n) p)).2
        exact (le_antisymm (edges _).2 (locate.1.symm.trans_le bound)).trans locate.2
      have neq := parity (Fin.last n) (markerPoint (chain.ray t).val) (markerPoint j)
        (start.symm.trans (spans_ofBelowHeight (chain.component (Fin.last n)).lower.val).1.symm)
        (edge.symm.trans (spans_ofBelowHeight (chain.component (Fin.last n)).lower.val).2.symm)
      change ((chain.ray t).val.val + 1) % 2 ≠ (j.val + 1) % 2 at neq
      have last := alternates t
      change (chain.ray t).val.val % 2 = (phase + (n-1)) % 2 at last
      omega
  · have atEnd := reaches.1 locate.1.le
    refine ⟨atEnd ▸ own,?_⟩
    by_cases zero : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapLeft word g).val % 2 = (j.val + 1) % 2 at same
      rw [empty zero]
      change j.val % 2 = ((gapLeft word g).val % 2 + 1) % 2
      omega
    · let t : Fin n := ⟨0,Nat.pos_of_ne_zero zero⟩
      have finish : (chain.component 0).spanRight = x (markerPoint (chain.ray t).val) := chain.leftEnd t
      have edge : (chain.component 0).spanLeft = x (markerPoint j) := by
        have bound := (chain.owner_bounds (atEnd ▸ own : chain.Owns 0 p)).1
        exact (le_antisymm (bound.trans_eq locate.1) (edges _).1).trans locate.2
      have neq := parity 0 (markerPoint j) (markerPoint (chain.ray t).val)
        (edge.symm.trans (spans_ofBelowHeight (chain.component 0).lower.val).1.symm)
        (finish.symm.trans (spans_ofBelowHeight (chain.component 0).lower.val).2.symm)
      change (j.val + 1) % 2 ≠ ((chain.ray t).val.val + 1) % 2 at neq
      have first := alternates t
      change (chain.ray t).val.val % 2 = (phase+0) % 2 at first
      omega

/-- Every other gap in a terminal component is on the side of the
ceiling cut occupied by the prefix of the word. -/
theorem CeilingCut.mem_terminal_prefix_side
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (cut : CeilingCut x (Fin.last word.length)) (order : WordDrawingOrder x height)
    {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ Fin.last word.length) :
    p ∈ cut.sideColumns blocks i (goingRight word word.length) := by
  let g := Fin.last word.length
  let b := goingRight word word.length
  have outside := cut.excludes p ne
  have other : ¬ p ∈ cut.sideColumns blocks i (!b) := by
    intro mem
    have leads := cut.side_columns_before_after order mem
    change (if (Bool.not b == goingRight word g.val) then p.val < g.val else g.val < p.val) at leads
    have direction : goingRight word g.val = b := rfl
    rw [direction] at leads
    have after : g.val < p.val := by cases hd : b <;> simpa [hd] using leads
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) after
  change p ∈ cut.sideColumns blocks i b
  apply cut.mem_sideColumns.mpr ⟨pm,ne,?_⟩
  cases hd : b
  · exact outside.resolve_left (fun left => other (cut.mem_sideColumns.mpr
      ⟨pm,ne,by simpa [hd] using left⟩))
  · exact outside.resolve_right (fun right => other (cut.mem_sideColumns.mpr
      ⟨pm,ne,by simpa [hd] using right⟩))

/-- The ray preceding a final turn lies inside the ceiling if an empty
cut crosses the ceiling but does not cross the attaching gap. -/
private theorem previous_ray_inside_uncovered_final_turn
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : WordDrawingOrder x height) (cut : CeilingCut x (Fin.last word.length))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) :
    InGap x (markerPoint k) (Fin.last word.length) := by
  let g := Fin.last word.length
  let p := j.castSucc
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have atPrev : p.castSucc = markerPoint k := Fin.ext (congrArg Fin.val before).symm
  have atAttach : p.succ = markerPoint j := Fin.ext rfl
  have ne : p ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have outside := cut.excludes p ne
  have cutWithin := cut.inside
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have width := order.gaps p
  change x (gapLeft word g) < x (markerPoint k) ∧ x (markerPoint k) < x (gapRight word g)
  cases facing : goingRight word g.val
  · have opposite : goingRight word p.val = true := by
      rw [facing] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have pLeft : gapLeft word p = markerPoint k := (ite_eq_left opposite).trans atPrev
    have pRight : gapRight word p = markerPoint j := (ite_eq_left opposite).trans atAttach
    have gRight : gapRight word g = markerPoint j := (ite_eq_right (Bool.eq_false_iff.mp facing)).trans atTurn
    rw [pLeft,pRight] at width outside
    rw [gRight] at cutWithin ⊢
    have right := outside.resolve_left (fun h => cutWithin.2.not_ge h)
    exact ⟨cutWithin.1.trans_lt right,width⟩
  · have opposite : goingRight word p.val = false := by
      rw [facing] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have pLeft : gapLeft word p = markerPoint j := (ite_eq_right (Bool.eq_false_iff.mp opposite)).trans atAttach
    have pRight : gapRight word p = markerPoint k := (ite_eq_right (Bool.eq_false_iff.mp opposite)).trans atPrev
    have gLeft : gapLeft word g = markerPoint j := (ite_eq_left facing).trans atTurn
    rw [pLeft,pRight] at width outside
    rw [gLeft] at cutWithin ⊢
    have left := outside.resolve_right (fun h => h.not_ge cutWithin.1)
    exact ⟨width,left.trans_lt cutWithin.2⟩

/-- The ray immediately before an uncovered final turn at a child
root is the first or last contact of the nonempty side chain. -/
theorem CeilingSideChain.final_turn_contacts_end_child
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x (Fin.last word.length)} {n : Nat}
    (chain : CeilingSideChain order injective cut (goingRight word word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (columns : chain.columns = cut.sideColumns blocks i (goingRight word word.length))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (root : gapSegment order injective j.castSucc = lower.val.ofBelowHeight) :
    ∃ c : Fin n, x (markerPoint k) = x (markerPoint (chain.ray c).val) ∧
      if goingRight word word.length then c.val = 0 ∧ chain.Owns 0 j.castSucc
      else c.val + 1 = n ∧ chain.Owns (Fin.last n) j.castSucc := by
  let g := Fin.last word.length
  let p := j.castSucc
  have pass := previous_ray_inside_uncovered_final_turn order cut last before turn
  have visible := visible_to_ceiling_of_ray_at_lower_root order injective stations ray
    (Or.inr before.symm) pass lower root
  let seg := gapSegment order injective
  obtain ⟨left,right,_⟩ := visible_ceiling_joins_lower_components order injective checked visible
  have belongs (q : Gap word) (under : (seg q).Within (seg g)) (low : (seg q).height < (seg g).height) :
      q ∈ chain.columns := by
    have roots := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,under,Within.refl _⟩
    have qm : q ∈ blocks.columns i := blocks.mem_columns.mpr
      ((blocks.mem_columns.mp gm).trans ((top q g).mpr roots).symm)
    rw [columns]
    exact cut.mem_terminal_prefix_side order qm (fun eq => (lt_irrefl _) (eq ▸ low))
  obtain ⟨lRun,rRun⟩ := adjacent_ray_runs k ray
  have lLow : (seg (leftTunnelColumn word k)).height < (seg g).height := by
    simpa only [seg,Segment.height,gapSegment_height,lRun] using visible.2.2.1
  have rLow : (seg (rightTunnelColumn word k)).height < (seg g).height := by
    simpa only [seg,Segment.height,gapSegment_height,rRun] using visible.2.2.1
  have lm := belongs _ left lLow
  have rm := belongs _ right rLow
  have keep : RetainedCut chain.columns k := by
    cases headed : goingRight word k.val
    · exact ⟨by simpa [rightTunnelColumn,headed] using rm,by simpa [leftTunnelColumn,headed] using lm⟩
    · exact ⟨by simpa [leftTunnelColumn,headed] using lm,by simpa [rightTunnelColumn,headed] using rm⟩
  obtain ⟨contact,lIndex,rIndex,aligned⟩ := chain.contact_indices_of_visible_ray checked keep visible
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have rayDir : goingRight word k.val = goingRight word p.val := by
    change goingRight word k.castSucc.val = goingRight word j.castSucc.val
    rw [← before]
    exact congrArg (fun w : RunIndex word => w.val % 2 == 0) (ray_same_run k ray)
  have atTurn : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have atAttach : p.succ = markerPoint j := Fin.ext rfl
  refine ⟨contact,aligned,?_⟩
  change if goingRight word g.val then contact.val = 0 ∧ chain.Owns 0 p
    else contact.val + 1 = n ∧ chain.Owns (Fin.last n) p
  cases facing : goingRight word g.val <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · have heading : goingRight word p.val = true := by
      rw [facing] at flip
      cases dir : goingRight word p.val <;> simp [dir] at flip ⊢
    have port : rightTunnelColumn word k = p := by
      rw [rightTunnelColumn,rayDir.trans heading,ite_eq_left rfl]
      exact before
    have own := (chain.index_eq_iff_owns checked rm).mp rIndex
    rw [port] at own
    have pEnd : gapRight word p = markerPoint j := (ite_eq_left heading).trans atAttach
    have gEnd : gapRight word g = markerPoint j :=
      (ite_eq_right (Bool.eq_false_iff.mp facing)).trans atTurn
    have atEnd := (chain.owner_at_ceiling_end checked own).2 (congrArg x (gEnd.trans pEnd.symm)).le
    exact ⟨congrArg Fin.val atEnd,atEnd ▸ own⟩
  · have heading : goingRight word p.val = false := by
      rw [facing] at flip
      cases dir : goingRight word p.val <;> simp [dir] at flip ⊢
    have port : leftTunnelColumn word k = p := by
      rw [leftTunnelColumn,rayDir.trans heading,ite_eq_right Bool.false_ne_true]
      exact before
    have own := (chain.index_eq_iff_owns checked lm).mp lIndex
    rw [port] at own
    have pEnd : gapLeft word p = markerPoint j :=
      (ite_eq_right (Bool.eq_false_iff.mp heading)).trans atAttach
    have gEnd : gapLeft word g = markerPoint j := (ite_eq_left facing).trans atTurn
    have atEnd := (chain.owner_at_ceiling_end checked own).1 (congrArg x (pEnd.trans gEnd.symm)).le
    exact ⟨congrArg Fin.val atEnd,atEnd ▸ own⟩

/-- For an uncovered final turn at a child root, a preceding ray
determines the folded side of the turn and all its exterior lower ports. -/
theorem Blocks.end_ports_of_uncovered_final_turn_after_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {cut : CeilingCut x (Fin.last word.length)} {n : Nat}
    (chain : CeilingSideChain order injective cut (goingRight word word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (before : k.succ = j.castSucc)
    (turn : (word.get j).switchWalls = false) (ray : (word.get k).switchWalls = true)
    (lower : LowerComponent (gapSegment order injective (Fin.last word.length)))
    (root : gapSegment order injective j.castSucc = lower.val.ofBelowHeight)
    (parity : ∀ t, (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite) :
    ∃ phase : Nat, (∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2) ∧
      cut.EndPorts chain blocks i phase := by
  let g := Fin.last word.length
  let seg := gapSegment order injective
  have columns := chain.columns_eq_sideColumns cut checked top gm (fun _ => highest)
  obtain ⟨contact,atK,attached⟩ :=
    chain.final_turn_contacts_end_child stations checked top gm columns last before turn ray lower root
  let phase := (chain.ray ⟨0,Nat.zero_lt_of_lt contact.isLt⟩).val.val % 2
  have alternates : ∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2 :=
    chain.alternating_contact_phase parity (Nat.zero_lt_of_lt contact.isLt)
  have contactSide := RayStationStack.coincident_point_parity order injective stations checked atK
  change (k.val + 1) % 2 = ((chain.ray contact).val.val + 1) % 2 at contactSide
  have phaseEq := alternates contact
  have step : k.val + 1 = j.val := congrArg Fin.val before
  refine ⟨phase,alternates,?_⟩
  intro c p pm incident port
  have pmIn := (cut.mem_sideColumns.mp pm).1
  have pne := (cut.mem_sideColumns.mp pm).2.1
  have side := (cut.mem_sideColumns.mp pm).2.2
  have inner (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  have turnCase (cg : GapIncident g c) : c = j ∧ p = j.castSucc := by
    have neq : c.castSucc ≠ g := fun eq => c.isLt.ne (congrArg Fin.val eq)
    have atEnd : c.succ = g := cg.resolve_left (fun eq => neq eq.symm) |>.symm
    have same : c = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (atEnd.trans last.symm)))
    exact ⟨same,(incident.resolve_right (fun eq => pne (eq.trans atEnd))).trans (congrArg Fin.castSucc same)⟩
  rcases port with turns | cross
  · obtain ⟨cj,pj⟩ := turnCase turns
    subst c
    subst p
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at attached ⊢
      exact ⟨attached.2,by omega⟩
    · rw [ite_eq_right dir] at attached ⊢
      exact ⟨attached.2,by omega⟩
  obtain ⟨t,own⟩ := chain.mem_columns.mp (columns.symm ▸ pm)
  have rayC := (blocks.atBoundary c cross).1
  have atPort : p = rightTunnelColumn word c ∨ p = leftTunnelColumn word c := by
    cases dir : goingRight word c.val <;>
      simpa [GapIncident,leftTunnelColumn,rightTunnelColumn,dir,or_comm] using incident
  have idx := (blocks.mem_columns.mp pmIn).symm
  rcases atPort with rfl | rfl
  · have edge := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 idx
    have atPoint := congrArg x (adjacent_ray_gaps c rayC).2
    have le : x (gapLeft word (rightTunnelColumn word c)) ≤ x (gapLeft word g) :=
      atPoint.trans edge.symm |>.le.trans (span_bounds (Within.refl (seg g))).1
    have first := (chain.owner_at_ceiling_end checked own).1 le
    have atOwn : chain.Owns 0 (rightTunnelColumn word c) := first ▸ own
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at side attached ⊢
      have lo := (chain.owner_bounds atOwn).1.trans_eq atPoint
      have nested := (inner 0).span_nested.1
      rw [(spans_ofBelowHeight _).1,edge] at nested
      have atEdge : (chain.component 0).spanLeft = x (markerPoint c) := le_antisymm lo nested
      let firstContact : Fin n := ⟨0,Nat.zero_lt_of_lt contact.isLt⟩
      have atFirst : firstContact = contact := Fin.ext attached.1.symm
      have hi := chain.leftEnd firstContact
      have diff := parity 0 (markerPoint c) (markerPoint (chain.ray firstContact).val)
        (atEdge.symm.trans (spans_ofBelowHeight _).1.symm)
        (hi.symm.trans (spans_ofBelowHeight _).2.symm)
      change (c.val + 1) % 2 ≠ ((chain.ray firstContact).val.val + 1) % 2 at diff
      rw [atFirst] at diff
      exact ⟨atOwn,by omega⟩
    · rw [ite_eq_right dir] at side
      exact (side.not_ge (le.trans cut.inside.1)).elim
  · have edge := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).2 idx
    have atPoint := congrArg x (adjacent_ray_gaps c rayC).1
    have le : x (gapRight word g) ≤ x (gapRight word (leftTunnelColumn word c)) :=
      (span_bounds (Within.refl (seg g))).2.trans (edge.trans atPoint.symm).le
    have finish := (chain.owner_at_ceiling_end checked own).2 le
    have atOwn : chain.Owns (Fin.last n) (leftTunnelColumn word c) := finish ▸ own
    by_cases dir : goingRight word word.length = true
    · rw [ite_eq_left dir] at side
      exact (cut.inside.2.not_ge (le.trans side)).elim
    · rw [ite_eq_right dir] at side attached ⊢
      have hi := atPoint.symm.trans_le (chain.owner_bounds atOwn).2
      have nested := (inner (Fin.last n)).span_nested.2
      rw [(spans_ofBelowHeight _).2,edge] at nested
      have atEdge : (chain.component (Fin.last n)).spanRight = x (markerPoint c) := le_antisymm nested hi
      have atLast : contact.succ = Fin.last n := Fin.ext attached.1
      have lo := chain.rightStart contact
      rw [atLast] at lo
      have diff := parity (Fin.last n) (markerPoint (chain.ray contact).val) (markerPoint c)
        (lo.symm.trans (spans_ofBelowHeight _).1.symm)
        (atEdge.symm.trans (spans_ofBelowHeight _).2.symm)
      change ((chain.ray contact).val.val + 1) % 2 ≠ (c.val + 1) % 2 at diff
      exact ⟨atOwn,by omega⟩

set_option maxHeartbeats 1600000 in
/-- The checked prefix supplies the lower orders for an uncovered
final turn anchored at a preceding ray. The attaching child encloses
its exterior ports even if its span extends beyond the ceiling itself. -/
theorem FinalTurnAfterRay.assemble
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (shape : FinalTurnAfterRay order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,drawn,nonempty,unmarked,cut,j,k,last,before,ray,lower,inside,root⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let word := RayDiagram.word (pre ++ [r])
  let g := Fin.last word.length
  let seg := gapSegment order injective
  let b := goingRight word word.length
  have lengthRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at lengthRead
  have length : word.length = (RayDiagram.word pre).length + 1 := by
    change (RayDiagram.word (pre ++ [r])).length = _
    rw [lengthRead,List.length_append,List.length_singleton]
  have shorter : (RayDiagram.word pre).length < word.length := length ▸ Nat.lt_succ_self _
  have idx : j.val + 1 = word.length := congrArg Fin.val last
  have attachIndex : j.val = (RayDiagram.word pre).length := Nat.succ.inj (idx.trans length)
  have turn : (word.get j).switchWalls = false := by
    have letter : word[j.val]? = some (if r.height < (pre.getLast nonempty).height then Junction.east else Junction.west) := by
      rw [attachIndex]
      change (RayDiagram.word (pre ++ [r]))[(RayDiagram.word pre).length]? = _
      rw [lengthRead,List.getElem?_append_right le_rfl]
      simp
    have value : word.get j = if r.height < (pre.getLast nonempty).height then Junction.east else Junction.west :=
      Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans letter)
    rw [value]
    split <;> rfl
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have run := (Segment.ofColumn_first_of_final_run nonempty whole g length).1
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  have rootTop := (blocks.highest_gap_eq_top_root checked top gm (@highest)).symm ▸
    (topComponent checked (seg g)).property
  have pLow : (seg j.castSucc).height < (seg g).height := by
    rw [show seg j.castSucc = _ from root]
    exact (mem_belowHeight.mp lower.val.runMem).2
  have pWithin : (seg j.castSucc).Within (seg g) := by
    rw [show seg j.castSucc = _ from root]
    exact inside
  have roots := (topComponent_eq_iff_common_container checked).mpr ⟨seg g,pWithin,Within.refl _⟩
  have pm : j.castSucc ∈ blocks.columns i := blocks.mem_columns.mpr
    ((blocks.mem_columns.mp gm).trans ((top j.castSucc g).mpr roots).symm)
  have ne : j.castSucc ≠ g := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have nonemptySide := cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest)
    (cut.mem_terminal_prefix_side order pm ne)
  obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
    (fun _ => highest) b nonemptySide
  have columns := chain.columns_eq_sideColumns cut checked top gm (fun _ => highest)
  have childUnder (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.Within (seg g) := by
    obtain ⟨q,atQ⟩ := (gapSegment_bijective order injective).2 (chain.component t).lower.val.ofBelowHeight
    have own : chain.Owns t q := by
      change (seg q).Within (chain.component t).lower.val.ofBelowHeight
      rw [show seg q = _ from atQ]
      exact Within.refl _
    exact atQ ▸ ((chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨t,own⟩)).2.1
  have parity (t : Fin (n + 1)) : (chain.component t).lower.val.ofBelowHeight.SpanSidesOpposite :=
    spanParity_of_lower_component_of_top_final_turn (chain.component t).lower (childUnder t)
      stations checked drawn whole nonempty unmarked maximal run (smallerParity _ shorter)
  obtain ⟨phase,alternates,ends⟩ := blocks.end_ports_of_uncovered_final_turn_after_ray
    chain stations checked top gm (@highest) last before turn ray lower root parity
  let partition := chain.partition first phase stations checked alternates
  have owns (t) (p : Gap word) : p ∈ partition.part t ↔ chain.Owns t p :=
    chain.mem_partition_part first phase stations checked alternates
  have attachRoot {t : Fin (n + 1)} (own : chain.Owns t j.castSucc) :
      seg j.castSucc = (chain.component t).lower.val.ofBelowHeight := by
    have under : lower.val.ofBelowHeight.Within (chain.component t).lower.val.ofBelowHeight := root ▸ own
    exact root.trans (congrArg Segment.ofBelowHeight (lower.property _ (within_ofBelowHeight_iff.mp under)))
  have data (t : Fin (n + 1)) :
      ∃ out : partition.ChildOrder height t, ∀ p ∈ partition.part t,
        (∀ q ∈ partition.part t, q ≠ p → height (gapRun word q) < height (gapRun word p)) →
        ∀ q ∈ partition.part t, q ≠ p →
          InsideTunnel (coordinateInterval out.order.coord q) (coordinateInterval out.order.coord p) := by
    obtain ⟨p,inRoof,low,component⟩ := partition.lower_component_columns t drawn whole
      (chain.component t).lower (childUnder t) (owns t)
    refine partition.exists_child_order_of_maximal_final_run_with_enclosure order injective
      drawn whole nonempty _ run (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal)
      p inRoof low component (fun a am al => Or.inl ?_) (smaller _ shorter)
    have atAttach : a = j.castSucc := Fin.ext (al.trans attachIndex.symm)
    subst a
    intro q qm ne
    have under : (seg q).Within (seg j.castSucc) := (attachRoot ((owns t _).mp am)).symm ▸ (owns t q).mp qm
    have strict := lt_of_le_of_ne under.height_le
      (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
    simpa only [seg,Segment.height,gapSegment_height] using strict
  choose children enclosesChild using data
  obtain ⟨oneSide,compare⟩ := cut.exists_side_wall_order_of_chain_with_comparisons
    checked stations top gm (fun _ => highest) phase chain alternates children ends
  have none (d : Bool) (other : d ≠ b) : cut.sideColumns blocks i d = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨p,pm⟩
    have near := cut.side_columns_before_after order pm
    have outside : g.val < p.val := by
      change (if d == b then p.val < g.val else g.val < p.val) at near
      simpa [other] using near
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ p.isLt)) outside
  let sides (d : Bool) : CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i d) :=
    if equal : d = b then equal.symm ▸ oneSide else CeilingCut.SideWallOrder.of_empty (none d equal)
  have atSide : sides b = oneSide := by simp [sides]
  obtain ⟨result,_,enclosed,_⟩ := cut.exists_local_wall_order_of_compatible_side_orders order gm
    (fun _ => highest) true (fun d => (sides d).order) (fun d => (sides d).nested) (fun d => (sides d).free) (by
      intro c a p turnAt cross inc pMem pNe _
      have trim {z : Fin word.length} (inc : IncidentCut (cut.sideColumns blocks i true ∪
          cut.sideColumns blocks i false) g z) :
          z = j ∧ portColumn g z = j.castSucc ∧ portColumn g z ∈ cut.sideColumns blocks i b := by
        have ne : z.castSucc ≠ g := fun eq => z.isLt.ne (congrArg Fin.val eq)
        rcases inc with ⟨eq,_⟩ | ⟨eq,mem⟩
        · exact (ne eq).elim
        · have sj : z = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (eq.trans last.symm)))
          have atP : portColumn g z = z.castSucc := ite_eq_right ne
          have sideMem : z.castSucc ∈ cut.sideColumns blocks i b := by
            rcases Finset.mem_union.mp mem with yes | no
            · exact cut.mem_terminal_prefix_side order (cut.mem_sideColumns.mp yes).1 ne
            · exact cut.mem_terminal_prefix_side order (cut.mem_sideColumns.mp no).1 ne
          exact ⟨sj,atP.trans (congrArg Fin.castSucc sj),atP.symm ▸ sideMem⟩
      obtain ⟨cj,atQ,qMem⟩ := trim turnAt
      have pSide := cut.mem_terminal_prefix_side order pMem pNe
      have atQ' : portColumn g c = c.castSucc := cj.symm ▸ atQ
      have cg : GapIncident g c := Or.inr (cj.symm ▸ last.symm)
      have pEnd := ends a pSide inc (Or.inr cross)
      have qEnd := ends c qMem (Or.inl atQ') (Or.inl cg)
      by_cases same : p = portColumn g c
      · exact Or.inl same
      refine Or.inr ⟨b,pSide,qMem,?_⟩
      rw [atSide]
      have lift (t : Fin (n + 1)) (pOwn : chain.Owns t p) (qOwn : chain.Owns t (portColumn g c)) :
          InsideTunnel (coordinateInterval oneSide.order.coord p)
            (coordinateInterval oneSide.order.coord (portColumn g c)) := by
        have pPart := (owns _ _).mpr pOwn
        have qPart := (owns _ _).mpr qOwn
        have high (q : Gap word) (qm : q ∈ partition.part t) (ne : q ≠ portColumn g c) :
            height (gapRun word q) < height (gapRun word (portColumn g c)) := by
          rw [atQ] at qOwn ne ⊢
          have under : (seg q).Within (seg j.castSucc) := (attachRoot qOwn).symm ▸ (owns _ _).mp qm
          have low := lt_of_le_of_ne under.height_le
            (fun eq => ne (gapSegment_injective order injective (under.eq_of_height_eq checked eq)))
          simpa only [seg,Segment.height,gapSegment_height] using low
        have inside := enclosesChild t _ qPart high _ pPart same
        exact ⟨(compare t qPart pPart).mpr inside.1,(compare t pPart qPart).mpr inside.2⟩
      by_cases side : b = true
      · have pa := (ite_eq_left side) ▸ pEnd
        have qa := (ite_eq_left side) ▸ qEnd
        exact lift 0 pa.1 qa.1
      · have pa := (ite_eq_right side) ▸ pEnd
        have qa := (ite_eq_right side) ▸ qEnd
        exact lift (Fin.last n) pa.1 qa.1)
  have span := spanSidesOpposite_of_uncovered_final_run_after_ray stations checked drawn nonempty unmarked
    rootTop cut last before ray lower inside root smallerParity
  apply blocks.hasCheckedComponentOrder_of_outermost top gm (@highest) result enclosed
  intro a c cross meet enter exit same
  have lo := (blocks.span_edges_at_interfaces checked top gm (@highest) cross).1 enter
  have hi := (blocks.span_edges_at_interfaces checked top gm (@highest) meet).2 exit
  have sides := span (markerPoint a) (markerPoint c) lo.symm hi.symm
  change (a.val + 1) % 2 ≠ (c.val + 1) % 2 at sides
  omega

/-- For an uncovered marked final gap, the lower children and their
span parities both come from the clipped prefix. No spanning gaps or
separate assumptions about exterior ports are needed. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_final_ray_of_smaller_span_parities
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat} {first : Bool}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])), blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (gm : Fin.last _ ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last _ →
      height (gapRun _ p) < height (gapRun _ (Fin.last _)))
    (uncovered : ¬ GapCovered x height (Fin.last _))
    (smaller : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < (RayDiagram.word (pre ++ [r])).length →
      CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  let long := RayDiagram.word (pre ++ [r])
  let g := Fin.last long.length
  let b := goingRight long long.length
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨cut⟩ := blocks.exists_ceiling_cut_of_uncovered order gm uncovered (fun _ => highest)
  by_cases existsLower : ∃ p ∈ blocks.columns i, p ≠ g
  · obtain ⟨p,pm,pg⟩ := existsLower
    have onSide : p ∈ cut.sideColumns blocks i b := cut.mem_terminal_prefix_side order pm pg
    obtain ⟨n,⟨chain⟩⟩ := blocks.exists_ceiling_side_chain cut order injective stations checked gm
      (fun _ => highest) b (cut.side_nonempty_of_mem_sideColumns checked top gm (fun _ => highest) onSide)
    have parity (k : Fin (n + 1)) : (chain.component k).lower.val.ofBelowHeight.SpanSidesOpposite := by
      let lower := (chain.component k).lower
      obtain ⟨q,hq⟩ := (gapSegment_bijective order injective).2 lower.val.ofBelowHeight
      have owns : chain.Owns k q := by
        change (gapSegment order injective q).Within lower.val.ofBelowHeight
        rw [hq]
        exact Within.refl _
      have data := (chain.mem_columns_iff_within_side checked).mp (chain.mem_columns.mpr ⟨k,owns⟩)
      have under := hq ▸ data.2.1
      exact spanParity_of_lower_component_of_top_final_ray lower under stations checked drawn whole marks maximal smallerParity
    obtain ⟨runs,valid,embed,deleted,read,_,_,_⟩ :=
      exists_scaled_top_final_ray_clip_preserving_components whole marks maximal
    let short := RayDiagram.word runs
    have len : long.length = short.length + 1 := by
      change long = short ++ [_] at read
      rw [read,List.length_append,List.length_singleton]
    let j : Fin long.length := ⟨short.length, by omega⟩
    have atLast : j.succ = g := Fin.ext (show short.length + 1 = long.length from len.symm)
    obtain ⟨left,right⟩ := cut.span_edges_of_final_ray order injective checked
      (j := j) atLast (last_written_ray read j rfl)
    obtain ⟨phase,alternates,ends⟩ := blocks.phase_and_end_ports_of_span_parities stations checked top
      gm (fun _ => highest) cut chain left right parity
    have span := Segment.spanSidesOpposite_of_endpoint_span stations checked left right
    have opposite {j k : Fin long.length} (jc : blocks.index j.castSucc ≠ blocks.index j.succ)
        (kc : blocks.index k.castSucc ≠ blocks.index k.succ)
        (enter : blocks.index (rightTunnelColumn long j) = i)
        (exit : blocks.index (leftTunnelColumn long k) = i) : j.val % 2 ≠ k.val % 2 := by
      have ne := span (markerPoint j) (markerPoint k)
        (((blocks.span_edges_at_interfaces checked top gm highest jc).1 enter).symm)
        (((blocks.span_edges_at_interfaces checked top gm highest kc).2 exit).symm)
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at ne
      omega
    exact blocks.hasCheckedComponentOrder_of_uncovered_terminal_ray stations checked top
      ⟨pre,r,keep,m,drawn,marks,cut,gm,(fun _ => highest),n,phase,chain,alternates,ends,@opposite⟩ smaller
  · apply blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
    intro j both
    by_cases first : j.castSucc = g
    · exact existsLower ⟨j.succ,both.2,fun second => Fin.castSucc_lt_succ.ne (first.trans second.symm)⟩
    · exact existsLower ⟨j.castSucc,both.1,first⟩

/-- Data for reassembling a covered terminal gap after its last ray is
removed. Its lower children get their orders from the shorter word. -/
structure Blocks.CoveredTerminalRayCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  prefixRuns : List Run
  last : Run
  retained : List RayMatching.Mark
  mark : RayMatching.Mark
  drawing : drawWord x height = prefixRuns ++ [last]
  marks : last.marks = retained ++ [mark]
  contacts : Nat
  chain : CoveredCeilingChain order injective (Fin.last word.length) contacts
  covered : GapCovered x height (Fin.last word.length)
  columns : blocks.columns i = insert (Fin.last word.length) chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  exterior : blocks.LowerPortsSpan chain i

/-- The covered terminal gap reassembles from child orders for the
strictly shorter word obtained by deleting its last ray. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_terminal_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredTerminalRayCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨pre,r,keep,m,drawn,marks,n,chain,covered,columns,opposite,exterior⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  let long := RayDiagram.word (pre ++ [r])
  let ceiling := Fin.last long.length
  have gm : ceiling ∈ blocks.columns i := columns.symm ▸ Finset.mem_insert_self _ _
  have highest {q : Gap long} (qm : q ∈ blocks.columns i) (ne : q ≠ ceiling) :
      height (gapRun long q) < height (gapRun long ceiling) := by
    have mem := (Finset.mem_insert.mp (columns ▸ qm)).resolve_left ne
    have h := ((chain.mem_lowerColumns_iff_within checked).mp mem).1
    simpa only [Segment.height, gapSegment_height] using h
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have maximal := final_gap_isTop blocks checked top drawn rfl gm (fun _ => highest)
  obtain ⟨children⟩ := chain.exists_child_orders_of_top_final_ray stations checked drawn whole
    marks maximal opposite smaller
  have noCut (j : Fin long.length) : ¬ IncidentCut chain.lowerColumns ceiling j :=
    no_lower_cut_at_final_ray (pre := pre) marks height chain.lowerColumns
      (fun p pm => by simpa only [Segment.height, gapSegment_height] using
        ((chain.mem_lowerColumns_iff_within checked).mp pm).1) j
  exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top
    ⟨ceiling,n,chain,covered,columns,opposite,fun j incident => (noCut j incident).elim,exterior,children⟩

/-- Spanning interior gaps fix the relative sides of successive contacts.
Cut-free end children supply the spanning lower exterior ports. -/
def Blocks.CoveredTerminalRayCeiling.of_spanning_children
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    {n : Nat} (chain : CoveredCeilingChain order injective (Fin.last word.length) n)
    (covered : GapCovered x height (Fin.last word.length))
    (columns : blocks.columns i = insert (Fin.last word.length) chain.lowerColumns)
    (contacts : 0 < n)
    (interior : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p, chain.Spans k p)
    (noEndCuts : ∀ k : Fin (n + 1), (k = 0 ∨ k = Fin.last n) →
      ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (exterior : blocks.LowerPortsNonterminal chain i) :
    blocks.CoveredTerminalRayCeiling i order injective where
  prefixRuns := pre
  last := r
  retained := keep
  mark := m
  drawing := drawn
  marks := marks
  contacts := n
  chain := chain
  covered := covered
  columns := columns
  opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j k next
    have bound : j.succ.val < n := by change j.val + 1 < n; rw [next]; exact k.isLt
    obtain ⟨p, _, lo, hi⟩ := interior j.succ (Nat.succ_pos j.val) bound
    exact ⟨p, lo, hi⟩)
  exterior := blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked
    columns contacts noEndCuts exterior

/-- A marked final gap is assembled from shorter checked words in
both the covered and uncovered cases. -/
theorem Blocks.hasCheckedComponentOrder_of_marked_final_gap
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} {keep : List RayMatching.Mark} {m : RayMatching.Mark}
    (drawn : drawWord x height = pre ++ [r]) (marks : r.marks = keep ++ [m])
    (gm : Fin.last word.length ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ Fin.last word.length →
      height (gapRun word p) < height (gapRun word (Fin.last word.length)))
    (smaller : ∀ w : List Junction, w.length < word.length → CheckedComponentOrders w)
    (smallerParity : ∀ w : List Junction, w.length < word.length → CheckedSpanSides w) :
    blocks.HasCheckedComponentOrder order injective i := by
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  by_cases covered : GapCovered x height (Fin.last _)
  · obtain ⟨_, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective stations checked covered
    have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (@highest)
    exact (blocks.hasCheckedComponentOrder_of_covered_terminal_ray_of_smaller_span_parities
      stations checked top drawn marks chain columns covered smaller smallerParity).1
  · exact blocks.hasCheckedComponentOrder_of_uncovered_final_ray_of_smaller_span_parities
      stations checked top drawn marks gm highest covered smaller smallerParity

/-- If a covered final turn attaches at a child root whose other end
is a ray inside the ceiling, the attachment uses that end child's
exposed side. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.final_turn_port_of_previous_ray
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {order : WordDrawingOrder x height} {injective : Function.Injective height} {n : Nat}
    (chain : CoveredCeilingChain order injective (Fin.last word.length) n)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ a b : Fin n, a.val + 1 = b.val →
      (chain.ray a).val.val % 2 ≠ (chain.ray b).val.val % 2)
    {j k : Fin word.length} (last : j.succ = Fin.last word.length) (turn : (word.get j).switchWalls = false)
    (before : k.succ = j.castSucc) (ray : (word.get k).switchWalls = true)
    (pass : InGap x (markerPoint k) (Fin.last word.length))
    {t : Fin (n + 1)} (root : gapSegment order injective j.castSucc = (chain.component t).val.val.ofBelowHeight) :
    (chain.Owns 0 j.castSucc ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.Owns (Fin.last n) j.castSucc ∧ j.val % 2 = (chain.phase + n) % 2) := by
  let g := Fin.last word.length
  let p := j.castSucc
  have seen := visible_to_ceiling_of_ray_at_lower_root order injective stations ray
    (Or.inr before.symm) pass (chain.component t).val root
  let contact := chain.ray.symm ⟨k,seen⟩
  have atK : (chain.ray contact).val = k := congrArg Subtype.val (chain.ray.apply_symm_apply _)
  have own : chain.Owns t p := by
    change (gapSegment order injective p).Within (chain.component t).val.val.ofBelowHeight
    rw [show gapSegment order injective p = _ from root]
    exact Within.refl _
  have point : g.castSucc = markerPoint j := Fin.ext (congrArg Fin.val last).symm
  have flip := travel_reverses_at_turn turn
  change goingRight word j.succ.val = !goingRight word p.val at flip
  rw [last] at flip
  change goingRight word g.val = !goingRight word p.val at flip
  have rayDir : goingRight word k.val = goingRight word p.val := by
    change goingRight word k.castSucc.val = goingRight word j.castSucc.val
    rw [← before]
    exact congrArg (fun w : RunIndex word => w.val % 2 == 0) (ray_same_run k ray)
  have step : k.val + 1 = j.val := congrArg Fin.val before
  have phase := chain.contact_parity opposite contact
  rw [atK] at phase
  have ends := chain.owner_at_ceiling_end checked own
  cases dir : goingRight word g.val
  · have prior : goingRight word p.val = true := by
      rw [dir] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have equal : x (gapRight word p) = x (gapRight word g) := by
      simp only [gapRight,prior,dir,ite_true,ite_false,Bool.false_eq_true,point]
      rfl
    have atEnd := ends.2 equal.ge
    have col : rightTunnelColumn word k = p := by
      rw [rightTunnelColumn,rayDir.trans prior,ite_eq_left rfl]
      exact before
    have picked := chain.rightPort contact
    rw [atK,col] at picked
    have loc := chain.owns_unique checked picked (atEnd ▸ own : chain.Owns (Fin.last n) p)
    have index : contact.val + 1 = n := congrArg Fin.val loc
    exact Or.inr ⟨atEnd ▸ own,by omega⟩
  · have prior : goingRight word p.val = false := by
      rw [dir] at flip
      cases heading : goingRight word p.val <;> simp [heading] at flip ⊢
    have equal : x (gapLeft word p) = x (gapLeft word g) := by
      simp only [gapLeft,prior,dir,ite_true,ite_false,Bool.false_eq_true,point]
      rfl
    have atEnd := ends.1 equal.le
    have col : leftTunnelColumn word k = p := by
      rw [leftTunnelColumn,rayDir.trans prior,ite_eq_right Bool.false_ne_true]
      exact before
    have picked := chain.leftPort contact
    rw [atK,col] at picked
    have loc := chain.owns_unique checked picked (atEnd ▸ own : chain.Owns 0 p)
    have index : contact.val = 0 := congrArg Fin.val loc
    exact Or.inl ⟨atEnd ▸ own,by omega⟩


end MapFolding.ComponentAssembly
