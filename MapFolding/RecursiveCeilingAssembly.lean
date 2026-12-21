import MapFolding.TurnSweepAssembly

/-! Covered ceilings assemble recursively when every nested ceiling is
in an interior child. Above each successive ceiling, one more gap
passes through every internal ray abscissa. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {m : Nat}

mutual

/-- A covered ceiling with cut-free end children. Its interior children
retain only turns or have covered ceilings of their own. The index adds
the endpoint crossing parity to the number of higher gaps. An odd index
requires opposite span sides for turn-only interior children.
Nested ceilings derive those sides recursively. -/
inductive CoveredCeilingDecomposition (order : WordDrawingOrder x height)
    (injective : Function.Injective height) :
    {g : Gap word} → {m : Nat} → CoveredCeilingChain order injective g m → Nat → Prop where
  | node {g m higher} {chain : CoveredCeilingChain order injective g m}
      (covered : GapCovered x height g) (contacts : 0 < m)
      (noEndCuts : ∀ v : Fin (m + 1), (v = 0 ∨ v = Fin.last m) →
        ∀ j : Fin word.length, ¬ (chain.Owns v j.castSucc ∧ chain.Owns v j.succ))
      (turnSpanSides : Odd higher → ∀ v : Fin (m + 1), 0 < v.val → v.val < m →
        (∀ j : Fin word.length, chain.Owns v j.castSucc → chain.Owns v j.succ →
          (word.get j).switchWalls = false) → (chain.component v).val.val.ofBelowHeight.SpanSidesOpposite)
      (interior : ∀ v : Fin (m + 1), 0 < v.val → v.val < m →
        CoveredInteriorChild order injective chain v higher) :
      CoveredCeilingDecomposition order injective chain higher

/-- A branch of a covered decomposition is a turn-only child or a
smaller covered ceiling. -/
inductive CoveredInteriorChild (order : WordDrawingOrder x height)
    (injective : Function.Injective height) :
    {g : Gap word} → {m : Nat} → CoveredCeilingChain order injective g m → Fin (m + 1) → Nat → Prop where
  | turns {g m higher} {chain : CoveredCeilingChain order injective g m} {t : Fin (m + 1)}
      (turns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) :
      CoveredInteriorChild order injective chain t higher
  | ceiling {g m higher} {chain : CoveredCeilingChain order injective g m} {t : Fin (m + 1)}
      {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
      (root : gapSegment order injective q = (chain.component t).val.val.ofBelowHeight)
      (shape : CoveredCeilingDecomposition order injective child (higher + 1)) :
      CoveredInteriorChild order injective chain t higher

end

private theorem interior_index_of_not_end {t : Fin (m + 1)}
    (inside : ¬ (t = 0 ∨ t = Fin.last m)) : 0 < t.val ∧ t.val < m :=
  ⟨Nat.pos_of_ne_zero (fun eq => inside (Or.inl (Fin.ext eq))),
    lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun eq => inside (Or.inr (Fin.ext eq)))⟩

private theorem even_and_order_of_cut_free_child (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ)) :
    Even (chain.childRays t).card ∧
      ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
        Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  refine ⟨?_, fun opposite => chain.child_order_of_no_retained_cuts first stations checked opposite t noCut⟩
  rw [chain.childRays_eq_empty_of_internal_turns t (fun j a b => (noCut j ⟨a, b⟩).elim), Finset.card_empty]
  exact Even.zero

private theorem even_and_order_of_turn_child (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1))
    (after : 0 < t.val) (before : t.val < m)
    (turns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    Even (chain.childRays t).card ∧
      ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
        Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  refine ⟨?_, fun opposite => ?_⟩
  · rw [chain.childRays_eq_empty_of_internal_turns t turns, Finset.card_empty]
    exact Even.zero
  · let l : Fin m := ⟨t.val - 1, by omega⟩
    let r : Fin m := ⟨t.val, before⟩
    have atT : l.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
    have adjacent : l.val + 1 = r.val := congrArg Fin.val atT
    rw [← atT] at turns ⊢
    exact chain.exists_interior_child_order_of_internal_turns stations checked opposite l r adjacent turns

private theorem rightEndParity_eq_of_turn_interval {p q : Gap word} (ordered : p ≤ q)
    (turns : ∀ j : Fin word.length, p ≤ j.castSucc → j.succ ≤ q →
      (word.get j).switchWalls = false) :
    rightEndParity word p = rightEndParity word q := by
  induction q using Fin.induction with
  | zero => rw [le_antisymm ordered (Fin.zero_le _)]
  | succ j ih =>
    by_cases same : p = j.succ
    · rw [same]
    · have earlier : p ≤ j.castSucc := by
        have ne := Fin.val_injective.ne same
        change p.val ≤ j.val + 1 at ordered
        change p.val ≠ j.val + 1 at ne
        exact show p.val ≤ j.val by omega
      exact (ih earlier (fun k lo hi => turns k lo (hi.trans (Fin.castSucc_le_succ j)))).trans
        (rightEndParity_eq_of_turn (turns j earlier le_rfl))

/-- A turn-only traversal within a child can certify both span sides.
Its first and last gaps can reach the two extremes separately. -/
theorem _root_.MapFolding.RayFaceAccounting.CoveredCeilingChain.spanSidesOpposite_of_turn_subpath
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)} {p q : Gap word}
    (left : x (gapLeft word p) = (chain.component t).val.val.spanLeft)
    (right : x (gapRight word q) = (chain.component t).val.val.spanRight)
    (own : ∀ r, min p q ≤ r → r ≤ max p q → chain.Owns t r)
    (turns : ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  have inside : ∀ j : Fin word.length, min p q ≤ j.castSucc → j.succ ≤ max p q →
      (word.get j).switchWalls = false := fun j lo hi =>
    turns j (own _ lo ((Fin.castSucc_le_succ j).trans hi))
      (own _ (lo.trans (Fin.castSucc_le_succ j)) hi)
  have same : rightEndParity word p = rightEndParity word q := by
    rcases le_total p q with ordered | ordered
    · exact rightEndParity_eq_of_turn_interval ordered (by simpa only [min_eq_left ordered,max_eq_right ordered] using inside)
    · exact (rightEndParity_eq_of_turn_interval ordered (by simpa only [min_eq_right ordered,max_eq_left ordered] using inside)).symm
  have rightParity (r : Gap word) : rightEndParity word r = ((gapRight word r).val + 1) % 2 := by
    cases dir : goingRight word r.val <;> simp [rightEndParity,gapRight,dir]
    omega
  have diff : (gapLeft word p).val % 2 ≠ (gapRight word p).val % 2 := by
    cases dir : goingRight word p.val <;> simp [gapLeft,gapRight,dir] <;> omega
  intro a b lo hi
  rw [(spans_ofBelowHeight _).1,← left] at lo
  rw [(spans_ofBelowHeight _).2,← right] at hi
  rw [RayStationStack.coincident_point_parity order injective stations checked lo,
    RayStationStack.coincident_point_parity order injective stations checked hi]
  rw [rightParity,rightParity] at same
  omega

private theorem opposite_contacts_of_local_span (chain : CoveredCeilingChain order injective g m)
    (l r : Fin m) (next : l.val + 1 = r.val)
    (parity : (chain.component l.succ).val.val.ofBelowHeight.SpanSidesOpposite) :
    (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
  have nextChild : l.succ = r.castSucc := Fin.ext next
  have left := (spans_ofBelowHeight (chain.component l.succ).val.val).1.trans (chain.rightStart l)
  have right := (spans_ofBelowHeight (chain.component l.succ).val.val).2.trans (nextChild ▸ chain.leftEnd r)
  have h := parity (markerPoint (chain.ray l).val) (markerPoint (chain.ray r).val) left.symm right.symm
  change ((chain.ray l).val.val + 1) % 2 ≠ ((chain.ray r).val.val + 1) % 2 at h
  omega

/-- A covered decomposition under an interior child gives an even ray
count, opposite span sides, and a wall order with exposed joining walls. -/
theorem CoveredCeilingDecomposition.even_span_and_order_of_crossing_parity
    {g : Gap word} {m : Nat} (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)}
    (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (start : ¬ parent.Owns t 0) (finish : ¬ parent.Owns t (Fin.last word.length))
    {higher : Finset (Gap word)} {offset : Nat}
    (above : CeilingUpperGaps x height q higher) (ends : WordEndCrossingParity x q offset)
    (shape : CoveredCeilingDecomposition order injective child (higher.card + offset)) :
    Even (parent.childRays t).card ∧ (gapSegment order injective q).SpanSidesOpposite ∧
      ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (parent.ray l).val.val % 2 ≠ (parent.ray r).val.val % 2),
        Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) := by
  rcases shape with ⟨covered, contacts, noEndCuts, turnSpanSides, interior⟩
  have inside {v : Fin (n + 1)} {p : Gap word} (own : child.Owns v p) : parent.Owns t p :=
    (parent.owns_iff_insert_lowerColumns child checked root p).mpr
      (Finset.mem_insert_of_mem (child.mem_lowerColumns.mpr ⟨v, own⟩))
  have outerParity (v : Fin (n + 1)) (atEnd : v = 0 ∨ v = Fin.last n) :
      (child.component v).val.val.ofBelowHeight.SpanSidesOpposite :=
    child.child_spanSidesOpposite_of_no_retained_cuts_of_turn_attachment stations checked v
      (parent.incident_nested_ceiling_of_leaving_turn after before child stations checked root)
      (noEndCuts v atEnd) (fun h => start (inside h)) (fun h => finish (inside h))
  have localChild (v : Fin (n + 1)) :
      Even (child.childRays v).card ∧
        (Odd (higher.card + offset) → (child.component v).val.val.ofBelowHeight.SpanSidesOpposite) ∧
        ∀ (opposite : ∀ l r : Fin n, l.val + 1 = r.val →
          (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2),
          Nonempty ((child.partition first stations checked opposite).ChildOrder height v) := by
    by_cases atEnd : v = 0 ∨ v = Fin.last n
    · obtain ⟨even,order⟩ := even_and_order_of_cut_free_child child stations checked v (noEndCuts v atEnd)
      exact ⟨even,fun _ => outerParity v atEnd,order⟩
    · obtain ⟨lowIndex, highIndex⟩ := interior_index_of_not_end atEnd
      cases interior v lowIndex highIndex with
      | turns turns =>
        obtain ⟨even,order⟩ := even_and_order_of_turn_child child stations checked v lowIndex highIndex turns
        exact ⟨even,fun odd => turnSpanSides odd v lowIndex highIndex turns,order⟩
      | ceiling =>
        rename_i ceiling size nested topGap branch
        have own := (child.owns_iff_insert_lowerColumns nested checked topGap ceiling).mpr
          (Finset.mem_insert_self _ _)
        have strictlyInside := child.gap_strictly_inside_ceiling checked lowIndex highIndex own
        have nextAbove := ceilingUpperGaps_of_interior_child child checked lowIndex highIndex nested topGap above
        have count : (insert q higher).card = higher.card + 1 :=
          Finset.card_insert_of_notMem (fun h => (lt_irrefl _) (above.1 q h))
        have nextCount : (insert q higher).card + offset = higher.card + offset + 1 := by omega
        rw [← nextCount] at branch
        obtain ⟨even,opposite,order⟩ := even_span_and_order_of_crossing_parity child stations checked
          lowIndex highIndex nested topGap (fun h => start (inside h)) (fun h => finish (inside h))
          nextAbove (ends.of_inside ⟨strictlyInside.1.le, strictlyInside.2.le⟩) branch
        exact ⟨even,fun _ => topGap ▸ opposite,order⟩
  have even := even_child_rays_of_covered_ceiling_crossing_parity parent stations checked child root covered above ends
    (fun v => (localChild v).1)
  have childOpposite (l r : Fin n) (next : l.val + 1 = r.val) :
      (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2 := by
    rcases Nat.even_or_odd (higher.card + offset) with parity | parity
    · have castParity := raysAt_parity_of_crossing_parity (order := order) (injective := injective)
        stations checked (child.ray l).property above ends
      rw [Nat.cast_add, parity.natCast_zmod_two, Nat.cast_one, zero_add] at castParity
      exact (child.opposite_contacts_iff_even_child_rays stations checked l r next
        (fun h => start (inside h)) (fun h => finish (inside h))
        (ZMod.natCast_eq_one_iff_odd.mp castParity)).mpr (localChild l.succ).1
    · exact opposite_contacts_of_local_span child l r next ((localChild l.succ).2.1 parity)
  refine ⟨even,child.spanSidesOpposite_of_end_children stations checked covered childOpposite outerParity,
    fun opposite => ?_⟩
  exact parent.assemble_interior_covered_child stations checked opposite t after before child covered
    contacts root start finish noEndCuts childOpposite (fun v => Classical.choice ((localChild v).2.2 childOpposite))
termination_by height (gapRun word q)
decreasing_by exact ((child.owns_iff_span_overlap checked).mp own).1

theorem CoveredCeilingDecomposition.even_and_order_of_crossing_parity
    {g : Gap word} {m : Nat} (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)}
    (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (start : ¬ parent.Owns t 0) (finish : ¬ parent.Owns t (Fin.last word.length))
    {higher : Finset (Gap word)} {offset : Nat}
    (above : CeilingUpperGaps x height q higher) (ends : WordEndCrossingParity x q offset)
    (shape : CoveredCeilingDecomposition order injective child (higher.card + offset)) :
    Even (parent.childRays t).card ∧
      ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (parent.ray l).val.val % 2 ≠ (parent.ray r).val.val % 2),
        Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) := by
  obtain ⟨even,_,order⟩ := CoveredCeilingDecomposition.even_span_and_order_of_crossing_parity parent stations checked
    after before child root start finish above ends shape
  exact ⟨even,order⟩

theorem CoveredCeilingDecomposition.even_and_order
    {g : Gap word} {m : Nat} (parent : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {t : Fin (m + 1)}
    (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (start : ¬ parent.Owns t 0) (finish : ¬ parent.Owns t (Fin.last word.length))
    {higher : Finset (Gap word)} (above : CeilingUpperGaps x height q higher) (ends : WordEndsToOneSide x q)
    (shape : CoveredCeilingDecomposition order injective child higher.card) :
    Even (parent.childRays t).card ∧
      ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
        (parent.ray l).val.val % 2 ≠ (parent.ray r).val.val % 2),
        Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) :=
  even_and_order_of_crossing_parity parent stations checked after before child root start finish
    above ends.crossingParity (by simpa only [Nat.add_zero] using shape)

private theorem Blocks.even_and_order_of_recursive_interior_child
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ ∃ (q : Gap word) (n : Nat) (child : CoveredCeilingChain order injective q n),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight ∧
          CoveredCeilingDecomposition order injective child 1)) :
    ∀ (t : Fin (m + 1)), ¬ (t = 0 ∨ t = Fin.last m) →
      Even (chain.childRays t).card ∧
        ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
          (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
          Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
  intro t atEnd
  have rootAbove := blocks.ceilingUpperGaps_empty chain checked columns
  obtain ⟨after, before⟩ := interior_index_of_not_end atEnd
  rcases interior t after before with turns | ⟨apart, q, n, child, root, shape⟩
  · exact even_and_order_of_turn_child chain stations checked t after before turns
  · have childAbove := ceilingUpperGaps_of_interior_child chain checked after before child root rootAbove
    have own := (chain.owns_iff_insert_lowerColumns child checked root q).mpr (Finset.mem_insert_self _ _)
    exact CoveredCeilingDecomposition.even_and_order chain stations checked after before child root
      (fun h => apart (chain.owns_unique checked h start))
      (fun h => apart (chain.owns_unique checked h finish)) childAbove
      (wordEndsToOneSide_of_distinct_children chain checked apart start finish own)
      (by simpa only [Finset.insert_empty, Finset.card_singleton] using shape)

/-- Spanning ports allow turn-only end children even when interior
children contain covered ceilings of arbitrary depth. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_spanning_ports_and_recursive_children
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (turnSpans : ∀ j, IncidentCut chain.lowerColumns g j → ∃ t, chain.Spans t (portColumn g j))
    (exterior : blocks.LowerPortsSpan chain i)
    (endTurns : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false)
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ ∃ (q : Gap word) (n : Nat) (child : CoveredCeilingChain order injective q n),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight ∧
          CoveredCeilingDecomposition order injective child 1)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have localChild := blocks.even_and_order_of_recursive_interior_child chain stations checked columns
    start finish interior
  have even (t : Fin (m + 1)) : Even (chain.childRays t).card := by
    by_cases atEnd : t = 0 ∨ t = Fin.last m
    · rw [chain.childRays_eq_empty_of_internal_turns t (endTurns t atEnd),Finset.card_empty]
      exact Even.zero
    · exact (localChild t atEnd).1
  have opposite := blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child
    chain stations checked covered columns even start finish
  exact Blocks.SpanningCoveredCeiling.of_turn_only_end_children blocks chain stations checked covered
    columns turnSpans exterior endTurns opposite (fun t atEnd => (localChild t atEnd).2 opposite)

/-- Assemble a maximal covered component with recursively covered
interior children. Both word ends belong to one child, and the nested
decompositions are among the other children. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_nonterminal_ports_and_recursive_children
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns) (contacts : 0 < m)
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i)
    (noEndCuts : ∀ t : Fin (m + 1), (t = 0 ∨ t = Fin.last m) →
      ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ))
    {u : Fin (m + 1)} (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (interior : ∀ t : Fin (m + 1), 0 < t.val → t.val < m →
      (∀ j : Fin word.length, chain.Owns t j.castSucc → chain.Owns t j.succ →
        (word.get j).switchWalls = false) ∨
      (t ≠ u ∧ ∃ (q : Gap word) (n : Nat) (child : CoveredCeilingChain order injective q n),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight ∧
          CoveredCeilingDecomposition order injective child 1)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have localChild (t : Fin (m + 1)) :
      Even (chain.childRays t).card ∧
        ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
          (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
          Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
    by_cases atEnd : t = 0 ∨ t = Fin.last m
    · exact even_and_order_of_cut_free_child chain stations checked t (noEndCuts t atEnd)
    · exact blocks.even_and_order_of_recursive_interior_child chain stations checked columns
        start finish interior t atEnd
  have opposite := blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child
    chain stations checked covered columns (fun t => (localChild t).1) start finish
  exact ⟨g, m, chain, covered, columns, opposite,
    fun j inc pos => chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc pos
      (turnPorts j inc).1 (turnPorts j inc).2,
    blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns contacts noEndCuts exterior,
    fun t => Classical.choice ((localChild t).2 opposite)⟩

/-- A maximal covered decomposition can be assembled when the word
ends lie outside the component and give constant crossing parity. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_exterior_word_ends_and_decomposition
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    {offset : Nat} (ends : WordEndCrossingParity x g offset) (noStart : blocks.index (0 : Gap word) ≠ i)
    (noFinish : blocks.index (Fin.last word.length) ≠ i)
    (shape : CoveredCeilingDecomposition order injective chain offset) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have spans : Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) := by
    cases shape with
    | node covered contacts noEndCuts turnSpanSides interior =>
      have inside {p : Gap word} (mem : p ∈ chain.lowerColumns) : blocks.index p = i :=
        (blocks.mem_columns.mp (columns.symm ▸ Finset.mem_insert_of_mem mem)).symm
      have nonterminal {p : Gap word} (mem : p ∈ chain.lowerColumns) :
          p ≠ 0 ∧ p ≠ Fin.last word.length :=
        ⟨fun eq => noStart (eq ▸ inside mem), fun eq => noFinish (eq ▸ inside mem)⟩
      have exterior : blocks.LowerPortsNonterminal chain i := fun _ mem _ => nonterminal mem
      have rootAbove := blocks.ceilingUpperGaps_empty chain checked columns
      have outside {t : Fin (m + 1)} {p : Gap word} (ne : blocks.index p ≠ i) : ¬ chain.Owns t p :=
        fun own => ne (inside (chain.mem_lowerColumns.mpr ⟨t, own⟩))
      have nestedData {t : Fin (m + 1)} (after : 0 < t.val) (before : t.val < m)
          {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
          (root : gapSegment order injective q = (chain.component t).val.val.ofBelowHeight)
          (nested : CoveredCeilingDecomposition order injective child (offset + 1)) :
          (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite ∧
          ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
            (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
            Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
        have childAbove := ceilingUpperGaps_of_interior_child chain checked after before child root rootAbove
        have own := (chain.owns_iff_insert_lowerColumns child checked root q).mpr (Finset.mem_insert_self _ _)
        have bounds := chain.gap_strictly_inside_ceiling checked after before own
        obtain ⟨_,parity,order⟩ := CoveredCeilingDecomposition.even_span_and_order_of_crossing_parity
          (first := first) chain stations checked after before child root (outside noStart) (outside noFinish)
          childAbove (ends.of_inside ⟨bounds.1.le,bounds.2.le⟩)
          (by simpa only [Finset.insert_empty, Finset.card_singleton, Nat.add_comm 1 offset] using nested)
        exact ⟨root ▸ parity,order⟩
      have opposite (l r : Fin m) (next : l.val + 1 = r.val) :
          (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2 := by
        rcases Nat.even_or_odd offset with even | odd
        · have count := raysAt_parity_of_crossing_parity (order := order) (injective := injective)
            stations checked (chain.ray l).property rootAbove ends
          rw [Finset.card_empty, Nat.zero_add, Nat.cast_add, even.natCast_zmod_two,
            Nat.cast_one, zero_add] at count
          exact (chain.opposite_contacts_iff_even_child_rays stations checked l r next
            (outside noStart) (outside noFinish) (ZMod.natCast_eq_one_iff_odd.mp count)).mpr
            (chain.even_childRays_of_no_word_ends stations checked (outside noStart) (outside noFinish))
        · have after : 0 < l.succ.val := Nat.zero_lt_succ _
          have before : l.succ.val < m := by change l.val + 1 < m; rw [next]; exact r.isLt
          apply opposite_contacts_of_local_span chain l r next
          cases interior l.succ after before with
          | turns turns => exact turnSpanSides odd l.succ after before turns
          | ceiling child root nested => exact (nestedData after before child root nested).1
      have children (t : Fin (m + 1)) :
          Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
        by_cases atEnd : t = 0 ∨ t = Fin.last m
        · exact chain.child_order_of_no_retained_cuts first stations checked opposite t (noEndCuts t atEnd)
        · obtain ⟨after, before⟩ := interior_index_of_not_end atEnd
          cases interior t after before with
          | turns turns =>
            exact (even_and_order_of_turn_child chain stations checked t after before turns).2 opposite
          | ceiling child root nested => exact (nestedData after before child root nested).2 opposite
      exact ⟨⟨g, m, chain, covered, columns, opposite,
        fun j inc pos => chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc pos
          (nonterminal (port_mem inc)).1 (nonterminal (port_mem inc)).2,
        blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns contacts noEndCuts exterior,
        fun t => Classical.choice (children t)⟩⟩
  exact Classical.choice spans

/-- With both word endpoints outside the component, their block
positions determine the parity needed by the covered decomposition. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_decomposition_and_exterior_endpoints
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    (noStart : blocks.index (0 : Gap word) ≠ i)
    (noFinish : blocks.index (Fin.last word.length) ≠ i)
    (shape : CoveredCeilingDecomposition order injective chain
      (if decide (blocks.index (0 : Gap word) < i) =
          decide (blocks.index (Fin.last word.length) < i) then 0 else 1)) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have index : blocks.index g = i :=
    (blocks.mem_columns.mp (columns.symm ▸ Finset.mem_insert_self _ _)).symm
  have points (p : Gap word) :
      (x (gapLeft word p) ≤ x p.castSucc ∧ x p.castSucc ≤ x (gapRight word p)) ∧
      (x (gapLeft word p) ≤ x p.succ ∧ x p.succ ≤ x (gapRight word p)) := by
    have wide := order.gaps p
    cases direction : goingRight word p.val <;> simp [gapLeft, gapRight, direction] at wide ⊢ <;> omega
  have left {p : Gap word} (atLeft : blocks.index p < i) :
      x p.castSucc ≤ x (gapLeft word g) ∧ x p.succ ≤ x (gapLeft word g) := by
    have bound := blocks.geometricOrder (index.symm ▸ atLeft)
    exact ⟨(points p).1.2.trans bound, (points p).2.2.trans bound⟩
  have right {p : Gap word} (atRight : i < blocks.index p) :
      x (gapRight word g) ≤ x p.castSucc ∧ x (gapRight word g) ≤ x p.succ := by
    have bound := blocks.geometricOrder (index.symm ▸ atRight)
    exact ⟨bound.trans (points p).1.1, bound.trans (points p).2.1⟩
  have same (ends : WordEndsToOneSide x g) (decomp : CoveredCeilingDecomposition order injective chain 0) :=
    Blocks.SpanningCoveredCeiling.of_exterior_word_ends_and_decomposition blocks chain stations checked
      columns ends.crossingParity noStart noFinish decomp
  have across (ends :
      (x 0 ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x (Fin.last (word.length + 1))) ∨
      (x (Fin.last (word.length + 1)) ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ x 0))
      (decomp : CoveredCeilingDecomposition order injective chain 1) :=
    Blocks.SpanningCoveredCeiling.of_exterior_word_ends_and_decomposition blocks chain stations checked
      columns (WordEndCrossingParity.of_straddle ends) noStart noFinish decomp
  refine Classical.choice ?_
  rcases lt_or_gt_of_ne noStart with start | start <;> rcases lt_or_gt_of_ne noFinish with finish | finish
  · exact ⟨same (Or.inl ⟨(left start).1,(left finish).2⟩) (by simpa [start,finish] using shape)⟩
  · exact ⟨across (Or.inl ⟨(left start).1,(right finish).2⟩) (by simpa [start,finish.not_gt] using shape)⟩
  · exact ⟨across (Or.inr ⟨(left finish).2,(right start).1⟩) (by simpa [start.not_gt,finish] using shape)⟩
  · exact ⟨same (Or.inr ⟨(right start).1,(right finish).2⟩) (by simpa [start.not_gt,finish.not_gt] using shape)⟩

/-- When both endpoints lie in one outer child, the interior ray counts
supply the contact parities for a covered ceiling. -/
noncomputable def Blocks.SpanningCoveredCeiling.of_word_ends_in_outer_child
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (columns : blocks.columns i = insert g chain.lowerColumns)
    {u : Fin (m + 1)} (outer : u = 0 ∨ u = Fin.last m)
    (start : chain.Owns u 0) (finish : chain.Owns u (Fin.last word.length))
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    (exterior : blocks.LowerPortsSpan chain i)
    (orders : ∀ (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2) t,
      (chain.partition first stations checked opposite).ChildOrder height t) :
    blocks.SpanningCoveredCeiling i order injective stations checked := by
  have opposite := blocks.opposite_contacts_of_word_ends_in_outer_child chain stations checked
    columns outer start finish
  exact ⟨g,m,chain,covered,columns,opposite,turnPorts,exterior,orders opposite⟩

end MapFolding.ComponentAssembly
