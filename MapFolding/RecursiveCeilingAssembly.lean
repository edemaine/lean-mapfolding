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
retain only turns or have covered ceilings of their own. If the number
of higher gaps is odd, each interior child supplies a spanning gap. -/
inductive CoveredCeilingDecomposition (order : WordDrawingOrder x height)
    (injective : Function.Injective height) :
    {g : Gap word} → {m : Nat} → CoveredCeilingChain order injective g m → Nat → Prop where
  | node {g m higher} {chain : CoveredCeilingChain order injective g m}
      (covered : GapCovered x height g) (contacts : 0 < m)
      (noEndCuts : ∀ v : Fin (m + 1), (v = 0 ∨ v = Fin.last m) →
        ∀ j : Fin word.length, ¬ (chain.Owns v j.castSucc ∧ chain.Owns v j.succ))
      (spans : Odd higher → ∀ v : Fin (m + 1), 0 < v.val → v.val < m → ∃ p, chain.Spans v p)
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

/-- A covered decomposition under an interior child gives an even ray
count and a local wall order with exposed joining walls. -/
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
        Nonempty ((parent.partition first stations checked opposite).ChildOrder height t) := by
  rcases shape with ⟨covered, contacts, noEndCuts, spans, interior⟩
  have inside {v : Fin (n + 1)} {p : Gap word} (own : child.Owns v p) : parent.Owns t p :=
    (parent.owns_iff_insert_lowerColumns child checked root p).mpr
      (Finset.mem_insert_of_mem (child.mem_lowerColumns.mpr ⟨v, own⟩))
  have localChild (v : Fin (n + 1)) :
      Even (child.childRays v).card ∧
        ∀ (opposite : ∀ l r : Fin n, l.val + 1 = r.val →
          (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2),
          Nonempty ((child.partition first stations checked opposite).ChildOrder height v) := by
    by_cases atEnd : v = 0 ∨ v = Fin.last n
    · exact even_and_order_of_cut_free_child child stations checked v (noEndCuts v atEnd)
    · obtain ⟨lowIndex, highIndex⟩ := interior_index_of_not_end atEnd
      cases interior v lowIndex highIndex with
      | turns turns => exact even_and_order_of_turn_child child stations checked v lowIndex highIndex turns
      | ceiling =>
        rename_i ceiling size nested topGap branch
        have own := (child.owns_iff_insert_lowerColumns nested checked topGap ceiling).mpr
          (Finset.mem_insert_self _ _)
        have strictlyInside := child.gap_strictly_inside_ceiling checked lowIndex highIndex own
        have nextAbove := ceilingUpperGaps_of_interior_child child checked lowIndex highIndex nested topGap above
        have count : (insert q higher).card = higher.card + 1 :=
          Finset.card_insert_of_notMem (fun h => (lt_irrefl _) (above.1 q h))
        rw [← count] at branch
        exact even_and_order child stations checked lowIndex highIndex nested topGap
          (fun h => start (inside h)) (fun h => finish (inside h))
          nextAbove (ends.of_inside ⟨strictlyInside.1.le, strictlyInside.2.le⟩) branch
  have even := even_child_rays_of_covered_ceiling parent stations checked child root covered above ends
    (fun v => (localChild v).1)
  refine ⟨even, fun opposite => ?_⟩
  have childOpposite (l r : Fin n) (next : l.val + 1 = r.val) :
      (child.ray l).val.val % 2 ≠ (child.ray r).val.val % 2 := by
    rcases Nat.even_or_odd higher.card with parity | parity
    · have castParity := raysAt_parity_of_ceiling_upper_gaps (order := order) (injective := injective)
        stations checked (child.ray l).property above ends
      rw [Nat.cast_add, parity.natCast_zmod_two, Nat.cast_one, zero_add] at castParity
      exact (child.opposite_contacts_iff_even_child_rays stations checked l r next
        (fun h => start (inside h)) (fun h => finish (inside h))
        (ZMod.natCast_eq_one_iff_odd.mp castParity)).mpr (localChild l.succ).1
    · have before : l.succ.val < n := by change l.val + 1 < n; rw [next]; exact r.isLt
      obtain ⟨_, _, left, right⟩ := spans parity l.succ (Nat.zero_lt_succ _) before
      rw [child.rightStart l] at left
      rw [show l.succ = r.castSucc from Fin.ext next, child.leftEnd r] at right
      exact Blocks.opposite_sides_of_spanning_gap order injective stations checked left right
  exact parent.assemble_interior_covered_child stations checked opposite t after before child covered
    contacts root start finish noEndCuts childOpposite (fun v => Classical.choice ((localChild v).2 childOpposite))
termination_by height (gapRun word q)
decreasing_by exact ((child.owns_iff_span_overlap checked).mp own).1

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
  have rootAbove := blocks.ceilingUpperGaps_empty chain checked columns
  have localChild (t : Fin (m + 1)) :
      Even (chain.childRays t).card ∧
        ∀ (opposite : ∀ l r : Fin m, l.val + 1 = r.val →
          (chain.ray l).val.val % 2 ≠ (chain.ray r).val.val % 2),
          Nonempty ((chain.partition first stations checked opposite).ChildOrder height t) := by
    by_cases atEnd : t = 0 ∨ t = Fin.last m
    · exact even_and_order_of_cut_free_child chain stations checked t (noEndCuts t atEnd)
    · obtain ⟨after, before⟩ := interior_index_of_not_end atEnd
      rcases interior t after before with turns | ⟨apart, q, n, child, root, shape⟩
      · exact even_and_order_of_turn_child chain stations checked t after before turns
      · have childAbove := ceilingUpperGaps_of_interior_child chain checked after before child root rootAbove
        have own := (chain.owns_iff_insert_lowerColumns child checked root q).mpr (Finset.mem_insert_self _ _)
        exact CoveredCeilingDecomposition.even_and_order chain stations checked after before child root
          (fun h => apart (chain.owns_unique checked h start))
          (fun h => apart (chain.owns_unique checked h finish)) childAbove
          (wordEndsToOneSide_of_distinct_children chain checked apart start finish own)
          (by simpa only [Finset.insert_empty, Finset.card_singleton] using shape)
  have opposite := blocks.opposite_contacts_of_even_child_rays_with_word_ends_in_child
    chain stations checked covered columns (fun t => (localChild t).1) start finish
  exact ⟨g, m, chain, covered, columns, opposite,
    fun j inc pos => chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts inc pos
      (turnPorts j inc).1 (turnPorts j inc).2,
    blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns contacts noEndCuts exterior,
    fun t => Classical.choice ((localChild t).2 opposite)⟩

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
