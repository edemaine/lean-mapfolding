import MapFolding.CeilingCutInductionChains

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- Reattach an uncovered ceiling on a final run to the nonempty side of its
cut after obtaining the child orders from the shorter prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_maximal_final_run
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])),
      blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap (RayDiagram.word (pre ++ [r]))}
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun _ p) < height (gapRun _ g))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ [])
    (run : (Segment.ofColumn whole g).run = r)
    (suffixTop : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight (RayDiagram.word (pre ++ [r])) g.val) n)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word pre).length →
      (∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p)) ∨
      (∀ j : Fin (RayDiagram.word (pre ++ [r])).length, chain.Owns k j.castSucc → chain.Owns k j.succ →
        j.val % 2 ≠ (RayDiagram.word pre).length % 2))
    (compatible : cut.PortsCompatible blocks i height)
    (opposite : ∀ {j k : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn _ j) = i → blocks.index (leftTunnelColumn _ k) = i →
      j.val % 2 ≠ k.val % 2)
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run stations checked
    drawn whole nonempty run suffixTop phase alternates attached shorter
  have prefixChecked := check_prefix_of_maximal_final_run whole nonempty suffixTop
  have wordRead := word_snoc_run pre.dropLast (pre.getLast nonempty) r
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word pre).length ≤ (RayDiagram.word (pre ++ [r])).length := by
    rw [wordRead]
    simp
  have absent : r ∉ pre := by
    intro mem
    have heights := heights_nodup_of_check whole
    rw [List.map_append, List.nodup_append] at heights
    exact heights.2.2 _ (List.mem_map_of_mem mem) _ (by simp) rfl
  have gAfter : (RayDiagram.word pre).length < g.val := by
    by_contra! before
    let j : Gap (RayDiagram.word pre) := ⟨g.val, Nat.lt_succ_of_le before⟩
    have eq := Segment.ofColumn_ofPrefix prefixChecked whole j g rfl
    have kept : (Segment.ofColumn whole g).run ∈ pre :=
      congrArg Segment.run eq ▸ (Segment.ofColumn prefixChecked j).runMem
    exact absent (run ▸ kept)
  have heights (p : Gap (RayDiagram.word (pre ++ [r]))) :
      (Segment.ofColumn whole p).height = height (gapRun _ p) := by
    rw [← gapSegment_height order injective]
    have eq : cast (congrArg Segment drawn) (gapSegment order injective p) = Segment.ofColumn whole p := by
      rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn p]
      congr 1
    have castHeight {rs ts : List Run} (read : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment read) s).height = s.height := by
      cases read
      rfl
    exact (congrArg (fun s : Segment (pre ++ [r]) => s.height) eq).symm.trans
      (castHeight drawn _)
  have retained (p : Gap (RayDiagram.word (pre ++ [r]))) (mem : p ∈ blocks.columns i) (ne : p ≠ g) :
      p.val ≤ (RayDiagram.word pre).length := by
    have low := highest p mem ne
    have survives : (Segment.ofColumn whole p).run ∈ pre := by
      rcases List.mem_append.mp (Segment.ofColumn whole p).runMem with keep | last
      · exact keep
      · have same : (Segment.ofColumn whole p).height = (Segment.ofColumn whole g).height := by
          change (Segment.ofColumn whole p).run.height = (Segment.ofColumn whole g).run.height
          rw [List.mem_singleton.mp last, run]
        rw [← heights p, ← heights g, same] at low
        exact (lt_irrefl _ low).elim
    exact Segment.column_index_le_of_run_mem_prefix prefixChecked whole length p survives
  have side (b : Bool) :
      Nonempty (CeilingCut.SideWallOrder blocks g height (cut.sideColumns blocks i b)) := by
    by_cases present : b = goingRight (RayDiagram.word (pre ++ [r])) g.val
    · subst b
      exact cut.exists_side_wall_order_of_chain checked stations top gm highest
        phase chain alternates children ends
    · apply Nonempty.intro ∘ CeilingCut.SideWallOrder.of_empty
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p, mem⟩
      have location := cut.side_columns_before_after order mem
      have after : g.val < p.val := by simpa [present] using location
      obtain ⟨inBlock, different, _⟩ := cut.mem_sideColumns.mp mem
      exact (gAfter.trans_le after.le).not_ge (retained p inBlock different)
  let sides (b : Bool) := Classical.choice (side b)
  obtain ⟨result, _, enclosed⟩ := cut.exists_local_wall_order_preserving_sides order gm highest
    (fun b => (sides b).order) (fun b => (sides b).nested) (fun b => (sides b).free)
    compatible
  exact blocks.hasCheckedComponentOrder_of_outermost top gm (fun {_} => highest _) result enclosed opposite

/-- Reattach an uncovered terminal ceiling to the nonempty side of its
cut after obtaining the child orders from the shorter prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_terminal_prefix
    {pre : List Run} {r : Run} {first : Bool}
    {x : WordPoint (RayDiagram.word (pre ++ [r])) → Nat}
    {height : RunIndex (RayDiagram.word (pre ++ [r])) → Nat}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation (RayDiagram.word (pre ++ [r])) s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap (RayDiagram.word (pre ++ [r])),
      blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap (RayDiagram.word (pre ++ [r]))} (_terminal : g = Fin.last _)
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun _ p) < height (gapRun _ g))
    (drawn : drawWord x height = pre ++ [r])
    (whole : check (pre ++ [r]) = true) (nonempty : pre ≠ []) (unmarked : r.marks = [])
    (run : (Segment.ofColumn whole g).run = r) (maximal : (Segment.ofColumn whole g).IsTop)
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight (RayDiagram.word (pre ++ [r])) g.val) n)
    (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (attached : ∀ k p, chain.Owns k p → p.val + 1 = (RayDiagram.word (pre ++ [r])).length →
      ∀ q, chain.Owns k q → q ≠ p → height (gapRun _ q) < height (gapRun _ p))
    (compatible : cut.PortsCompatible blocks i height)
    (opposite : ∀ {j k : Fin (RayDiagram.word (pre ++ [r])).length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn _ j) = i → blocks.index (leftTunnelColumn _ k) = i →
      j.val % 2 ≠ k.val % 2)
    (shorter : CheckedComponentOrders (RayDiagram.word pre)) :
    blocks.HasCheckedComponentOrder order injective i := by
  have wordRead := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
  rw [List.dropLast_append_getLast nonempty] at wordRead
  have length : (RayDiagram.word (pre ++ [r])).length = (RayDiagram.word pre).length + 1 := by
    rw [wordRead]
    simp
  exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked
    top cut gm highest drawn whole nonempty run
    (CeilingCut.maximal_unmarked_final_run unmarked _ run maximal) chain phase alternates ends
    (fun k p own atEnd => Or.inl (attached k p own (by omega))) compatible opposite shorter

/-- An uncovered terminal ceiling whose lower chain can be reattached
once each child has been ordered in the shorter prefix. -/
structure Blocks.TerminalPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  terminal : ceiling = Fin.last word.length
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  unmarked : last.marks = []
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (goingRight word ceiling.val) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  attached : ∀ k p, chain.Owns k p → p.val + 1 = word.length →
    ∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)
  compatible : cut.PortsCompatible blocks i height
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- An uncovered ceiling on a maximal final run whose lower chain can be reattached
once each child has been ordered in the shorter prefix. -/
structure Blocks.FinalRunPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximalLast : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  phase : Nat
  chain : CeilingSideChain order injective cut (goingRight word ceiling.val) contacts
  alternates : ∀ k : Fin contacts, (chain.ray k).val.val % 2 = (phase + k.val) % 2
  ends : cut.EndPorts chain blocks i phase
  attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word prefixRuns).length →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ (RayDiagram.word prefixRuns).length % 2)
  compatible : cut.PortsCompatible blocks i height
  opposite : ∀ {j k : Fin word.length},
    blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
    j.val % 2 ≠ k.val % 2

/-- A final-run ceiling starting at the attaching turn admits a prefix
certificate from spanning interior children, an outer child with no cuts,
and aligned exterior interfaces. -/
theorem Blocks.exists_final_run_certificate_of_cut_free_end
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {r : Run} (drawing : drawWord x height = pre ++ [r])
    (nonempty : pre ≠ [])
    (maximalLast : ∀ s : Segment (pre ++ [r]), s.run = r → s.IsTop)
    {g : Gap word} (atRun : (gapSegment order injective g).run = r)
    (start : g.val = (RayDiagram.word pre).length + 1)
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CeilingSideChain order injective cut (goingRight word g.val) n)
    (spans : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component k).spanLeft ∧
        x (gapRight word p) = (chain.component k).spanRight)
    (outerCutFree : ∀ j : Fin word.length,
      let k : Fin (n + 1) := if goingRight word g.val then 0 else Fin.last n
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ shape : blocks.FinalRunPrefixCeiling i order injective, shape.prefixRuns = pre := by
  obtain ⟨phase, alternates, ends⟩ := blocks.phase_and_end_ports order injective stations checked top cut gm highest
    chain spans outerCutFree leftInterface rightInterface
  refine ⟨⟨g, cut, gm, highest, pre, r, drawing, nonempty, maximalLast, atRun, n, phase, chain,
    alternates, ends, ?_, cut.portsCompatible_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface, ?_⟩, rfl⟩
  · intro k p own last
    right
    have bound := g.isLt
    let j : Fin word.length := ⟨(RayDiagram.word pre).length, by omega⟩
    have jp : p = j.castSucc := Fin.ext last
    have jg : g = j.succ := Fin.ext start
    have cm := chain.mem_columns.mpr ⟨k, own⟩
    have pm := chain.columns_eq_sideColumns cut checked top gm highest ▸ cm
    have ending := ends j pm (Or.inl jp) (Or.inl (Or.inr jg))
    let outer : Fin (n + 1) := if goingRight word g.val then 0 else Fin.last n
    have outerOwn : chain.Owns outer p := by
      change (if goingRight word g.val then _ else _) at ending
      split at ending <;> rename_i dir
      all_goals simpa only [outer, dir, Bool.false_eq_true, ↓reduceIte] using ending.1
    have atOuter := ((chain.index_eq_iff_owns checked cm).mpr own).symm.trans
      ((chain.index_eq_iff_owns checked cm).mpr outerOwn)
    subst k
    intro l lm rm _
    exact outerCutFree l ⟨lm, rm⟩
  · intro j k jCross kCross enters exits
    exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
      (leftInterface jCross enters) (rightInterface kCross exits)

/-- The terminal certificate reduces its child orders to strictly
shorter words. -/
theorem Blocks.hasCheckedComponentOrder_of_terminal_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.TerminalPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, terminal, cut, gm, highest, pre, r, drawn, nonempty, unmarked, atRun,
    n, phase, chain, alternates, ends, attached, compatible, opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have rootEq := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have rootTop : (gapSegment order injective g).IsTop :=
    rootEq.symm ▸ (topComponent checked (gapSegment order injective g)).property
  have original := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [original]
    congr 1
  have transport {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      s.IsTop → let t := cast (congrArg Segment eq) s; t.IsTop ∧ t.run = s.run := by
    cases eq
    exact fun h => ⟨h, rfl⟩
  have preserved := transport drawn _ rootTop
  rw [correspondence] at preserved
  have shorter : (RayDiagram.word pre).length < (RayDiagram.word (pre ++ [r])).length := by
    have words := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) r unmarked
    rw [List.dropLast_append_getLast nonempty] at words
    rw [words, List.length_append]
    exact Nat.lt_succ_self _
  exact blocks.hasCheckedComponentOrder_of_terminal_prefix order injective stations checked top terminal
    cut gm highest drawn whole nonempty unmarked (preserved.2.trans atRun) preserved.1
    chain phase alternates ends attached compatible opposite (smaller _ shorter)

/-- Reassemble a maximal final run using the component orders of
its retained prefix. -/
theorem Blocks.hasCheckedComponentOrder_of_final_run_prefix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.FinalRunPrefixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.prefixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, cut, gm, highest, pre, r, drawn, nonempty, maximalLast, atRun,
    n, phase, chain, alternates, ends, attached, compatible, opposite⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have original := CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [original]
    congr 1
  have transport {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have atLast : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run correspondence).symm.trans ((transport drawn _).trans atRun)
  exact blocks.hasCheckedComponentOrder_of_maximal_final_run order injective stations checked top
    cut gm highest drawn whole nonempty atLast maximalLast
    chain phase alternates ends attached compatible opposite shorter

/-- The component at a maximal final run reduces to the strictly
shorter prefix in the word-length induction. -/
theorem Blocks.hasCheckedComponentOrder_of_final_run_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.FinalRunPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_final_run_prefix_orders stations checked top shape
  apply smaller
  have words := word_snoc_run shape.prefixRuns.dropLast (shape.prefixRuns.getLast shape.nonempty) shape.last
  rw [List.dropLast_append_getLast shape.nonempty] at words
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word shape.drawing)
  calc
    (RayDiagram.word shape.prefixRuns).length < (RayDiagram.word (shape.prefixRuns ++ [shape.last])).length := by
      rw [words]
      simp [List.length_append]
    _ = word.length := congrArg List.length read.symm

/-- A covered ceiling on a maximal final run whose lower orders can be
inherited from the checked prefix. -/
structure Blocks.CoveredFinalRunPrefixCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) {height : RunIndex word → Nat}
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height) where
  ceiling : Gap word
  prefixRuns : List Run
  last : Run
  drawing : drawWord x height = prefixRuns ++ [last]
  nonempty : prefixRuns ≠ []
  maximalLast : ∀ s : Segment (prefixRuns ++ [last]), s.run = last → s.IsTop
  atRun : (gapSegment order injective ceiling).run = last
  contacts : Nat
  chain : CoveredCeilingChain order injective ceiling contacts
  covered : GapCovered x height ceiling
  columns : blocks.columns i = insert ceiling chain.lowerColumns
  opposite : ∀ j k : Fin contacts, j.val + 1 = k.val →
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2
  turns : ∀ j, IncidentCut chain.lowerColumns ceiling j → 0 < contacts →
    (x (markerPoint j) = x (gapLeft word ceiling) →
      x (gapRight word (portColumn ceiling j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word ceiling) →
      x (gapLeft word (portColumn ceiling j)) = (chain.component (Fin.last contacts)).val.val.spanLeft)
  exterior : blocks.LowerPortsSpan chain i
  attached : ∀ k p, chain.Owns k p → p.val = (RayDiagram.word prefixRuns).length →
    (∀ q, chain.Owns k q → q ≠ p → height (gapRun word q) < height (gapRun word p)) ∨
    (∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      j.val % 2 ≠ (RayDiagram.word prefixRuns).length % 2)

/-- Cut-free end children supply the attaching walls of a covered
final ceiling. Spanning interior gaps fix the two sides of each
interior child, even when that child retains ray links. -/
theorem Blocks.exists_covered_final_run_certificate_of_cut_free_ends
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)} {g : Gap word}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {pre : List Run} {last : Run} (drawing : drawWord x height = pre ++ [last]) (nonempty : pre ≠ [])
    (maximalLast : ∀ s : Segment (pre ++ [last]), s.run = last → s.IsTop)
    (atRun : (gapSegment order injective g).run = last)
    (atStart : g.val = (RayDiagram.word pre).length + 1)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g →
      height (gapRun word p) < height (gapRun word g))
    {n : Nat} (chain : CoveredCeilingChain order injective g n)
    (covered : GapCovered x height g) (contacts : 0 < n)
    (interior : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p, chain.Spans k p)
    (noEndCuts : ∀ k : Fin (n + 1), (k = 0 ∨ k = Fin.last n) →
      ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (turnPorts : ∀ j, IncidentCut chain.lowerColumns g j →
      portColumn g j ≠ 0 ∧ portColumn g j ≠ Fin.last word.length)
    (exterior : blocks.LowerPortsNonterminal chain i) :
    ∃ shape : blocks.CoveredFinalRunPrefixCeiling i order injective, shape.prefixRuns = pre := by
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (fun {_} => highest)
  have opposite := chain.opposite_contacts_of_spanning_children stations checked (by
    intro j k next
    have bound : j.succ.val < n := by change j.val + 1 < n; rw [next]; exact k.isLt
    obtain ⟨p, _, lo, hi⟩ := interior j.succ (Nat.succ_pos j.val) bound
    exact ⟨p, lo, hi⟩)
  refine ⟨⟨g, pre, last, drawing, nonempty, maximalLast, atRun, n, chain, covered, columns,
    opposite, ?_, blocks.lowerPortsSpan_of_no_retained_end_cuts chain stations checked columns
      contacts noEndCuts exterior, ?_⟩, rfl⟩
  · intro j incident pos
    obtain ⟨start, finish⟩ := turnPorts j incident
    exact chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked noEndCuts
      incident pos start finish
  · intro k p own atPrefix
    let j : Fin word.length := ⟨p.val, by have bound := g.isLt; omega⟩
    have left : j.castSucc = p := Fin.ext rfl
    have right : j.succ = g := Fin.ext (by change p.val + 1 = g.val; omega)
    have incident : IncidentCut chain.lowerColumns g j :=
      Or.inr ⟨right, left.symm ▸ chain.mem_lowerColumns.mpr ⟨k, own⟩⟩
    have atPort : portColumn g j = p := by
      have distinct : j.castSucc ≠ g := fun same => by
        have eq := congrArg Fin.val same
        change p.val = g.val at eq
        omega
      rw [portColumn, ite_eq_right distinct, left]
    have endChild := chain.incident_turn_port_at_end stations checked incident
    have atEnd : k = 0 ∨ k = Fin.last n := endChild.imp
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
      (fun h => chain.owns_unique checked own (atPort ▸ h.1))
    exact Or.inr (fun j left right => (noEndCuts k atEnd j ⟨left, right⟩).elim)

/-- A covered final ceiling uses prefix orders for the children under
its entire span. The balance condition assembles their contact rays. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_run_prefix_orders
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredFinalRunPrefixCeiling i order injective)
    (shorter : CheckedComponentOrders (RayDiagram.word shape.prefixRuns)) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨g, pre, r, drawn, nonempty, maximalLast, atRun, n, chain, covered, columns,
    opposite, turns, exterior, attached⟩ := shape
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawn)
  subst word
  have whole : check (pre ++ [r]) = true := drawn ▸ checked
  have correspondence : cast (congrArg Segment drawn) (gapSegment order injective g) = Segment.ofColumn whole g := by
    rw [CeilingCut.cast_gapSegment_eq_ofColumn order injective whole drawn g]
    congr 1
  have preserves {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
      (cast (congrArg Segment eq) s).run = s.run := by cases eq; rfl
  have last : (Segment.ofColumn whole g).run = r :=
    (congrArg Segment.run correspondence).symm.trans ((preserves drawn _).trans atRun)
  obtain ⟨children⟩ := chain.exists_child_orders_of_maximal_final_run stations checked drawn whole
    nonempty last maximalLast opposite attached shorter
  exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top
    ⟨g, n, chain, covered, columns, opposite, turns, exterior, children⟩

/-- The covered final-run certificate reduces the child's orders
to the strictly shorter prefix in the word-length induction. -/
theorem Blocks.hasCheckedComponentOrder_of_covered_final_run_certificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CoveredFinalRunPrefixCeiling i order injective)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by

  apply blocks.hasCheckedComponentOrder_of_covered_final_run_prefix_orders stations checked top shape
  apply smaller
  have words := word_snoc_run shape.prefixRuns.dropLast (shape.prefixRuns.getLast shape.nonempty) shape.last
  rw [List.dropLast_append_getLast shape.nonempty] at words
  have read := (word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word shape.drawing)
  calc
    (RayDiagram.word shape.prefixRuns).length < (RayDiagram.word (shape.prefixRuns ++ [shape.last])).length := by
      rw [words]
      simp [List.length_append]
    _ = word.length := congrArg List.length read.symm

/-- A component must be assembled directly only if none of the
available ceiling constructions applies. -/
structure Blocks.NoCeilingAssemblyCertificate
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) : Prop where
  singleRun : ¬ blocks.HasCeilingOverSingleLowerRun height i
  spanning : ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)
  aligned : ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked)
  cutFree : ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective)
  chain : ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked)
  terminal : ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective)
  finalRun : ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective)
  coveredRun : ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective)
  separatedPorts : ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i)

/-- Apply the known constructors before handing a component to the
word-length induction's remaining case. -/
theorem Blocks.hasCheckedComponentOrder_of_ceiling_cases
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat} {first : Bool}
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (ih : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short)
    (remaining : ¬ blocks.InternalTurns i →
      blocks.NoCeilingAssemblyCertificate i order injective stations checked →
      blocks.HasCheckedComponentOrder order injective i) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases turns : blocks.InternalTurns i
  · exact blocks.hasCheckedComponentOrder_of_internal_turns order injective stations checked top turns
  by_cases oneRun : blocks.HasCeilingOverSingleLowerRun height i
  · exact blocks.hasCheckedComponentOrder_of_single_lower_run order injective stations checked top oneRun
  by_cases covered : Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := covered
    exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top shape
  by_cases aligned : Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := aligned
    exact blocks.hasCheckedComponentOrder_of_aligned_covered_ceiling top shape
  by_cases cutFree : Nonempty (blocks.CutFreeUncoveredCeiling i order injective)
  · obtain ⟨shape⟩ := cutFree
    exact blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling stations checked top shape
  by_cases chain : Nonempty (blocks.UncoveredChainCeiling i order injective stations checked)
  · obtain ⟨shape⟩ := chain
    exact blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling top shape
  by_cases terminal : Nonempty (blocks.TerminalPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := terminal
    exact blocks.hasCheckedComponentOrder_of_terminal_certificate stations checked top shape ih
  by_cases finalRun : Nonempty (blocks.FinalRunPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := finalRun
    exact blocks.hasCheckedComponentOrder_of_final_run_certificate stations checked top shape ih
  by_cases coveredRun : Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective)
  · obtain ⟨shape⟩ := coveredRun
    exact blocks.hasCheckedComponentOrder_of_covered_final_run_certificate stations checked top shape ih
  by_cases ceiling : Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i)
  · obtain ⟨c⟩ := ceiling
    exact c.cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
      c.member c.highest c.nonterminal c.shareSide c.lowerPorts ih
  · exact remaining turns ⟨oneRun,covered,aligned,cutFree,chain,terminal,finalRun,coveredRun,ceiling⟩

/-- The induction needs only components with retained rays that
have no single lower run, chain certificate, or suitable cut
through an uncovered maximum. -/
theorem checkedComponentOrders_of_remaining
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ blocks.HasCeilingOverSingleLowerRun height i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.TerminalPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.FinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.CoveredFinalRunPrefixCeiling i order injective) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        (∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  intro word
  induction word using (measure (fun word : List Junction => word.length)).wf.induction with
  | h word ih =>
    intro first x height order injective stations checked blocks top i
    apply blocks.hasCheckedComponentOrder_of_ceiling_cases i order injective stations checked top ih
    rintro turns ⟨oneRun,covered,aligned,cutFree,chain,terminal,finalRun,coveredRun,ceiling⟩
    exact remaining word first x height order injective stations checked blocks top i
      turns oneRun covered aligned cutFree chain terminal finalRun coveredRun ceiling ih

/-- Component orders for a checked drawing with a spanning unmarked
last run supply a stack whose final tunnel encloses every earlier one. -/
theorem exists_enclosing_layout_of_spanning_final_run
    {pre : List Run} {last : Run} (first : Bool) (nonempty : pre ≠ [])
    (valid : check (pre ++ [last]) = true) (unmarked : last.marks = [])
    (span : ∀ s ∈ pre, s.height < last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right)
    (orders : CheckedComponentOrders (RayDiagram.word (pre ++ [last]))) :
    let w := RayDiagram.word (pre ++ [last])
    ∃ layout : TunnelWallOrder first w.get, ∀ p ≠ Fin.last w.length,
      InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last w.length)) := by
  intro w
  let g := Fin.last w.length
  have length : g.val = (RayDiagram.word pre).length + 1 := by
    have read := word_snoc_unmarked pre.dropLast (pre.getLast nonempty) last unmarked
    rw [List.dropLast_append_getLast nonempty] at read
    change (RayDiagram.word (pre ++ [last])).length = (RayDiagram.word pre).length + 1
    rw [read, List.length_append, List.length_singleton]
  let root := Segment.ofColumn valid g
  have rootRun : root.run = last := (Segment.ofColumn_first_of_final_run nonempty valid g length).1
  have rootBounds : (root.left, root.right) = (last.left, last.right) := by
    have mem := root.segmentMem
    rw [rootRun] at mem
    have only : last.segments = [(last.left,last.right)] := by
      simp only [Run.segments, Run.forward, Run.points, unmarked, List.map_nil,
        Run.left, Run.right, Nat.min_def, Nat.max_def]
      split <;> simp_all <;> omega
    rw [only] at mem
    exact List.mem_singleton.mp mem
  have under (s : Segment (pre ++ [last])) : s.Within root := by
    have ordered := List.all_eq_true.mp (ordered_of_check valid) s.run s.runMem
    have width := s.run.segment_lt ordered s.segmentMem
    obtain ⟨p,q⟩ := s.run.segment_endpoints_mem s.segmentMem
    have lo := (s.run.point_between_edges ordered p).1
    have hi := (s.run.point_between_edges ordered q).2
    have limits : s.height ≤ last.height ∧ last.left ≤ s.left ∧ s.right ≤ last.right := by
      rcases List.mem_append.mp s.runMem with older | atLast
      · have ⟨h,l,r⟩ := span s.run older
        exact ⟨h.le, l.trans lo, hi.trans r⟩
      · have same := List.mem_singleton.mp atLast
        have le : s.height ≤ last.height := by simp [Segment.height, same]
        rw [same] at lo hi
        exact ⟨le, lo, hi⟩
    have lower : s.height ≤ root.height := by simpa only [Segment.height, rootRun] using limits.1
    apply Within.of_overlap lower
    exact ⟨width.trans_le (limits.2.2.trans_eq (congrArg Prod.snd rootBounds).symm),
      ((congrArg Prod.fst rootBounds).trans_le limits.2.1).trans_lt width⟩
  obtain ⟨x,height,order,injective,stations,drawing⟩ := exists_indexed_drawing_of_check valid
  have checked : check (drawWord x height) = true := drawing.symm ▸ valid
  let seg := gapSegment order injective
  have mapped (p : Gap w) : cast (congrArg Segment drawing) (seg p) = Segment.ofColumn valid p := by
    have result := CeilingCut.cast_gapSegment_eq_ofColumn order injective valid drawing p
    simpa only [Fin.cast_eq_self] using result
  have foldUnder (p : Gap w) : (seg p).Within (seg g) := by
    have castWithin {left right : List Run} (eq : left = right) (a b : Segment left)
        (within : (cast (congrArg Segment eq) a).Within (cast (congrArg Segment eq) b)) :
        a.Within b := by subst right; exact within
    apply castWithin drawing
    rw [mapped p, mapped g]
    exact under _
  have maximal : (seg g).IsTop := by
    intro s within
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
    exact within.antisymm checked (foldUnder p)
  obtain ⟨blocks, top⟩ := exists_blocks first order injective stations checked
  let i := blocks.index g
  have rootEq : (topComponent checked (seg g)).val = seg g :=
    (maximal _ (within_topComponent checked (seg g))).symm
  have all (p : Gap w) : p ∈ blocks.columns i := by
    have within : (seg p).Within (topComponent checked (seg g)).val := by
      rw [rootEq]
      exact foldUnder p
    exact blocks.mem_columns.mpr (((top p g).mpr (topComponent_eq_of_within checked within)).symm)
  obtain ⟨result, encloses, _⟩ := orders first x height order injective stations checked blocks top i
  obtain ⟨layout, compare⟩ := result.order.complete all
  refine ⟨layout, fun p ne => ?_⟩
  have inside := encloses (all p) (all g) ne maximal
  exact ⟨(compare (all g) (all p)).mpr inside.1,(compare (all p) (all g)).mpr inside.2⟩

/-- Under component-order soundness for the one-letter extension,
an extreme diagram endpoint supplies exposed terminal stack walls. -/
theorem terminal_page_exposed_of_extreme_finish {pre : List Run} {r : Run}
    (first : Bool) (valid : check (pre ++ [r]) = true)
    (extreme : ∀ s ∈ pre, if r.forward then s.right < r.finish else r.finish < s.left)
    (orders : CheckedComponentOrders (RayDiagram.word (pre ++ [r]) ++ [.west])) :
    ∃ layout : TunnelWallOrder first (RayDiagram.word (pre ++ [r])).get, layout.TerminalPageExposed := by
  obtain ⟨before,last,checked,read,unmarked,span⟩ := check_append_spanning_west_of_extreme_finish valid extreme
  have nonempty : before ≠ [] := by
    rintro rfl
    have length := congrArg List.length read
    simp [RayDiagram.word, unmarked] at length
  have existsLayout := exists_enclosing_layout_of_spanning_final_run first nonempty checked unmarked span
    (read.symm ▸ orders)
  let w := RayDiagram.word (pre ++ [r])
  have transport (long : List Junction) (eq : long = w ++ [.west])
      (witness : ∃ layout : TunnelWallOrder first long.get, ∀ p ≠ Fin.last long.length,
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last long.length))) :
      ∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed := by
    subst long
    obtain ⟨layout, encloses⟩ := witness
    apply layout.exists_prefix_with_terminal_page (v := []) (j := .west)
    intro p bound
    have lastGap : Fin.last (w ++ [Junction.west]).length =
        (⟨w.length + 1, by simp⟩ : Fin ((w ++ [Junction.west]).length + 1)) := Fin.ext (by simp)
    rw [← lastGap]
    exact encloses p (fun eq => by
      have atLast := congrArg Fin.val eq
      simp at atLast
      omega)
  exact transport _ read existsLayout

/-- The component-order property on a word suffices for soundness of
the cached gluing search on that word. -/
theorem solveWordCached_sound_of_checkedComponentOrders {word : List Junction}
    (orders : CheckedComponentOrders word) (accepted : solveWordCached word = true) :
    FlatFoldable (Assignment.fromJunctions false word.get) := by
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram word).mp accepted
  obtain ⟨blocks, top⟩ := exists_blocks false order injective stations checked
  have components := orders false x height order injective stations checked blocks top
  choose result properties using components
  obtain ⟨layout, _⟩ := blocks.exists_layout_of_local_wall_orders injective result (by
    intro j k parity jCross kCross face
    exact (properties (blocks.index (rightTunnelColumn word j))).2 parity jCross kCross rfl face.symm)
  exact (flatFoldable_iff_tunnelWallOrder false word.get).mpr ⟨layout⟩

/-- Component orders certify the public decision procedure for
mountain–valley-labeled two-row maps. -/
theorem solveAssignment_sound_of_checkedComponentOrders
    (orders : ∀ word, CheckedComponentOrders word) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_iff_word.mpr (fun w => solveWordCached_sound_of_checkedComponentOrders (orders w))

end MapFolding.ComponentAssembly
