import MapFolding.CeilingCutPorts
import MapFolding.CeilingCutRestriction
import MapFolding.WordIntervalOrders

/-! Folds of the prefix and suffix at an empty ceiling cut give wall
orders on the two sets of original columns, with the ceiling in both. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayFaceAccounting StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

namespace CeilingCut

variable (cut : CeilingCut x g)

/-- The physical side determines whether a retained gap belongs to
the prefix or the suffix adjacent to the ceiling. -/
theorem side_columns_before_after (order : WordDrawingOrder x height)
    {b : Bool} {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b) :
    if b == goingRight word g.val then p.val < g.val else g.val < p.val := by
  have head := cut.word_point_le_iff order p.castSucc
  have tail := cut.word_point_le_iff order p.succ
  have zone := (cut.mem_sideColumns.mp pm).2
  have wide := order.gaps p
  change (x p.castSucc ≤ cut.left ↔ if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at head
  change (x p.succ ≤ cut.left ↔ if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at tail
  cases b <;> cases dir : goingRight word g.val <;>
    simp [dir] at head tail zone ⊢ <;>
    cases heading : goingRight word p.val <;>
    simp only [gapLeft, gapRight, heading, Bool.false_eq_true, ite_false, ite_true] at wide zone <;> omega

/-- The corresponding subword's column interval contains the ceiling
and all lower columns on its side of the cut. -/
theorem side_with_ceiling_subset_interval (order : WordDrawingOrder x height) (b : Bool) :
    insert g (cut.sideColumns blocks i b) ⊆
      if b == goingRight word g.val then (JunctionInterval.beforeGap word g).columns
      else (JunctionInterval.afterGap word g).columns := by
  intro p pm
  rcases Finset.mem_insert.mp pm with rfl | lower
  · split
    · exact JunctionInterval.beforeGap_mem.mpr le_rfl
    · exact JunctionInterval.afterGap_mem.mpr le_rfl
  · have h := cut.side_columns_before_after order lower
    by_cases before : (b == goingRight word g.val) = true
    · simp only [before, ite_true] at h ⊢
      exact JunctionInterval.beforeGap_mem.mpr h.le
    · simp only [before] at h ⊢
      exact JunctionInterval.afterGap_mem.mpr h.le

/-- Static folds of the two shorter words give partial orders on
the original block columns, retaining the ceiling in each order. -/
theorem exists_half_wall_orders_of_flatFoldable (order : WordDrawingOrder x height)
    (prefixFold : FlatFoldable (Assignment.fromJunctions first (word.take g.val).get))
    (suffixFold : FlatFoldable (Assignment.fromJunctions first (word.drop g.val).get)) :
    Nonempty (∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b))) := by
  obtain ⟨pre⟩ := (JunctionInterval.beforeGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using prefixFold)
  obtain ⟨post⟩ := (JunctionInterval.afterGap word g).exists_partial_wall_order_of_flatFoldable
    (word := word.get) (by simpa using suffixFold)
  refine ⟨fun b => ?_⟩
  have included := cut.side_with_ceiling_subset_interval (blocks := blocks) (i := i) order b
  by_cases before : (b == goingRight word g.val) = true
  · exact pre.restrictTo (by simpa only [before, ite_true] using included)
  · exact post.restrictTo (by simpa only [before, Bool.false_eq_true, ite_false] using included)

/-- Orders for both halves reassemble a maximal component when each
shortened ceiling encloses its half and the lower exterior walls
are exposed. Alignment certifies the interface sides. -/
theorem assemble_outermost_halves
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (halves : ∀ b, PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)))
    (inside : ∀ b p, p ∈ cut.sideColumns blocks i b →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord g))
    (nested : ∀ b {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (halves b).coord p) (coordinateInterval (halves b).coord q))
    (exterior : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, (halves b).Exposed (j.val % 2) (a, p))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  let lower (b : Bool) := (halves b).restrictTo (Finset.subset_insert g (cut.sideColumns blocks i b))
  have free (b : Bool) (j : Fin word.length) {p : Gap word} (pm : p ∈ cut.sideColumns blocks i b)
      (port : GapIncident p j) (leaving : GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ)
      (a : Bool) : (lower b).Exposed (j.val % 2) (a, p) := by
    obtain ⟨_, ne, _⟩ := cut.mem_sideColumns.mp pm
    rcases leaving with atG | cross
    · have absent : g ∉ cut.sideColumns blocks i b := fun h => (cut.mem_sideColumns.mp h).2.1 rfl
      have incident : IncidentCut (cut.sideColumns blocks i b) g j := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · exact Or.inr ⟨r.symm, pm⟩
        · exact Or.inl ⟨l.symm, pm⟩
        · exact (ne r.symm).elim
      have position : portColumn g j = p := by
        rcases port with rfl | rfl <;> rcases atG with l | r
        · exact (ne l.symm).elim
        · simp [portColumn, ne]
        · simp [portColumn, l.symm]
        · exact (ne r.symm).elim
      have turns := enclosing_turns_of_lower_gaps order absent
        (fun hp => highest _ (cut.mem_sideColumns.mp hp).1 (cut.mem_sideColumns.mp hp).2.1)
      have exposed := (outermost_extension_iff_exposed (lower b) absent turns).mp
        ⟨halves b, (fun _ _ => Iff.rfl), inside b⟩
      rw [← position]
      exact fun k kept parity v => exposed j k incident kept parity.symm a v
    · intro k kept parity v
      exact exterior b j pm port cross a k ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩ parity v
  refine ⟨cut.exists_local_wall_order_of_sides order gm highest lower nested free
    (cut.portsCompatible_of_aligned_interfaces order injective stations checked highest leftInterface rightInterface), ?_⟩
  intro j k jCross kCross enter exit
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (leftInterface jCross enter) (rightInterface kCross exit)

end CeilingCut
end MapFolding.ComponentAssembly
