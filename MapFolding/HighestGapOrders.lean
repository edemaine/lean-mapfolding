import MapFolding.AdjacentTerminalCeilings
import MapFolding.NestedTerminalCeilings
import MapFolding.CoveredCeilingSideCaps
import MapFolding.PairedCeilingContraction
import MapFolding.RunHeightRedraw
import MapFolding.DisjointAnchors
import MapFolding.AnchorGeometry
import MapFolding.CeilingBaseGeometry
import MapFolding.TerminalFiveExterior
import MapFolding.ExteriorSuffixClipGeometry
import MapFolding.SeparatedExteriorOrders
import MapFolding.RootedInteriorCeilingReversal
import MapFolding.SeparatedTurnExteriorReversal

/-! At the unique highest gap, a turn-only child can expose a wall for
an attaching turn by sweeping the child together with the highest gap. -/

namespace MapFolding.RayFaceAccounting.CoveredCeilingChain

open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly
  TunnelInsertion StackAssembly TunnelWallOrder RayParity RayStationStack

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {injective : Function.Injective h}
variable {g : Gap w} {m : Nat} {first : Bool}
variable (chain : CoveredCeilingChain order injective g m)
variable (checked : check (drawWord x h) = true)
variable (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))

private theorem owned_bounds {t : Fin (m + 1)} {p : Gap w} (own : chain.Owns t p) :
    (chain.component t).val.val.spanLeft ≤ x (gapLeft w p) ∧
      x (gapRight w p) ≤ (chain.component t).val.val.spanRight := by
  have bounds := span_bounds own
  rw [spans_ofBelowHeight _ |>.1, spans_ofBelowHeight _ |>.2] at bounds
  exact bounds

include checked highest in
private theorem leaving_turn_reaches_highest {t : Fin (m + 1)} {j : Fin w.length}
    (leaves : chain.Leaves t j) (turn : (w.get j).switchWalls = false) :
    GapIncident g j := by
  have owns {p q : Gap w} (own : chain.Owns t p)
      (low : h (gapRun w q) < h (gapRun w g)) (overlap : GapOverlap x p q) : chain.Owns t q := by
    have bounds := chain.owned_bounds own
    exact (chain.owns_iff_span_overlap checked).mpr
      ⟨low, bounds.1.trans_lt overlap.1, overlap.2.trans_le bounds.2⟩
  have overlap := incident_gaps_overlap_of_turn order turn
  rcases leaves with ⟨before, after⟩ | ⟨after, before⟩
  · refine Or.inr ?_
    by_contra ne
    exact after (owns before (highest _ (Ne.symm ne)) overlap)
  · refine Or.inl ?_
    by_contra ne
    exact before (owns after (highest _ (Ne.symm ne)) overlap.symm)

private theorem ray_inside_highest_span
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    {j : Fin w.length} (ray : (w.get j).switchWalls = true) :
    (gapSegment order injective g).spanLeft < x (markerPoint j) ∧
      x (markerPoint j) < (gapSegment order injective g).spanRight := by
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  have lo := (span_bounds (within (leftTunnelColumn w j))).1
  have hi := (span_bounds (within (rightTunnelColumn w j))).2
  change (gapSegment order injective g).spanLeft ≤ x (gapLeft w (leftTunnelColumn w j)) at lo
  change x (gapRight w (rightTunnelColumn w j)) ≤ (gapSegment order injective g).spanRight at hi
  exact ⟨lo.trans_lt ((order.gaps _).trans_eq (congrArg x left)),
    (congrArg x right).symm.trans_lt ((order.gaps _).trans_le hi)⟩

include checked in
private theorem leaving_ray_opposite_highest_turn
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (covered : GapCovered x h g)
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    {t : Fin (m + 1)} {p : Gap w} {j k : Fin w.length}
    (ray : (w.get j).switchWalls = true) (leaves : chain.Leaves t j)
    (own : chain.Owns t p) (port : GapIncident p j)
    (attach : IncidentCut chain.lowerColumns g k) (attachOwn : chain.Owns t (portColumn g k))
    (phase : rightEndParity w p = rightEndParity w (portColumn g k)) :
    j.val % 2 ≠ k.val % 2 := by
  have atPort : GapIncident (portColumn g k) k := by
    rcases attach with ⟨atLeft, _⟩ | ⟨atRight, _⟩
    · exact Or.inr (by simp [portColumn, atLeft])
    · have ne : k.castSucc ≠ g := atRight ▸ (Fin.castSucc_lt_succ (i := k)).ne
      exact Or.inl (by simp [portColumn, ne])
  have ends := chain.owned_gap_end_at_leaving_ray checked own ray leaves
  have inside := ray_inside_highest_span (order := order) (injective := injective) within ray
  have span := chain.span_eq_child_ends checked covered
  obtain ⟨side, atGap, atEnd⟩ | ⟨side, atGap, atEnd⟩ :=
    chain.incident_turn_port_at_end stations checked attach
  · have same := chain.owns_unique checked attachOwn side
    intro parity
    have hit := same_end_of_equal_right_end_parity port atPort parity phase
    rcases hit with ⟨left, _⟩ | ⟨_, right⟩
    · have eq := (congrArg x left).symm.trans (ends.1 (congrArg x left))
      rw [same, ← span.1] at eq
      exact inside.1.ne eq.symm
    · have narrow := order.gaps (portColumn g k)
      rw [atEnd, right] at narrow
      exact (Nat.lt_irrefl _ narrow)
  · have same := chain.owns_unique checked attachOwn side
    intro parity
    have hit := same_end_of_equal_right_end_parity port atPort parity phase
    rcases hit with ⟨_, left⟩ | ⟨right, _⟩
    · have narrow := order.gaps (portColumn g k)
      rw [atEnd, left] at narrow
      exact (Nat.lt_irrefl _ narrow)
    · have eq := (congrArg x right).symm.trans (ends.2 (congrArg x right))
      rw [same, ← span.2] at eq
      exact inside.2.ne eq

private theorem extend_kept_cases {columns : Finset (Gap w)} {root : Gap w}
    {j : Fin w.length} (kept : RetainedCut (insert root columns) j) :
    RetainedCut columns j ∨ IncidentCut columns root j := by
  rcases Finset.mem_insert.mp kept.1 with left | left <;>
    rcases Finset.mem_insert.mp kept.2 with right | right
  · exact ((Fin.castSucc_lt_succ (i := j)).ne (left.trans right.symm)).elim
  · exact Or.inr (Or.inl ⟨left, right⟩)
  · exact Or.inr (Or.inr ⟨right, left⟩)
  · exact Or.inl ⟨left, right⟩

private theorem exposed_of_enclosing_partial_wall_order
    {columns : Finset (Gap w)} {root : Gap w} (absent : root ∉ columns)
    (walls : PartialWallOrder first w.get (insert root columns))
    (encloses : ∀ p ∈ columns, InsideTunnel (coordinateInterval walls.coord p)
      (coordinateInterval walls.coord root))
    {j k : Fin w.length} (attach : IncidentCut columns root j)
    (kept : RetainedCut columns k) (face : k.val % 2 = j.val % 2) (a b : Bool) :
    let e := link w.get k b
    ¬ BetweenWalls (walls.coord e.1) (walls.coord e.2) (walls.coord (a, portColumn root j)) := by
  have jKept : RetainedCut (insert root columns) j := by
    rcases attach with ⟨left, right⟩ | ⟨right, left⟩
    · exact ⟨left ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem right⟩
    · exact ⟨Finset.mem_insert_of_mem left, right ▸ Finset.mem_insert_self _ _⟩
  have kKept : RetainedCut (insert root columns) k :=
    ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩
  have distinct : k ≠ j := by
    rintro rfl
    exact absent (attach.elim (fun p => p.1 ▸ kept.1) (fun p => p.1 ▸ kept.2))
  let c := walls.coord
  have outside (u : Bool) : ¬ BetweenWalls (c (link w.get k b).1)
      (c (link w.get k b).2) (c (u, root)) := by
    have lo := encloses _ kept.1
    have hi := encloses _ kept.2
    have ordLo := walls.ordered _ kKept.1
    have ordHi := walls.ordered _ kKept.2
    change c (false, k.castSucc) < c (true, k.castSucc) at ordLo
    change c (false, k.succ) < c (true, k.succ) at ordHi
    change InsideTunnel (coordinateInterval c k.castSucc) (coordinateInterval c root) at lo
    change InsideTunnel (coordinateInterval c k.succ) (coordinateInterval c root) at hi
    cases u <;> cases b <;> cases label : (w.get k).switchWalls <;>
      simp only [InsideTunnel, coordinateInterval] at lo hi <;>
      simp only [BetweenWalls, link, label, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] <;> omega
  obtain ⟨ac, ad, bc, bd⟩ := separated_cuts distinct face
  have unequal {u v : Wall w.length} (hu : u.2 ∈ insert root columns)
      (hv : v.2 ∈ insert root columns) (ne : u.2 ≠ v.2) : c u ≠ c v :=
    fun eq => ne (congrArg Prod.snd (walls.distinct hu hv eq))
  have sameFace (v : Bool) :
      BetweenWalls (c (link w.get k b).1) (c (link w.get k b).2) (c (v, j.castSucc)) ↔
      BetweenWalls (c (link w.get k b).1) (c (link w.get k b).2)
        (c (v ^^ (w.get j).switchWalls, j.succ)) := by
    exact (not_alternates_iff_between_walls
      (unequal kKept.1 jKept.1 ac) (unequal kKept.1 jKept.2 ad)
      (unequal kKept.2 jKept.1 bc) (unequal kKept.2 jKept.2 bd)).mp
      (walls.links k j kKept jKept distinct face b v)
  change ¬ BetweenWalls (c (link w.get k b).1) (c (link w.get k b).2) (c (a, portColumn root j))
  rcases attach with ⟨left, _⟩ | ⟨right, _⟩
  · have port : portColumn root j = j.succ := by simp [portColumn, left]
    have free := sameFace (a ^^ (w.get j).switchWalls)
    rw [left, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at free
    exact fun hit => outside _ (free.mpr (port ▸ hit))
  · have ne : j.castSucc ≠ root := fun eq => (Fin.castSucc_lt_succ (i := j)).ne (eq.trans right.symm)
    have port : portColumn root j = j.castSucc := by simp [portColumn, ne]
    have free := sameFace a
    rw [right] at free
    exact fun hit => outside _ (free.mp (port ▸ hit))

include highest in
/-- A turn-only lower child of a spanning highest gap can expose all
its joining walls. The temporary enclosing gap protects an attaching
turn even when it meets the interior of the child's horizontal span. -/
theorem exists_turn_child_order_of_highest
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (covered : GapCovered x h g)
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (t : Fin (m + 1)) (turns : ∀ j : Fin w.length, chain.Owns t j.castSucc →
      chain.Owns t j.succ → (w.get j).switchWalls = false) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder h t) := by
  classical
  let part := (chain.partition first stations checked opposite).part t
  have mem {p : Gap w} : p ∈ part ↔ chain.Owns t p := chain.mem_partition_part stations checked opposite
  have absent : g ∉ part := fun own => (lt_irrefl _) ((chain.owns_iff_span_overlap checked).mp (mem.mp own)).1
  have lower {p : Gap w} (own : p ∈ part) : p ∈ chain.lowerColumns :=
    chain.mem_lowerColumns.mpr ⟨t, mem.mp own⟩
  have inc {j : Fin w.length} (attach : IncidentCut part g j) : IncidentCut chain.lowerColumns g j :=
    attach.imp (fun e => ⟨e.1, lower e.2⟩) (fun e => ⟨e.1, lower e.2⟩)
  have turn {j : Fin w.length} (attach : IncidentCut part g j) : (w.get j).switchWalls = false := by
    obtain ⟨inbound, outbound⟩ := highest_column_incident_turns order highest
    rcases attach with ⟨left, _⟩ | ⟨right, _⟩
    · rw [outbound j left]
      rfl
    · rw [inbound j right]
      rfl
  have keptTurn (j : Fin w.length) (kept : RetainedCut part j) : (w.get j).switchWalls = false :=
    turns j (mem.mp kept.1) (mem.mp kept.2)
  have incident {j : Fin w.length} (leaving : chain.Leaves t j)
      (heading : (w.get j).switchWalls = false) : IncidentCut part g j := by
    have atRoof := chain.leaving_turn_reaches_highest checked highest leaving heading
    rcases atRoof with atLeft | atRight
    · rcases leaving with ⟨left, _⟩ | ⟨right, _⟩
      · exact (absent (atLeft.symm ▸ mem.mpr left)).elim
      · exact Or.inl ⟨atLeft.symm, mem.mpr right⟩
    · rcases leaving with ⟨left, _⟩ | ⟨right, _⟩
      · exact Or.inr ⟨atRight.symm, mem.mpr left⟩
      · exact (absent (atRight.symm ▸ mem.mpr right)).elim
  by_cases attaches : ∃ j, IncidentCut part g j
  swap
  · refine chain.exists_turn_child_order_of_span_sides stations checked opposite t ?_ turns ?_
    · obtain ⟨q, read⟩ := (gapSegment_bijective order injective).surjective (chain.component t).val.val.ofBelowHeight
      exact read ▸ spanSidesOpposite_of_check order injective checked q
    · intro j p leaving _ _ heading
      exact (attaches ⟨j, incident leaving heading⟩).elim
  obtain ⟨j₀, attach⟩ := attaches
  let child := (chain.component t).val.val.ofBelowHeight
  have none : raysWithin order injective child = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hit
    obtain ⟨ray, left, right⟩ := mem_raysWithin.mp hit
    exact Bool.noConfusion (ray.symm.trans (turns j left right))
  obtain ⟨v, phase⟩ := exists_rightEndParity_of_no_internal_rays order injective checked child none
  have phasePart (p : Gap w) (own : p ∈ part) : rightEndParity w p = v :=
    phase p (mem.mp own)
  have rootPhase : rightEndParity w g = v := by
    have same := rightEndParity_eq_of_turn (turn attach)
    rcases attach with ⟨left, right⟩ | ⟨right, left⟩
    · exact (left ▸ same).trans (phasePart _ right)
    · exact (right ▸ same.symm).trans (phasePart _ left)
  have fullPhase (p : Gap w) (own : p ∈ insert g part) : rightEndParity w p = v :=
    (Finset.mem_insert.mp own).elim (fun eq => eq ▸ rootPhase) (phasePart p)
  have fullTurn (j : Fin w.length) (kept : RetainedCut (insert g part) j) :
      (w.get j).switchWalls = false :=
    (extend_kept_cases kept).elim (keptTurn j) turn
  let leaves (j : Fin w.length) := chain.Leaves t j ∧ (w.get j).switchWalls = true
  have rayNotKept (j : Fin w.length) (exit : leaves j) : ¬ RetainedCut (insert g part) j :=
    fun kept => Bool.noConfusion (exit.2.symm.trans (fullTurn j kept))
  obtain ⟨_, forest, outermost⟩ := exists_turn_forest_of_ports_clear_of_same_page_turns
    (columns := insert g part) (leaves := leaves) order injective stations checked
    fullTurn rayNotKept fullPhase (some g) (by
      intro p eq q _ ne
      obtain rfl := (Option.some.inj eq).symm
      exact highest q ne) (by
      intro j p k exit own port kept parity
      have pMem : p ∈ part := by
        refine (Finset.mem_insert.mp own).resolve_left ?_
        intro eq
        subst p
        have distinct : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
        have same := congrArg h (ray_same_run j exit.2)
        rcases port with atLeft | atRight
        · exact (highest j.succ (fun eq => distinct (atLeft.symm.trans eq.symm))).ne
            (atLeft ▸ same.symm)
        · exact (highest j.castSucc (fun eq => distinct (eq.trans atRight))).ne
            (atRight ▸ same)
      rcases extend_kept_cases kept with both | ceiling
      · have edges := chain.owned_gap_end_at_leaving_ray checked (mem.mp pMem) exit.2 exit.1
        have bounds := chain.owned_bounds (mem.mp both.1)
        have ends := marker_at_end_of_incident_gap (x := x)
          (show GapIncident k.castSucc k from Or.inl rfl)
        have wide := order.gaps k.castSucc
        refine ⟨?_, ?_⟩
        · intro atLeft
          have edge := (congrArg x atLeft).symm.trans (edges.1 (congrArg x atLeft))
          rcases ends with lo | hi <;> omega
        · intro atRight
          have edge := (congrArg x atRight).symm.trans (edges.2 (congrArg x atRight))
          rcases ends with lo | hi <;> omega
      · exact (chain.leaving_ray_opposite_highest_turn checked stations covered within exit.2 exit.1
          (mem.mp pMem) port (inc ceiling) (mem.mp (port_mem ceiling))
          ((phasePart _ pMem).trans (phasePart _ (port_mem ceiling)).symm) parity).elim)
  obtain ⟨walls, nested, free, preserves⟩ :=
    forest.exists_wall_order_preserving_forest (first := first) fullTurn rayNotKept
  have enclosed (p : Gap w) (own : p ∈ part) :
      InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord g) :=
    preserves (outermost rfl (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem own)
      (fun eq => absent (eq ▸ own)))
  have subset : part ⊆ insert g part := fun _ hm => Finset.mem_insert_of_mem hm
  let out : PartialWallOrder first w.get part :=
    ⟨walls.coord, fun _ ha _ hb => walls.distinct (subset ha) (subset hb),
      fun i hi => walls.ordered i (subset hi),
      fun hi hj different => walls.laminar (subset hi) (subset hj) different,
      fun j kept => walls.step j ⟨subset kept.1, subset kept.2⟩,
      fun j k hj hk => walls.links j k ⟨subset hj.1, subset hj.2⟩ ⟨subset hk.1, subset hk.2⟩⟩
  refine ⟨⟨out, ?_, ?_⟩⟩
  · intro p q hp hq overlap low
    exact nested (subset hp) (subset hq) overlap low
  · intro j notKept p hp port a
    have leaving := chain.leaves_of_incident_no_cut (mem.mp hp) port
      (fun both => notKept ⟨mem.mpr both.1, mem.mpr both.2⟩)
    cases lab : (w.get j).switchWalls
    · have attach := incident leaving lab
      have same : p = portColumn g j := by
        have gne : p ≠ g := fun eq => absent (eq ▸ hp)
        rcases attach with ⟨left, _⟩ | ⟨right, _⟩
        · exact (port.resolve_left (fun eq => gne (eq.trans left))).trans (by simp [portColumn, left])
        · have notLeft : j.castSucc ≠ g := by rw [← right]; exact (Fin.castSucc_lt_succ (i := j)).ne
          exact (port.resolve_right (fun eq => gne (eq.trans right))).trans (by simp [portColumn, notLeft])
      subst p
      exact fun k kept side b => exposed_of_enclosing_partial_wall_order absent walls enclosed attach kept side a b
    · exact fun k kept side b => free j ⟨leaving, lab⟩ port (subset hp) a k ⟨subset kept.1, subset kept.2⟩ side b


include checked highest in
/-- The capped first child can have arbitrary rays when the ceiling
reaches its left span endpoint. The retained piece of that ceiling
exposes the attaching turn after the cap ports have been exposed. -/
theorem exists_left_child_order_of_highest
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (covered : GapCovered x h g)
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (positive : 0 < m)
    (noOverhang : x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val →
      (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder h 0) := by
  classical
  let j := (chain.ray ⟨0, positive⟩).val
  let line := x (markerPoint j)
  let part := (chain.partition first stations checked opposite).part 0
  let side := DiagramSeparator.sideColumns x line false
  have mem {p : Gap w} : p ∈ part ↔ chain.Owns 0 p := chain.mem_partition_part stations checked opposite
  have absent : g ∉ part := fun own => (lt_irrefl _) ((chain.owns_iff_span_overlap checked).mp (mem.mp own)).1
  have seen : VisibleToGap x h j g := (chain.ray ⟨0, positive⟩).property
  have edge : (chain.component 0).val.val.spanRight = line := chain.leftEnd ⟨0, positive⟩
  have sameColumns : side = insert g part := by
    ext p
    rw [DiagramSeparator.mem_sideColumns, Finset.mem_insert]
    have lt : DiagramSeparator.rightBlock x line p = false ↔ x (gapLeft w p) < line := by
      simp [DiagramSeparator.rightBlock]
    rw [lt]
    by_cases same : p = g
    · subst p
      exact iff_of_true seen.2.1.1 (Or.inl rfl)
    rw [or_iff_right same]
    refine ⟨fun left => mem.mpr ((chain.owns_iff_span_overlap checked).mpr ⟨highest p same, ?_, ?_⟩),
      fun keep => ?_⟩
    · have bound := (span_bounds (within p)).1
      change (gapSegment order injective g).spanLeft ≤ x (gapLeft w p) at bound
      rw [← (chain.span_eq_child_ends checked covered).1]
      exact bound.trans_lt (order.gaps p)
    · exact left.trans_eq edge.symm
    · have bounds := chain.owned_bounds (mem.mp keep)
      exact (order.gaps p).trans_le (bounds.2.trans edge.le)
  obtain ⟨out⟩ := chain.exists_leftmost_child_sideWallOrder checked highest covered positive
    (fun {_ _} => stations) within unmarked smaller first
  let restrict (cols : Finset (Gap w)) (sub : cols ⊆ side) : PartialWallOrder first w.get cols :=
    ⟨out.order.coord, fun _ pm _ qm => out.order.distinct (sub pm) (sub qm),
      fun p pm => out.order.ordered p (sub pm),
      fun pm qm different => out.order.laminar (sub pm) (sub qm) different,
      fun j kept => out.order.step j ⟨sub kept.1, sub kept.2⟩,
      fun j k jm km => out.order.links j k ⟨sub jm.1, sub jm.2⟩ ⟨sub km.1, sub km.2⟩⟩
  have fullSubset : insert g part ⊆ side := fun _ hm => sameColumns.symm ▸ hm
  let walls := restrict (insert g part) fullSubset
  have enclosed (p : Gap w) (hm : p ∈ part) : InsideTunnel (coordinateInterval walls.coord p)
      (coordinateInterval walls.coord g) := by
    have bounds := chain.owned_bounds (mem.mp hm)
    have ov : GapOverlap x p g :=
      ⟨(order.gaps p).trans_le (bounds.2.trans (edge.le.trans seen.2.1.2.le)),
        noOverhang.trans_lt (bounds.1.trans_lt (order.gaps p))⟩
    have pg : p ≠ g := fun eq => absent (eq ▸ hm)
    exact out.contains (fullSubset (Finset.mem_insert_of_mem hm))
      (fullSubset (Finset.mem_insert_self _ _)) ov (highest p pg)
  have subset : part ⊆ side := fun _ hm => fullSubset (Finset.mem_insert_of_mem hm)
  let partOrder := restrict part subset
  refine ⟨⟨partOrder, fun pm qm ov low => out.contains (subset pm) (subset qm) ov low, ?_⟩⟩
  intro k notKept p pm incident a
  by_cases keep : RetainedCut side k
  · rw [sameColumns] at keep
    have attach := (extend_kept_cases keep).resolve_left notKept
    have atPort : p = portColumn g k := by
      have ne : p ≠ g := fun eq => absent (eq ▸ pm)
      rcases attach with ⟨left, _⟩ | ⟨right, _⟩
      · exact (incident.resolve_left (fun eq => ne (eq.trans left))).trans (by simp [portColumn, left])
      · have notLeft : k.castSucc ≠ g := fun eq => (Fin.castSucc_lt_succ (i := k)).ne (eq.trans right.symm)
        exact (incident.resolve_right (fun eq => ne (eq.trans right))).trans (by simp [portColumn, notLeft])
    subst p
    intro t both face b
    have exposed := exposed_of_enclosing_partial_wall_order absent walls enclosed attach both face a b
    exact exposed
  · have crosses : StackAssembly.joinsBlocks (DiagramSeparator.rightBlock x line) k := by
      intro eq
      rcases incident with rfl | rfl
      · exact keep ⟨subset pm, DiagramSeparator.mem_sideColumns.mpr (eq.symm.trans (DiagramSeparator.mem_sideColumns.mp (subset pm)))⟩
      · exact keep ⟨DiagramSeparator.mem_sideColumns.mpr (eq.trans (DiagramSeparator.mem_sideColumns.mp (subset pm))), subset pm⟩
    intro t both face b
    exact out.exposed crosses incident (subset pm) a t ⟨subset both.1, subset both.2⟩ face b

end MapFolding.RayFaceAccounting.CoveredCeilingChain

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {injective : Function.Injective h}
variable {g : Gap w} {m : Nat} {first : Bool}

/-- If there is one top component, every gap lies in the sublevel of its
highest gap. -/
theorem highest_owns_all_gaps
    (checked : check (drawWord x h) = true)
    (single : Subsingleton (TopComponent (drawWord x h)))
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g)) :
    ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g) := by
  let seg := gapSegment order injective
  let root := topComponent checked (seg g)
  have own := within_topComponent checked (seg g)
  obtain ⟨q, atRoot⟩ := (gapSegment_bijective order injective).surjective root.val
  have same : q = g := by
    by_contra ne
    change (seg g).Within root.val at own
    rw [← atRoot] at own
    have weak := own.height_le
    change (gapSegment order injective g).run.height ≤ (gapSegment order injective q).run.height at weak
    rw [gapSegment_height, gapSegment_height] at weak
    exact (highest q ne).not_ge weak
  intro p
  have child := within_topComponent checked (seg p)
  change (seg p).Within (topComponent checked (seg p)).val at child
  have eq := single.elim (topComponent checked (seg p)) root
  rw [eq, ← atRoot, same] at child
  exact child

/-- Orders of the lower children assemble under the unique covered
highest gap. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_highest_child_orders
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (top : ∀ a b : Gap w, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (single : Subsingleton (TopComponent (drawWord x h))) (gm : g ∈ blocks.columns i)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (covered : GapCovered x h g)
    (children : ∀ (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite) t,
      Nonempty ((chain.partition first stations checked (chain.opposite_contacts_of_child_span_parity parity)).ChildOrder h t)) :
    blocks.HasLocalOrderWithOppositeInterfaces h i := by
  have same (p q : Gap w) : blocks.index p = blocks.index q := (top p q).mpr (single.elim _ _)
  have columns := blocks.columns_eq_insert_lowerColumns chain checked top gm (fun _ ne => highest _ ne)
  have parity (t : Fin (m + 1)) : (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q, atRoot⟩ := (gapSegment_bijective order injective).surjective (chain.component t).val.val.ofBelowHeight
    exact atRoot ▸ spanSidesOpposite_of_check order injective checked q
  classical
  obtain ⟨layout, _, _⟩ := blocks.hasCheckedComponentOrder_of_covered_ceiling_with_compatible_ports
    stations checked top chain columns covered parity (fun t => Classical.choice (children parity t))
    (fun _ _ _ _ cross => (cross (same _ _)).elim)
  exact ⟨⟨layout⟩, fun cross => (cross (same _ _)).elim⟩


/-- The unique covered highest gap can be assembled whenever each of
its lower components retains only turns. Its joins may attach below
the highest gap of a child. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_turn_only_highest_children
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (top : ∀ a b : Gap w, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (single : Subsingleton (TopComponent (drawWord x h))) (gm : g ∈ blocks.columns i)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (covered : GapCovered x h g)
    (turns : ∀ t (j : Fin w.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (w.get j).switchWalls = false) :
    blocks.HasLocalOrderWithOppositeInterfaces h i := by
  have within := highest_owns_all_gaps (order := order) (injective := injective) checked single highest
  apply blocks.hasLocalOrderWithOppositeInterfaces_of_highest_child_orders chain
    (fun {_ _} => stations) checked top single gm highest covered
  intro parity t
  exact chain.exists_turn_child_order_of_highest checked highest stations covered within
    (chain.opposite_contacts_of_child_span_parity parity) t (turns t)

/-- The first child may retain rays if its span starts at the highest
gap's left endpoint. The other children can use turn-only sweeps. -/
theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_leftmost_cap_and_turn_only_children
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (top : ∀ a b : Gap w, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (single : Subsingleton (TopComponent (drawWord x h))) (gm : g ∈ blocks.columns i)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (covered : GapCovered x h g)
    (unmarked : (gapSegment order injective g).run.marks = [])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (turns : ∀ t, (t = 0 ∧ 0 < m ∧ x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft) ∨
      ∀ j : Fin w.length, chain.Owns t j.castSucc → chain.Owns t j.succ → (w.get j).switchWalls = false) :
    blocks.HasLocalOrderWithOppositeInterfaces h i := by
  have within := highest_owns_all_gaps (order := order) (injective := injective) checked single highest
  apply blocks.hasLocalOrderWithOppositeInterfaces_of_highest_child_orders chain
    (fun {_ _} => stations) checked top single gm highest covered
  intro parity t
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  rcases turns t with ⟨rfl, positive, bound⟩ | turns
  · exact chain.exists_left_child_order_of_highest checked highest (fun {_ _} => stations)
      covered within unmarked positive bound opposite smaller
  · exact chain.exists_turn_child_order_of_highest checked highest stations covered within opposite t turns

end MapFolding.ComponentAssembly

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

/-- A highest ceiling can be assembled from a certified decomposition
or from child orders supplied by turns and the first capped child. -/
def HighestCeilingReduction {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (g : Gap w) : Prop :=
  (∃ a, CeilingDecomposition order injective g a) ∨
  ∃ (m : Nat) (chain : CoveredCeilingChain order injective g m), GapCovered x h g ∧
    ∀ t, (t = 0 ∧ 0 < m ∧ x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft) ∨
      ∀ j : Fin w.length, chain.Owns t j.castSucc → chain.Owns t j.succ → (w.get j).switchWalls = false

private theorem Blocks.hasLocalOrderWithOppositeInterfaces_of_highest_reduction
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {first : Bool}
    {order : WordDrawingOrder x h} {injective : Function.Injective h}
    (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)} {g : Gap w}
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (top : ∀ a b : Gap w, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (single : Subsingleton (TopComponent (drawWord x h))) (gm : g ∈ blocks.columns i)
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (unmarked : (gapSegment order injective g).run.marks = [])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (reduction : HighestCeilingReduction order injective g) : blocks.HasLocalOrderWithOppositeInterfaces h i := by
  rcases reduction with ⟨_, shape⟩ | ⟨_, chain, covered, turns⟩
  · obtain ⟨layout, _, _, _⟩ :=
      shape.assembleWithAnchor (fun {_ _} => stations) checked top gm (fun _ ne => highest _ ne)
    exact ⟨⟨layout⟩, fun cross => (cross ((top _ _).mpr (single.elim _ _))).elim⟩
  · exact blocks.hasLocalOrderWithOppositeInterfaces_of_leftmost_cap_and_turn_only_children chain
      (fun {_ _} => stations) checked top single gm highest covered unmarked smaller turns

/-- The highest-gap obligation after trying the leftmost cap, visible
endpoint rays, and existing ceiling decompositions. -/
def RemainingHighestGapsAfterLeftCap (w : List Junction) : Prop :=
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (_checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → raysAt x line = ∅) →
      ∀ g : Gap w,
      (∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) →
      (∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
      (gapSegment order injective g).run.marks = [] →
      (0 < g.val → g.val < w.length → GapCovered x h g) →
      (∀ a, ¬ CeilingDecomposition order injective g a) →
      (g = 0 ∨ g = Fin.last w.length → ∀ j, ¬ VisibleToGap x h j g) →
      (∀ m (chain : CoveredCeilingChain order injective g m), GapCovered x h g →
        ∃ t j, chain.Owns t j.castSucc ∧ chain.Owns t j.succ ∧ (w.get j).switchWalls = true ∧
          ¬ (t = 0 ∧ 0 < m ∧ x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft)) →
      ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

theorem compatibleDrawingOrders_of_refined_remaining_highest_gaps_after_left_cap
    (remaining : ∀ w, (∀ u, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      RemainingHighestGapsAfterLeftCap w) :
    ∀ w, CompatibleDrawingOrders w := by
  classical
  apply compatibleDrawingOrders_of_refined_unseparated_components
  intro w prior first x h order injective stations checked noCut noRays blocks top i large _ _ coveredAtInterior
  have smaller (u : List Junction) (lt : drawingSize u < drawingSize w) :=
    prior u (drawingInductionSize_lt_of_drawingSize_lt lt)
  have noSeparator (j : Fin w.length) (ray : (w.get j).switchWalls = true) :
      ¬ DiagramSeparator x (x (markerPoint j)) := by
    intro sep
    have present := (mem_raysAt (x := x)).mpr ⟨ray, rfl⟩
    rw [noRays _ sep] at present
    exact Finset.notMem_empty _ present
  have single := single_top_component_of_no_separator order injective (fun {_ _} => stations) checked noSeparator
  have same (p q : Gap w) : blocks.index p = blocks.index q := (top p q).mpr (single.elim _ _)
  obtain ⟨anchor, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt large)
  have all (p : Gap w) : p ∈ blocks.columns i := by
    have eq : blocks.index p = blocks.index anchor := same p anchor
    exact blocks.mem_columns.mpr ((blocks.mem_columns.mp hm).trans eq.symm)
  obtain ⟨g, marks, highest, _, _⟩ :=
    highest_gap_decomposition order injective (fun {_ _} => stations) checked noSeparator
  have within := highest_owns_all_gaps (order := order) (injective := injective) checked single highest
  have coveredRoot := coveredAtInterior g (all g) (fun p _ ne => highest p ne)
  by_cases reduction : HighestCeilingReduction order injective g
  · exact blocks.hasLocalOrderWithOppositeInterfaces_of_highest_reduction
      (fun {_ _} => stations) checked top single (all g) highest marks smaller reduction
  obtain ⟨layout, nested⟩ : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
    by_cases endpoint : (g = 0 ∨ g = Fin.last w.length) ∧ ∃ j, VisibleToGap x h j g
    · obtain ⟨rfl | rfl, visible⟩ := endpoint
      · exact exists_layout_of_initial_gap_with_visible_ray order injective checked visible
          highest within smaller first
      · exact exists_layout_of_final_gap_with_visible_ray order injective checked visible
          highest marks smaller first
    refine remaining w prior first x h order injective (fun {_ _} => stations) checked
      noCut noRays g within highest marks coveredRoot (fun a shape => reduction (Or.inl ⟨a, shape⟩)) ?_ ?_
    · intro atEnd j visible
      exact endpoint ⟨atEnd, j, visible⟩
    · intro m chain covered
      by_contra! none
      apply reduction
      refine Or.inr ⟨m, chain, covered, fun t => ?_⟩
      by_cases cap : t = 0 ∧ 0 < m ∧ x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft
      · exact Or.inl cap
      · exact Or.inr fun j left right => Bool.eq_false_iff.mpr (fun ray => cap (none t j left right ray))
  exact ⟨⟨⟨PartialWallOrder.restrict layout _, fun _ _ overlap low => nested _ _ low overlap,
    fun {j} cross {_} _ _ _ => (cross (same j.castSucc j.succ)).elim⟩⟩,
    fun cross => (cross (same _ _)).elim⟩

theorem compatibleDrawingOrders_of_remaining_highest_gaps_after_left_cap
    (remaining : ∀ w, (∀ u, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      RemainingHighestGapsAfterLeftCap w) :
    ∀ w, CompatibleDrawingOrders w :=
  compatibleDrawingOrders_of_refined_remaining_highest_gaps_after_left_cap
    (fun w prior => remaining w (fun u lt => prior u (drawingInductionSize_lt_of_drawingSize_lt lt)))

open DiagramSeparator RayParity

private theorem exists_visible_ray_at_of_no_lower_straddler
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    {g : Gap w} {j : Fin w.length} (ray : (w.get j).switchWalls = true)
    (through : InGap x (markerPoint j) g)
    (above : ∀ k : Fin w.length, (w.get k).switchWalls = true →
      InGap x (markerPoint k) g → h (gapRun w k.castSucc) < h (gapRun w g))
    (noLower : ∀ p : Gap w, h (gapRun w p) < h (gapRun w g) → ¬ InGap x (markerPoint j) p) :
    ∃ k, x (markerPoint k) = x (markerPoint j) ∧ VisibleToGap x h k g := by
  classical
  let line := x (markerPoint j)
  have marked : j ∈ raysAt x line := mem_raysAt.mpr ⟨ray, rfl⟩
  have fresh {p : WordPoint w} (atLine : x p = line) : ¬ IsStation w p := by
    intro station
    have atJ := stations station atLine
    exact markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray) (atJ ▸ station)
  obtain ⟨k, kMem, greatest⟩ := Finset.exists_max_image (raysAt x line)
    (fun k => h (gapRun w k.castSucc)) ⟨j, marked⟩
  obtain ⟨kRay, kLine⟩ := mem_raysAt.mp kMem
  have crosses : InGap x (markerPoint k) g := by
    change x (gapLeft w g) < x (markerPoint k) ∧ x (markerPoint k) < x (gapRight w g)
    rwa [kLine]
  refine ⟨k, kLine, kRay, crosses, above k kRay crosses, ?_⟩
  · rintro ⟨m, lower, upper, lo, hi⟩
    rw [kLine] at lo hi
    obtain ⟨r, mem, height, left, right⟩ := drawWord_run_of_gap_of_order order.gaps injective m
    have rightStrict : line < r.right := by
      rcases hi.lt_or_eq with less | eq
      · exact less.trans_eq right.symm
      · exact (fresh eq.symm (runRightPoint m).property).elim
    obtain ⟨a, b, piece, leftOf, rightOf⟩ := r.segment_covering_unit (left.trans_le lo) rightStrict
    obtain ⟨p, pHeight, pLeft, pRight⟩ := gap_of_segment order injective mem piece
    have sameHeight := pHeight.symm.trans height
    have endOnLine : x (gapLeft w p) = line := by
      apply le_antisymm (pLeft ▸ leftOf)
      by_contra! before
      exact noLower p (sameHeight.trans_lt upper) ⟨before, pRight ▸ rightOf⟩
    obtain ⟨t, endAt, isRay⟩ := exists_ray_of_not_station (fresh endOnLine)
    have side : t.castSucc = p ∨ t.succ = p := by
      cases forward : goingRight w p.val
      · left
        apply Fin.ext
        have eq := congrArg Fin.val endAt
        simpa [markerPoint, gapLeft, forward] using eq
      · right
        apply Fin.ext
        have eq := congrArg Fin.val endAt
        simpa [markerPoint, gapLeft, forward] using eq
    have tHeight : h (gapRun w t.castSucc) = h (gapRun w p) := by
      rcases side with eq | eq
      · rw [eq]
      · rw [← eq, ray_same_run t isRay]
    have atLine : x (markerPoint t) = line := endAt ▸ endOnLine
    have le := greatest t (mem_raysAt.mpr ⟨isRay, atLine⟩)
    rw [tHeight, sameHeight] at le
    exact lower.not_ge le

/-- If a gap lies above every ray it crosses and sees no ray, each ray line in a drawing without
ray separators still crosses a lower gap. -/
private theorem exists_other_gap_straddling_ray_of_no_visible
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (noSeparator : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g : Gap w} (above : ∀ k : Fin w.length, (w.get k).switchWalls = true →
      InGap x (markerPoint k) g → h (gapRun w k.castSucc) < h (gapRun w g))
    (noVisible : ∀ j, ¬ VisibleToGap x h j g)
    {j : Fin w.length} (ray : (w.get j).switchWalls = true) :
    ∃ p : Gap w, p ≠ g ∧ InGap x (markerPoint j) p := by
  classical
  let line := x (markerPoint j)
  by_contra cannot
  have marked : j ∈ raysAt x line := mem_raysAt.mpr ⟨ray, rfl⟩
  have through : InGap x (markerPoint j) g := by
    by_contra misses
    have sep : DiagramSeparator x line := ⟨order.gaps, fun p => by
      have none : ¬ InGap x (markerPoint j) p := by
        by_cases eq : p = g
        · rwa [eq]
        · exact fun hit => cannot ⟨p, eq, hit⟩
      change ¬ (x (gapLeft w p) < line ∧ line < x (gapRight w p)) at none
      omega⟩
    exact Finset.notMem_empty _ (noSeparator _ sep ▸ marked)
  obtain ⟨k, _, sees⟩ := exists_visible_ray_at_of_no_lower_straddler order injective
    (fun {_ _} => stations) ray through above (fun p lt inside => cannot ⟨p, fun eq => (lt_irrefl _) (eq ▸ lt), inside⟩)
  exact noVisible k sees

/-- If the highest gap sees no ray, each ray line in a drawing without
ray separators still crosses a lower gap. -/
theorem exists_lower_gap_straddling_ray_of_highest_without_visible_ray
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (noSeparator : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g : Gap w} (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (noVisible : ∀ j, ¬ VisibleToGap x h j g)
    {j : Fin w.length} (ray : (w.get j).switchWalls = true) :
    ∃ p : Gap w, p ≠ g ∧ InGap x (markerPoint j) p := by
  apply exists_other_gap_straddling_ray_of_no_visible order injective (fun {_ _} => stations)
    noSeparator (fun k kRay _ => ?_) noVisible ray
  apply highest
  intro atG
  have ne : k.succ ≠ g := fun eq =>
    Nat.succ_ne_self k.val (congrArg Fin.val (eq.trans atG.symm))
  have lower := highest _ ne
  rw [← ray_same_run k kRay, atG] at lower
  exact (lt_irrefl _) lower

/-- A consecutive set of gaps forms one lower component if every
retained ray has a straddling gap in the set. -/
private theorem exists_component_of_consecutive_gaps
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {cols : Finset (Gap w)} (nonempty : cols.Nonempty)
    (consecutive : ∀ {a b : Gap w}, a ∈ cols → b ∈ cols → ∀ p, a ≤ p → p ≤ b → p ∈ cols)
    (straddles : ∀ {j : Fin w.length}, j.castSucc ∈ cols → j.succ ∈ cols →
      (w.get j).switchWalls = true → ∃ p ∈ cols, InGap x (markerPoint j) p) :
    ∃ q ∈ cols, ∀ p ∈ cols, (gapSegment order injective p).Within (gapSegment order injective q) := by
  let seg := gapSegment order injective
  obtain ⟨q, qm, greatest⟩ := Finset.exists_max_image cols (fun p => h (gapRun w p)) nonempty
  have below (p : Gap w) (mem : p ∈ cols) : (seg p).height ≤ (seg q).height := by
    simpa only [seg, Segment.height, gapSegment_height] using greatest p mem
  have linked (j : Fin w.length) (before : j.castSucc ∈ cols) (after : j.succ ∈ cols) :
      ConnectedBelow (seg q).height (seg j.castSucc) (seg j.succ) := by
    by_cases ray : (w.get j).switchWalls = true
    · obtain ⟨p, pm, inside⟩ := straddles before after ray
      have left := gap_overlap_at_end inside (order.gaps j.castSucc) (Or.inr rfl)
      have right := gap_overlap_at_end inside (order.gaps j.succ) (Or.inl rfl)
      exact (ConnectedBelow.of_overlap (below _ before) (below _ pm) left.symm).trans
        (ConnectedBelow.of_overlap (below _ pm) (below _ after) right)
    · exact ConnectedBelow.of_overlap (below _ before) (below _ after)
        (RayStationStack.incident_gaps_overlap_of_turn order (Bool.eq_false_iff.mpr ray))
  have walk (a b : Gap w) (ab : a ≤ b) (keep : ∀ p : Gap w, a ≤ p → p ≤ b → p ∈ cols) :
      ConnectedBelow (seg q).height (seg a) (seg b) := by
    induction b using Fin.induction with
    | zero =>
      have eq : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ab)
      subst a
      exact ConnectedBelow.refl (below _ (keep _ le_rfl le_rfl))
    | succ j ih =>
      by_cases eq : a = j.succ
      · subst a
        exact ConnectedBelow.refl (below _ (keep _ le_rfl le_rfl))
      · have before : a ≤ j.castSucc := by
          change a.val ≤ j.val + 1 at ab
          change a.val ≤ j.val
          have ne : a.val ≠ j.val + 1 := fun atJ => eq (Fin.ext atJ)
          omega
        have side : j.castSucc ≤ j.succ := Nat.le_succ _
        exact (ih before (fun p lo hi => keep p lo (hi.trans side))).trans
          (linked j (keep _ before side) (keep _ ab le_rfl))
  refine ⟨q, qm, fun p pm => ?_⟩
  rcases le_total p q with ends | ends
  · exact walk p q ends (consecutive pm qm)
  · exact (walk q p ends (consecutive qm pm)).symm

/-- Below two terminal ceilings, the remaining gaps share a component
unless a ray visible to the lower ceiling lies on a separator of the
retained gaps. -/
theorem common_base_or_visible_ray_of_terminal_ceilings
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g q : Gap w} (long : 1 < w.length)
    (ends : (g = 0 ∧ q = Fin.last w.length) ∨ (q = 0 ∧ g = Fin.last w.length))
    (low : h (gapRun w q) < h (gapRun w g))
    (below : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q))
    (invisible : ∀ j, ¬ VisibleToGap x h j g) :
    (∃ base : Gap w, (gapSegment order injective base).height < (gapSegment order injective q).height ∧
      ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order injective p).Within (gapSegment order injective base)) ∨
    ∃ j : Fin w.length, VisibleToGap x h j q ∧
      ∀ p : Gap w, p ≠ g → p ≠ q → ¬ InGap x (markerPoint j) p := by
  classical
  let cols := Finset.univ.filter fun p : Gap w => 0 < p.val ∧ p.val < w.length
  have bounds {p : Gap w} : p ∈ cols ↔ 0 < p.val ∧ p.val < w.length := by simp [cols]
  have keep {p : Gap w} : p ∈ cols ↔ p ≠ g ∧ p ≠ q := by
    rw [bounds]
    have bound := p.isLt
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ne_eq, ← Fin.val_inj, Fin.val_zero, Fin.val_last] <;> omega
  have atRay (j : Fin w.length) (ray : (w.get j).switchWalls = true) :
      h (gapRun w j.castSucc) < h (gapRun w q) := by
    have same := congrArg h (ray_same_run j ray)
    have neq : j.castSucc ≠ j.succ := fun eq =>
      Nat.succ_ne_self j.val (congrArg Fin.val eq.symm)
    by_cases left : j.castSucc = q
    · have rightQ : j.succ ≠ q := fun right => neq (left.trans right.symm)
      have rightG : j.succ ≠ g := fun right => low.ne (left ▸ right ▸ same)
      exact False.elim ((lt_irrefl (h (gapRun w q)))
        ((left ▸ same).trans_lt (below _ rightG rightQ)))
    · apply below _ _ left
      intro atG
      have rightG : j.succ ≠ g := fun right => neq (atG.trans right.symm)
      have rightQ : j.succ ≠ q := fun right => low.ne (atG ▸ right ▸ same.symm)
      exact low.not_gt ((atG ▸ same).trans_lt (below _ rightG rightQ))
  have highest (p : Gap w) (pg : p ≠ g) : h (gapRun w p) < h (gapRun w g) := by
    by_cases pq : p = q
    · exact pq ▸ low
    · exact (below p pg pq).trans low
  by_cases every : ∀ j : Fin w.length, (w.get j).switchWalls = true →
      ∃ p ∈ cols, InGap x (markerPoint j) p
  · left
    have nonempty : cols.Nonempty := ⟨⟨1, by omega⟩, bounds.mpr ⟨Nat.zero_lt_succ _, long⟩⟩
    obtain ⟨base, bm, conn⟩ := exists_component_of_consecutive_gaps order injective nonempty
      (by
        intro a b am bm p ap pb
        exact bounds.mpr ⟨Nat.lt_of_lt_of_le (bounds.mp am).1 ap, Nat.lt_of_le_of_lt pb (bounds.mp bm).2⟩)
      (fun {j} _ _ ray => every j ray)
    refine ⟨base, ?_, fun p pg pq => conn p (keep.mpr ⟨pg, pq⟩)⟩
    simpa only [Segment.height, gapSegment_height] using below base (keep.mp bm).1 (keep.mp bm).2
  · right
    push Not at every
    obtain ⟨j, ray, none⟩ := every
    obtain ⟨p, pg, through⟩ := exists_lower_gap_straddling_ray_of_highest_without_visible_ray
      order injective (fun {_ _} => stations) noRays highest invisible ray
    have pq : p = q := by
      by_contra other
      exact none p (keep.mpr ⟨pg, other⟩) through
    have noLower (p : Gap w) (lt : h (gapRun w p) < h (gapRun w q)) :
        ¬ InGap x (markerPoint j) p :=
      none p (keep.mpr ⟨fun eq => low.not_gt (eq ▸ lt), fun eq => (lt_irrefl _) (eq ▸ lt)⟩)
    obtain ⟨k, same, sees⟩ := exists_visible_ray_at_of_no_lower_straddler order injective
      (fun {_ _} => stations) ray (pq ▸ through) (fun k ray _ => atRay k ray) noLower
    exact ⟨k, sees, fun p pg pq => by simpa only [InGap, same] using none p (keep.mpr ⟨pg, pq⟩)⟩

/-- With no ray separator and no ray visible to the highest endpoint,
all surviving gaps belong to the same lower overlap component. -/
theorem single_lower_gap_of_highest_endpoint_without_visible_ray
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (noSeparator : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g : Gap w} (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (endpoint : g = 0 ∨ g = Fin.last w.length)
    (noVisible : ∀ j, ¬ VisibleToGap x h j g) (other : ∃ p : Gap w, p ≠ g) :
    ∃ q : Gap w, h (gapRun w q) < h (gapRun w g) ∧
      ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q) := by
  classical
  let cols := Finset.univ.filter fun p : Gap w => p ≠ g
  have mem {p : Gap w} : p ∈ cols ↔ p ≠ g := by simp [cols]
  obtain ⟨q, qm, owns⟩ := exists_component_of_consecutive_gaps order injective
    (cols := cols) (other.imp fun _ ne => mem.mpr ne) (by
      intro a b am bm p lo hi
      apply mem.mpr
      intro eq
      subst p
      rcases endpoint with rfl | rfl
      · exact mem.mp am (Fin.ext (Nat.eq_zero_of_le_zero lo))
      · exact mem.mp bm (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ b.isLt) hi))) (by
      intro j _ _ ray
      obtain ⟨p, ne, inside⟩ := exists_lower_gap_straddling_ray_of_highest_without_visible_ray
        order injective (fun {_ _} => stations) noSeparator highest noVisible ray
      exact ⟨p, mem.mpr ne, inside⟩)
  exact ⟨q, highest q (mem.mp qm), fun p ne => owns p (mem.mpr ne)⟩

/-- A covered gap without visible rays has one lower component. -/
theorem lower_component_of_invisible_covered_gap
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) {g : Gap w}
    (covered : GapCovered x h g) (invisible : ∀ j, ¬ VisibleToGap x h j g) :
    ∃ q : Gap w, (gapSegment order injective q).height < (gapSegment order injective g).height ∧
      ∀ p : Gap w, (gapSegment order injective p).height < (gapSegment order injective g).height →
        (gapSegment order injective p).Within (gapSegment order injective g) →
        (gapSegment order injective p).Within (gapSegment order injective q) := by
  obtain ⟨m, ⟨chain⟩⟩ := exists_covered_ceiling_chain order injective (fun {_ _} => stations) checked covered
  have zero : m = 0 := by
    by_contra ne
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero ne⟩
    exact invisible (chain.ray i).val (chain.ray i).property
  obtain ⟨q, read⟩ := (gapSegment_bijective order injective).surjective (chain.component 0).val.val.ofBelowHeight
  have own : chain.Owns 0 q := by
    unfold CoveredCeilingChain.Owns
    rw [read]
    exact Within.refl _
  have qLow := ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨0, own⟩)).1
  refine ⟨q, qLow, ?_⟩
  intro p low within
  obtain ⟨t, pt⟩ := chain.mem_lowerColumns.mp ((chain.mem_lowerColumns_iff_within checked).mpr ⟨low, within⟩)
  have first : t = 0 := Fin.ext (by have bound := t.isLt; omega)
  unfold CoveredCeilingChain.Owns at pt
  rwa [first, ← read] at pt

/-- A covered highest gap with no visible rays has one lower
component. The remaining gaps are all below its highest gap. -/
theorem single_lower_gap_of_covered_highest_without_visible_ray
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) {g : Gap w} (covered : GapCovered x h g)
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (noRay : ∀ j, ¬ VisibleToGap x h j g) :
    ∃ q : Gap w, h (gapRun w q) < h (gapRun w g) ∧
      ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q) := by
  obtain ⟨q, qLow, owns⟩ := lower_component_of_invisible_covered_gap order injective
    (fun {_ _} => stations) checked covered noRay
  exact ⟨q, by simpa only [Segment.height, gapSegment_height] using qLow, fun p ne => owns p
    (by simpa only [Segment.height, gapSegment_height] using highest p ne) (within p)⟩

/-- Every other gap overlapping an endpoint ceiling reaches its
attaching gap along strictly rising overlaps. -/
def EndpointAttachmentHasRisingPaths {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  (∃ j : Fin w.length, g = 0 ∧ j.castSucc = g ∧
    ∀ p : Gap w, p ≠ g → p ≠ j.succ → GapOverlap x p g → Rising x h p j.succ) ∨
  (∃ j : Fin w.length, g = Fin.last w.length ∧ j.succ = g ∧
    ∀ p : Gap w, p ≠ g → p ≠ j.castSucc → GapOverlap x p g → Rising x h p j.castSucc)

/-- The drawing forces the attaching gap of an endpoint turn to be
exposed to every other junction on the same folded side. -/
def EndpointAttachmentExposed {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  (∃ j : Fin w.length, g = 0 ∧ j.castSucc = g ∧
    ∀ k : Fin w.length, k ≠ j → k.val % 2 = j.val % 2 → GapExposesLink x h j.succ k) ∨
  (∃ j : Fin w.length, g = Fin.last w.length ∧ j.succ = g ∧
    ∀ k : Fin w.length, k ≠ j → k.val % 2 = j.val % 2 → GapExposesLink x h j.castSucc k)

/-- An enclosing tunnel supplies the slots of an endpoint ceiling. -/
def EndpointAttachmentHasAnchor {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  (∃ j : Fin w.length, g = 0 ∧ j.castSucc = g ∧ EndpointCeilingAnchor x h j g j.succ) ∨
  (∃ j : Fin w.length, g = Fin.last w.length ∧ j.succ = g ∧ EndpointCeilingAnchor x h j g j.castSucc)

/-- A turn on the attaching page can protect the terminal port from the retained links. -/
def EndpointAttachmentHasProtectingTurn {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  (∃ j : Fin w.length, g = 0 ∧ j.castSucc = g ∧ EndpointTurnExposure x h j g j.succ) ∨
  (∃ j : Fin w.length, g = Fin.last w.length ∧ j.succ = g ∧ EndpointTurnExposure x h j g j.castSucc)

/-- A gap whose run is highest at every abscissa admits one of the
highest-gap constructions after raising its run. -/
def HasAttachableLocalMaximum {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) : Prop :=
  ∃ q : Gap w, (∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q)) ∧
    (EndpointAttachmentHasRisingPaths x h q ∨ EndpointAttachmentExposed x h q ∨
      EndpointAttachmentHasAnchor x h q ∨ EndpointAttachmentHasProtectingTurn x h q ∨
      ∃ j, VisibleToGap x h j q)

/-- A ray at a separator would belong to the separator's ray set. -/
private theorem no_separator_at_ray {w : List Junction} {x : WordPoint w → Nat}
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    (j : Fin w.length) (ray : (w.get j).switchWalls = true) :
    ¬ DiagramSeparator x (x (markerPoint j)) := by
  intro sep
  have present : j ∈ raysAt x (x (markerPoint j)) := mem_raysAt.mpr ⟨ray, rfl⟩
  exact Finset.notMem_empty _ ((noRays _ sep) ▸ present)

/-- With no ray on a separator, a locally highest run can become the unique
highest gap while all other heights and every overlap comparison stay fixed. -/
theorem exists_highest_gap_redraw_of_local_maximum {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {q : Gap w}
    (maximal : ∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q)) :
    ∃ (hs : RunIndex w → Nat) (inj : Function.Injective hs) (same : SameRunHeightOrder x h hs),
      (∀ r, r ≠ gapRun w q → hs r = h r) ∧ check (drawWord x hs) = true ∧
      (∀ p, p ≠ q → hs (gapRun w p) < hs (gapRun w q)) ∧
      (gapSegment (same.drawingOrder order) inj q).run.marks = [] := by
  obtain ⟨hs, inj, same, fixed, topRun⟩ := exists_highest_run_height_fixing_other_runs injective q maximal
  let raisedOrder := same.drawingOrder order
  have valid := same.check order injective inj (fun {_ _} => stations) checked
  obtain ⟨p, marks, highest, _, _⟩ := highest_gap_decomposition raisedOrder inj
    (fun {_ _} => stations) valid (no_separator_at_ray noRays)
  have root : p = q := by
    by_contra ne
    have high := highest q (fun eq => ne eq.symm)
    by_cases run : gapRun w p = gapRun w q
    · exact (lt_irrefl _) (run ▸ high)
    · exact high.not_gt (topRun p run)
  subst p
  exact ⟨hs, inj, same, fixed, valid, highest, marks⟩

/-- Lift a local maximum and use its attachment or its visible ray
to construct an order of the original drawing. -/
theorem exists_layout_of_attachable_local_maximum {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    (attachable : HasAttachableLocalMaximum x h)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨q, maximal, attach⟩ := attachable
  obtain ⟨hs, inj, same, _, valid, top, marks⟩ := exists_highest_gap_redraw_of_local_maximum
    order injective (fun {_ _} => stations) checked noRays maximal
  let ord := same.drawingOrder order
  have rising {a b : Gap w} (path : Rising x h a b) : Rising x hs a b := by
    induction path with
    | single edge => exact .single ⟨edge.1, (same.on_gap_overlap order edge.1).mp edge.2⟩
    | tail _ edge ih => exact .tail ih ⟨edge.1, (same.on_gap_overlap order edge.1).mp edge.2⟩
  have exposed {a : Gap w} {k : Fin w.length} (free : GapExposesLink x h a k) :
      GapExposesLink x hs a k := by
    rcases free with through | ⟨l, r⟩ | ⟨l, r⟩ | rayPair
    · exact Or.inl through
    · exact Or.inr (Or.inl ⟨rising l, rising r⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rising l, rising r⟩))
    · obtain ⟨r, far, host, rayK, rayR, opposite, ⟨q, side, above⟩, along, apart⟩ := rayPair
      exact Or.inr (Or.inr (Or.inr ⟨r, far, host, rayK, rayR, opposite,
        ⟨q, side, rising above⟩, along.imp id rising, apart.imp id rising⟩))
  have anchor {j : Fin w.length} {roof port : Gap w}
      (found : EndpointCeilingAnchor x h j roof port) : EndpointCeilingAnchor x hs j roof port := by
    obtain ⟨a, away, inside, covers, regions⟩ := found
    refine ⟨a, away, rising inside, fun p old ov => (covers p old ov).imp id rising, ?_⟩
    intro k ne page
    rcases regions k ne page with ⟨apart, agree⟩ | ⟨eq, inside, within⟩ | ⟨eq, inside, within⟩
    · refine Or.inl ⟨apart, ?_⟩
      rcases agree with ⟨freePort, freeAnchor⟩ | ⟨ray, host⟩ | ⟨low, high⟩ | ⟨low, high⟩
      · exact Or.inl ⟨exposed freePort, exposed freeAnchor⟩
      · exact Or.inr (Or.inl ⟨ray, host.imp rising rising⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rising low, rising high⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rising low, rising high⟩))
    · exact Or.inr (Or.inl ⟨eq, rising inside, rising within⟩)
    · exact Or.inr (Or.inr ⟨eq, rising inside, rising within⟩)
  have turnExposure {j : Fin w.length} {roof port : Gap w}
      (exposure : EndpointTurnExposure x h j roof port) : EndpointTurnExposure x hs j roof port := by
    obtain ⟨k, outer, inner, old, page, turn, ends, band, inside, encloses, separated⟩ := exposure
    refine ⟨k, outer, inner, old, page, turn, ends, rising band, rising inside,
      fun p old notOuter => rising (encloses p old notOuter), ?_⟩
    have preserveRaySeparation {a b : Gap w} (apart : SeparatedByRay x h a b) :
        SeparatedByRay x hs a b := by
      obtain ⟨r, ray, sides⟩ := apart
      refine ⟨r, ray, sides.imp ?_ ?_⟩ <;>
        exact fun s => ⟨s.1.imp id rising, s.2.imp id rising⟩
    have preserveNonNesting {a b : Gap w} (cert : GapCannotNest x h j a b) :
        GapCannotNest x hs j a b := by
      induction cert with
      | separated apart => exact .separated (preserveRaySeparation apart)
      | reversedContainment rise => exact .reversedContainment (rising rise)
      | ofInside rise _ ih => exact .ofInside (rising rise) ih
      | turn s r host sOld rOld samePage turn ray arms atRay l rr =>
        exact .turn s r host sOld rOld samePage turn ray arms atRay (rising l) (rising rr)
      | oppositeTurns forward k t s r e kOld tOld sOld rOld eOld sequence ray labels tTurn sTurn
          eNe page probe aIn bIn cIn dIn atQ =>
        exact .oppositeTurns forward k t s r e kOld tOld sOld rOld eOld sequence ray labels tTurn sTurn
          eNe page probe (rising aIn) (rising bIn) (rising cIn) (rising dIn) atQ
    exact fun r old ne side => (separated r old ne side).imp preserveNonNesting preserveNonNesting
  have connected := single_top_component_of_no_separator ord inj (fun {_ _} => stations) valid
    (no_separator_at_ray noRays)
  have within := highest_owns_all_gaps (order := ord) (injective := inj) valid connected top
  have produce : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x hs := by
    rcases attach with paths | exposure | anchors | protectedPort | ⟨j, seen⟩
    · rcases paths with ⟨j, rfl, atStart, paths⟩ | ⟨j, rfl, atEnd, paths⟩
      · exact exists_layout_of_initial_gap_with_rising_paths_to_attachment ord inj valid atStart top within
          (fun p ne port ov => rising (paths p (by simpa only [atStart] using ne) port
            (by simpa only [atStart] using ov))) smaller first
      · exact exists_layout_of_final_gap_with_rising_paths_to_attachment ord inj valid atEnd top marks
          (fun p ne port ov => rising (paths p (by simpa only [atEnd] using ne) port
            (by simpa only [atEnd] using ov))) smaller first
    · rcases exposure with ⟨j, rfl, atStart, exposure⟩ | ⟨j, rfl, atEnd, exposure⟩
      · exact exists_layout_of_initial_gap_of_attachment ord inj valid atStart top within
          (Or.inr fun k ne side => exposed (exposure k ne side)) smaller first
      · exact exists_layout_of_final_gap_of_attachment ord inj valid atEnd top marks
          (Or.inr fun k ne side => exposed (exposure k ne side)) smaller first
    · rcases anchors with ⟨j, rfl, atStart, found⟩ | ⟨j, rfl, atEnd, found⟩
      · exact exists_layout_of_initial_gap_of_attachment_or_anchor ord inj valid atStart top within
          (Or.inr (anchor (atStart.symm ▸ found))) smaller first
      · exact exists_layout_of_final_gap_of_attachment_or_anchor ord inj valid atEnd top marks
          (Or.inr (anchor (atEnd.symm ▸ found))) smaller first
    · rcases protectedPort with ⟨j, rfl, atStart, found⟩ | ⟨j, rfl, atEnd, found⟩
      · exact exists_layout_of_initial_gap_of_attachment_anchor_or_turn ord inj valid atStart top within
          (Or.inr (turnExposure (atStart.symm ▸ found))) smaller first
      · exact exists_layout_of_final_gap_of_attachment_anchor_or_turn ord inj valid atEnd top marks
          (Or.inr (turnExposure (atEnd.symm ▸ found))) smaller first
    have newVisible : ∃ k, VisibleToGap x hs k q := ⟨j, (same.visibleToGap_iff order j q).mpr seen⟩
    by_cases atStart : q = 0
    · subst q
      exact exists_layout_of_initial_gap_with_visible_ray ord inj valid newVisible top within smaller first
    by_cases atFinish : q = Fin.last w.length
    · subst q
      exact exists_layout_of_final_gap_with_visible_ray ord inj valid newVisible top marks smaller first
    have interior : 0 < q.val ∧ q.val < w.length :=
      ⟨Nat.pos_of_ne_zero (fun eq => atStart (Fin.ext eq)),
        lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) (fun eq => atFinish (Fin.ext eq))⟩
    have covered : GapCovered x hs q := by
      intro s lo hi
      have other : ∃ p : Gap w, p ≠ q ∧
          x (gapLeft w p) ≤ x s ∧ x s < x (gapRight w p) := by
        by_contra! only
        apply noCut q interior.1 interior.2
        refine ⟨⟨x s, ⟨lo, hi⟩, fun p ne => ?_⟩⟩
        have out := only p ne
        omega
      obtain ⟨p, ne, before, after⟩ := other
      have range := Horizontal.gap_in_run_span_of_gaps order.gaps p
      exact ⟨p, top p ne, range.1.trans before, after.trans_le range.2⟩
    exact exists_layout_of_paired_highest_ceiling ord inj valid covered top marks newVisible smaller first
  obtain ⟨layout, nested⟩ := produce
  exact ⟨layout, fun a b lt ov => nested a b ((same.on_gap_overlap order ov).mp lt) ov⟩

private theorem overlap_of_common_endpoint_of_distinct_runs {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h)
    {a b : Gap w} (ne : gapRun w a ≠ gapRun w b)
    (touch : gapRight w a = gapLeft w b) :
    GapOverlap x a b := by
  have adjacent {p q : Gap w} (ends : p.succ = q.castSucc)
      (diff : gapRun w p ≠ gapRun w q) : GapOverlap x p q := by
    have vals := congrArg (fun i : WordPoint w => i.val) ends
    simp only [Fin.val_succ, Fin.val_castSucc] at vals
    let j : Fin w.length := ⟨p.val, by have := q.isLt; omega⟩
    have atP : j.castSucc = p := Fin.ext rfl
    have atQ : j.succ = q := Fin.ext vals
    have turn : (w.get j).switchWalls = false := Bool.eq_false_iff.mpr (fun ray =>
      diff (atP ▸ atQ ▸ ray_same_run j ray))
    exact atP ▸ atQ ▸ RayStationStack.incident_gaps_overlap_of_turn order turn
  unfold gapRight gapLeft at touch
  split at touch <;> split at touch
  · exact adjacent touch ne
  · exact (ne (congrArg (gapRun w) (Fin.succ_injective _ touch))).elim
  · exact (ne (congrArg (gapRun w) (Fin.castSucc_injective _ touch))).elim
  · exact (adjacent touch.symm ne.symm).symm

/-- Disjoint gaps that each exhaust their run have disjoint closed
run spans. They cannot touch at a station of the traversal. -/
theorem disjoint_run_spans_of_disjoint_single_gap_runs {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    {g c : Gap w} (different : gapRun w g ≠ gapRun w c)
    (topAlone : ∀ p : Gap w, gapRun w p = gapRun w g → p = g)
    (lowerAlone : ∀ p : Gap w, gapRun w p = gapRun w c → p = c)
    (apart : ¬ GapOverlap x g c) :
    ∀ t, RunContains x c t → ¬ RunContains x g t := by
  obtain ⟨leftG, rightG⟩ := run_points_of_unique_gap topAlone
  obtain ⟨leftC, rightC⟩ := run_points_of_unique_gap lowerAlone
  intro t atC atG
  simp only [RunContains, leftG, rightG, leftC, rightC] at atC atG
  exact apart ⟨by
    apply lt_of_le_of_ne (atG.1.trans atC.2)
    intro same
    have station : IsStation w (gapRight w c) := rightC ▸ (runRightPoint c).property
    exact apart ((overlap_of_common_endpoint_of_distinct_runs order different.symm
      (stations station same.symm)).symm),
    by
      apply lt_of_le_of_ne (atC.1.trans atG.2)
      intro same
      have station : IsStation w (gapRight w g) := rightG ▸ (runRightPoint g).property
      exact apart (overlap_of_common_endpoint_of_distinct_runs order different
        (stations station same.symm))⟩

private theorem common_base_of_disjoint_interior_lower_gap
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    {g q : Gap w}
    (within : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (interior : 0 < q.val ∧ q.val < w.length)
    (apart : ∀ t, RunContains x q t → ¬ RunContains x g t)
    (invisible : ∀ j, ¬ VisibleToGap x h j q) :
    ∃ base : Gap w, (gapSegment order injective base).height < (gapSegment order injective q).height ∧
      ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order injective p).Within (gapSegment order injective base) := by
  have strict (p : Gap w) (ne : p ≠ g) (other : p ≠ q) :
      (gapSegment order injective p).height < (gapSegment order injective q).height :=
    lt_of_le_of_ne (within p ne).height_le
      (fun eq => other (gapSegment_injective order injective ((within p ne).eq_of_height_eq checked eq)))
  have covered : GapCovered x h q := by
    intro s lo hi
    have other : ∃ p : Gap w, p ≠ q ∧ x (gapLeft w p) ≤ x s ∧ x s < x (gapRight w p) := by
      by_contra! absent
      apply noCut q interior.1 interior.2
      exact ⟨⟨x s, ⟨lo, hi⟩, fun p ne => by have out := absent p ne; omega⟩⟩
    obtain ⟨p, ne, pl, pr⟩ := other
    have range := Horizontal.gap_in_run_span_of_gaps order.gaps p
    have qRange := Horizontal.gap_in_run_span_of_gaps order.gaps q
    have old : p ≠ g := fun eq => apart (x s) ⟨qRange.1.trans lo, hi.le.trans qRange.2⟩
      (eq ▸ ⟨range.1.trans pl, pr.le.trans range.2⟩)
    exact ⟨p, by simpa only [Segment.height, gapSegment_height] using strict p old ne,
      range.1.trans pl, pr.trans_le range.2⟩
  obtain ⟨base, low, owns⟩ := lower_component_of_invisible_covered_gap order injective
    (fun {_ _} => stations) checked covered invisible
  exact ⟨base, low, fun p ne nq => owns p (strict p ne nq) (within p ne)⟩

private theorem disjoint_second_ceiling_is_local_maximum
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true) {g q : Gap w}
    (qLow : h (gapRun w q) < h (gapRun w g))
    (within : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (separate : ¬ GapOverlap x g q) :
    (∀ p, gapRun w p = gapRun w q → p = q) ∧
      (∀ t, RunContains x q t → ¬ RunContains x g t) ∧
      (∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q)) := by
  have weak (p : Gap w) (ne : p ≠ g) : h (gapRun w p) ≤ h (gapRun w q) := by
    simpa only [Segment.height, gapSegment_height] using (within p ne).height_le
  have different : gapRun w g ≠ gapRun w q := fun eq => qLow.ne (congrArg h eq).symm
  have topAlone (p : Gap w) (eq : gapRun w p = gapRun w g) : p = g := by
    by_contra ne
    exact ((weak p ne).trans_lt qLow).ne (congrArg h eq)
  have lowerAlone (p : Gap w) (eq : gapRun w p = gapRun w q) : p = q := by
    have old : p ≠ g := fun same => different (same ▸ eq)
    apply gapSegment_injective order injective
    exact (within p old).eq_of_height_eq checked (by simp only [Segment.height, gapSegment_height, eq])
  have apart := disjoint_run_spans_of_disjoint_single_gap_runs order (fun {_ _} => stations)
    different topAlone lowerAlone separate
  have maximal (p : Gap w) (t : Nat) (atQ : RunContains x q t) (atP : RunContains x p t) :
      h (gapRun w p) ≤ h (gapRun w q) :=
    weak p (fun eq => apart t atQ (eq ▸ atP))
  exact ⟨lowerAlone, apart, maximal⟩

private theorem exists_layout_of_highest_ceiling_reduction
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g : Gap w} (highest : ∀ p, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (reduction : HighestCeilingReduction order injective g)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have noSeparator (j : Fin w.length) (ray : (w.get j).switchWalls = true) :
      ¬ DiagramSeparator x (x (markerPoint j)) := by
    intro sep
    have present := (mem_raysAt (x := x)).mpr ⟨ray, rfl⟩
    rw [noRays _ sep] at present
    exact Finset.notMem_empty _ present
  have single := single_top_component_of_no_separator order injective (fun {_ _} => stations) checked noSeparator
  obtain ⟨blocks, top⟩ := exists_blocks first order injective (fun {_ _} => stations) checked
  have all (p : Gap w) : p ∈ blocks.columns (blocks.index g) :=
    blocks.mem_columns.mpr ((top g p).mpr (single.elim _ _))
  have marks := gapSegment_unmarked_of_unique_gap order injective checked (g := g) (by
    intro p same
    by_contra ne
    exact (highest p ne).ne (congrArg h same))
  obtain ⟨⟨localOrder⟩, _⟩ := blocks.hasLocalOrderWithOppositeInterfaces_of_highest_reduction
    (fun {_ _} => stations) checked top single (all g) highest marks smaller reduction
  obtain ⟨layout, compares⟩ := localOrder.order.complete all
  refine ⟨layout, fun a b lt ov => ?_⟩
  have inside := localOrder.contains (all a) (all b) ov lt
  exact ⟨(compares (all b) (all a)).mpr inside.1, (compares (all a) (all b)).mpr inside.2⟩

/-- Raising one locally highest run leaves the rest of the height assignment
fixed. Failure in the raised drawing yields a lowest sublevel where
no enclosure supports all forced ports or a paired ceiling. -/
def RaisedCeilingObstruction {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (q : Gap w) : Prop :=
  ∃ (hs : RunIndex w → Nat) (order : WordDrawingOrder x hs) (injective : Function.Injective hs),
    SameRunHeightOrder x h hs ∧ (∀ r, r ≠ gapRun w q → hs r = h r) ∧
    check (drawWord x hs) = true ∧ (∀ p, p ≠ q → hs (gapRun w p) < hs (gapRun w q)) ∧
    ¬ HighestCeilingReduction order injective q ∧ HasIncompatibleInteriorAttachment order injective q ∧
    LowestCeilingObstruction order injective q

/-- The highest-ceiling constructions can be applied to any locally
highest run. A resulting wall order preserves nesting in the original drawing. -/
theorem exists_layout_or_raised_ceiling_obstruction_of_local_maximum
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {q : Gap w}
    (maximal : ∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    (∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h) ∨
      RaisedCeilingObstruction x h q := by
  classical
  obtain ⟨hs, inj, same, fixed, valid, highest, _⟩ := exists_highest_gap_redraw_of_local_maximum order
    injective (fun {_ _} => stations) checked noRays maximal
  let raisedOrder := same.drawingOrder order
  by_cases reduction : HighestCeilingReduction raisedOrder inj q
  · obtain ⟨layout, nested⟩ := exists_layout_of_highest_ceiling_reduction raisedOrder inj
      (fun {_ _} => stations) valid noRays highest reduction smaller first
    exact Or.inl ⟨layout, fun p s lt touch => nested p s ((same.on_gap_overlap order touch).mp lt) touch⟩
  · have failure := exists_incompatible_interior_attachment (order := raisedOrder)
      (injective := inj) (fun {_ _} => stations) valid (fun shape => reduction (Or.inl ⟨q, shape⟩))
    have lowest := exists_lowest_ceiling_obstruction (order := raisedOrder) (injective := inj)
      (fun {_ _} => stations) valid (fun a shape => reduction (Or.inl ⟨a, shape⟩))
    exact Or.inr ⟨hs, raisedOrder, inj, same, fixed, valid, highest, reduction, failure, lowest⟩

/-- The second ceiling can be raised to the top while preserving the height
order at overlaps, and the raised ceiling has no applicable decomposition. -/
def RaisedSecondCeilingObstruction {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (q : Gap w) : Prop :=
  ∃ (hs : RunIndex w → Nat) (order : WordDrawingOrder x hs) (injective : Function.Injective hs),
    SameRunHeightOrder x h hs ∧ check (drawWord x hs) = true ∧
    (∀ p, p ≠ q → hs (gapRun w p) < hs (gapRun w q)) ∧ ¬ HighestCeilingReduction order injective q

/-- When the two highest gaps are disjoint, the existing highest-ceiling
constructions also apply to the second gap after raising it. -/
theorem exists_layout_or_raised_second_ceiling_obstruction
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    {g q : Gap w} (qLow : h (gapRun w q) < h (gapRun w g))
    (within : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (separate : ¬ GapOverlap x g q)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    (∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h) ∨
      RaisedSecondCeilingObstruction x h q := by
  obtain ⟨_, _, maximal⟩ := disjoint_second_ceiling_is_local_maximum order injective
    (fun {_ _} => stations) checked qLow within separate
  refine (exists_layout_or_raised_ceiling_obstruction_of_local_maximum order injective
    (fun {_ _} => stations) checked noRays maximal smaller first).imp_right ?_
  rintro ⟨hs, ord, inj, same, _, valid, highest, reduction, _, _⟩
  exact ⟨hs, ord, inj, same, valid, highest, reduction⟩

/-- If neither of two disjoint top ceilings admits a local attachment,
all remaining gaps form a common lower component. -/
theorem common_base_of_disjoint_upper_gaps
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (noCut : ∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p))
    (noRays : ∀ line, DiagramSeparator x line → raysAt x line = ∅)
    (noRaise : ¬ HasAttachableLocalMaximum x h) {g q : Gap w}
    (qLow : h (gapRun w q) < h (gapRun w g))
    (within : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (separate : ¬ GapOverlap x g q) :
    ∃ base : Gap w, (gapSegment order injective base).height < (gapSegment order injective q).height ∧
      ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order injective p).Within (gapSegment order injective base) := by
  classical
  have weak (p : Gap w) (ne : p ≠ g) : h (gapRun w p) ≤ h (gapRun w q) := by
    simpa only [Segment.height, gapSegment_height] using (within p ne).height_le
  have different : gapRun w g ≠ gapRun w q := fun eq => qLow.ne (congrArg h eq).symm
  obtain ⟨lowerAlone, apart, maximal⟩ := disjoint_second_ceiling_is_local_maximum order injective
    (fun {_ _} => stations) checked qLow within separate
  have invisible (j : Fin w.length) : ¬ VisibleToGap x h j q := by
    intro sees
    exact noRaise ⟨q, maximal, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, sees⟩)))⟩
  have highest (p : Gap w) (ne : p ≠ g) := (weak p ne).trans_lt qLow
  have topInvisible (j : Fin w.length) : ¬ VisibleToGap x h j g := by
    intro sees
    refine noRaise ⟨g, fun p t _ _ => ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, sees⟩)))⟩
    by_cases eq : p = g
    · exact eq ▸ le_rfl
    · exact (highest p eq).le
  have hasBase : ∃ p : Gap w, p ≠ g ∧ p ≠ q := by
    obtain ⟨west, east⟩ := highest_column_incident_turns order highest
    by_cases last : g = Fin.last w.length
    · have positive : 0 < w.length := by
        by_contra! empty
        have eq : g = q := Fin.ext (by have := g.isLt; have := q.isLt; omega)
        exact different (congrArg (gapRun w) eq)
      let j : Fin w.length := ⟨w.length - 1, by omega⟩
      have atG : j.succ = g := (Fin.ext (by simp only [Fin.val_succ, Fin.val_last, j]; omega)).trans last.symm
      have overlap := RayStationStack.incident_gaps_overlap_of_turn order (j := j) (by rw [west j atG]; rfl)
      refine ⟨j.castSucc, ?_, fun eq => separate (atG ▸ eq ▸ overlap.symm)⟩
      intro eq
      exact Nat.succ_ne_self _ (congrArg Fin.val (atG.trans eq.symm))
    · have lt : g.val < w.length := by
        have ne : g.val ≠ w.length := fun eq => last (Fin.ext eq)
        have := g.isLt
        omega
      let j : Fin w.length := ⟨g.val, lt⟩
      have atG : j.castSucc = g := rfl
      have overlap := RayStationStack.incident_gaps_overlap_of_turn order (j := j) (by rw [east j atG]; rfl)
      refine ⟨j.succ, ?_, fun eq => separate (atG ▸ eq ▸ overlap)⟩
      intro eq
      exact Nat.succ_ne_self _ (congrArg Fin.val (eq.trans atG.symm))
  by_cases interior : 0 < q.val ∧ q.val < w.length
  · exact common_base_of_disjoint_interior_lower_gap order injective (fun {_ _} => stations)
      checked noCut within interior apart invisible
  have endpoint (p : Gap w) (outside : ¬ (0 < p.val ∧ p.val < w.length)) :
      p = 0 ∨ p = Fin.last w.length := by
    by_cases zero : p.val = 0
    · exact Or.inl (Fin.ext zero)
    · exact Or.inr (Fin.ext (by have := p.isLt; simp only [Fin.val_last]; omega))
  have qEnd := endpoint q interior
  by_cases gEnd : g = 0 ∨ g = Fin.last w.length
  · have ends : (g = 0 ∧ q = Fin.last w.length) ∨ (q = 0 ∧ g = Fin.last w.length) := by
      have ne : g ≠ q := fun eq => different (congrArg (gapRun w) eq)
      rcases gEnd with gZero | gLast <;> rcases qEnd with qZero | qLast
      · exact (ne (gZero.trans qZero.symm)).elim
      · exact Or.inl ⟨gZero, qLast⟩
      · exact Or.inr ⟨qZero, gLast⟩
      · exact (ne (gLast.trans qLast.symm)).elim
    have long : 1 < w.length := by
      obtain ⟨p, pg, pq⟩ := hasBase
      have bound := p.isLt
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [ne_eq, ← Fin.val_inj, Fin.val_zero, Fin.val_last] at pg pq <;> omega
    have below (p : Gap w) (pg : p ≠ g) (pq : p ≠ q) : h (gapRun w p) < h (gapRun w q) := by
      have rel := within p pg
      have lt := lt_of_le_of_ne rel.height_le
        (fun eq => pq (gapSegment_injective order injective (rel.eq_of_height_eq checked eq)))
      simpa only [Segment.height, gapSegment_height] using lt
    rcases common_base_or_visible_ray_of_terminal_ceilings order injective (fun {_ _} => stations)
        noRays long ends qLow below topInvisible with base | ⟨j, seen, _⟩
    · exact base
    · exact (invisible j seen).elim
  have gInterior : 0 < g.val ∧ g.val < w.length := by
    by_contra notInterior
    exact gEnd (endpoint g notInterior)
  obtain ⟨hs, inj, same, fixes, top⟩ := exists_highest_run_height_fixing_other_runs injective q maximal
  have newOrder := same.drawingOrder order
  have valid := same.check order injective inj (fun {_ _} => stations) checked
  have unchanged (p : Gap w) (ne : p ≠ q) : hs (gapRun w p) = h (gapRun w p) :=
    fixes _ (fun eq => ne (lowerAlone p eq))
  have gOther : g ≠ q := fun eq => different (congrArg (gapRun w) eq)
  have qHighest (p : Gap w) (ne : p ≠ q) : hs (gapRun w p) < hs (gapRun w q) :=
    top p (fun eq => ne (lowerAlone p eq))
  have gHighest (p : Gap w) (oldG : p ≠ g) (oldQ : p ≠ q) :
      hs (gapRun w p) < hs (gapRun w g) := by
    rw [unchanged p oldQ, unchanged g gOther]
    exact highest p oldG
  have unseenQ (j : Fin w.length) : ¬ VisibleToGap x hs j q :=
    fun sees => invisible j ((same.visibleToGap_iff order j q).mp sees)
  have unseenG (j : Fin w.length) : ¬ VisibleToGap x hs j g :=
    fun sees => topInvisible j ((same.visibleToGap_iff order j g).mp sees)
  obtain ⟨root, lowRoot, owns⟩ := single_lower_gap_of_highest_endpoint_without_visible_ray
    newOrder inj (fun {_ _} => stations) noRays qHighest qEnd unseenQ ⟨g, gOther⟩
  have sameRoot : root = g := by
    by_contra ne
    have rootOther : root ≠ q := fun eq => (lt_irrefl _) (eq ▸ lowRoot)
    have level := (owns g gOther).height_le
    simp only [Segment.height, gapSegment_height] at level
    exact (gHighest root ne rootOther).not_ge level
  subst root
  obtain ⟨base, lowBase, holds⟩ := common_base_of_disjoint_interior_lower_gap
    newOrder inj (fun {_ _} => stations) valid noCut owns gInterior (fun t a b => apart t b a) unseenG
  let seg := gapSegment order injective
  let draw : Gap w ≃ Segment (drawWord x hs) :=
    Equiv.ofBijective (gapSegment newOrder inj) (gapSegment_bijective newOrder inj)
  let back (s : Segment (drawWord x hs)) : Segment (drawWord x h) := seg (draw.symm s)
  have fixedLevel (p : Gap w) (ne : p ≠ q) : (draw p).height = (seg p).height := by
    change (gapSegment newOrder inj p).height = (gapSegment order injective p).height
    simp only [Segment.height, gapSegment_height, unchanged p ne]
  have qHigher : (draw g).height < (draw q).height := by
    change (gapSegment newOrder inj g).height < (gapSegment newOrder inj q).height
    simpa only [Segment.height, gapSegment_height] using qHighest g gOther
  have baseBelow : (draw base).height < (draw g).height := lowBase
  have baseOther : base ≠ q := fun eq => qHigher.not_gt (eq ▸ baseBelow)
  have keptOfBelow (p : Gap w) (level : (draw p).height ≤ (draw base).height) : p ≠ q :=
    fun eq => qHigher.not_ge ((eq ▸ level).trans baseBelow.le)
  have liftEdge (a b : Segment (drawWord x hs)) (edge : OverlapsBelow (draw base).height a b) :
      OverlapsBelow (seg base).height (back a) (back b) := by
    obtain ⟨p, rfl⟩ := draw.surjective a
    obtain ⟨s, rfl⟩ := draw.surjective b
    have ha := edge.1
    have hb := edge.2.1
    rw [fixedLevel p (keptOfBelow p ha), fixedLevel base baseOther] at ha
    rw [fixedLevel s (keptOfBelow s hb), fixedLevel base baseOther] at hb
    have overlap : GapOverlap x p s := edge.2.2
    simpa only [back, Equiv.symm_apply_apply] using
      (show OverlapsBelow (seg base).height (seg p) (seg s) from ⟨ha, hb, overlap⟩)
  refine ⟨base, ?_, fun p oldG oldQ => ?_⟩
  · have baseNotG : base ≠ g := fun eq => (lt_irrefl _) (eq ▸ baseBelow)
    have level := (within base baseNotG).height_le
    exact lt_of_le_of_ne level (fun sameHeight => baseOther
      (gapSegment_injective order injective ((within base baseNotG).eq_of_height_eq checked sameHeight)))
  · have path : ConnectedBelow (draw base).height (draw p) (draw base) := holds p oldQ oldG
    have low := path.1
    rw [fixedLevel p oldQ, fixedLevel base baseOther] at low
    refine ⟨low, le_rfl, ?_⟩
    simpa only [Function.onFun, back, Equiv.symm_apply_apply] using
      Relation.ReflTransGen.lift back liftEdge _ _ path.2.2

/-- The top two ceilings can be inserted into one lower order using
disjoint anchors. -/
def HasDisjointTopCeilingAnchors {w : List Junction} (first : Bool)
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  ∃ c : Gap w, ¬ GapOverlap x g c ∧ h (gapRun w c) < h (gapRun w g) ∧
    (∀ p : Gap w, p ≠ g → p ≠ c → h (gapRun w p) < h (gapRun w c)) ∧
    DisjointCeilingAnchors first x h g c

/-- Disjoint ceiling anchors may be chosen in the reversed drawing and
then transferred back along with the retained order. -/
def ReversedDisjointTopCeilingAnchors {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (g : Gap w) : Prop :=
  ∃ reversed : ReversedIndexedDrawing x h, ∃ phase : Bool,
    HasDisjointTopCeilingAnchors phase reversed.coordinates reversed.heights (reversed.gaps g)

theorem ReversedDisjointTopCeilingAnchors.exists_layout {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w}
    (shape : ReversedDisjointTopCeilingAnchors x h g) (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨reversed, phase, c, apart, low, below, anchors⟩ := shape
  obtain ⟨layout, nested⟩ := exists_layout_of_disjoint_ceiling_anchors reversed.order apart low below anchors
  exact reversed.restore_layout layout nested first

private theorem exists_incident_cut_of_second_ceiling {w : List Junction} {g q : Gap w}
    {columns : Finset (Gap w)} (different : g ≠ q) (nonadjacent : ¬ AdjacentHighestCeilings g q)
    (mem : ∀ p : Gap w, p ≠ g → p ≠ q → p ∈ columns) :
    ∃ j, IncidentCut columns q j := by
  have len : 0 < w.length := by
    by_contra! zero
    have gZero : g.val = 0 := by have bound := g.isLt; omega
    have qZero : q.val = 0 := by have bound := q.isLt; omega
    exact different (Fin.ext (gZero.trans qZero.symm))
  by_cases first : q = 0
  · let j : Fin w.length := ⟨0, len⟩
    have start : j.castSucc = q := first.symm
    have other : j.succ ≠ g := fun eq =>
      nonadjacent (Or.inr ⟨(congrArg Fin.val eq).symm, first⟩)
    exact ⟨j, Or.inl ⟨start, mem _ other (fun eq => Fin.castSucc_lt_succ.ne (start.trans eq.symm))⟩⟩
  have nonzero : 0 < q.val := Nat.pos_of_ne_zero fun eq => first (Fin.ext eq)
  let j : Fin w.length := ⟨q.val - 1, by have := q.isLt; omega⟩
  have before : j.succ = q := Fin.ext (by change q.val - 1 + 1 = q.val; omega)
  by_cases other : j.castSucc = g
  swap
  · exact ⟨j, Or.inr ⟨before, mem _ other (fun eq => Fin.castSucc_lt_succ.ne (eq.trans before.symm))⟩⟩
  have interior : q.val < w.length := by
    have gv := congrArg Fin.val other
    change q.val - 1 = g.val at gv
    have qv := q.isLt
    by_contra! last
    have atEnd : q = Fin.last w.length := Fin.ext (by simpa using (show q.val = w.length by omega))
    exact nonadjacent (Or.inl ⟨by omega, atEnd⟩)
  let k : Fin w.length := ⟨q.val, interior⟩
  have after : k.castSucc = q := Fin.ext rfl
  have ne : k.succ ≠ g := by
    intro eq
    have val := congrArg Fin.val (eq.trans other.symm)
    change q.val + 1 = q.val - 1 at val
    omega
  exact ⟨k, Or.inl ⟨after, mem _ ne (fun eq => Fin.castSucc_lt_succ.ne (after.trans eq.symm))⟩⟩

/-- If all local maxima below the two roofs overlap the second roof,
every gap below both roofs has a rising path to the second roof. -/
theorem rising_to_second_ceiling_of_local_maxima
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g q p : Gap w}
    (maxima : ∀ r, RetainedGapLocalMaximum x h g q r → GapOverlap x r q)
    (lower : ∀ r : Gap w, r ≠ g → r ≠ q → h (gapRun w r) < h (gapRun w q))
    (pNeG : p ≠ g) (pNeQ : p ≠ q) : Rising x h p q := by
  obtain ⟨r, maximal, path⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) pNeG pNeQ
  have edge : RisingOverlap x h r q := ⟨maxima r maximal, lower r maximal.1 maximal.2.1⟩
  exact path.elim (fun eq => eq.symm ▸ Relation.TransGen.single edge) (fun reaches => reaches.tail edge)

/-- The exterior turns from the second ceiling to the highest one
have rising paths to the second ceiling when their ports lie below it.
The common base supplies its exterior exposure and the folded sides. -/
def HasSecondCeilingWithRisingPorts {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (g q : Gap w) : Prop :=
  let seg := gapSegment order injective
  let cols := fun p => sublevelColumns (order := order) (injective := injective) (seg p)
  (∀ j, IncidentCut (cols q) g j → portColumn g j ≠ q → Rising x h (portColumn g j) q) ∧
    ∃ b a : Gap w, (seg b).height < (seg q).height ∧ insert q (cols b) = cols q ∧
      CeilingDecomposition order injective b a ∧
      (((∀ {j p}, ¬ RetainedCut (cols b) j → GapIncident p j → (seg p).Within (seg b) →
        UsesPage (cols b) (j.val % 2) →
        (x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight) ∨ a = p) ∧
        (ExteriorTurnsHavePhase order injective q (rightEndParity w q) ∨
          (¬ AdjacentHighestCeilings g q ∧ ∃ phase, ExteriorTurnsHavePhase order injective b phase))) ∨
        (¬ AdjacentHighestCeilings g q ∧ (seg b).spanLeft = x (gapLeft w b) ∧
          (seg b).spanRight = x (gapRight w b)))

private theorem assemble_second_ceiling_from_base
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q b a : Gap w}
    (all : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (inner : CeilingOverSingleBase order injective q b a)
    (base : CeilingDecomposition order injective b a)
    (basePorts : ∀ {j p}, ¬ RetainedCut
      (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) j →
      GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective b) →
      UsesPage (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b))
        (j.val % 2) →
      (x (markerPoint j) = (gapSegment order injective b).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective b).spanRight) ∨ a = p) :
    CeilingDecomposition order injective g g := by
  classical
  let seg := gapSegment order injective
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := injective) (seg p)
  have inserted : insert g (cols q) = cols g := by
    ext p
    refine ⟨fun _ => mem_sublevelColumns.mpr (all p), fun _ => ?_⟩
    by_cases eq : p = g
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (mem_sublevelColumns.mpr (owns p eq))
  have outer : CeilingOverSingleBase order injective g q q := by
    refine ⟨by simpa only [Segment.height, gapSegment_height] using low, inserted, ?_⟩
    intro _ k _ _ leaves _ _ _
    exact (leaves (inserted.symm ▸
      ⟨mem_sublevelColumns.mpr (all k.castSucc), mem_sublevelColumns.mpr (all k.succ)⟩)).elim
  exact .singleBase (.extend outer (.single inner)) (fun {_ _} => basePorts) base

/-- The rising paths suffice for insertion under the highest ceiling,
regardless of whether the two ceiling gaps share a turn or overlap. -/
theorem HasSecondCeilingWithRisingPorts.decomposition
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q : Gap w}
    (shape : HasSecondCeilingWithRisingPorts order injective g q)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (all : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q)) :
    CeilingDecomposition order injective g g := by
  classical
  let seg := gapSegment order injective
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := injective) (seg p)
  obtain ⟨paths, b, a, below, atQ, base, ports⟩ := shape
  change insert q (cols b) = cols q at atQ
  have gAbsent : g ∉ cols q := by
    intro mem
    have le := (mem_sublevelColumns.mp mem).height_le
    exact low.not_ge (by simpa only [seg, Segment.height, gapSegment_height] using le)
  have member {p : Gap w} : p ∈ cols q ↔ p ≠ g :=
    ⟨fun mem eq => gAbsent (eq ▸ mem), fun ne => mem_sublevelColumns.mpr (owns p ne)⟩
  have baseMember (p : Gap w) (neG : p ≠ g) (neQ : p ≠ q) : p ∈ cols b :=
    (Finset.mem_insert.mp (atQ.symm ▸ member.mpr neG)).resolve_left neQ
  have inheritPhase (nonadjacent : ¬ AdjacentHighestCeilings g q)
      {phase : Nat} (fromBase : ExteriorTurnsHavePhase order injective b phase) :
      ExteriorTurnsHavePhase order injective q (rightEndParity w q) := by
    obtain ⟨j, atTurn⟩ := exists_incident_cut_of_second_ceiling
      (fun eq => low.ne.symm (congrArg (h ∘ gapRun w) eq)) nonadjacent baseMember
    exact ExteriorTurnsHavePhase.of_single_base below atQ fromBase atTurn
  have prepared :
      (∀ {j p}, ¬ RetainedCut (cols b) j → GapIncident p j → (seg p).Within (seg b) →
        UsesPage (cols b) (j.val % 2) →
        (x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight) ∨ a = p) ∧
      ExteriorTurnsHavePhase order injective q (rightEndParity w q) := by
    rcases ports with ⟨basePorts, phase | ⟨nonadjacent, _, phase⟩⟩ | ⟨nonadjacent, left, right⟩
    · exact ⟨fun {_ _} => basePorts, phase⟩
    · exact ⟨fun {_ _} => basePorts, inheritPhase nonadjacent phase⟩
    · refine ⟨?_, inheritPhase nonadjacent (phase := rightEndParity w b) ?_⟩
      · intro j p leaves incident own _
        exact Or.inl (exterior_port_at_spanning_root (fun {_ _} => stations) checked left right leaves incident own)
      · exact ExteriorTurnsHavePhase.of_visible_phase (fun {_ _} => stations) checked
          (Segment.visibleGapsHaveSpanPhase_of_endpoint_span checked left right)
  have turns : EnclosingTurns (cols q) g w.get :=
    enclosing_turns_of_lower_gaps order gAbsent (fun {p} mem => by
      have le := (mem_sublevelColumns.mp mem).height_le
      exact (show h (gapRun w p) ≤ h (gapRun w q) by
        simpa only [seg, Segment.height, gapSegment_height] using le).trans_lt low)
  have inner : CeilingOverSingleBase order injective q b a := by
    apply CeilingOverSingleBase.of_rising_turns (fun {_ _} => stations) checked below atQ prepared.2
    intro k p leaves inc own
    have inBase : p ∈ cols b := mem_sublevelColumns.mpr own
    have inQ : p ∈ cols q := atQ ▸ Finset.mem_insert_of_mem inBase
    have pNeG := member.mp inQ
    have pNeQ : p ≠ q := by
      intro eq
      have less := own.height_le.trans_lt below
      exact (lt_irrefl _) (eq ▸ less)
    have atPort : IncidentCut (cols q) g k ∧ p = portColumn g k := by
      rcases inc with rfl | rfl
      · have roof : k.succ = g := Classical.byContradiction (fun ne => leaves ⟨inQ, member.mpr ne⟩)
        exact ⟨Or.inr ⟨roof, inQ⟩, by simp [portColumn, pNeG]⟩
      · have roof : k.castSucc = g := Classical.byContradiction (fun ne => leaves ⟨member.mpr ne, inQ⟩)
        exact ⟨Or.inl ⟨roof, inQ⟩, by simp [portColumn, roof]⟩
    have kind := turns k atPort.1
    have turn : (w.get k).switchWalls = false := by split at kind <;> rw [kind] <;> rfl
    have different : portColumn g k ≠ q := fun eq => pNeQ (atPort.2.trans eq)
    exact ⟨turn, atPort.2.symm ▸ paths k atPort.1 different⟩
  exact assemble_second_ceiling_from_base all low owns inner base (fun {_ _} => prepared.1)

-- Keep the base geometry shared by the two criteria on its ports.
private def HasSecondCeilingBase {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (q : Gap w)
    (ports : Gap w → Gap w → Prop) : Prop :=
  let seg := gapSegment order injective
  let cols := fun p => sublevelColumns (order := order) (injective := injective) (seg p)
  ∃ b a : Gap w, (seg b).height < (seg q).height ∧ insert q (cols b) = cols q ∧
    CeilingDecomposition order injective b a ∧
    (∀ {j p}, ¬ RetainedCut (cols b) j → GapIncident p j → (seg p).Within (seg b) →
      UsesPage (cols b) (j.val % 2) →
      (x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight) ∨ a = p) ∧ ports b a

/-- The second ceiling has a common base whose exterior ports can be
exposed at a span endpoint or through the base's enclosing tunnel. -/
def HasSecondCeilingWithExposedBase {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (q : Gap w) : Prop :=
  HasSecondCeilingBase order injective q fun _ _ => True

/-- At each pair of turns on the same page, the port at the highest ceiling
is already inside the second ceiling's attaching tunnel in the base order. -/
def HasSecondCeilingWithFittingPorts {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (g q : Gap w) : Prop :=
  let seg := gapSegment order injective
  let cols := fun p => sublevelColumns (order := order) (injective := injective) (seg p)
  HasSecondCeilingBase order injective q fun b a =>
    ∀ j k, IncidentCut (cols b) q j → IncidentCut (cols q) g k →
      portColumn g k ≠ q → j.val % 2 = k.val % 2 →
      portColumn g k = portColumn q j ∨
        Rising x h (portColumn g k) (portColumn q j) ∨ a = portColumn q j

theorem HasSecondCeilingWithFittingPorts.decomposition
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q : Gap w}
    (shape : HasSecondCeilingWithFittingPorts order injective g q)
    (all : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q)) :
    CeilingDecomposition order injective g g := by
  classical
  let seg := gapSegment order injective
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := injective) (seg p)
  obtain ⟨b, a, below, atQ, base, basePorts, fits⟩ := shape
  change insert q (cols b) = cols q at atQ
  apply assemble_second_ceiling_from_base all low owns _ base (fun {_ _} => basePorts)
  refine ⟨below, atQ, ?_⟩
  intro j k p cut leaves inc present page
  have inQ : p ∈ cols q := atQ ▸ Finset.mem_insert_of_mem present
  have outside : ¬ RetainedCut (cols q) k := atQ ▸ leaves
  have inside := mem_sublevelColumns.mp present
  have different : p ≠ q := fun eq => (lt_irrefl _) (eq ▸ inside.height_le.trans_lt below)
  have incident : IncidentCut (cols q) g k ∧ p = portColumn g k := by
    rcases inc with rfl | rfl
    · have other : k.succ = g := by
        by_contra different
        exact outside ⟨inQ, mem_sublevelColumns.mpr (owns _ different)⟩
      have ne : k.castSucc ≠ g := other ▸ Fin.castSucc_lt_succ.ne
      exact ⟨Or.inr ⟨other, inQ⟩, by simp [portColumn, ne]⟩
    · have other : k.castSucc = g := by
        by_contra different
        exact outside ⟨mem_sublevelColumns.mpr (owns _ different), inQ⟩
      exact ⟨Or.inl ⟨other, inQ⟩, by simp [portColumn, other]⟩
  rcases fits j k cut incident.1 (fun eq => different (incident.2.trans eq)) page with eq | nested
  · exact Or.inl (incident.2.trans eq)
  · exact Or.inr ⟨inside, incident.2.symm ▸ nested⟩

/-- Removing two gaps can delete at most two cuts on either page. -/
private theorem usesPage_of_two_omitted_gaps {w : List Junction} {cols : Finset (Gap w)}
    {g q : Gap w} (long : 6 ≤ w.length)
    (keeps : ∀ p : Gap w, p ≠ g → p ≠ q → p ∈ cols)
    {page : Nat} (side : page < 2) : UsesPage cols page := by
  by_contra unused
  have omitted (j : Fin w.length) (parity : j.val % 2 = page) :
      g.val = j.val ∨ g.val = j.val + 1 ∨ q.val = j.val ∨ q.val = j.val + 1 := by
    by_contra! notOmitted
    obtain ⟨ga, gb, qa, qb⟩ := notOmitted
    exact unused ⟨j, ⟨keeps _ (fun eq => ga (congrArg Fin.val eq).symm)
        (fun eq => qa (congrArg Fin.val eq).symm),
      keeps _ (fun eq => gb (congrArg Fin.val eq).symm)
        (fun eq => qb (congrArg Fin.val eq).symm)⟩, parity⟩
  have first := omitted ⟨page, by omega⟩ (by change page % 2 = page; omega)
  have second := omitted ⟨page + 2, by omega⟩ (by change (page + 2) % 2 = page; omega)
  have third := omitted ⟨page + 4, by omega⟩ (by change (page + 4) % 2 = page; omega)
  change g.val = page ∨ g.val = page + 1 ∨ q.val = page ∨ q.val = page + 1 at first
  change g.val = page + 2 ∨ g.val = page + 3 ∨ q.val = page + 2 ∨ q.val = page + 3 at second
  change g.val = page + 4 ∨ g.val = page + 5 ∨ q.val = page + 4 ∨ q.val = page + 5 at third
  omega

/-- Disjoint ceilings over an exposed base with both pages in use can
be nested in one of the two orders. -/
theorem disjoint_ceilings_decompose_over_exposed_base
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {g q b a : Gap w}
    (checked : check (drawWord x h) = true)
    (long : 6 ≤ w.length)
    (apart : ¬ GapOverlap x g q)
    (all : ∀ p : Gap w, (gapSegment order inj p).Within (gapSegment order inj g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order inj p).Within (gapSegment order inj q))
    (below : (gapSegment order inj b).height < (gapSegment order inj q).height)
    (atQ : insert q (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) =
      sublevelColumns (order := order) (injective := inj) (gapSegment order inj q))
    (base : CeilingDecomposition order inj b a)
    (basePorts : ∀ {j p}, ¬ RetainedCut
      (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j →
      GapIncident p j → (gapSegment order inj p).Within (gapSegment order inj b) →
      UsesPage (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) (j.val % 2) →
      (x (markerPoint j) = (gapSegment order inj b).spanLeft ∨
        x (markerPoint j) = (gapSegment order inj b).spanRight) ∨ a = p) :
    ∃ enclosing, CeilingDecomposition order inj g enclosing := by
  classical
  let seg := gapSegment order inj
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
  change insert q (cols b) = cols q at atQ
  have kept (p : Gap w) (oldG : p ≠ g) (oldQ : p ≠ q) : p ∈ cols b :=
    (Finset.mem_insert.mp (atQ.symm ▸ mem_sublevelColumns.mpr (owns p oldG))).resolve_left oldQ
  rcases disjoint_ceilings_choose_enclosing_port checked apart low below
      (fun _ side => usesPage_of_two_omitted_gaps long kept side) (fun {_ _} => basePorts) with forward | reverse
  · refine ⟨g, HasSecondCeilingWithFittingPorts.decomposition
      ⟨b, a, below, atQ, base, (fun {_ _} => basePorts), ?_⟩ all low owns⟩
    intro j k cut exterior oldQ page
    change IncidentCut (cols q) g k at exterior
    have old : IncidentCut (cols b) g k := by
      rcases exterior with ⟨before, present⟩ | ⟨after, present⟩
      · refine Or.inl ⟨before, (Finset.mem_insert.mp (atQ.symm ▸ present)).resolve_left ?_⟩
        simpa [portColumn, before] using oldQ
      · have ne : k.castSucc ≠ g := after ▸ Fin.castSucc_lt_succ.ne
        refine Or.inr ⟨after, (Finset.mem_insert.mp (atQ.symm ▸ present)).resolve_left ?_⟩
        simpa [portColumn, ne] using oldQ
    exact Or.inr (Or.inr (forward j k cut old page))
  · have columns : insert q (insert g (cols b)) = cols g := by
      rw [Finset.insert_comm, atQ]
      ext p
      constructor
      · intro _
        exact mem_sublevelColumns.mpr (all p)
      · intro _
        by_cases eq : p = g
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (mem_sublevelColumns.mpr (owns p eq))
    refine ⟨q, .pair ⟨low, fun ov => apart ov.symm, ?_, columns, (fun {_ _} => basePorts), ?_, ?_⟩ base⟩
    · intro p own
      simpa only [Segment.height, gapSegment_height] using own.height_le.trans_lt below
    · intro k j p exterior leaves inc present page
      have retains {r : Gap w} (ne : r ≠ q) : r ∈ insert g (cols b) := by
        by_cases eq : r = g
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (kept r eq ne)
      have cut : IncidentCut (cols b) q j := by
        rcases inc with rfl | rfl
        · exact Or.inr ⟨Classical.byContradiction (fun ne =>
            leaves ⟨Finset.mem_insert_of_mem present, retains ne⟩), present⟩
        · exact Or.inl ⟨Classical.byContradiction (fun ne =>
            leaves ⟨retains ne, Finset.mem_insert_of_mem present⟩), present⟩
      exact Or.inr ⟨mem_sublevelColumns.mp present, Or.inr (reverse j k cut exterior page.symm)⟩
    · intro _ j _ _ leaves _ _ _
      exact (leaves (columns.symm ▸
        ⟨mem_sublevelColumns.mpr (all j.castSucc), mem_sublevelColumns.mpr (all j.succ)⟩)).elim


/-- The second ceiling attaches to a common base on different folded pages
from the exterior turns into the highest ceiling. -/
def HasSecondCeilingWithSeparatePages {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (g q : Gap w) : Prop :=
  let seg := gapSegment order injective
  let cols := fun p => sublevelColumns (order := order) (injective := injective) (seg p)
  HasSecondCeilingBase order injective q fun b _ =>
    ∀ j k, IncidentCut (cols b) q j → IncidentCut (cols q) g k → j.val % 2 ≠ k.val % 2

theorem HasSecondCeilingWithSeparatePages.decomposition
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q : Gap w}
    (shape : HasSecondCeilingWithSeparatePages order injective g q)
    (all : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q)) :
    CeilingDecomposition order injective g g := by
  obtain ⟨b, a, below, atQ, base, basePorts, separate⟩ := shape
  exact HasSecondCeilingWithFittingPorts.decomposition
    ⟨b, a, below, atQ, base, (fun {_ _} => basePorts),
      fun j k cut exterior _ page => (separate j k cut exterior page).elim⟩ all low owns

/-- A spanning base exposes its boundary ports at opposite ends.
The two ceiling insertions therefore need no same-page containment. -/
theorem HasSecondCeilingWithFittingPorts.of_spanning_base
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q b a : Gap w}
    (checked : check (drawWord x h) = true)
    (below : (gapSegment order injective b).height < (gapSegment order injective q).height)
    (low : h (gapRun w q) < h (gapRun w g))
    (atQ : insert q (sublevelColumns (order := order) (injective := injective) (gapSegment order injective b)) =
      sublevelColumns (order := order) (injective := injective) (gapSegment order injective q))
    (base : CeilingDecomposition order injective b a)
    (left : (gapSegment order injective b).spanLeft = x (gapLeft w b))
    (right : (gapSegment order injective b).spanRight = x (gapRight w b)) :
    HasSecondCeilingWithFittingPorts order injective g q := by
  let seg := gapSegment order injective
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := injective) (seg p)
  change insert q (cols b) = cols q at atQ
  have stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have atEdge {j : Fin w.length} {p : Gap w} (outside : ¬ RetainedCut (cols b) j)
      (incident : GapIncident p j) (inside : (seg p).Within (seg b)) :
      x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight :=
    exterior_port_at_spanning_root (fun {_ _} => stations) checked left right outside incident inside
  refine ⟨b, a, below, atQ, base, fun {_ _} leaves inc own _ => Or.inl (atEdge leaves inc own), ?_⟩
  intro j k cut exterior ne page
  have smaller {p : Gap w} (mem : p ∈ cols b) : h (gapRun w p) < h (gapRun w q) := by
    simpa only [seg, Segment.height, gapSegment_height] using
      (mem_sublevelColumns.mp mem).height_le.trans_lt below
  have qAbsent : q ∉ cols b := fun mem => (lt_irrefl _) (smaller mem)
  have gAbsent : g ∉ cols q := fun mem => low.not_ge
    (by simpa only [seg, Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le)
  have atPort (s : Gap w) (i : Fin w.length) : GapIncident (portColumn s i) i := by
    unfold portColumn
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have jLeaves : ¬ RetainedCut (cols b) j := fun kept =>
    qAbsent (cut.elim (fun edge => edge.1 ▸ kept.1) (fun edge => edge.1 ▸ kept.2))
  have jRetained : RetainedCut (cols q) j := by
    rw [← atQ]
    rcases cut with ⟨eq, mem⟩ | ⟨eq, mem⟩
    · exact ⟨eq.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem⟩
    · exact ⟨Finset.mem_insert_of_mem mem, eq.symm ▸ Finset.mem_insert_self _ _⟩
  have kLeaves : ¬ RetainedCut (cols q) k := fun kept =>
    gAbsent (exterior.elim (fun edge => edge.1 ▸ kept.1) (fun edge => edge.1 ▸ kept.2))
  have kLeavesBase : ¬ RetainedCut (cols b) k := fun kept =>
    kLeaves (atQ ▸ ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩)
  have kBase : portColumn g k ∈ cols b :=
    (Finset.mem_insert.mp (atQ.symm ▸ port_mem exterior)).resolve_left ne
  have kind := enclosing_turns_of_lower_gaps order qAbsent (fun {_} => smaller) j cut
  have turn : (w.get j).switchWalls = false := by split at kind <;> rw [kind] <;> rfl
  have different : j ≠ k := fun eq => kLeaves (eq ▸ jRetained)
  exact (span_end_ports_use_opposite_pages checked different turn
    (atEdge jLeaves (atPort q j) (mem_sublevelColumns.mp (port_mem cut)))
    (atEdge kLeavesBase (atPort g k) (mem_sublevelColumns.mp kBase)) page).elim

/-- The second ceiling has a common lower base and a phase for its
visible gaps. Every locally highest gap of the base overlaps the
second ceiling, so every exterior port of the base can rise to it. -/
def HasRisingSecondCeilingAssembly {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h) (g q : Gap w) : Prop :=
  let seg := gapSegment order injective
  let cols := fun p => sublevelColumns (order := order) (injective := injective) (seg p)
  (seg q).VisibleGapsHaveSpanPhase order injective ∧
    (∀ r, RetainedGapLocalMaximum x h g q r → GapOverlap x r q) ∧
    ∃ b a : Gap w, (seg b).height < (seg q).height ∧ insert q (cols b) = cols q ∧
      CeilingDecomposition order injective b a ∧
      ∀ {j p}, ¬ RetainedCut (cols b) j → GapIncident p j → (seg p).Within (seg b) →
        UsesPage (cols b) (j.val % 2) →
        (x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight) ∨ a = p

/-- The rising paths suffice for insertion under the highest ceiling,
regardless of whether the two ceiling gaps share a turn or overlap. -/
theorem HasRisingSecondCeilingAssembly.decomposition
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {injective : Function.Injective h} {g q : Gap w}
    (shape : HasRisingSecondCeilingAssembly order injective g q)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (all : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g))
    (low : h (gapRun w q) < h (gapRun w g))
    (owns : ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q))
    (lower : ∀ p : Gap w, p ≠ g → p ≠ q → h (gapRun w p) < h (gapRun w q)) :
    CeilingDecomposition order injective g g := by
  obtain ⟨phase, maxima, b, a, below, atQ, base, basePorts⟩ := shape
  apply HasSecondCeilingWithRisingPorts.decomposition ?_ (fun {_ _} => stations) checked all low owns
  refine ⟨?_, b, a, below, atQ, base, Or.inl ⟨fun {_ _} => basePorts, Or.inl ?_⟩⟩
  · intro j cut ne
    have bound := (mem_sublevelColumns.mp (port_mem cut)).height_le
    have le : h (gapRun w (portColumn g j)) ≤ h (gapRun w q) := by
      simpa only [Segment.height, gapSegment_height] using bound
    exact rising_to_second_ceiling_of_local_maxima maxima lower (fun eq => low.not_ge (eq ▸ le)) ne
  · exact ExteriorTurnsHavePhase.of_visible_phase (fun {_ _} => stations) checked phase

/-- Both ceilings lie within the horizontal interval of the common base's root gap. -/
def CeilingsWithinBaseExtent {w : List Junction} (x : WordPoint w → Nat) (g q b : Gap w) : Prop :=
  ∀ r : Gap w, r = g ∨ r = q →
    x (gapLeft w b) ≤ x (gapLeft w r) ∧ x (gapRight w r) ≤ x (gapRight w b)

private theorem top_gaps_around_common_root
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {g q b : Gap w}
    (checked : check (drawWord x h) = true)
    (below : (gapSegment order inj b).height < (gapSegment order inj q).height)
    (low : h (gapRun w q) < h (gapRun w g))
    (base : ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order inj p).Within (gapSegment order inj b))
    (spanOrRoofs : ((gapSegment order inj b).spanLeft = x (gapLeft w b) ∧
        (gapSegment order inj b).spanRight = x (gapRight w b)) ∨ CeilingsWithinBaseExtent x g q b) :
    w.length ≤ 2 ∨ AdjacentHighestCeilings g q ∨
      (g = 0 ∧ q.val = 1 ∧ b.val = 2) ∨
      (g = Fin.last w.length ∧ q.val + 1 = w.length ∧ b.val + 2 = w.length) := by
  let seg := gapSegment order inj
  let cols := sublevelColumns (order := order) (injective := inj) (seg b)
  have lower {p : Gap w} (pm : p ∈ cols) : h (gapRun w p) < h (gapRun w q) := by
    simpa only [seg, Segment.height, gapSegment_height] using
      (mem_sublevelColumns.mp pm).height_le.trans_lt below
  have rootPort {r : Gap w} {j : Fin w.length} (roof : r = g ∨ r = q) (cut : IncidentCut cols r j) :
      portColumn r j = b := by
    have belowR {p : Gap w} (pm : p ∈ cols) : h (gapRun w p) < h (gapRun w r) := by
      rcases roof with rfl | rfl
      · exact (lower pm).trans low
      · exact lower pm
    have absent : r ∉ cols := fun mem => (lt_irrefl _) (belowR mem)
    have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => belowR) j cut
    have turn : (w.get j).switchWalls = false := by split at kind <;> rw [kind] <;> rfl
    have leaves : ¬ RetainedCut cols j := fun kept =>
      absent (cut.elim (fun edge => edge.1 ▸ kept.1) (fun edge => edge.1 ▸ kept.2))
    have inc : GapIncident (portColumn r j) j := by unfold portColumn; split <;> simp [GapIncident]
    rcases spanOrRoofs with ⟨left, right⟩ | contained
    · exact exterior_turn_port_eq_spanning_root checked left right turn leaves inc
        (mem_sublevelColumns.mp (port_mem cut))
    · obtain ⟨lo, hi⟩ := contained r roof
      have atR : GapIncident r j := cut.imp (fun edge => edge.1.symm) (fun edge => edge.1.symm)
      apply exterior_turn_at_root_extent checked turn leaves inc (mem_sublevelColumns.mp (port_mem cut))
      rcases marker_at_end_of_incident_gap (x := x) atR with atLeft | atRight
      · rw [atLeft]
        exact ⟨lo, (order.gaps r).le.trans hi⟩
      · rw [atRight]
        exact ⟨lo.trans (order.gaps r).le, hi⟩
  have neighbors {r : Gap w} (roof : r = g ∨ r = q) :
      (r.val = 0 ∨ r.val = g.val + 1 ∨ r.val = q.val + 1 ∨ r.val = b.val + 1) ∧
      (r.val = w.length ∨ r.val + 1 = g.val ∨ r.val + 1 = q.val ∨ r.val + 1 = b.val) := by
    constructor
    · by_cases zero : r.val = 0
      · exact Or.inl zero
      let j : Fin w.length := ⟨r.val - 1, by have := r.isLt; omega⟩
      have atR : j.succ = r := Fin.ext (by change r.val - 1 + 1 = r.val; omega)
      by_cases atG : j.castSucc = g
      · right; left
        rw [← atR, ← atG]
        rfl
      by_cases atQ : j.castSucc = q
      · right; right; left
        rw [← atR, ← atQ]
        rfl
      have ne : j.castSucc ≠ r := atR ▸ Fin.castSucc_lt_succ.ne
      have cut : IncidentCut cols r j := Or.inr ⟨atR, mem_sublevelColumns.mpr (base _ atG atQ)⟩
      have atB : j.castSucc = b := by simpa [portColumn, ne] using rootPort roof cut
      right; right; right
      rw [← atR, ← atB]
      rfl
    · by_cases last : r.val = w.length
      · exact Or.inl last
      let j : Fin w.length := ⟨r.val, by have := r.isLt; omega⟩
      have atR : j.castSucc = r := Fin.ext rfl
      by_cases atG : j.succ = g
      · right; left
        rw [← atR, ← atG]
        rfl
      by_cases atQ : j.succ = q
      · right; right; left
        rw [← atR, ← atQ]
        rfl
      have cut : IncidentCut cols r j := Or.inl ⟨atR, mem_sublevelColumns.mpr (base _ atG atQ)⟩
      have atB : j.succ = b := by simpa [portColumn, atR] using rootPort roof cut
      right; right; right
      rw [← atR, ← atB]
      rfl
  have bBelow : h (gapRun w b) < h (gapRun w q) := by
    simpa only [Segment.height, gapSegment_height] using below
  have neqGQ : g.val ≠ q.val := fun eq => (lt_irrefl _) ((Fin.ext eq : g = q) ▸ low)
  have neqBQ : b.val ≠ q.val := fun eq => (lt_irrefl _) ((Fin.ext eq : b = q) ▸ bBelow)
  have neqBG : b.val ≠ g.val := fun eq => (lt_irrefl _) ((Fin.ext eq : b = g) ▸ bBelow.trans low)
  obtain ⟨gLeft, gRight⟩ := neighbors (Or.inl rfl : g = g ∨ g = q)
  obtain ⟨qLeft, qRight⟩ := neighbors (Or.inr rfl : q = g ∨ q = q)
  unfold AdjacentHighestCeilings
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have gb := g.isLt
  have qb := q.isLt
  have bb := b.isLt
  omega

private theorem common_root_raises_terminal_cap
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {g q b : Gap w}
    (checked : check (drawWord x h) = true)
    (below : (gapSegment order inj b).height < (gapSegment order inj q).height)
    (low : h (gapRun w q) < h (gapRun w g))
    (base : ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order inj p).Within (gapSegment order inj b))
    (spanOrRoofs : ((gapSegment order inj b).spanLeft = x (gapLeft w b) ∧
        (gapSegment order inj b).spanRight = x (gapRight w b)) ∨ CeilingsWithinBaseExtent x g q b) :
    w.length ≤ 2 ∨ AdjacentHighestCeilings g q ∨ RaisableTerminalCap x h g q := by
  rcases top_gaps_around_common_root checked below low base spanOrRoofs with small | adjacent | initial | final
  · exact Or.inl small
  · exact Or.inr (Or.inl adjacent)
  all_goals
    apply Or.inr ∘ Or.inr
    have bBelow : h (gapRun w b) < h (gapRun w q) := by
      simpa only [Segment.height, gapSegment_height] using below
    have lower {i : Gap w} (ig : i ≠ g) (iq : i ≠ q) : h (gapRun w i) ≤ h (gapRun w b) := by
      simpa only [Segment.height, gapSegment_height] using (base i ig iq).height_le
    have separate (i : Gap w) (ne : i ≠ b) : gapRun w i ≠ gapRun w b := by
      intro eq
      have level := congrArg h eq
      have ig : i ≠ g := fun eq => (bBelow.trans low).ne (eq ▸ level.symm)
      have iq : i ≠ q := fun eq => bBelow.ne (eq ▸ level.symm)
      have inside := base i ig iq
      have equal : (gapSegment order inj i).height = (gapSegment order inj b).height := by
        simpa only [Segment.height, gapSegment_height] using level
      exact ne (gapSegment_injective order inj (inside.eq_of_height_eq checked equal))
    have maximal (i : Gap w) (lo : h (gapRun w i) < h (gapRun w q)) : h (gapRun w i) ≤ h (gapRun w b) :=
      lower (fun eq => low.not_gt (eq ▸ lo)) (fun eq => (lt_irrefl _) (eq ▸ lo))
    have reaches {i r : Gap w} (ig : i ≠ g) (iq : i ≠ q) (roof : r = b ∨ r = g ∨ r = q)
        (overlap : GapOverlap x i r) : GapOverlap x i b := by
      rcases spanOrRoofs with ⟨left, right⟩ | contained
      · have bounds := span_bounds (base i ig iq)
        exact ⟨(order.gaps i).trans_le (bounds.2.trans_eq right),
          (left.symm.trans_le bounds.1).trans_lt (order.gaps i)⟩
      · rcases roof with rfl | roof
        · exact overlap
        · obtain ⟨lo, hi⟩ := contained r roof
          exact ⟨overlap.1.trans_le hi, lo.trans_lt overlap.2⟩
    refine ⟨b, bBelow, separate, fun i _ _ _ lo => maximal i lo, ?_⟩
  · obtain ⟨rfl, qAt, bAt⟩ := initial
    refine Or.inr ⟨rfl, qAt, bAt, ?_⟩
    intro i r early atR overlap
    have roof : r = b ∨ r = 0 ∨ r = q := by
      simp only [Fin.ext_iff, Fin.val_zero]
      omega
    have ig : i ≠ 0 := fun eq => by rw [eq, Fin.val_zero, bAt] at early; omega
    have iq : i ≠ q := fun eq => by rw [eq, qAt, bAt] at early; omega
    obtain ⟨rightReach, leftReach⟩ := reaches ig iq roof overlap
    cases dir : goingRight w b.val
    · have width := order.gaps b
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width leftReach
      simp only [width, ↓reduceIte]
      exact leftReach
    · have width := order.gaps b
      simp only [gapLeft, gapRight, dir, ↓reduceIte] at width rightReach
      simp only [width.not_gt, ↓reduceIte]
      exact rightReach
  · obtain ⟨rfl, qAt, bAt⟩ := final
    refine Or.inl ⟨rfl, qAt, bAt, ?_⟩
    intro i r early atR overlap
    have roof : r = b ∨ r = Fin.last w.length ∨ r = q := by
      simp only [Fin.ext_iff, Fin.val_last]
      have := r.isLt
      omega
    have ig : i ≠ Fin.last w.length := fun eq => by rw [eq, Fin.val_last] at early; omega
    have iq : i ≠ q := fun eq => by rw [eq] at early; omega
    obtain ⟨rightReach, leftReach⟩ := reaches ig iq roof overlap
    cases dir : goingRight w b.val
    · have width := order.gaps b
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width rightReach
      simp only [width.not_gt, ↓reduceIte]
      exact rightReach
    · have width := order.gaps b
      simp only [gapLeft, gapRight, dir, ↓reduceIte] at width leftReach
      simp only [width, ↓reduceIte]
      exact leftReach

/-- The highest gap has a single lower component. No locally highest
run has an applicable endpoint attachment or a visible ray, and
neither traversal direction supplies a two-ceiling anchor repair.
A second ceiling over a common base still lacks the assembly from
its exterior phase and rising ports to the highest ceiling, or direct
containment at their same-page ports. The terminal-cap assembly applies
when the base root spans the component or contains both ceilings'
horizontal intervals. Disjoint
ceilings have one common base. Overlapping terminal
ceilings also have a common base, or a ray visible to the lower
ceiling lies on a separator of the retained gaps. An overlapping
interior second ceiling has a visible ray, a cut crossed only by
the two ceilings, or a common base with the highest gap.
When either of the nonadjacent ceilings is terminal, pruning supplies
the lower wall order by induction. A terminal port that reaches the roof
has a contact climbing to another retained local maximum. The same
condition holds for a retained anchor that meets the roof and link tests.
With room for two interior caps, the retained peak blocking a
two-ceiling cut must belong to the exterior. At least one exterior
junction is a ray. A single ray that separates two exterior turn
orders is also handled.
Every locally highest run still has a lowest sublevel with incompatible
forced enclosures after raising it. -/
def RemainingHighestGapOrdersAfterPairedCaps : Prop :=
    ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (_checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → raysAt x line = ∅) →
      ∀ g : Gap w,
      (∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) →
      (∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
      (gapSegment order injective g).run.marks = [] →
      (∀ a, ¬ CeilingDecomposition order injective g a) →
      ¬ HasAttachableLocalMaximum x h →
      (∀ q, (∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q)) →
        RaisedCeilingObstruction x h q) →
      ¬ HasDisjointTopCeilingAnchors first x h g →
      ¬ ReversedDisjointTopCeilingAnchors x h g →
      ¬ RaisableCeilingAnchors x h →
      ¬ ReversedRaisableCeilingAnchors x h →
      ¬ MixedFinalRuns x h →
      ¬ MixedInitialRuns x h →
      ¬ RaisableMixedTerminalRuns x h →
      (GapCovered x h g ∨ g = 0 ∨ g = Fin.last w.length) →
      (∃ q : Gap w, h (gapRun w q) < h (gapRun w g) ∧
        (∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q)) ∧
        ¬ HasSecondCeilingWithRisingPorts order injective g q ∧
        ¬ HasSecondCeilingWithFittingPorts order injective g q ∧
        (¬ GapOverlap x g q → 6 ≤ w.length → ¬ HasSecondCeilingWithExposedBase order injective q) ∧
        (1 < w.length → ¬ AdjacentHighestCeilings g q) ∧
        (2 < w.length → ¬ TerminalTripleCeiling h g q) ∧
        (2 < w.length → ¬ DescendingInitialCeilings x h g q) ∧
        (2 < w.length → ¬ RaisableTerminalCap x h g q) ∧
        ¬ TerminalBeneathCeiling x h g q ∧ ¬ ReversedTerminalBeneathCeiling x h g q ∧
        TerminalPortObstruction x h g q ∧ TerminalAnchorObstruction x h g q ∧
        (SeparatedTerminalCeilings g q →
          ¬ NestedTerminalCeilingAnchorsWithClearPorts x h g q) ∧
        (SeparatedTerminalCeilings g q →
          ¬ NestedCeilingsWithExposedOuterPorts x h g q) ∧
        (SeparatedTerminalCeilings g q → HasLowerOrderBelowCeilings first x h g q) ∧
        ((GapOverlap x g q ∧
          (1 < w.length → ((g = 0 ∧ q = Fin.last w.length) ∨ (q = 0 ∧ g = Fin.last w.length)) →
            ∃ j : Fin w.length, VisibleToGap x h j q ∧
              ∀ p : Gap w, p ≠ g → p ≠ q → ¬ InGap x (markerPoint j) p) ∧
          (0 < q.val → q.val < w.length →
            (GapCovered x h q ∧ ∃ j : Fin w.length, VisibleToGap x h j q) ∨
              ∃ cut : TwoCeilingCut x g q, cut.HasClippedOrders h ∧
                ¬ (cut.HasRisingCoveringShortcut h ∨ cut.HasFallingCoveringExcursion h) ∧
                ¬ cut.HasMarkedSingleRunExteriors h ∧
                ¬ cut.HasAscendingExteriorPair h ∧
                ¬ (TwoCeilingCut.HasRootedExteriorBeforeCeilings x h g q ∨
                  TwoCeilingCut.HasRootedExteriorAfterCeilings x h g q) ∧
                ¬ (TwoCeilingCut.HasSeparatedTurnExteriorBeforeCeilings x g q ∨
                  TwoCeilingCut.HasSeparatedTurnExteriorAfterCeilings x g q ∨
                  TwoCeilingCut.HasSeparatedTurnExteriorAfterUpperCeiling x g q ∨
                  TwoCeilingCut.HasSeparatedTurnExteriorBeforeUpperCeiling x g q) ∧
                (¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val) →
                  ¬ (min g.val q.val = 1 ∧ max g.val q.val + 1 = w.length) ∧
                  ¬ TwoCeilingCut.ExteriorTurnsOnly g q ∧
                  ((g.val = 0 ∨ g.val = w.length) →
                    max g.val q.val + 5 < w.length + min g.val q.val ∧
                      ¬ TwoCeilingCut.ExteriorSingleSeparatingRay x g q ∧
                      ¬ TwoCeilingCut.HasClippedExteriorPrefix x h g q ∧
                      ¬ TwoCeilingCut.HasSeparatingExteriorSuffix x h g q ∧
                      ¬ TwoCeilingCut.HasRootedExteriorPrefix x h g q ∧
                      ∃ p : Gap w, RetainedGapLocalMaximum x h g q p ∧
                        (p.val < min g.val q.val ∨ max g.val q.val < p.val) ∧ ¬ GapOverlap x p q) ∧
                  ∃ p : Gap w, RetainedGapLocalMaximum x h g q p ∧ ¬ GapOverlap x p g ∧ ¬ GapOverlap x p q ∧
                    (∀ j : Fin w.length, GapIncident p j → (w.get j).switchWalls = false) ∧
                    ¬ InsideSingleTurnExcursion x p ∧
                    (max g.val q.val + 3 ≤ w.length + min g.val q.val →
                      p.val < min g.val q.val ∨ max g.val q.val < p.val)))) ∨
          ∃ base : Gap w,
            (gapSegment order injective base).height < (gapSegment order injective q).height ∧
            (∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order injective p).Within (gapSegment order injective base)) ∧
            ¬ (((gapSegment order injective base).spanLeft = x (gapLeft w base) ∧
              (gapSegment order injective base).spanRight = x (gapRight w base)) ∨
              CeilingsWithinBaseExtent x g q base) ∧
            (¬ GapOverlap x g q → SeparatedTerminalCeilings g q →
              ¬ DisjointCeilingAnchorsInDrawing x h g q))) →
      (∀ m (chain : CoveredCeilingChain order injective g m), GapCovered x h g →
        ∃ t j, chain.Owns t j.castSucc ∧ chain.Owns t j.succ ∧ (w.get j).switchWalls = true ∧
          ¬ (t = 0 ∧ 0 < m ∧ x (gapLeft w g) ≤ (chain.component 0).val.val.spanLeft)) →
      ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h

/-- Raise a locally highest run that admits an endpoint attachment
or the visible-ray construction. -/
theorem compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps
    (remaining : RemainingHighestGapOrdersAfterPairedCaps) :
    ∀ w, CompatibleDrawingOrders w := by
  classical
  apply compatibleDrawingOrders_of_refined_remaining_highest_gaps_after_left_cap
  intro w prior first x h order injective stations checked noCut noRays g within highest marks covered
    noDecomposition noEndpoint noChildren
  have smaller (u : List Junction) (lt : drawingSize u < drawingSize w) :=
    prior u (drawingInductionSize_lt_of_drawingSize_lt lt)
  by_cases promote : HasAttachableLocalMaximum x h
  · exact exists_layout_of_attachable_local_maximum order injective (fun {_ _} => stations)
      checked noCut noRays promote smaller first
  by_cases anchored : HasDisjointTopCeilingAnchors first x h g
  · obtain ⟨c, apart, lower, below, anchors⟩ := anchored
    exact exists_layout_of_disjoint_ceiling_anchors order apart lower below anchors
  by_cases reversedAnchors : ReversedDisjointTopCeilingAnchors x h g
  · exact reversedAnchors.exists_layout first
  by_cases raisedPair : RaisableCeilingAnchors x h
  · exact raisedPair.exists_layout order injective (fun {_ _} => stations) checked smaller
  by_cases reversedPair : ReversedRaisableCeilingAnchors x h
  · exact reversedPair.exists_layout smaller first
  by_cases finalChain : MixedFinalRuns x h
  · exact finalChain.exists_layout (order := order) (inj := injective) checked smaller first
  by_cases initialChain : MixedInitialRuns x h
  · exact initialChain.exists_layout (order := order) (inj := injective) checked smaller first
  by_cases raiseChain : RaisableMixedTerminalRuns x h
  · exact raiseChain.exists_layout (order := order) (inj := injective) (fun {_ _} => stations) checked smaller first
  by_cases solved : ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h
  · exact solved
  have raised (q : Gap w)
      (maximal : ∀ p t, RunContains x q t → RunContains x p t → h (gapRun w p) ≤ h (gapRun w q)) :
      RaisedCeilingObstruction x h q :=
    (exists_layout_or_raised_ceiling_obstruction_of_local_maximum order injective
      (fun {_ _} => stations) checked noRays maximal smaller first).resolve_left solved
  have noVisible (j : Fin w.length) : ¬ VisibleToGap x h j g := by
    intro sees
    refine promote ⟨g, fun p _ _ _ => ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨j, sees⟩)))⟩
    by_cases eq : p = g
    · rw [eq]
    · exact (highest p eq).le
  have finish (relevant : GapCovered x h g ∨ g = 0 ∨ g = Fin.last w.length)
      (lower : ∃ q : Gap w, h (gapRun w q) < h (gapRun w g) ∧
        ∀ p : Gap w, p ≠ g → (gapSegment order injective p).Within (gapSegment order injective q)) :
      ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
    obtain ⟨q, low, owns⟩ := lower
    have belowQ (p : Gap w) (oldG : p ≠ g) (oldQ : p ≠ q) : h (gapRun w p) < h (gapRun w q) := by
      have belongs := owns p oldG
      have lower := lt_of_le_of_ne belongs.height_le
        (fun level => oldQ (gapSegment_injective order injective (belongs.eq_of_height_eq checked level)))
      simpa only [Segment.height, gapSegment_height] using lower
    have noRisingAssembly : ¬ HasSecondCeilingWithRisingPorts order injective g q :=
      fun shape => noDecomposition g (shape.decomposition (fun {_ _} => stations) checked within low owns)
    have noFittingPorts : ¬ HasSecondCeilingWithFittingPorts order injective g q :=
      fun shape => noDecomposition g (shape.decomposition within low owns)
    have noExposedBase (apart : ¬ GapOverlap x g q) (long : 6 ≤ w.length) :
        ¬ HasSecondCeilingWithExposedBase order injective q := by
      rintro ⟨b, a, below, atQ, base, ports, _⟩
      obtain ⟨enclosing, assembly⟩ := disjoint_ceilings_decompose_over_exposed_base checked
        long apart within low owns below atQ base (fun {_ _} => ports)
      exact noDecomposition enclosing assembly
    by_cases adjacent : 1 < w.length ∧ AdjacentHighestCeilings g q
    · exact adjacent.2.exists_layout order injective checked adjacent.1 low belowQ smaller first
    by_cases raiseCap : 2 < w.length ∧ RaisableTerminalCap x h g q
    · exact raiseCap.2.exists_layout (order := order) (inj := injective) (fun {_ _} => stations)
        checked raiseCap.1 low belowQ smaller first
    have noBaseCap (b : Gap w)
        (below : (gapSegment order injective b).height < (gapSegment order injective q).height)
        (connected : ∀ p : Gap w, p ≠ g → p ≠ q → (gapSegment order injective p).Within
          (gapSegment order injective b)) :
        ¬ (((gapSegment order injective b).spanLeft = x (gapLeft w b) ∧
          (gapSegment order injective b).spanRight = x (gapRight w b)) ∨
          CeilingsWithinBaseExtent x g q b) := by
      intro extent
      by_cases long : 2 < w.length
      · rcases common_root_raises_terminal_cap checked below low connected extent with
          short | near | cap
        · omega
        · exact adjacent ⟨by omega, near⟩
        · exact raiseCap ⟨long, cap⟩
      have bBelow : h (gapRun w b) < h (gapRun w q) := by
        simpa only [Segment.height, gapSegment_height] using below
      have bg : b.val ≠ g.val := fun eq => (lt_irrefl _) ((Fin.ext eq : b = g) ▸ bBelow.trans low)
      have bq : b.val ≠ q.val := fun eq => (lt_irrefl _) ((Fin.ext eq : b = q) ▸ bBelow)
      have gq : g.val ≠ q.val := fun eq => (lt_irrefl _) ((Fin.ext eq : g = q) ▸ low)
      have unique {p : Gap w} (own : (gapSegment order injective p).Within (gapSegment order injective b)) :
          p = b := by
        have pBelow : h (gapRun w p) < h (gapRun w q) := by
          simpa only [Segment.height, gapSegment_height] using own.height_le.trans_lt below
        have pg : p.val ≠ g.val := fun eq => low.not_gt ((Fin.ext eq : p = g) ▸ pBelow)
        have pq : p.val ≠ q.val := fun eq => (lt_irrefl _) ((Fin.ext eq : p = q) ▸ pBelow)
        apply Fin.ext
        have := p.isLt
        have := b.isLt
        have := g.isLt
        have := q.isLt
        omega
      have base : CeilingDecomposition order injective b b := .cutFree fun {_} lo hi =>
        Fin.castSucc_lt_succ.ne ((unique lo).trans (unique hi).symm)
      have left : (gapSegment order injective b).spanLeft = x (gapLeft w b) := by
        obtain ⟨edge, own, atLeft⟩ := (gapSegment order injective b).spanLeft_attained
        obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
        obtain rfl := unique own
        exact atLeft.symm
      have right : (gapSegment order injective b).spanRight = x (gapRight w b) := by
        obtain ⟨edge, own, atRight⟩ := (gapSegment order injective b).spanRight_attained
        obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 edge
        obtain rfl := unique own
        exact atRight.symm
      let cols (p : Gap w) := sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective p)
      have atQ : insert q (cols b) = cols q := by
        ext p
        refine ⟨fun mem => ?_, fun mem => ?_⟩
        · rcases Finset.mem_insert.mp mem with rfl | inBase
          · exact mem_sublevelColumns.mpr (Within.refl _)
          · have lower : h (gapRun w p) < h (gapRun w q) := by
              simpa only [Segment.height, gapSegment_height] using
                (mem_sublevelColumns.mp inBase).height_le.trans_lt below
            exact mem_sublevelColumns.mpr (owns p (fun eq => low.not_gt (eq ▸ lower)))
        · by_cases eq : p = q
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · have pBelow : h (gapRun w p) ≤ h (gapRun w q) := by
              simpa only [Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le
            exact Finset.mem_insert_of_mem (mem_sublevelColumns.mpr
              (connected p (fun same => low.not_ge (same ▸ pBelow)) eq))
      exact noFittingPorts (.of_spanning_base checked below low atQ base left right)
    by_cases triple : 2 < w.length ∧ TerminalTripleCeiling h g q
    · exact triple.2.exists_layout order injective checked triple.1 low smaller first
    by_cases descending : 2 < w.length ∧ DescendingInitialCeilings x h g q
    · exact descending.2.exists_layout (order := order) (inj := injective) checked descending.1 low smaller first
    by_cases inner : TerminalBeneathCeiling x h g q
    · exact inner.exists_layout order injective checked low belowQ smaller first
    by_cases revInner : ReversedTerminalBeneathCeiling x h g q
    · exact revInner.exists_layout low belowQ smaller first
    rcases exists_layout_or_terminal_port_obstruction order injective checked low belowQ smaller first with
      layout | portObstruction
    · exact layout
    rcases exists_layout_or_terminal_anchor_obstruction order injective checked low belowQ smaller first with
      layout | anchorObstruction
    · exact layout
    by_cases nestedTerminals : SeparatedTerminalCeilings g q ∧
        NestedTerminalCeilingAnchorsWithClearPorts x h g q
    · exact nestedTerminals.2.exists_layout_of_terminal_ceiling order injective (fun {_ _} => stations)
        checked nestedTerminals.1 low belowQ smaller
    by_cases exposedTerminals : SeparatedTerminalCeilings g q ∧
        NestedCeilingsWithExposedOuterPorts x h g q
    · exact exposedTerminals.2.exists_layout_of_terminal_ceiling order injective (fun {_ _} => stations)
        checked exposedTerminals.1 low belowQ smaller
    have lowerOrder (ends : SeparatedTerminalCeilings g q) :=
      ends.exists_lower_order order injective checked low belowQ smaller first
    refine remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut noRays
      g within highest marks noDecomposition promote raised anchored reversedAnchors raisedPair reversedPair
      finalChain initialChain raiseChain relevant
      ⟨q, low, owns, noRisingAssembly, noFittingPorts, noExposedBase,
        fun long shape => adjacent ⟨long, shape⟩, fun long shape => triple ⟨long, shape⟩,
        fun long shape => descending ⟨long, shape⟩,
        fun long shape => raiseCap ⟨long, shape⟩, inner, revInner, portObstruction, anchorObstruction,
        fun ends shape => nestedTerminals ⟨ends, shape⟩,
        fun ends shape => exposedTerminals ⟨ends, shape⟩, lowerOrder, ?_⟩ noChildren
    by_cases overlap : GapOverlap x g q
    · by_cases interior : 0 < q.val ∧ q.val < w.length
      · have noTerminal :
            ¬ ((g = 0 ∧ q = Fin.last w.length) ∨ (q = 0 ∧ g = Fin.last w.length)) := by
          rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
          · exact (lt_irrefl _) interior.2
          · exact (lt_irrefl _) interior.1
        rcases covered_or_two_ceiling_cut order low belowQ (noCut q interior.1 interior.2) with cover | cut
        · by_cases seen : ∃ j : Fin w.length, VisibleToGap x h j q
          · exact Or.inl ⟨overlap, fun _ ends => (noTerminal ends).elim, fun _ _ => Or.inl ⟨cover, seen⟩⟩
          · obtain ⟨base, baseLow, lower⟩ :=
              lower_component_of_invisible_covered_gap order injective (fun {_ _} => stations)
                checked cover (fun j visible => seen ⟨j, visible⟩)
            have connected (p : Gap w) (pg : p ≠ g) (pq : p ≠ q) :
                (gapSegment order injective p).Within (gapSegment order injective base) :=
              lower p (by simpa only [Segment.height, gapSegment_height] using belowQ p pg pq) (owns p pg)
            exact Or.inr ⟨base, baseLow, connected, noBaseCap base baseLow connected,
              fun apart => (apart overlap).elim⟩
        · obtain ⟨cut⟩ := cut
          have clipped := cut.hasClippedOrders order injective checked low belowQ within owns noVisible prior
          have unjoined : ¬ (cut.HasRisingCoveringShortcut h ∨ cut.HasFallingCoveringExcursion h) :=
            fun fits => solved (fits.elim
              (fun rise => cut.exists_layout_of_rising_covering_shortcut order injective low belowQ rise first)
              (fun fall => cut.exists_layout_of_falling_covering_excursion order injective checked low
                belowQ noVisible prior fall first))
          have noMarkedSingleRun : ¬ cut.HasMarkedSingleRunExteriors h := fun shape =>
            solved (cut.exists_layout_of_marked_single_run_exteriors order injective checked low belowQ noVisible
              prior shape first)
          have noAscendingPair : ¬ cut.HasAscendingExteriorPair h := fun shape =>
            solved (cut.exists_layout_of_ascending_exterior_pair order injective checked low belowQ noVisible
              prior shape first)
          have noRootedExterior : ¬ (TwoCeilingCut.HasRootedExteriorBeforeCeilings x h g q ∨
              TwoCeilingCut.HasRootedExteriorAfterCeilings x h g q) := by
            rintro (rootedBefore | rootedAfter)
            · have space := rootedBefore.1
              have apart : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val) := by omega
              exact solved (cut.exists_layout_of_rooted_prefix_at_ceilings order injective low belowQ
                (clipped.exists_exterior apart) rootedBefore first)
            · exact solved (cut.exists_layout_of_rooted_suffix_at_ceilings order injective checked
                low belowQ noVisible prior rootedAfter first)
          have noSeparatedTurns : ¬ (TwoCeilingCut.HasSeparatedTurnExteriorBeforeCeilings x g q ∨
              TwoCeilingCut.HasSeparatedTurnExteriorAfterCeilings x g q ∨
              TwoCeilingCut.HasSeparatedTurnExteriorAfterUpperCeiling x g q ∨
              TwoCeilingCut.HasSeparatedTurnExteriorBeforeUpperCeiling x g q) := by
            rintro (pre | post | upperPost | upperPre)
            · have space := pre.1
              have apart : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val) := by omega
              exact solved (cut.exists_layout_of_separated_turn_prefix_at_ceilings order injective checked low belowQ
                (clipped.exists_exterior apart) pre first)
            · exact solved (cut.exists_layout_of_separated_turn_suffix_at_ceilings order injective checked
                low belowQ noVisible prior post first)
            · have space := upperPost.1
              have apart : ¬ (g.val + 1 = q.val ∨ q.val + 1 = g.val) := by omega
              exact solved (cut.exists_layout_of_separated_turn_suffix_after_upper_ceiling order injective checked
                low belowQ (clipped.exists_exterior apart) interior.1 upperPost first)
            · exact solved (cut.exists_layout_of_falling_cut_with_separated_turn_exterior order injective checked
                low belowQ noVisible prior (Or.inr ⟨interior.2, upperPre⟩) first)
          refine Or.inl ⟨overlap, fun _ ends => (noTerminal ends).elim, fun _ _ =>
            Or.inr ⟨cut, clipped, unjoined, noMarkedSingleRun, noAscendingPair,
              noRootedExterior, noSeparatedTurns, ?_⟩⟩
          intro separated
          have noEndPair : ¬ (min g.val q.val = 1 ∧ max g.val q.val + 1 = w.length) := by
            intro ends
            exact solved (cut.exists_layout_of_ceilings_with_exterior_room order injective checked low belowQ
              noVisible prior clipped (Or.inr interior) separated
              (cut.exterior_paths_of_one_turn_at_each_end order low belowQ ends) (Or.inl (Or.inr ends)) first)
          have excludesTerminalTurns (terminal : g.val = 0 ∨ g.val = w.length)
              (turns : TwoCeilingCut.ExteriorTurnsOnly g q) : False :=
            solved (cut.exists_layout_of_terminal_turn_exterior order injective checked low belowQ
              noVisible prior clipped interior separated terminal turns first)
          have noTurns : ¬ TwoCeilingCut.ExteriorTurnsOnly g q := by
            intro turns
            by_cases terminal : g.val = 0 ∨ g.val = w.length
            · exact excludesTerminalTurns terminal turns
            have topBound := g.isLt
            have enough : TwoCeilingCut.RoomForTwoInteriorCaps g q := by
              unfold TwoCeilingCut.RoomForTwoInteriorCaps
              rcases interior with ⟨positive, beforeLast⟩
              omega
            exact solved (cut.exists_layout_of_exterior_turns_with_two_caps order injective checked low belowQ
              noVisible prior clipped interior separated enough turns first)
          refine ⟨noEndPair, noTurns, ?_, ?_⟩
          · intro terminal
            have excludes (paths : ∀ p : Gap w, p.val < min g.val q.val ∨ max g.val q.val < p.val →
                Rising x h p q) : False :=
              solved (cut.exists_layout_of_terminal_enclosed_exterior order injective checked low belowQ
                noVisible prior clipped interior separated terminal paths first)
            have excludesRay (ray : TwoCeilingCut.ExteriorSingleSeparatingRay x g q) : False :=
              solved (cut.exists_layout_of_terminal_separating_ray_exterior order injective checked low belowQ
                noVisible prior clipped interior separated terminal ray first)
            have excludesClipped (shape : TwoCeilingCut.HasClippedExteriorPrefix x h g q) : False :=
              solved (cut.exists_layout_of_final_ceiling_with_clipped_exterior order injective checked low belowQ
                prior clipped separated shape first)
            have excludesSuffix (shape : TwoCeilingCut.HasSeparatingExteriorSuffix x h g q) : False :=
              solved (cut.exists_layout_of_initial_ceiling_with_separating_suffix_ray order injective checked
                low belowQ noVisible prior separated shape first)
            have excludesRooted (shape : TwoCeilingCut.HasRootedExteriorPrefix x h g q) : False :=
              solved (cut.exists_layout_of_final_ceiling_with_rooted_exterior order injective low belowQ
                clipped separated shape first)
            refine ⟨lt_of_not_ge ?_, excludesRay, excludesClipped, excludesSuffix, excludesRooted, ?_⟩
            · intro short
              by_cases oneCap : w.length + min g.val q.val ≤ max g.val q.val + 2
              · exact excludes (cut.exterior_paths_of_short_terminal_cut order belowQ terminal oneCap)
              have excludesPaths (paths : ∀ p : Gap w,
                  p.val < min g.val q.val ∨ max g.val q.val < p.val → Rising x h p g) : False :=
                solved (cut.exists_layout_of_ceilings_with_exterior_room order injective checked low belowQ
                  noVisible prior clipped (Or.inr interior) separated paths (Or.inl (Or.inl (by omega))) first)
              by_cases three : w.length + min g.val q.val = max g.val q.val + 3
              · exact excludesPaths (cut.exterior_paths_of_three_terminal_junctions order
                  (fun {_ _} => stations) low belowQ noCut terminal three)
              by_cases four : w.length + min g.val q.val = max g.val q.val + 4
              · exact excludesPaths (cut.exterior_paths_of_four_terminal_junctions order injective checked
                  (fun {_ _} => stations) low belowQ noCut terminal four)
              have five : w.length + min g.val q.val = max g.val q.val + 5 := by omega
              exact (cut.exterior_turns_or_paths_of_five_terminal_junctions order injective checked
                (fun {_ _} => stations) low belowQ noCut noRays terminal five).elim noTurns excludesPaths
            by_contra noPeak
            apply excludes
            intro p exterior
            have pg : p ≠ g := fun eq => (eq ▸ exterior).elim
              (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
            have pq : p ≠ q := fun eq => (eq ▸ exterior).elim
              (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
            obtain ⟨r, peak, reaches⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) pg pq
            have rBelow := belowQ r peak.1 peak.2.1
            have outside := reaches.elim (fun eq => eq ▸ exterior)
              (fun path => cut.exterior_of_rising_below order path exterior (rBelow.trans low) rBelow)
            have meets : GapOverlap x r q := by
              by_contra absent
              exact noPeak ⟨r, peak, outside, absent⟩
            have edge : Rising x h r q := .single ⟨meets, rBelow⟩
            exact reaches.elim (fun eq => eq.symm ▸ edge) (fun walk => walk.trans edge)
          by_contra absent
          let exterior (p : Gap w) := p.val < min g.val q.val ∨ max g.val q.val < p.val
          have paths (p : Gap w) (pg : p ≠ g) (pq : p ≠ q)
              (outside : max g.val q.val + 3 ≤ w.length + min g.val q.val → exterior p) : Rising x h p g := by
            obtain ⟨r, peak, reaches⟩ := exists_rising_to_retained_local_maximum (x := x) (h := h) pg pq
            have rise : Rising x h r g := by
              by_cases meetsRoof : GapOverlap x r g
              · exact Relation.TransGen.single ⟨meetsRoof, (belowQ r peak.1 peak.2.1).trans low⟩
              by_cases meetsCap : GapOverlap x r q
              · exact Relation.TransGen.tail (Relation.TransGen.single ⟨meetsCap, belowQ r peak.1 peak.2.1⟩)
                  ⟨overlap.symm, low⟩
              · refine (absent ⟨r, peak, meetsRoof, meetsCap,
                  fun _ incident => peak.incident_turn_of_disjoint_ceilings order injective checked noRays
                    meetsRoof meetsCap incident,
                  peak.not_inside_single_turn_excursion order injective checked noRays meetsRoof meetsCap,
                  fun budget => ?_⟩).elim
                have rBelow := belowQ r peak.1 peak.2.1
                exact reaches.elim (fun eq => eq ▸ outside budget)
                  (fun path => cut.exterior_of_rising_below order path (outside budget) (rBelow.trans low) rBelow)
            exact reaches.elim (fun eq => eq.symm ▸ rise) (fun walk => walk.trans rise)
          apply solved (cut.exists_layout_of_ceilings_with_exterior_room order injective checked low belowQ
            noVisible prior clipped (Or.inr interior) separated ?_ ?_ first)
          · intro p outside
            apply paths p _ _ (fun _ => outside)
            · intro eq
              subst p
              exact outside.elim (Nat.not_lt_of_ge (min_le_left ..)) (Nat.not_lt_of_ge (le_max_left ..))
            · intro eq
              subst p
              exact outside.elim (Nat.not_lt_of_ge (min_le_right ..)) (Nat.not_lt_of_ge (le_max_right ..))
          · by_cases budget : max g.val q.val + 3 ≤ w.length + min g.val q.val
            · exact Or.inl (Or.inl budget)
            refine Or.inr (fun p left right => paths p ?_ ?_ (fun enough => (budget enough).elim))
            · intro eq
              subst p
              rcases le_total g.val q.val with le | le
              · exact (min_eq_left le ▸ left).false
              · exact (max_eq_left le ▸ right).false
            · intro eq
              subst p
              rcases le_total g.val q.val with le | le
              · exact (max_eq_right le ▸ right).false
              · exact (min_eq_right le ▸ left).false
      · have noInterior (lo : 0 < q.val) (hi : q.val < w.length) : False := interior ⟨lo, hi⟩
        by_cases terminal : 1 < w.length ∧
            ((g = 0 ∧ q = Fin.last w.length) ∨ (q = 0 ∧ g = Fin.last w.length))
        · rcases common_base_or_visible_ray_of_terminal_ceilings order injective (fun {_ _} => stations)
              noRays terminal.1 terminal.2 low belowQ noVisible with ⟨base, baseLow, connected⟩ | seen
          · exact Or.inr ⟨base, baseLow, connected, noBaseCap base baseLow connected, fun apart => (apart overlap).elim⟩
          · exact Or.inl ⟨overlap, fun _ _ => seen, fun lo hi => (noInterior lo hi).elim⟩
        · exact Or.inl ⟨overlap, fun long ends => (terminal ⟨long, ends⟩).elim, fun lo hi => (noInterior lo hi).elim⟩
    · obtain ⟨base, baseLow, connected⟩ := common_base_of_disjoint_upper_gaps order injective
        (fun {_ _} => stations) checked noCut noRays promote low owns overlap
      refine Or.inr ⟨base, baseLow, connected, noBaseCap base baseLow connected, fun _ ends => ?_⟩
      intro geometry
      refine anchored ⟨q, overlap, low, belowQ, ?_⟩
      obtain ⟨walls, nested⟩ := lowerOrder ends
      exact geometry.realize order injective (fun {_ _} => stations) checked overlap
        (fun p oldG oldQ => ⟨(belowQ p oldG oldQ).trans low, belowQ p oldG oldQ⟩)
        walls (fun pm sm ov lt => nested _ pm _ sm lt ov)
  by_cases relevant : GapCovered x h g
  · exact finish (Or.inl relevant)
      (single_lower_gap_of_covered_highest_without_visible_ray order injective
        (fun {_ _} => stations) checked relevant within highest noVisible)
  · have endpoint : g = 0 ∨ g = Fin.last w.length := by
      by_cases zero : g.val = 0
      · exact Or.inl (Fin.ext zero)
      · have final : w.length ≤ g.val := Nat.le_of_not_gt fun interior =>
          relevant (covered (Nat.pos_of_ne_zero zero) interior)
        exact Or.inr (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ g.isLt) final))
    by_cases small : w.length = 0
    · have empty : w = [] := List.length_eq_zero_iff.mp small
      subst w
      let layout : TunnelWallOrder first ([] : List Junction).get :=
        { wallRank := fun p => if p.1 then 1 else 0
          distinct := by
            rintro ⟨a, i⟩ ⟨b, j⟩ eq
            have same : i = j := Fin.ext (by simp)
            subst j
            cases a <;> cases b <;> simp_all
          ordered := fun _ => by change (0 : Fin 2) < 1; decide
          laminar := fun {i j} ne =>
            (ne (Fin.ext (by simp))).elim
          step := fun j => Fin.elim0 j
          links := fun j => Fin.elim0 j }
      refine ⟨layout, fun p q low _ => ?_⟩
      have same : p = q := Fin.ext (by simp)
      rw [same] at low
      exact ((lt_irrefl _) low).elim
    · have other : ∃ p : Gap w, p ≠ g := by
        rcases endpoint with rfl | rfl
        · exact ⟨Fin.last w.length, fun eq => small (congrArg Fin.val eq)⟩
        · exact ⟨0, fun eq => small (congrArg Fin.val eq.symm)⟩
      exact finish (Or.inr endpoint)
        (single_lower_gap_of_highest_endpoint_without_visible_ray order injective
          (fun {_ _} => stations) noRays highest endpoint noVisible other)

theorem compatibleDrawingOrders_of_remaining_highest_gaps
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (_checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → raysAt x line = ∅) →
      ∀ g : Gap w,
      (∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) →
      (∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
      (gapSegment order injective g).run.marks = [] →
      (0 < g.val → g.val < w.length → GapCovered x h g) →
      (∀ a, ¬ CeilingDecomposition order injective g a) →
      (g = Fin.last w.length → (gapSegment order injective g).run.forward = true →
        ∀ j, ¬ VisibleToGap x h j g) →
      (∀ m (chain : CoveredCeilingChain order injective g m), GapCovered x h g →
        ∃ t j, chain.Owns t j.castSucc ∧ chain.Owns t j.succ ∧ (w.get j).switchWalls = true) →
      ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h) :
    ∀ w, CompatibleDrawingOrders w := by
  apply compatibleDrawingOrders_of_remaining_highest_gaps_after_left_cap
  intro w smaller first x h order injective stations checked noCut noRays g within highest marks
    coveredRoot certificate noEndpoint children
  apply remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut noRays
    g within highest marks coveredRoot certificate (fun last _ => noEndpoint (Or.inr last))
  intro m chain covered
  obtain ⟨t, j, left, right, ray, _⟩ := children m chain covered
  exact ⟨t, j, left, right, ray⟩

end MapFolding.ComponentAssembly
