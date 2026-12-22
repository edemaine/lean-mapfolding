import MapFolding.TerminalRayCeiling

/-! Visible phases and exterior junctions of ceilings over one base. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {inj : Function.Injective h} {g b : Gap w}

/-- When a sublevel's root spans the component, every exterior
junction incident to the component is at a span endpoint. -/
theorem exterior_port_at_spanning_root
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (spanLeft : (gapSegment order inj b).spanLeft = x (gapLeft w b))
    (spanRight : (gapSegment order inj b).spanRight = x (gapRight w b))
    {j : Fin w.length} {p : Gap w}
    (outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j)
    (incident : GapIncident p j) (inside : (gapSegment order inj p).Within (gapSegment order inj b)) :
    x (markerPoint j) = (gapSegment order inj b).spanLeft ∨
      x (markerPoint j) = (gapSegment order inj b).spanRight := by
  let seg := gapSegment order inj
  have bounds : (seg b).spanLeft ≤ x (gapLeft w p) ∧ x (gapRight w p) ≤ (seg b).spanRight :=
    span_bounds inside
  have withinSpan : (seg b).spanLeft ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ (seg b).spanRight := by
    rcases marker_at_end_of_incident_gap (x := x) incident with left | right
    · rw [left]
      exact ⟨bounds.1, (order.gaps p).le.trans bounds.2⟩
    · rw [right]
      exact ⟨bounds.1.trans (order.gaps p).le, bounds.2⟩
  by_contra! off
  have through : InGap x (markerPoint j) b := by
    unfold InGap
    rw [← spanLeft, ← spanRight]
    exact ⟨lt_of_le_of_ne withinSpan.1 (Ne.symm off.1), lt_of_le_of_ne withinSpan.2 off.2⟩
  have pNeB : p ≠ b := by
    intro same
    subst p
    rcases marker_at_end_of_incident_gap (x := x) incident with left | right
    · exact through.1.ne left.symm
    · exact through.2.ne right
  have below : h (gapRun w p) < h (gapRun w b) := by
    have low := lt_of_le_of_ne inside.height_le (fun eq => pNeB
      (gapSegment_injective order inj (inside.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using low
  have clear := (simpleCenterline_drawWord_iff_of_order order inj (fun {_ _} => stations)).mp
    (geometryValid_of_check checked).1
  have impossible {r : Gap w}
      (across : (p = j.castSucc ∧ r = j.succ) ∨ (p = j.succ ∧ r = j.castSucc))
      (absent : ¬ (seg r).Within (seg b)) : False := by
    have incidentR : GapIncident r j := across.imp And.right And.right |>.symm
    have touch : GapOverlap x r b := by
      rcases marker_at_end_of_incident_gap (x := x) incidentR with left | right
      · exact ⟨left.symm.trans_lt through.2, through.1.trans (left.trans_lt (order.gaps r))⟩
      · exact ⟨((order.gaps r).trans_eq right.symm).trans through.2, through.1.trans_eq right⟩
    have high : h (gapRun w b) < h (gapRun w r) := by
      by_contra! le
      exact absent (Within.of_overlap
        (by simpa only [seg, Segment.height, gapSegment_height] using le) touch)
    cases kind : (w.get j).switchWalls with
    | true =>
      have same := congrArg h (ray_same_run j kind)
      have levels : h (gapRun w p) = h (gapRun w r) := by
        rcases across with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact same
        · exact same.symm
      exact (below.trans high).ne levels
    | false =>
      have barrier := height_outside_turn_of_through order inj (fun {_ _} => stations) clear kind through
      rcases across with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact barrier.elim (fun low => high.not_gt low.2) (fun up => below.not_gt up.1)
      · exact barrier.elim (fun low => high.not_gt low.1) (fun up => below.not_gt up.2)
  have pm := mem_sublevelColumns.mpr inside
  rcases incident with rfl | rfl
  · exact impossible (Or.inl ⟨rfl, rfl⟩) (fun mem => outside ⟨pm, mem_sublevelColumns.mpr mem⟩)
  · exact impossible (Or.inr ⟨rfl, rfl⟩) (fun mem => outside ⟨mem_sublevelColumns.mpr mem, pm⟩)

/-- Distinct exterior ports at the ends of the same span use opposite
folded pages when one port is a turn. -/
theorem span_end_ports_use_opposite_pages
    (checked : check (drawWord x h) = true) {j k : Fin w.length}
    (different : j ≠ k) (turn : (w.get j).switchWalls = false)
    (atJ : x (markerPoint j) = (gapSegment order inj b).spanLeft ∨
      x (markerPoint j) = (gapSegment order inj b).spanRight)
    (atK : x (markerPoint k) = (gapSegment order inj b).spanLeft ∨
      x (markerPoint k) = (gapSegment order inj b).spanRight) :
    j.val % 2 ≠ k.val % 2 := by
  have apart : x (markerPoint j) ≠ x (markerPoint k) := fun eq =>
    different (markerPoint_injective (drawWord_stations_separate_of_check order checked (station_of_turn turn) eq))
  have sides := spanSidesOpposite_of_check order inj checked b
  intro page
  have parity : (markerPoint j).val % 2 = (markerPoint k).val % 2 := by
    change (j.val + 1) % 2 = (k.val + 1) % 2
    omega
  rcases atJ with leftJ | rightJ <;> rcases atK with leftK | rightK
  · exact apart (leftJ.trans leftK.symm)
  · exact sides _ _ leftJ rightK parity
  · exact sides _ _ leftK rightJ parity.symm
  · exact apart (rightJ.trans rightK.symm)

/-- An attaching turn transfers a common exterior phase of a base to
the new ceiling. The remaining turns either leave at the ceiling or
were already exterior to the base. -/
theorem ExteriorTurnsHavePhase.of_single_base
    {phase : Nat}
    (below : (gapSegment order inj b).height < (gapSegment order inj g).height)
    (columns : insert g (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) =
      sublevelColumns (order := order) (injective := inj) (gapSegment order inj g))
    (basePhase : ExteriorTurnsHavePhase order inj b phase)
    {j : Fin w.length} (attaches : IncidentCut
      (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) g j) :
    ExteriorTurnsHavePhase order inj g (rightEndParity w g) := by
  let seg := gapSegment order inj
  let cols (p : Gap w) := sublevelColumns (order := order) (injective := inj) (seg p)
  change insert g (cols b) = cols g at columns
  have low {p : Gap w} (mem : p ∈ cols b) : h (gapRun w p) < h (gapRun w g) := by
    simpa only [seg, Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le.trans_lt below
  have absent : g ∉ cols b := fun mem => (lt_irrefl _) (low mem)
  have wordKind := enclosing_turns_of_lower_gaps order absent (fun {_} => low) j attaches
  have turn : (w.get j).switchWalls = false := by split at wordKind <;> rw [wordKind] <;> rfl
  have same : rightEndParity w g = phase := by
    have across := rightEndParity_eq_of_turn turn
    rcases attaches with ⟨roof, mem⟩ | ⟨roof, mem⟩
    · exact (roof ▸ across).trans (basePhase (fun kept => absent (roof ▸ kept.1))
        (Or.inr rfl) (mem_sublevelColumns.mp mem) turn)
    · exact (roof ▸ across.symm).trans (basePhase (fun kept => absent (roof ▸ kept.2))
        (Or.inl rfl) (mem_sublevelColumns.mp mem) turn)
  intro k p leaves incident own kind
  have pm : p ∈ cols g := mem_sublevelColumns.mpr own
  rcases Finset.mem_insert.mp (columns.symm ▸ pm) with rfl | member
  · rfl
  · have outside : ¬ RetainedCut (cols b) k := by
      intro kept
      apply leaves
      change RetainedCut (cols g) k
      rw [← columns]
      exact ⟨Finset.mem_insert_of_mem kept.1, Finset.mem_insert_of_mem kept.2⟩
    exact (basePhase outside incident (mem_sublevelColumns.mp member) kind).trans same.symm

/-- A turn leaving a component with a spanning root is incident to the root gap. -/
theorem exterior_turn_port_eq_spanning_root
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {b : Gap w}
    (checked : check (drawWord x h) = true)
    (left : (gapSegment order inj b).spanLeft = x (gapLeft w b))
    (right : (gapSegment order inj b).spanRight = x (gapRight w b))
    {j : Fin w.length} {p : Gap w} (turn : (w.get j).switchWalls = false)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j)
    (atP : GapIncident p j) (own : (gapSegment order inj p).Within (gapSegment order inj b)) :
    p = b := by
  have stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have edge := exterior_port_at_spanning_root (fun {_ _} => stations) checked left right leaves atP own
  have point : markerPoint j = gapLeft w b ∨ markerPoint j = gapRight w b :=
    edge.imp (fun eq => stations (station_of_turn turn) (eq.trans left))
      (fun eq => stations (station_of_turn turn) (eq.trans right))
  have atB : GapIncident b j := by
    cases dir : goingRight w b.val <;> simp only [gapLeft, gapRight, dir, Bool.false_eq_true,
      ↓reduceIte] at point
    all_goals
      rcases point with same | same
      all_goals
        have val := congrArg Fin.val same
        simp only [markerPoint, Fin.val_castSucc, Fin.val_succ] at val
        unfold GapIncident
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
  have pMem := mem_sublevelColumns.mpr own
  have bMem := mem_sublevelColumns.mpr (Within.refl (gapSegment order inj b))
  rcases atP with rfl | rfl <;> rcases atB with eq | eq
  · exact eq.symm
  · exact (leaves ⟨pMem, eq ▸ bMem⟩).elim
  · exact (leaves ⟨eq ▸ bMem, pMem⟩).elim
  · exact eq.symm

end MapFolding.ComponentAssembly
