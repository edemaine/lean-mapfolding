import MapFolding.TerminalRayCeiling

/-! Visible phases and exterior junctions of ceilings over one base. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting TunnelInsertion

variable {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
variable {order : WordDrawingOrder x h} {inj : Function.Injective h} {g b : Gap w}

/-- An exterior junction avoids the strict interior of the component's root gap. -/
theorem exterior_port_avoids_root_interior
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    {j : Fin w.length} {p : Gap w}
    (outside : ¬ RetainedCut (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j)
    (incident : GapIncident p j) (inside : (gapSegment order inj p).Within (gapSegment order inj b)) :
    ¬ InGap x (markerPoint j) b := by
  let seg := gapSegment order inj
  intro through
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
  exact exterior_port_avoids_root_interior (fun {_ _} => stations) checked outside incident inside through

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

/-- A turn within the closed extent of the root can leave the component
only through that root gap. -/
theorem exterior_turn_at_root_extent
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {b : Gap w}
    (checked : check (drawWord x h) = true)
    {j : Fin w.length} {p : Gap w} (turn : (w.get j).switchWalls = false)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j)
    (atP : GapIncident p j) (own : (gapSegment order inj p).Within (gapSegment order inj b))
    (closed : x (gapLeft w b) ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ x (gapRight w b)) :
    p = b := by
  have stations : ∀ {s t}, IsStation w s → x s = x t → s = t :=
    drawWord_stations_separate_of_check order checked
  have edge : x (markerPoint j) = x (gapLeft w b) ∨ x (markerPoint j) = x (gapRight w b) := by
    by_contra! away
    exact exterior_port_avoids_root_interior (fun {_ _} => stations) checked leaves atP own
      ⟨lt_of_le_of_ne closed.1 away.1.symm, lt_of_le_of_ne closed.2 away.2⟩
  have point : markerPoint j = gapLeft w b ∨ markerPoint j = gapRight w b :=
    edge.imp (fun eq => stations (station_of_turn turn) eq) (fun eq => stations (station_of_turn turn) eq)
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
  apply exterior_turn_at_root_extent checked turn leaves atP own
  rcases edge with atLeft | atRight
  · rw [atLeft.trans left]
    exact ⟨le_rfl, (order.gaps b).le⟩
  · rw [atRight.trans right]
    exact ⟨(order.gaps b).le, le_rfl⟩


open TunnelWallOrder in
/-- If disjoint roofs turn around opposite ends of a shared inner gap,
their other ends lie strictly inside that gap's geometric extent. -/
theorem other_port_of_disjoint_roofs_at_common_tunnel
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) {j k l : Fin w.length}
    (jTurn : (w.get j).switchWalls = false) (kTurn : (w.get k).switchWalls = false)
    (shared : turnInner w.get j = turnInner w.get k)
    (different : j ≠ k)
    (apart : ¬ GapOverlap x (turnOuter w.get j) (turnOuter w.get k))
    (atOther : GapIncident (turnOuter w.get j) l) (other : j ≠ l) :
    InGap x (markerPoint l) (turnInner w.get j) := by
  have stationNe : markerPoint j ≠ markerPoint k := fun eq => different (markerPoint_injective eq)
  have otherNe : markerPoint j ≠ markerPoint l := fun eq => other (markerPoint_injective eq)
  have width := order.gaps (turnInner w.get j)
  obtain leftJ | rightJ := turn_ends jTurn
  all_goals obtain leftK | rightK := turn_ends kTurn
  · exact (stationNe (leftJ.1.symm.trans (shared ▸ leftK.1))).elim
  · have across : x (gapRight w (turnOuter w.get j)) ≤ x (gapLeft w (turnOuter w.get k)) := by
      apply Nat.le_of_not_gt
      intro crosses
      apply apart
      unfold GapOverlap
      refine ⟨?_, crosses⟩
      rw [leftJ.2, rightK.2, ← leftJ.1, ← rightK.1, ← shared]
      exact width
    have atRight := (incident_end atOther).resolve_left (fun eq => otherNe (leftJ.2.symm.trans eq))
    refine ⟨?_, ?_⟩
    · rw [← atRight, leftJ.1, ← leftJ.2]
      exact order.gaps _
    · rw [← atRight, shared, rightK.1, ← rightK.2]
      exact across.trans_lt (order.gaps _)
  · have across : x (gapRight w (turnOuter w.get k)) ≤ x (gapLeft w (turnOuter w.get j)) := by
      apply Nat.le_of_not_gt
      intro crosses
      apply apart
      unfold GapOverlap
      refine ⟨crosses, ?_⟩
      rw [leftK.2, rightJ.2, ← leftK.1, ← rightJ.1, ← shared]
      exact width
    have atLeft := (incident_end atOther).resolve_right (fun eq => otherNe (rightJ.2.symm.trans eq))
    refine ⟨?_, ?_⟩
    · rw [← atLeft, shared, leftK.1, ← leftK.2]
      exact (order.gaps _).trans_le across
    · rw [← atLeft, rightJ.1, ← rightJ.2]
      exact order.gaps _
  · exact (stationNe (rightJ.1.symm.trans (shared ▸ rightK.1))).elim

open TunnelWallOrder in
/-- At every shared page the same ceiling can attach to the base enclosure.
This chooses an insertion order for two disjoint ceilings. -/
theorem disjoint_ceilings_choose_enclosing_port
    {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {order : WordDrawingOrder x h} {inj : Function.Injective h} {g q b a : Gap w}
    (checked : check (drawWord x h) = true)
    (apart : ¬ GapOverlap x g q)
    (low : h (gapRun w q) < h (gapRun w g))
    (below : (gapSegment order inj b).height < (gapSegment order inj q).height)
    (used : ∀ i, i < 2 → UsesPage
      (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) i)
    (basePorts : ∀ {j p}, ¬ RetainedCut
      (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) j →
      GapIncident p j → (gapSegment order inj p).Within (gapSegment order inj b) →
      UsesPage (sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)) (j.val % 2) →
      (x (markerPoint j) = (gapSegment order inj b).spanLeft ∨
        x (markerPoint j) = (gapSegment order inj b).spanRight) ∨ a = p) :
    let cols := sublevelColumns (order := order) (injective := inj) (gapSegment order inj b)
    (∀ j k, IncidentCut cols q j → IncidentCut cols g k → j.val % 2 = k.val % 2 → a = portColumn q j) ∨
    (∀ j k, IncidentCut cols q j → IncidentCut cols g k → j.val % 2 = k.val % 2 → a = portColumn g k) := by
  classical
  let seg := gapSegment order inj
  let cols := sublevelColumns (order := order) (injective := inj) (seg b)
  change (∀ j k, IncidentCut cols q j → IncidentCut cols g k → j.val % 2 = k.val % 2 → a = portColumn q j) ∨
    (∀ j k, IncidentCut cols q j → IncidentCut cols g k → j.val % 2 = k.val % 2 → a = portColumn g k)
  have bLow {p : Gap w} (mem : p ∈ cols) : h (gapRun w p) < h (gapRun w q) := by
    simpa only [seg, Segment.height, gapSegment_height] using (mem_sublevelColumns.mp mem).height_le.trans_lt below
  have gLow {p : Gap w} (mem : p ∈ cols) : h (gapRun w p) < h (gapRun w g) := (bLow mem).trans low
  have qAbsent : q ∉ cols := fun mem => (lt_irrefl _) (bLow mem)
  have gAbsent : g ∉ cols := fun mem => (lt_irrefl _) (gLow mem)
  have different : q ≠ g := fun eq => (lt_irrefl _) (eq ▸ low)
  have data {s : Gap w} {j : Fin w.length}
      (absent : s ∉ cols) (lower : ∀ {p}, p ∈ cols → h (gapRun w p) < h (gapRun w s))
      (cut : IncidentCut cols s j) :
      (w.get j).switchWalls = false ∧ turnOuter w.get j = s ∧ turnInner w.get j = portColumn s j := by
    have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => lower) j cut
    rcases cut with ⟨before, present⟩ | ⟨after, present⟩
    · simp only [before, ↓reduceIte] at kind
      change w[j.val] = .east at kind
      simp [turnOuter, turnInner, portColumn, kind, before, Junction.switchWalls]
    · have ne : j.castSucc ≠ s := fun eq => absent (eq ▸ present)
      simp only [ne, ↓reduceIte] at kind
      change w[j.val] = .west at kind
      simp [turnOuter, turnInner, portColumn, kind, after, ne, Junction.switchWalls]
  have atPort {s : Gap w} {j : Fin w.length} : GapIncident (portColumn s j) j := by
    unfold portColumn
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have exposed {s : Gap w} {j : Fin w.length} (absent : s ∉ cols) (cut : IncidentCut cols s j) :
      (x (markerPoint j) = (seg b).spanLeft ∨ x (markerPoint j) = (seg b).spanRight) ∨ a = portColumn s j :=
    basePorts (fun kept => absent (cut.elim (fun endAt => endAt.1 ▸ kept.1) (fun endAt => endAt.1 ▸ kept.2)))
      atPort (mem_sublevelColumns.mp (port_mem cut)) (used _ (Nat.mod_lt _ (by decide)))
  have distinct {j k : Fin w.length} (jAt : IncidentCut cols q j) (kAt : IncidentCut cols g k) :
      j ≠ k := by
    rintro rfl
    rcases jAt with ⟨jAt, neighbor⟩ | ⟨jAt, neighbor⟩ <;> rcases kAt with ⟨kAt, kept⟩ | ⟨kAt, kept⟩
    · exact different (jAt.symm.trans kAt)
    · exact gAbsent (kAt ▸ neighbor)
    · exact gAbsent (kAt ▸ neighbor)
    · exact different (jAt.symm.trans kAt)
  have covers {j k : Fin w.length} (jAt : IncidentCut cols q j) (kAt : IncidentCut cols g k)
      (page : j.val % 2 = k.val % 2) : a = portColumn q j ∨ a = portColumn g k := by
    rcases exposed qAbsent jAt with edgeJ | eqJ
    · rcases exposed gAbsent kAt with edgeK | eqK
      · exact (span_end_ports_use_opposite_pages checked (distinct jAt kAt)
          (data qAbsent (fun {_} => bLow) jAt).1 edgeJ edgeK page).elim
      · exact Or.inr eqK
    · exact Or.inl eqJ
  by_cases forward : ∀ j k, IncidentCut cols q j → IncidentCut cols g k → j.val % 2 = k.val % 2 →
      a = portColumn q j
  · exact Or.inl forward
  push Not at forward
  obtain ⟨j₀, k₀, cut₀, exterior₀, page₀, bad₀⟩ := forward
  have atAnchor := (covers cut₀ exterior₀ page₀).resolve_left bad₀
  refine Or.inr fun j k cut exterior page => ?_
  by_contra bad
  have anchorQ := (covers cut exterior page).resolve_right bad
  have distinctG : k₀ ≠ k := fun eq => bad (eq ▸ atAnchor)
  obtain ⟨gTurn, gOuter, gInner⟩ := data gAbsent (fun {_} => gLow) exterior₀
  obtain ⟨qTurn, qOuter, qInner⟩ := data qAbsent (fun {_} => bLow) cut
  have cutInside : InGap x (markerPoint k) a := by
    have byGeometry := other_port_of_disjoint_roofs_at_common_tunnel order gTurn qTurn
      (gInner.trans (atAnchor.symm.trans (anchorQ.trans qInner.symm)))
      (distinct cut exterior₀).symm
      (by rw [gOuter, qOuter]; exact apart)
      (by rw [gOuter]; exact exterior.imp (fun atG => atG.1.symm) (fun atG => atG.1.symm)) distinctG
    rwa [gInner, ← atAnchor] at byGeometry
  have inside := mem_sublevelColumns.mp (port_mem exterior₀)
  rw [← atAnchor] at inside
  have bounds := span_bounds inside
  rcases exposed gAbsent exterior with (edge | edge) | eq
  · exact ((bounds.1.trans_lt cutInside.1).ne edge.symm).elim
  · exact ((cutInside.2.trans_le bounds.2).ne edge).elim
  · exact bad eq

end MapFolding.ComponentAssembly
