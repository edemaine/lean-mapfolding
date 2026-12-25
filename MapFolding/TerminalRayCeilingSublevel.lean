import MapFolding.TerminalRayCeilingInitialTurns

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion
open TerminalRayCeilingInternal

section

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} {g : Gap word} {m : Nat}

/-- A ceiling with exactly one strict lower component has an empty
chain of joining rays, even if some of its span is uncovered. -/
theorem exists_ceiling_chain_of_single_lower_component
    (checked : check (drawWord x height) = true) {q : Gap word}
    (low : (gapSegment order injective q).height < (gapSegment order injective g).height)
    (under : (gapSegment order injective q).Within (gapSegment order injective g))
    (only : ∀ p : Gap word, (gapSegment order injective p).Within (gapSegment order injective g) →
      (gapSegment order injective p).height < (gapSegment order injective g).height →
      (gapSegment order injective p).Within (gapSegment order injective q)) :
    ∃ chain : CoveredCeilingChain order injective g 0,
      (gapSegment order injective q) = (chain.component 0).val.val.ofBelowHeight := by
  classical
  let seg := gapSegment order injective
  let ceiling := seg g
  let root := (seg q).toBelowHeight low
  have rootFull : root.ofBelowHeight = seg q := ofBelowHeight_toBelowHeight _ low
  have rootTop : root.IsTop := by
    intro b reaches
    have below : b.ofBelowHeight.height < ceiling.height := (mem_belowHeight.mp b.runMem).2
    have reachesFull : (seg q).Within b.ofBelowHeight :=
      rootFull ▸ within_ofBelowHeight_iff.mpr reaches
    have inside : b.ofBelowHeight.Within ceiling := by
      rcases reachesFull.containers_chain under with bg | gb
      · exact bg
      · exact (below.not_ge gb.height_le).elim
    obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 b.ofBelowHeight
    have back : b.ofBelowHeight.Within (seg q) := atP ▸ only p (atP.symm ▸ inside) (atP.symm ▸ below)
    exact ofBelowHeight_injective ((within_ofBelowHeight_iff.mpr reaches).eq_of_height_eq checked
      (le_antisymm reachesFull.height_le back.height_le))
  let lower : LowerComponent ceiling := ⟨root, rootTop⟩
  have reachesCeiling : root.ofBelowHeight.Within ceiling := rootFull.symm ▸ under
  have meet : MeetsCeiling ceiling lower := by
    obtain ⟨p, path, overlap⟩ := (connects_to_highest_iff_contact checked).mp reachesCeiling
    exact (contact_iff_span_overlap checked lower.val).mp
      ⟨p, lower.property.contains_connected path, overlap⟩
  let contact : CeilingContact ceiling := ⟨lower, meet⟩
  have unique (other : CeilingContact ceiling) : other = contact := by
    obtain ⟨p, pWithin, overlap⟩ := (contact_iff_span_overlap checked other.val.val).mpr other.property
    let b := other.val.val
    have bLow : b.ofBelowHeight.height < ceiling.height := (mem_belowHeight.mp b.runMem).2
    have bWithin : b.ofBelowHeight.Within ceiling :=
      (connects_to_highest_iff_contact checked).mpr
        ⟨p, pWithin.symm.mono (Nat.le_pred_of_lt bLow), overlap⟩
    obtain ⟨r, atR⟩ := (gapSegment_bijective order injective).2 b.ofBelowHeight
    have below : b.ofBelowHeight.Within (seg q) :=
      atR ▸ only r (atR.symm ▸ bWithin) (atR.symm ▸ bLow)
    exact Subtype.ext (Subtype.ext (other.val.property _ (within_ofBelowHeight_iff.mp (rootFull.symm ▸ below))))
  let noRays : IsEmpty {j : Fin word.length // VisibleToGap x height j g} :=
    ⟨fun j => no_visible_ray_of_single_lower_component checked low only j.val j.property⟩
  have one (i j : Fin (0 + 1)) : i = j := Fin.ext (by
    have := i.isLt
    have := j.isLt
    omega)
  let component : Fin (0 + 1) ≃ CeilingContact ceiling :=
    Equiv.ofBijective (fun _ => contact) ⟨fun i j _ => one i j, fun a => ⟨0, (unique a).symm⟩⟩
  let chain : CoveredCeilingChain order injective g 0 :=
    ⟨component, @Equiv.equivOfIsEmpty _ _ inferInstance noRays, fun i j lt => (lt.ne (one i j)).elim,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  exact ⟨chain, rootFull.symm⟩

/-- Exterior cuts on used pages meet the span at either end when
they are incident to lower gaps. -/
def TerminalRayCeilingInternal.LowerPortsAtSpanEnds (columns : Finset (Gap word)) (g : Gap word) (left right : Nat) : Prop :=
  ∀ {j : Fin word.length} {p : Gap word}, ¬ RetainedCut columns j → GapIncident p j →
    p ∈ columns → p ≠ g → UsesPage columns (j.val % 2) →
    x (markerPoint j) = left ∨ x (markerPoint j) = right

theorem TerminalRayCeilingInternal.child_span_sides (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) (t : Fin (m + 1)) :
    (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite := by
  obtain ⟨p, root⟩ := (gapSegment_bijective order injective).2 (chain.component t).val.val.ofBelowHeight
  exact root ▸ spanSidesOpposite_of_check order injective checked p

/-- A boundary cut at the span of a covered ceiling uses an exposed
page of the corresponding end child. Both rays and turns may leave
a lower component. -/
private theorem boundary_port_uses_end_child
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} {p : Gap word} (incident : GapIncident p j) (mem : p ∈ chain.lowerColumns)
    (boundary : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight) :
    (NeedsStart chain ∧ chain.Owns 0 p ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (NeedsFinish chain ∧ chain.Owns (Fin.last m) p ∧ j.val % 2 = (chain.phase + m) % 2) := by
  obtain ⟨t, own⟩ := chain.mem_lowerColumns.mp mem
  by_cases empty : m = 0
  · have only (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, only 0 ▸ own, page⟩
    · exact Or.inr ⟨Or.inl empty, only (Fin.last m) ▸ own, by simp only [empty, Nat.add_zero]; omega⟩
  let parity := child_span_sides chain checked
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  obtain ⟨roofLeft, roofRight⟩ := span_bounds (Within.refl (gapSegment order injective g))
  rcases boundary with atLeft | atRight
  · have atPort : x (gapLeft word p) ≤ x (markerPoint j) := by
      rcases incident_end incident with left | right
      · exact (congrArg x left).le
      · exact (order.gaps p).le.trans_eq (congrArg x right)
    have owner := (chain.owner_at_ceiling_end checked own).1 (atPort.trans (atLeft.trans_le roofLeft))
    have ownFirst : chain.Owns 0 p := owner ▸ own
    have bounds := (span_bounds ownFirst).1
    rw [(spans_ofBelowHeight _).1] at bounds
    have atFirst : x (markerPoint j) = (chain.component 0).val.val.spanLeft := by
      have inside := RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked 0
      exact le_antisymm (atLeft.trans_le (inside.span_nested.1.trans_eq (spans_ofBelowHeight _).1))
        (bounds.trans atPort)
    have need : NeedsStart chain := Or.inr (atFirst.symm.trans_le (atLeft.trans_le roofLeft))
    let k : Fin m := ⟨0, Nat.pos_of_ne_zero empty⟩
    have contact : (chain.component 0).val.val.spanRight = x (markerPoint (chain.ray k).val) :=
      chain.leftEnd k
    have sides := parity 0 (markerPoint j) (markerPoint (chain.ray k).val)
      (atFirst.trans (spans_ofBelowHeight _).1.symm)
      (contact.symm.trans (spans_ofBelowHeight _).2.symm)
    change (j.val + 1) % 2 ≠ ((chain.ray k).val.val + 1) % 2 at sides
    have page := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at page
    exact Or.inl ⟨need, ownFirst, by omega⟩
  · have atPort : x (markerPoint j) ≤ x (gapRight word p) := by
      rcases incident_end incident with left | right
      · exact (congrArg x left).symm.le.trans (order.gaps p).le
      · exact (congrArg x right).symm.le
    have owner := (chain.owner_at_ceiling_end checked own).2 (roofRight.trans_eq atRight.symm |>.trans atPort)
    have ownLast : chain.Owns (Fin.last m) p := owner ▸ own
    have bounds := (span_bounds ownLast).2
    rw [(spans_ofBelowHeight _).2] at bounds
    have atLast : x (markerPoint j) = (chain.component (Fin.last m)).val.val.spanRight := by
      have inside := RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked (Fin.last m)
      exact le_antisymm (atPort.trans bounds)
        ((spans_ofBelowHeight _).2.symm.trans_le (inside.span_nested.2.trans_eq atRight.symm))
    have need : NeedsFinish chain := Or.inr (roofRight.trans_eq (atRight.symm.trans atLast))
    let k : Fin m := ⟨m - 1, by omega⟩
    have last : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have contact := chain.rightStart k
    rw [last] at contact
    have sides := parity (Fin.last m) (markerPoint (chain.ray k).val) (markerPoint j)
      (contact.symm.trans (spans_ofBelowHeight _).1.symm)
      (atLast.trans (spans_ofBelowHeight _).2.symm)
    change ((chain.ray k).val.val + 1) % 2 ≠ (j.val + 1) % 2 at sides
    have page := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at page
    exact Or.inr ⟨need, ownLast, by omega⟩


/-- Ports on an attaching turn's page fit in its lower tunnel if
their gaps are that tunnel's gap or overlap it at a lower height. -/
def AttachingTurnFits (lower : Finset (Gap word)) (g : Gap word) (j : Fin word.length) : Prop :=
  ∀ {k p}, ¬ RetainedCut (insert g lower) k → GapIncident p k → p ∈ lower →
    j.val % 2 = k.val % 2 →
    p = portColumn g j ∨ GapOverlap x p (portColumn g j) ∧
      height (gapRun word p) < height (gapRun word (portColumn g j))

/-- A ceiling can attach at a span endpoint, at an enclosing child
tunnel of a child, or on an unused child page when its exterior ports fit. -/
def AttachingPortsCompatible {α : Type} (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g : Gap word) (lower : Finset (Gap word))
    (childRoot : α → Segment (drawWord x height)) (enclosing : α → Gap word) : Prop :=
  ∀ {j}, IncidentCut lower g j →
    (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
    (∃ a, enclosing a = portColumn g j ∧ (gapSegment order injective (portColumn g j)).Within (childRoot a)) ∨
    ∃ a, (gapSegment order injective (portColumn g j)).Within (childRoot a) ∧
      ¬ UsesPage (sublevelColumns (order := order) (injective := injective) (childRoot a)) (j.val % 2) ∧
      AttachingTurnFits (x := x) (height := height) lower g j

private theorem ne_roof_of_lower (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true) {p : Gap word} (mem : p ∈ chain.lowerColumns) :
    p ≠ g := fun eq => (lt_irrefl _) (eq ▸ ((chain.mem_lowerColumns_iff_within checked).mp mem).1)

theorem TerminalRayCeilingInternal.child_ports_at_span_ends_or_enclosure
    (chain : CoveredCeilingChain order injective g m)
    (checked : check (drawWord x height) = true)
    {enclosing : Fin (m + 1) → Gap word}
    (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
      (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
    (ports : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    {t : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (own : chain.Owns t p) (incident : GapIncident p j) (leaving : chain.Leaves t j)
    (used : UsesPage (sublevelColumns (order := order) (injective := injective)
      (chain.component t).val.val.ofBelowHeight) (j.val % 2)) :
    (x (markerPoint j) = (chain.component t).val.val.spanLeft ∨
      x (markerPoint j) = (chain.component t).val.val.spanRight) ∨
      enclosing t = p := by
  by_cases atEnclosure : enclosing t = p
  · exact Or.inr atEnclosure
  left
  have ends := marker_at_end_of_incident_gap (x := x) incident
  cases kind : (word.get j).switchWalls
  · have low := chain.mem_lowerColumns.mpr ⟨t, own⟩
    have mem : p ∈ insert g chain.lowerColumns := Finset.mem_insert_of_mem low
    have outer : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
      by_cases kept : RetainedCut (insert g chain.lowerColumns) j
      · have noCut : ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ) := fun h =>
          leaving.elim (fun l => l.2 h.2) (fun r => r.2 h.1)
        obtain ⟨atRoof, atPort⟩ := chain.turn_incident_to_cut_free_child checked own incident kind kept noCut
        rcases attaching atRoof with edge | ⟨u, atQ, owns⟩ | ⟨u, owns, unused, _⟩
        · exact edge
        · have location := chain.owns_unique checked own (atPort ▸ owns)
          exact (atEnclosure (location.symm ▸ atQ.trans atPort)).elim
        · have location := chain.owns_unique checked own (atPort ▸ owns)
          exact (unused (location ▸ used)).elim
      · exact ports kept incident mem (ne_roof_of_lower chain checked low) (used.of_subset (fun _ hp =>
          Finset.mem_insert_of_mem (chain.mem_lowerColumns.mpr ⟨t, mem_sublevelColumns.mp hp⟩)))
    let child := (chain.component t).val.val.ofBelowHeight
    have inside : child.Within (gapSegment order injective g) :=
      RayFaceAccounting.CoveredCeilingChain.child_within_ceiling_of_check chain checked t
    obtain ⟨outerL, outerR⟩ := inside.span_nested
    obtain ⟨innerL, innerR⟩ := span_bounds own
    change child.spanLeft ≤ x (gapLeft word p) at innerL
    change x (gapRight word p) ≤ child.spanRight at innerR
    have width := order.gaps p
    rcases outer with left | right <;> rcases ends with l | r
    · exact Or.inl ((show x (markerPoint j) = child.spanLeft by omega).trans (spans_ofBelowHeight _).1)
    · omega
    · omega
    · exact Or.inr ((show x (markerPoint j) = child.spanRight by omega).trans (spans_ofBelowHeight _).2)
  · have limits := chain.owned_gap_end_at_leaving_ray checked own kind leaving
    exact ends.imp (fun left => left.trans (limits.1 left.symm))
      (fun right => right.trans (limits.2 right.symm))

private theorem uncovered_port_side
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (A : CeilingContact (gapSegment order injective g)) {j : Fin word.length} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (inc : GapIncident p j)
    (location : (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨
      GapIncident g j) :
    (A.val.val.spanLeft ≤ x (gapLeft word g) ∧ j.val % 2 ≠ rightEndParity word g) ∨
    (x (gapRight word g) ≤ A.val.val.spanRight ∧ j.val % 2 = rightEndParity word g) := by
  obtain ⟨spanLeft, spanRight⟩ := span_bounds own
  rw [(spans_ofBelowHeight _).1] at spanLeft
  rw [(spans_ofBelowHeight _).2] at spanRight
  change A.val.val.spanLeft ≤ x (gapLeft word p) at spanLeft
  change x (gapRight word p) ≤ A.val.val.spanRight at spanRight
  have ends := marker_at_end_of_incident_gap (x := x) inc
  have wide := order.gaps p
  have pLeft : x (gapLeft word p) ≤ x (markerPoint j) :=
    ends.elim (fun h => h.ge) (fun h => wide.le.trans_eq h.symm)
  have pRight : x (markerPoint j) ≤ x (gapRight word p) :=
    ends.elim (fun h => h.trans_le wide.le) Eq.le
  rcases location with (left | right) | atRoof
  · have phase := (span_end_phase_of_uncovered_and_children checked uncovered (fun B _ => by
        obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 B.val.ofBelowHeight
        exact eq ▸ spanSidesOpposite_of_check order injective checked q)).1 _ left
    change (j.val + 1) % 2 = rightEndParity word g at phase
    have roofBound := (span_bounds (Within.refl (gapSegment order injective g))).1
    exact Or.inl ⟨spanLeft.trans (pLeft.trans (left.trans_le roofBound)), by omega⟩
  · have phase := (span_end_phase_of_uncovered_and_children checked uncovered (fun B _ => by
        obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 B.val.ofBelowHeight
        exact eq ▸ spanSidesOpposite_of_check order injective checked q)).2 _ right
    change (j.val + 2) % 2 = rightEndParity word g at phase
    have roofBound := (span_bounds (Within.refl (gapSegment order injective g))).2
    exact Or.inr ⟨roofBound.trans (right.symm.trans_le (pRight.trans spanRight)), by omega⟩
  · by_cases atRight : gapRight word g = markerPoint j
    · exact Or.inr ⟨(congrArg x atRight).trans_le (pRight.trans spanRight), ((right_end_iff_parity atRoof).mp atRight).symm⟩
    · have atLeft := (incident_end atRoof).resolve_right atRight
      exact Or.inl ⟨(spanLeft.trans pLeft).trans_eq (congrArg x atLeft).symm,
        fun same => atRight ((right_end_iff_parity atRoof).mpr same.symm)⟩

private theorem lower_child_cannot_span_of_uncovered
    (uncovered : ¬ GapCovered x height g) (A : LowerComponent (gapSegment order injective g)) :
    ¬ (A.val.spanLeft ≤ x (gapLeft word g) ∧ x (gapRight word g) ≤ A.val.spanRight) := by
  obtain ⟨p, lo, hi, noLower⟩ := exists_lower_cut_of_not_covered order uncovered
  rintro ⟨left, right⟩
  obtain ⟨s, _, a, b⟩ := A.val.spans_are_covered (left.trans lo) (hi.trans_le right)
  obtain ⟨q, atQ⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have level := (mem_belowHeight.mp s.runMem).2
  have low : height (gapRun word q) < height (gapRun word g) := by
    have bound : (gapSegment order injective q).height < (gapSegment order injective g).height := by
      rw [atQ]
      exact level
    simpa only [Segment.height, gapSegment_height] using bound
  exact (noLower q low).elim (fun high => (b.trans_eq (congrArg Segment.right atQ).symm).not_ge high)
    (fun low => low.not_ge ((congrArg Segment.left atQ).trans_le a))

private theorem uncovered_lower_port_uses_exposed_end
    (chain : CeilingContactStrip order injective g m)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (parity : ∀ t, (chain.component t).val.val.ofBelowHeight.SpanSidesOpposite)
    {t : Fin (m + 1)} {j : Fin word.length}
    (side :
      ((chain.component t).val.val.spanLeft ≤ x (gapLeft word g) ∧ j.val % 2 ≠ rightEndParity word g) ∨
      (x (gapRight word g) ≤ (chain.component t).val.val.spanRight ∧ j.val % 2 = rightEndParity word g)) :
    (chain.NeedsStart ∧ t = 0 ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.NeedsFinish ∧ t = Fin.last m ∧ j.val % 2 = (chain.phase + m) % 2) := by
  by_cases empty : m = 0
  · have only (u : Fin (m + 1)) : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
    by_cases page : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨Or.inl empty, only 0, page⟩
    · exact Or.inr ⟨Or.inl empty, only (Fin.last m), by simp only [empty, Nat.add_zero]; omega⟩
  let opposite := chain.opposite_contacts_of_child_span_parity parity
  rcases side with ⟨left, page⟩ | ⟨right, page⟩
  · have owner : t = 0 := by
      by_contra ne
      have positive : 0 < t.val := Nat.pos_of_ne_zero (fun h => ne (Fin.ext h))
      let k : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
      have atT : k.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
      exact (chain.ray k).property.2.1.1.not_ge ((chain.rightStart k).symm.trans_le (atT.symm ▸ left))
    subst t
    let k : Fin m := ⟨0, Nat.pos_of_ne_zero empty⟩
    let A := (chain.component 0).val
    have bound : A.val.spanRight ≤ x (gapRight word g) :=
      (not_le.mp (fun h => lower_child_cannot_span_of_uncovered uncovered A ⟨left, h⟩)).le
    have atR : A.val.spanRight = x (markerPoint (chain.ray k).val) := chain.leftEnd k
    have phase := child_side_phase_at_boundary checked A false ⟨left, (chain.ray k).property.2.1.1.trans_eq atR.symm, bound⟩
      (parity 0) _ atR.symm
    have contact := chain.contact_parity opposite k
    change ((chain.ray k).val.val + 2) % 2 = rightEndParity word g at phase
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at contact
    exact Or.inl ⟨Or.inr left, rfl, by omega⟩
  · have owner : t = Fin.last m := by
      by_contra ne
      let k : Fin m := ⟨t.val, lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun h => ne (Fin.ext h))⟩
      exact (chain.ray k).property.2.1.2.not_ge (right.trans_eq (chain.leftEnd k))
    subst t
    let k : Fin m := ⟨m - 1, by omega⟩
    let A := (chain.component (Fin.last m)).val
    have bound : x (gapLeft word g) ≤ A.val.spanLeft :=
      (not_le.mp (fun h => lower_child_cannot_span_of_uncovered uncovered A ⟨h, right⟩)).le
    have last : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have atL : A.val.spanLeft = x (markerPoint (chain.ray k).val) := by
      change (chain.component (Fin.last m)).val.val.spanLeft = _
      rw [← last]
      exact chain.rightStart k
    obtain ⟨s, atR⟩ := span_right_word_point order injective A.val.ofBelowHeight
    have phase := child_side_phase_at_boundary checked A true ⟨bound, atL.trans_lt (chain.ray k).property.2.1.2, right⟩
      (parity (Fin.last m)) s (atR.trans (spans_ofBelowHeight _).2)
    have sides := parity (Fin.last m) (markerPoint (chain.ray k).val) s
      (atL.symm.trans (spans_ofBelowHeight _).1.symm) atR
    have contact := chain.contact_parity opposite k
    change ((chain.ray k).val.val + 1) % 2 ≠ s.val % 2 at sides
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at contact
    exact Or.inr ⟨Or.inr right, rfl, by omega⟩

private theorem strict_lower_of_contact (checked : check (drawWord x height) = true)
    {A : CeilingContact (gapSegment order injective g)} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight) :
    p ∈ strictLowerColumns order injective g :=
  mem_strictLowerColumns.mpr ⟨own.height_le.trans_lt (mem_belowHeight.mp A.val.val.runMem).2,
    own.trans (contact_within_ceiling checked A)⟩

private theorem incidence_of_lower_port_at_retained_cut
    {j : Fin word.length} {p : Gap word}
    (leaves : ¬ RetainedCut (strictLowerColumns order injective g) j)
    (kept : RetainedCut (insert g (strictLowerColumns order injective g)) j)
    (pm : p ∈ strictLowerColumns order injective g) (inc : GapIncident p j) :
    IncidentCut (strictLowerColumns order injective g) g j ∧ portColumn g j = p := by
  have absent : g ∉ strictLowerColumns order injective g :=
    fun gm => (lt_irrefl _) (mem_strictLowerColumns.mp gm).1
  rcases inc with rfl | rfl
  · have atRoof : j.succ = g := (Finset.mem_insert.mp kept.2).resolve_right (fun mem => leaves ⟨pm, mem⟩)
    have other : j.castSucc ≠ g := fun eq => absent (eq ▸ pm)
    exact ⟨Or.inr ⟨atRoof, pm⟩, ite_eq_right other⟩
  · have atRoof : j.castSucc = g := (Finset.mem_insert.mp kept.1).resolve_right (fun mem => leaves ⟨mem, pm⟩)
    exact ⟨Or.inl ⟨atRoof, pm⟩, ite_eq_left atRoof⟩

private theorem lower_child_of_same_page_ports
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    {A B : CeilingContact (gapSegment order injective g)} {j k : Fin word.length} {p q : Gap word}
    (ownP : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (ownQ : (gapSegment order injective q).Within B.val.val.ofBelowHeight)
    (portP : GapIncident p j) (portQ : GapIncident q k)
    (external : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight)
    (atRoof : GapIncident g k) (page : j.val % 2 = k.val % 2) : A = B := by
  have endsP := uncovered_port_side checked uncovered A ownP portP (Or.inl external)
  have endsQ := uncovered_port_side checked uncovered B ownQ portQ (Or.inr atRoof)
  by_contra ne
  have different : A.val ≠ B.val := fun eq => ne (Subtype.ext eq)
  have separated := below_top_spans_separated checked different
  obtain ⟨meetsAleft, meetsAright⟩ := A.property
  obtain ⟨meetsBleft, meetsBright⟩ := B.property
  change A.val.val.spanLeft < x (gapRight word g) at meetsAleft
  change x (gapLeft word g) < A.val.val.spanRight at meetsAright
  change B.val.val.spanLeft < x (gapRight word g) at meetsBleft
  change x (gapLeft word g) < B.val.val.spanRight at meetsBright
  rcases endsP with ⟨leftA, pA⟩ | ⟨rightA, pA⟩ <;>
    rcases endsQ with ⟨leftB, pB⟩ | ⟨rightB, pB⟩ <;> omega

private theorem no_same_page_boundary_attachment
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length} (external : ¬ RetainedCut (insert g (strictLowerColumns order injective g)) j)
    (turn : IncidentCut (strictLowerColumns order injective g) g k)
    (atJ : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint j) = (gapSegment order injective g).spanRight)
    (atK : x (markerPoint k) = (gapSegment order injective g).spanLeft ∨
      x (markerPoint k) = (gapSegment order injective g).spanRight) : j.val % 2 ≠ k.val % 2 := by
  have low {p} (mem : p ∈ strictLowerColumns order injective g) : height (gapRun word p) < height (gapRun word g) := by
    simpa only [Segment.height, gapSegment_height] using (mem_strictLowerColumns.mp mem).1
  have absent : g ∉ strictLowerColumns order injective g := fun mem => (lt_irrefl _) (low mem)
  have kind := enclosing_turns_of_lower_gaps order absent (fun {_} => low) k turn
  have isTurn : (word.get k).switchWalls = false := by
    split at kind <;> rw [kind] <;> rfl
  have kept : RetainedCut (insert g (strictLowerColumns order injective g)) k := by
    rcases turn with ⟨h, mem⟩ | ⟨h, mem⟩
    · exact ⟨h.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem mem⟩
    · exact ⟨Finset.mem_insert_of_mem mem, h.symm ▸ Finset.mem_insert_self _ _⟩
  have separated : x (markerPoint k) ≠ x (markerPoint j) := fun eq =>
    external ((markerPoint_injective (stations (station_of_turn isTurn) eq)) ▸ kept)
  have phase := spanSidesOpposite_of_check order injective checked g
  intro side
  rcases atJ with jl | jr <;> rcases atK with kl | kr
  · exact separated (kl.trans jl.symm)
  · have h := phase _ _ jl kr
    change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at h
    omega
  · have h := phase _ _ kl jr
    change (k.val + 1) % 2 ≠ (j.val + 1) % 2 at h
    omega
  · exact separated (kr.trans jr.symm)

private theorem same_contact_of_overlapping_gaps
    (checked : check (drawWord x height) = true)
    {A B : CeilingContact (gapSegment order injective g)} {p q : Gap word}
    (ownP : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (ownQ : (gapSegment order injective q).Within B.val.val.ofBelowHeight)
    (overlap : GapOverlap x p q) : A = B := by
  by_contra ne
  have split := below_top_spans_separated checked (fun eq => ne (Subtype.ext eq))
  have boundsP := span_bounds ownP
  have boundsQ := span_bounds ownQ
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at boundsP boundsQ
  change A.val.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.val.spanRight at boundsP
  change B.val.val.spanLeft ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ B.val.val.spanRight at boundsQ
  unfold GapOverlap at overlap
  omega

private theorem ray_at_edge_of_contact_component
    (checked : check (drawWord x height) = true)
    (A : CeilingContact (gapSegment order injective g)) {j : Fin word.length} {p : Gap word}
    (ray : (word.get j).switchWalls = true) (inc : GapIncident p j)
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) j) :
    x (markerPoint j) = A.val.val.ofBelowHeight.spanLeft ∨ x (markerPoint j) = A.val.val.ofBelowHeight.spanRight := by
  let left := leftTunnelColumn word j
  let right := rightTunnelColumn word j
  have pEq : p = left ∨ p = right := by
    cases dir : goingRight word j.val <;> simpa [GapIncident, left, right, leftTunnelColumn, rightTunnelColumn, dir, or_comm] using inc
  obtain ⟨atLeft, atRight⟩ := adjacent_ray_gaps j ray
  have sameHeight : (gapSegment order injective left).height = (gapSegment order injective right).height := by
    obtain ⟨l, r⟩ := adjacent_ray_runs j ray
    simp only [left, right, Segment.height, gapSegment_height, l, r]
  have notBoth : ¬ ((gapSegment order injective left).Within A.val.val.ofBelowHeight ∧
      (gapSegment order injective right).Within A.val.val.ofBelowHeight) := by
    intro h
    have mem := And.intro (mem_sublevelColumns.mpr h.1) (mem_sublevelColumns.mpr h.2)
    apply leaves
    cases dir : goingRight word j.val <;> simpa [left, right, leftTunnelColumn, rightTunnelColumn, dir, RetainedCut, and_comm] using mem
  have low : A.val.val.ofBelowHeight.height < (gapSegment order injective g).height :=
    (mem_belowHeight.mp A.val.val.runMem).2
  have pLo := (span_bounds own).1
  have pHi := (span_bounds own).2
  rcases pEq with rfl | rfl
  · right
    change x (gapRight word left) ≤ A.val.val.ofBelowHeight.spanRight at pHi
    have before := (congrArg x atLeft).symm.trans_le pHi
    by_contra ne
    have inside := lt_of_le_of_ne before ne
    have childLeft := (spans_ofBelowHeight A.val.val).1.symm.trans_le pLo
    change A.val.val.spanLeft ≤ x (gapLeft word left) at childLeft
    have wide := order.gaps left
    have outside : (gapSegment order injective right).Within A.val.val.ofBelowHeight := by
      apply (A.val.contains_iff_span_overlap checked (sameHeight ▸ own.height_le.trans_lt low)).mpr
      constructor
      · exact childLeft.trans_lt (wide.trans ((congrArg x atLeft).trans_lt
          ((congrArg x atRight).symm.trans_lt (order.gaps right))))
      · exact (congrArg x atRight).trans_lt (inside.trans_eq (spans_ofBelowHeight _).2)
    exact notBoth ⟨own, outside⟩
  · left
    change A.val.val.ofBelowHeight.spanLeft ≤ x (gapLeft word right) at pLo
    have after := pLo.trans_eq (congrArg x atRight)
    by_contra ne
    have inside := lt_of_le_of_ne after (fun eq => ne eq.symm)
    have childRight := pHi.trans_eq (spans_ofBelowHeight A.val.val).2
    change x (gapRight word right) ≤ A.val.val.spanRight at childRight
    have wide := order.gaps right
    have outside : (gapSegment order injective left).Within A.val.val.ofBelowHeight := by
      apply (A.val.contains_iff_span_overlap checked (sameHeight.symm ▸ own.height_le.trans_lt low)).mpr
      constructor
      · exact ((spans_ofBelowHeight _).1.symm.trans_lt inside).trans_eq (congrArg x atLeft).symm
      · exact (order.gaps left).trans ((congrArg x atLeft).trans_lt
          ((congrArg x atRight).symm.trans_lt (wide.trans_le childRight)))
    exact notBoth ⟨outside, own⟩

theorem TerminalRayCeilingInternal.separated_child_ports_at_span_or_enclosure
    (checked : check (drawWord x height) = true)
    {enclosing : CeilingContact (gapSegment order injective g) → Gap word}
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    {A : CeilingContact (gapSegment order injective g)} {j : Fin word.length} {p : Gap word}
    (own : (gapSegment order injective p).Within A.val.val.ofBelowHeight)
    (inc : GapIncident p j)
    (leaves : ¬ RetainedCut (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) j)
    (used : UsesPage (sublevelColumns (order := order) (injective := injective) A.val.val.ofBelowHeight) (j.val % 2)) :
    (x (markerPoint j) = A.val.val.ofBelowHeight.spanLeft ∨ x (markerPoint j) = A.val.val.ofBelowHeight.spanRight) ∨
      enclosing A = p := by
  by_cases atEnclosure : enclosing A = p
  · exact Or.inr atEnclosure
  left
  cases kind : (word.get j).switchWalls
  · have pm := strict_lower_of_contact checked own
    have ends : x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight := by
      by_cases kept : RetainedCut (insert g (strictLowerColumns order injective g)) j
      · have notLower : ¬ RetainedCut (strictLowerColumns order injective g) j := by
          intro both
          have ov := RayStationStack.incident_gaps_overlap_of_turn order kind
          apply leaves
          rcases inc with rfl | rfl
          · obtain ⟨B, atB⟩ := exists_contact_of_mem_strictLowerColumns checked both.2
            have eq := same_contact_of_overlapping_gaps checked own atB ov
            exact ⟨mem_sublevelColumns.mpr own, mem_sublevelColumns.mpr (eq.symm ▸ atB)⟩
          · obtain ⟨B, atB⟩ := exists_contact_of_mem_strictLowerColumns checked both.1
            have eq := same_contact_of_overlapping_gaps checked own atB ov.symm
            exact ⟨mem_sublevelColumns.mpr (eq.symm ▸ atB), mem_sublevelColumns.mpr own⟩
        obtain ⟨cut, atP⟩ := incidence_of_lower_port_at_retained_cut notLower kept pm inc
        rcases attaching cut with boundary | ⟨B, tag, owns⟩ | ⟨B, owns, unused, _⟩
        · exact boundary
        · have eq := same_contact_of_overlapping_gaps checked own (atP ▸ owns) ⟨order.gaps p, order.gaps p⟩
          exact (atEnclosure (eq.symm ▸ tag.trans atP)).elim
        · have eq := same_contact_of_overlapping_gaps checked own (atP ▸ owns) ⟨order.gaps p, order.gaps p⟩
          exact (unused (eq ▸ used)).elim
      · have ne : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ (mem_strictLowerColumns.mp pm).1)
        exact boundary kept inc (Finset.mem_insert_of_mem pm) ne (used.of_subset (fun _ hp =>
          Finset.mem_insert_of_mem (strict_lower_of_contact checked (A := A) (mem_sublevelColumns.mp hp))))
    obtain ⟨outerL, outerR⟩ := (contact_within_ceiling checked A).span_nested
    obtain ⟨innerL, innerR⟩ := span_bounds own
    change A.val.val.ofBelowHeight.spanLeft ≤ x (gapLeft word p) at innerL
    change x (gapRight word p) ≤ A.val.val.ofBelowHeight.spanRight at innerR
    have wide := order.gaps p
    rcases ends with left | right <;> rcases marker_at_end_of_incident_gap (x := x) inc with l | r
    · exact Or.inl (by omega)
    · omega
    · omega
    · exact Or.inr (by omega)
  · exact ray_at_edge_of_contact_component checked A kind inc own leaves

theorem TerminalRayCeilingInternal.uncovered_order_with_separated_strips
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (uncovered : ¬ GapCovered x height g)
    (nonempty : Nonempty (CeilingContact (gapSegment order injective g)))
    {enclosing : CeilingContact (gapSegment order injective g) → Gap word}
    (attaching : AttachingPortsCompatible order injective g (strictLowerColumns order injective g)
      (fun A : CeilingContact (gapSegment order injective g) => A.val.val.ofBelowHeight) enclosing)
    (boundary : LowerPortsAtSpanEnds (x := x) (insert g (strictLowerColumns order injective g)) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    (children : ∀ A : CeilingContact (gapSegment order injective g),
      ∃ out : SublevelWallOrder order injective first A.val.val.ofBelowHeight,
        out.Encloses (enclosing A)) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.Encloses g := by
  let lower := strictLowerColumns order injective g
  let columns := insert g lower
  have absent : g ∉ lower := fun mem => (lt_irrefl _) (mem_strictLowerColumns.mp mem).1
  have higher {p} (mem : p ∈ lower) : p ≠ g := fun eq => absent (eq ▸ mem)
  have parity (A : CeilingContact (gapSegment order injective g)) : A.val.val.ofBelowHeight.SpanSidesOpposite := by
    obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 A.val.val.ofBelowHeight
    exact eq ▸ spanSidesOpposite_of_check order injective checked q
  obtain ⟨n, ⟨strips⟩⟩ := exists_separated_ceiling_strips stations checked nonempty
  choose child encloses using children
  apply SublevelWallOrder.enclose_uncovered_strips stations checked uncovered strips parity child
  · rintro i j p t leaves inc owns ⟨k, side⟩
    have used : UsesPage (strips.chain i).lowerColumns (j.val % 2) :=
      ⟨_, (strips.chain i).retained_contact k, side⟩
    let A := (strips.chain i).component t
    have own : (gapSegment order injective p).Within A.val.val.ofBelowHeight := owns
    have pm := strict_lower_of_contact checked own
    have location : (x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) ∨ GapIncident g j := by
      by_cases kept : RetainedCut columns j
      · obtain ⟨atRoof, _⟩ := incidence_of_lower_port_at_retained_cut leaves kept pm inc
        exact Or.inr ((atRoof.imp And.left And.left).imp Eq.symm Eq.symm)
      · exact Or.inl (boundary kept inc (Finset.mem_insert_of_mem pm) (higher pm)
          (used.of_subset (fun p hp => by
            obtain ⟨u, owns⟩ := (strips.chain i).mem_lowerColumns.mp hp
            exact Finset.mem_insert_of_mem (strict_lower_of_contact checked
              (A := (strips.chain i).component u) owns))))
    exact uncovered_lower_port_uses_exposed_end (strips.chain i) checked uncovered
      (fun k => parity ((strips.chain i).component k)) (uncovered_port_side checked uncovered A own inc location)
  · intro k j p turn outside inc pm side
    have kept : RetainedCut columns k := by
      rcases turn with ⟨eq, other⟩ | ⟨eq, other⟩
      · exact ⟨eq.symm ▸ Finset.mem_insert_self g lower, Finset.mem_insert_of_mem other⟩
      · exact ⟨Finset.mem_insert_of_mem other, eq.symm ▸ Finset.mem_insert_self g lower⟩
    have ex := boundary outside inc (Finset.mem_insert_of_mem pm) (higher pm) ⟨k, kept, side⟩
    rcases attaching turn with atSpan | ⟨A, atPort, own⟩ | ⟨_, _, _, fit⟩
    · exact (no_same_page_boundary_attachment stations checked outside turn ex atSpan side.symm).elim
    · obtain ⟨B, whereP⟩ := exists_contact_of_mem_strictLowerColumns checked pm
      have portAt : GapIncident (portColumn g k) k := by
        unfold portColumn
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      have aligned : B = A := lower_child_of_same_page_ports checked uncovered whereP own inc portAt ex
        ((turn.imp And.left And.left).imp Eq.symm Eq.symm) side.symm
      rw [aligned] at whereP
      by_cases eq : p = portColumn g k
      · exact Or.inl eq
      · have inside := (encloses A).inside whereP (fun same => eq (same.trans atPort))
        rw [atPort] at inside
        exact Or.inr (Or.inr ⟨A, whereP, own, inside⟩)
    · exact (fit outside inc pm side).imp_right Or.inl

theorem TerminalRayCeilingInternal.covered_order_with_compatible_attaching_ports
    (chain : CoveredCeilingChain order injective g m)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {enclosing : Fin (m + 1) → Gap word}
    (attaching : AttachingPortsCompatible order injective g chain.lowerColumns
      (fun t => (chain.component t).val.val.ofBelowHeight) enclosing)
    (atEnds : LowerPortsAtSpanEnds (x := x) (insert g chain.lowerColumns) g
      (gapSegment order injective g).spanLeft (gapSegment order injective g).spanRight)
    (children : ∀ t, (chain.partition first stations checked
      (chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked))).ChildOrder height t)
    (enclosures : ∀ t {p},
      p ∈ (chain.partition first stations checked
        (chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked))).part t →
      p ≠ enclosing t →
      InsideTunnel (coordinateInterval (children t).order.coord p)
        (coordinateInterval (children t).order.coord (enclosing t))) :
    ∃ layout : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord q)) ∧
      (∀ {j p}, ¬ RetainedCut (insert g chain.lowerColumns) j → GapIncident p j →
        p ∈ insert g chain.lowerColumns → ∀ a, layout.Exposed (j.val % 2) (a, p)) ∧
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval layout.coord p) (coordinateInterval layout.coord g) := by
  let opposite := chain.opposite_contacts_of_child_span_parity (child_span_sides chain checked)
  let part := chain.partition first stations checked opposite
  let ports : Set (Nat × Wall word.length) := {tag | ∃ j : Fin word.length,
    ¬ RetainedCut (insert g chain.lowerColumns) j ∧ GapIncident tag.2.2 j ∧
      tag.2.2 ∈ insert g chain.lowerColumns ∧ j.val % 2 = tag.1 ∧
      UsesPage (insert g chain.lowerColumns) (j.val % 2)}
  have active {side p} (tag : (side, p) ∈ ports) : p.2 ∈ insert g chain.lowerColumns :=
    tag.choose_spec.2.2.1
  have portEnds {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns) :
      (NeedsStart chain ∧ chain.Owns 0 p.2 ∧ side = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed side p) ∨
      (NeedsFinish chain ∧ chain.Owns (Fin.last m) p.2 ∧ side = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed side p) := by
    obtain ⟨j, leaves, incident, col, rfl, used⟩ := tag
    have exposed {t : Fin (m + 1)} (own : chain.Owns t p.2) : (children t).order.Exposed (j.val % 2) p := by
      apply (children t).exposed j _ ((chain.mem_partition_part stations checked opposite).mpr own) incident p.1
      intro kept
      exact leaves ⟨Finset.mem_insert_of_mem (part.mem_part.mp kept.1).1,
        Finset.mem_insert_of_mem (part.mem_part.mp kept.2).1⟩
    rcases boundary_port_uses_end_child chain checked incident mem
      (atEnds leaves incident col (ne_roof_of_lower chain checked mem) used)
      with ⟨need, own, side⟩ | ⟨need, own, side⟩
    · exact Or.inl ⟨need, own, side, exposed own⟩
    · exact Or.inr ⟨need, own, side, exposed own⟩
  have differentPage {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      {k : Fin word.length} (attaches : IncidentCut chain.lowerColumns g k)
      (atRoof : x (markerPoint k) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint k) = (gapSegment order injective g).spanRight) : k.val % 2 ≠ side := by
    obtain ⟨j, leaves, incident, col, rfl, used⟩ := tag
    intro same
    have kept : RetainedCut (insert g chain.lowerColumns) k := by
      rcases attaches with ⟨h, m⟩ | ⟨h, m⟩
      · exact ⟨h.symm ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem m⟩
      · exact ⟨Finset.mem_insert_of_mem m, h.symm ▸ Finset.mem_insert_self _ _⟩
    have distinct := fun eq : k = j => leaves (eq ▸ kept)
    have turn : (word.get k).switchWalls = false := by
      apply Bool.eq_false_iff.mpr
      intro ray
      have level := congrArg height (ray_same_run k ray)
      have lower {q : Gap word} (mem : q ∈ chain.lowerColumns) :
          height (gapRun word q) < height (gapRun word g) := by
        simpa only [Segment.height, gapSegment_height] using
          ((chain.mem_lowerColumns_iff_within checked).mp mem).1
      rcases attaches with ⟨h, m⟩ | ⟨h, m⟩
      · exact (lower m).ne (level.symm.trans (congrArg (height ∘ gapRun word) h))
      · exact (lower m).ne (level.trans (congrArg (height ∘ gapRun word) h))
    have separate : x (markerPoint k) ≠ x (markerPoint j) := fun eq =>
      distinct (markerPoint_injective (stations (station_of_turn turn) eq))
    have roof := spanSidesOpposite_of_check order injective checked g
    rcases atRoof with l | r <;>
      rcases atEnds leaves incident col (ne_roof_of_lower chain checked mem) used with start | finish
    · exact separate (l.trans start.symm)
    · have phase := roof _ _ l finish
      change (k.val + 1) % 2 ≠ (j.val + 1) % 2 at phase
      omega
    · have phase := roof _ _ start r
      change (j.val + 1) % 2 ≠ (k.val + 1) % 2 at phase
      omega
    · exact separate (r.trans finish.symm)
  have turnEnds (k) (inc : IncidentCut chain.lowerColumns g k) :=
    turn_ports_at_needed_ends chain stations checked (child_span_sides chain checked) inc
  have compatible {side p} (tag : (side, p) ∈ ports) (mem : p.2 ∈ chain.lowerColumns)
      (k) (inc : IncidentCut chain.lowerColumns g k) (samePage : k.val % 2 = side) :
      ∃ t, chain.Owns t p.2 ∧ chain.Owns t (portColumn g k) ∧
        (children t).order.coord (false, portColumn g k) ≤ (children t).order.coord p ∧
        (children t).order.coord p ≤ (children t).order.coord (true, portColumn g k) := by
    have location {u} (portOwn : chain.Owns u (portColumn g k)) : chain.Owns u p.2 := by
      rcases turnEnds k inc with ⟨needLeft, left, lp⟩ | ⟨needRight, right, rp⟩ <;>
        rcases portEnds tag mem with ⟨atStart, l, pageL, _⟩ | ⟨atFinish, r, pageR, _⟩
      · exact (chain.owns_unique checked left portOwn) ▸ l
      · have even := even_contacts_of_both_ends chain checked needLeft atFinish
        omega
      · have even := even_contacts_of_both_ends chain checked atStart needRight
        omega
      · exact (chain.owns_unique checked right portOwn) ▸ r
    have member {t p} (own : chain.Owns t p) : p ∈ part.part t :=
      (chain.mem_partition_part stations checked opposite).mpr own
    rcases attaching inc with atRoof | ⟨u, atPort, portOwn⟩ | ⟨u, portOwn, _, fit⟩
    · exact (differentPage tag mem inc atRoof samePage).elim
    · have owns := location portOwn
      refine ⟨u, owns, portOwn, wall_inside_closed_tunnel (children u).order (member owns) ?_ p.1⟩
      by_cases eq : p.2 = portColumn g k
      · exact Or.inl eq
      · have contains := enclosures u (member owns) (fun same => eq (same.trans atPort))
        rw [atPort] at contains
        exact Or.inr contains
    · have owns := location portOwn
      refine ⟨u, owns, portOwn, wall_inside_closed_tunnel (children u).order (member owns) ?_ p.1⟩
      obtain ⟨j, leaves, incident, _, rfl, _⟩ := tag
      exact (fit leaves incident mem samePage).imp_right (fun h =>
        (children u).contains (member owns) (member portOwn) h.1 h.2)
  have strip := exists_order_with_needed_ends chain first checked
  obtain ⟨layout, contains, exposed, enclosed⟩ := chain.exists_wall_order_with_outermost_ceiling_of_end_order
    stations checked strip opposite children
    turnEnds ports (fun {_ _} => active) (fun {_ _} => portEnds) (fun {_ _} => compatible)
  refine ⟨layout, contains, ?_, enclosed⟩
  intro j p leaves incident mem a
  by_cases used : UsesPage (insert g chain.lowerColumns) (j.val % 2)
  · exact exposed (j.val % 2) (a, p) ⟨j, leaves, incident, mem, rfl, used⟩
  · exact layout.exposed_of_unused_page used _

/-- A component decomposed by covered ceilings whose attaching turns
meet a span endpoint at each level above the turn-only leaves. -/
inductive CoveredDecompositionWithBoundaryTurns (order : WordDrawingOrder x height) (injective : Function.Injective height) :
    Gap word → Prop where
  | turns {g : Gap word}
      (retained : ∀ j : Fin word.length,
        (gapSegment order injective j.castSucc).Within (gapSegment order injective g) →
        (gapSegment order injective j.succ).Within (gapSegment order injective g) →
        (word.get j).switchWalls = false) :
      CoveredDecompositionWithBoundaryTurns order injective g
  | covered {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)
      (cover : GapCovered x height g)
      (attaching : ∀ {j}, IncidentCut chain.lowerColumns g j →
        x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
          x (markerPoint j) = (gapSegment order injective g).spanRight)
      (children : ∀ (t : Fin (m + 1)) (q : Gap word),
        gapSegment order injective q = (chain.component t).val.val.ofBelowHeight →
        CoveredDecompositionWithBoundaryTurns order injective q) :
      CoveredDecompositionWithBoundaryTurns order injective g

/-- A turn-only component can enclose its lower gaps. Exterior cuts at
its root and cuts on a page without retained links are exposed regardless
of their abscissas. -/
theorem SublevelWallOrder.exists_of_internal_turns_enclosing_root
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ j, RetainedCut
      (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j →
      (word.get j).switchWalls = false)
    (ports : ∀ {j p}, ¬ RetainedCut
      (sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)) j →
      GapIncident p j → (gapSegment order injective p).Within (gapSegment order injective g) →
      p ≠ g →
      UsesPage (sublevelColumns (order := order) (injective := injective)
        (gapSegment order injective g)) (j.val % 2) →
      x (markerPoint j) = (gapSegment order injective g).spanLeft ∨
        x (markerPoint j) = (gapSegment order injective g).spanRight) :
    ∃ out : SublevelWallOrder order injective first (gapSegment order injective g), out.RootEnclosed := by
  let root := gapSegment order injective g
  let cols := sublevelColumns (order := order) (injective := injective) root
  let leaves (j : Fin word.length) := ¬ RetainedCut cols j ∧ ¬ GapIncident g j ∧
    UsesPage cols (j.val % 2)
  have member {p : Gap word} : p ∈ cols ↔ (gapSegment order injective p).Within root :=
    mem_sublevelColumns
  have rootMem : g ∈ cols := member.mpr (Within.refl _)
  have none : raysWithin order injective root = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j present
    obtain ⟨ray, left, right⟩ := mem_raysWithin.mp present
    exact Bool.false_ne_true ((onlyTurns j ⟨member.mpr left, member.mpr right⟩).symm.trans ray)
  obtain ⟨v, uniform⟩ := exists_rightEndParity_of_no_internal_rays order injective checked root none
  have maxHeight : ∀ {p}, some g = some p → ∀ a ∈ cols, a ≠ p →
      height (gapRun word a) < height (gapRun word p) := by
    rintro p same a am ne
    obtain rfl := Option.some.inj same
    have own := member.mp am
    have lt := lt_of_le_of_ne own.height_le (fun eq =>
      ne (gapSegment_injective order injective (own.eq_of_height_eq checked eq)))
    simpa only [root, Segment.height, gapSegment_height] using lt
  obtain ⟨forest, contains, maximal⟩ := exists_turn_forest_of_ports_at_span_ends_with_maximum
    (leaves := leaves) order injective stations checked onlyTurns (fun _ h => h.1)
      (fun _ pm => uniform _ (member.mp pm)) (some g) maxHeight (by
        intro j p active pm inc
        have ends := ports active.1 inc (member.mp pm) (fun eq => active.2.1 (eq ▸ inc)) active.2.2
        have ⟨lo, hi⟩ := span_bounds (member.mp pm)
        change root.spanLeft ≤ x (gapLeft word p) at lo
        change x (gapRight word p) ≤ root.spanRight at hi
        have wide := order.gaps p
        constructor
        · intro atP q qm
          have edge : x (markerPoint j) = root.spanLeft := ends.resolve_right (fun atRight => by
            change x (markerPoint j) = root.spanRight at atRight
            have atX := congrArg x atP
            omega)
          exact edge.trans_le (span_bounds (member.mp qm)).1
        · intro atP q qm
          have edge : x (markerPoint j) = root.spanRight := ends.resolve_left (fun atLeft => by
            change x (markerPoint j) = root.spanLeft at atLeft
            have atX := congrArg x atP
            omega)
          exact (span_bounds (member.mp qm)).2.trans edge.symm.le)
  obtain ⟨walls, nest, free, compare⟩ :=
    contains.exists_wall_order_preserving_forest (first := first) onlyTurns (fun _ h => h.1)
  have enclosure (p) (pm : p ∈ cols) (ne : p ≠ g) :=
    compare (maximal rfl rootMem pm ne)
  refine ⟨⟨walls, fun pm qm ov low => nest (member.mpr pm) (member.mpr qm) ov low, ?_⟩, ?_⟩
  · intro j p outside inc own a
    by_cases eq : p = g
    · subst p
      exact walls.exposed_of_enclosing rootMem enclosure _ _
    have notRoot : ¬ GapIncident g j := by
      intro rootInc
      apply outside
      rcases inc with rfl | rfl <;> rcases rootInc with rfl | rfl
      · exact (eq rfl).elim
      · exact ⟨member.mpr own, rootMem⟩
      · exact ⟨rootMem, member.mpr own⟩
      · exact (eq rfl).elim
    by_cases active : UsesPage cols (j.val % 2)
    · exact free j ⟨outside, notRoot, active⟩ inc (member.mpr own) a
    · exact walls.exposed_of_unused_page active _
  · intro q p rootEq pm ne
    have eq := gapSegment_injective order injective rootEq
    subst q
    exact enclosure p (member.mpr pm) ne

/-- A sole lower sublevel can be enclosed when its ports are exposed
and every port that stays exterior fits in the corresponding attaching
tunnel. The attaching turns may lie inside the span on used pages. -/
structure CeilingOverSingleBase (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (g base enclosing : Gap word) : Prop where
  below : (gapSegment order injective base).height < (gapSegment order injective g).height
  columns : insert g (sublevelColumns (order := order) (injective := injective)
      (gapSegment order injective base)) =
    sublevelColumns (order := order) (injective := injective) (gapSegment order injective g)
  portsFit : ExteriorPortsFit (sublevelColumns (order := order) (injective := injective)
    (gapSegment order injective base)) g (FitsInBase order injective base enclosing)


end

end MapFolding.ComponentAssembly
