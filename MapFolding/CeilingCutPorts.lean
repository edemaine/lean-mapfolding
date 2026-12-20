import MapFolding.CeilingCutChains

/-! Geometric port positions and folded-side parity for the open chains
below an uncovered ceiling. These conditions supply a local assembly
certificate when the lower children have no retained internal cuts. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

namespace CeilingSideChain

variable {blocks} {cut : CeilingCut x g} {onLeft : Bool} {n : Nat}
variable (chain : CeilingSideChain order injective cut onLeft n)

/-- A cut that leaves a child inside the ceiling aligns with the
contact to the next child on that side. -/
theorem leaving_cut_inside_ceiling_contact
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {k : Fin (n + 1)} {j : Fin word.length} {p : Gap word}
    (port : GapIncident p j) (own : chain.Owns k p)
    (withinPort : InGap x (markerPoint j) g)
    (leaves : ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    ∃ t : Fin n, (word.get j).switchWalls = true ∧ x (markerPoint j) = x (markerPoint (chain.ray t).val) ∧
      ((k = t.castSucc ∧ p = leftTunnelColumn word j) ∨ (k = t.succ ∧ p = rightTunnelColumn word j)) := by
  have bound := chain.owner_bounds own
  change x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g) at withinPort
  have kept (q : Gap word) (inc : GapIncident q j) : q ∈ chain.columns := by
    have atQ := marker_at_end_of_incident_gap (x := x) inc
    have width := order.gaps q
    have ov : GapOverlap x q g := by unfold GapOverlap; rcases atQ with left | right <;> omega
    have ne : q ≠ g := by
      intro eq
      subst q
      exact atQ.elim withinPort.1.ne' withinPort.2.ne
    have qm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps ov).symm)
    have low := highest q qm ne
    have physical : if onLeft then x (gapRight word q) ≤ cut.left else cut.left < x (gapLeft word q) := by
      have pSide := (chain.component k).property
      have atP := marker_at_end_of_incident_gap (x := x) port
      have wp := order.gaps p
      cases onLeft
      · have late : cut.left < x (markerPoint j) := by
          change cut.left < (chain.component k).spanLeft at pSide
          rcases atP with pLeft | pRight <;> omega
        refine (cut.excludes q ne).resolve_left (fun left => ?_)
        rcases atQ with qLeft | qRight <;> omega
      · have early : x (markerPoint j) ≤ cut.left := by
          change (chain.component k).spanRight ≤ cut.left at pSide
          rcases atP with pLeft | pRight <;> omega
        refine (cut.excludes q ne).resolve_right (fun right => ?_)
        rcases atQ with qLeft | qRight <;> omega
    refine (chain.mem_columns_iff_within_side checked).mpr ⟨?_, ?_, physical⟩
    · simpa only [Segment.height, gapSegment_height] using low
    · apply Within.of_overlap
      · simpa only [Segment.height, gapSegment_height] using low.le
      · exact ov
  have lm := kept j.castSucc (Or.inl rfl)
  have rm := kept j.succ (Or.inr rfl)
  have distinct : chain.index j.castSucc ≠ chain.index j.succ := by
    intro eq
    rcases port with rfl | rfl
    · have atK := (chain.index_eq_iff_owns checked lm).mpr own
      exact leaves ⟨own, (chain.index_eq_iff_owns checked rm).mp (eq.symm.trans atK)⟩
    · have atK := (chain.index_eq_iff_owns checked rm).mpr own
      exact leaves ⟨(chain.index_eq_iff_owns checked lm).mp (eq.trans atK), own⟩
  obtain ⟨t, ray, left, right, aligned⟩ := chain.contact_of_retained_cut checked ⟨lm, rm⟩ distinct
  have atPort : p = leftTunnelColumn word j ∨ p = rightTunnelColumn word j := by
    cases dir : goingRight word j.val <;>
      simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact port | exact port.symm
  have index := (chain.index_eq_iff_owns checked (chain.mem_columns.mpr ⟨k, own⟩)).mpr own
  refine ⟨t, ray, aligned, ?_⟩
  rcases atPort with eq | eq
  · exact Or.inl ⟨index.symm.trans (eq.symm ▸ left), eq⟩
  · exact Or.inr ⟨index.symm.trans (eq.symm ▸ right), eq⟩

/-- A leaving cut inside the ceiling is at an endpoint of the child's span. -/
theorem leaving_cut_inside_ceiling_at_span_end
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {k : Fin (n + 1)} {j : Fin word.length} {p : Gap word}
    (port : GapIncident p j) (own : chain.Owns k p)
    (withinPort : InGap x (markerPoint j) g)
    (leaves : ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    x (markerPoint j) = (chain.component k).spanLeft ∨ x (markerPoint j) = (chain.component k).spanRight := by
  obtain ⟨t, _, atRay, same | same⟩ := chain.leaving_cut_inside_ceiling_contact
    checked gm highest port own withinPort leaves
  · exact Or.inr (atRay.trans (same.1 ▸ chain.leftEnd t).symm)
  · exact Or.inl (atRay.trans (same.1 ▸ chain.rightStart t).symm)

/-- Every leaving cut of an interior child is at one of its two ray
contacts. Both incident gaps stay on this side of the empty cut. -/
theorem interior_leaving_cut_at_span_end
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {k : Fin (n + 1)} (after : 0 < k.val) (before : k.val < n)
    {j : Fin word.length} {p : Gap word} (port : GapIncident p j) (own : chain.Owns k p)
    (leaves : ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    x (markerPoint j) = (chain.component k).spanLeft ∨ x (markerPoint j) = (chain.component k).spanRight := by
  let l : Fin n := ⟨k.val - 1, by omega⟩
  let r : Fin n := ⟨k.val, before⟩
  have atLeft : l.succ = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
  have atRight : r.castSucc = k := rfl
  have start := chain.rightStart l
  have finish := chain.leftEnd r
  rw [atLeft] at start
  rw [atRight] at finish
  have bound := chain.owner_bounds own
  have withinPort : x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g) := by
    have endAt := marker_at_end_of_incident_gap (x := x) port
    have insideLeft := (chain.ray l).property.2.1.1
    have insideRight := (chain.ray r).property.2.1.2
    rw [← start] at insideLeft
    rw [← finish] at insideRight
    have width := order.gaps p
    rcases endAt with left | right <;> omega
  exact chain.leaving_cut_inside_ceiling_at_span_end checked gm highest port own withinPort leaves

private theorem word_endpoint_on_side (chain : CeilingSideChain order injective cut onLeft n)
    {k : Fin (n + 1)} {p : Gap word} {s : WordPoint word} (own : chain.Owns k p)
    (endpoint : s = p.castSucc ∨ s = p.succ) : x s ≤ cut.left ↔ onLeft = true := by
  have bounds := chain.owner_bounds own
  have side := (chain.component k).property
  have width := order.gaps p
  have pBounds : x (gapLeft word p) ≤ x s ∧ x s ≤ x (gapRight word p) := by
    rcases endpoint with rfl | rfl <;> cases dir : goingRight word p.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width ⊢ <;> omega
  cases onLeft
  · exact ⟨fun hl => (side.not_ge (bounds.1.trans (pBounds.1.trans hl))).elim, Bool.noConfusion⟩
  · exact ⟨fun _ => rfl, fun _ => pBounds.2.trans (bounds.2.trans side)⟩

private theorem not_both_terminals (chain : CeilingSideChain order injective cut onLeft n)
    (k : Fin (n + 1)) : ¬ (chain.Owns k 0 ∧ chain.Owns k (Fin.last word.length)) := by
  rintro ⟨first, last⟩
  have start := chain.word_endpoint_on_side first (Or.inl rfl)
  have finish := chain.word_endpoint_on_side last (Or.inr rfl)
  have same := start.trans finish.symm
  change (x 0 ≤ cut.left ↔ x (Fin.last (word.length + 1)) ≤ cut.left) at same
  have atStart := cut.word_point_le_iff order 0
  have atFinish := cut.word_point_le_iff order (Fin.last (word.length + 1))
  change (x 0 ≤ cut.left ↔ if goingRight word g.val then 0 ≤ g.val else g.val < 0) at atStart
  change (x (Fin.last (word.length + 1)) ≤ cut.left ↔
    if goingRight word g.val then word.length + 1 ≤ g.val else g.val < word.length + 1) at atFinish
  have bit := atStart.symm.trans (same.trans atFinish)
  cases dir : goingRight word g.val <;> simp [dir, g.isLt, g.isLt.not_ge] at bit

private theorem endpoint_cuts_of_nonterminal {p : Gap word} (start : p ≠ 0)
    (finish : p ≠ Fin.last word.length) :
    (∃ j : Fin word.length, GapIncident p j ∧ markerPoint j = gapLeft word p) ∧
      (∃ j : Fin word.length, GapIncident p j ∧ markerPoint j = gapRight word p) := by
  have first : 0 < p.val := Nat.pos_of_ne_zero (fun eq => start (Fin.ext eq))
  have last : p.val < word.length := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => finish (Fin.ext eq))
  let prev : Fin word.length := ⟨p.val - 1, by omega⟩
  let next : Fin word.length := ⟨p.val, last⟩
  have fromPrev : prev.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  have atPrev : markerPoint prev = p.castSucc := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  cases dir : goingRight word p.val <;> simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨⟨next, Or.inl rfl, rfl⟩, ⟨prev, Or.inr fromPrev.symm, atPrev⟩⟩
  · exact ⟨⟨prev, Or.inr fromPrev.symm, atPrev⟩, ⟨next, Or.inl rfl, rfl⟩⟩

/-- With no retained cuts, every nonterminal gap of an interior child
extends between its two contacts. -/
theorem nonterminal_gap_spans_interior_child
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {k : Fin (n + 1)} (after : 0 < k.val) (before : k.val < n)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    {p : Gap word} (own : chain.Owns k p) (start : p ≠ 0) (finish : p ≠ Fin.last word.length) :
    x (gapLeft word p) = (chain.component k).spanLeft ∧
      x (gapRight word p) = (chain.component k).spanRight := by
  obtain ⟨⟨j, leftPort, leftEnd⟩, ⟨l, rightPort, rightEnd⟩⟩ := endpoint_cuts_of_nonterminal start finish
  have left := chain.interior_leaving_cut_at_span_end checked gm highest after before leftPort own (noCut j)
  have right := chain.interior_leaving_cut_at_span_end checked gm highest after before rightPort own (noCut l)
  rw [leftEnd] at left
  rw [rightEnd] at right
  have spanWidth : (chain.component k).spanLeft < (chain.component k).spanRight :=
    chain.component_span_nonempty checked k
  have wide := order.gaps p
  omega

/-- An interior child with no retained cuts has a spanning gap. The
two word endpoints lie on different sides of the empty cut, so at
most one terminal gap belongs to this child. -/
theorem interior_child_has_spanning_gap_of_no_cuts
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {k : Fin (n + 1)} (after : 0 < k.val) (before : k.val < n)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    ∃ p : Gap word, chain.Owns k p ∧ x (gapLeft word p) = (chain.component k).spanLeft ∧
      x (gapRight word p) = (chain.component k).spanRight := by
  by_contra none
  have onlyTerminal {p : Gap word} (own : chain.Owns k p) : p = 0 ∨ p = Fin.last word.length := by
    by_contra! neither
    exact none ⟨p, own, chain.nonterminal_gap_spans_interior_child checked gm highest after before noCut
      own neither.1 neither.2⟩
  let l : Fin n := ⟨k.val - 1, by omega⟩
  let r : Fin n := ⟨k.val, before⟩
  have atK : l.succ = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
  let p := rightTunnelColumn word (chain.ray l).val
  let q := leftTunnelColumn word (chain.ray r).val
  have pOwn : chain.Owns k p := atK ▸ chain.rightPort l
  have qOwn : chain.Owns k q := chain.leftPort r
  have eq : p = q := by
    have terminals := chain.not_both_terminals k
    rcases onlyTerminal pOwn with head | tail <;> rcases onlyTerminal qOwn with head' | tail'
    · exact head.trans head'.symm
    · exact (terminals ⟨head ▸ pOwn, tail' ▸ qOwn⟩).elim
    · exact (terminals ⟨head' ▸ qOwn, tail ▸ pOwn⟩).elim
    · exact tail.trans tail'.symm
  have lo := congrArg x (adjacent_ray_gaps (chain.ray l).val (chain.ray l).property.1).2
  have hi := congrArg x (adjacent_ray_gaps (chain.ray r).val (chain.ray r).property.1).1
  have left := (chain.rightStart l).symm
  rw [atK] at left
  exact none ⟨p, pOwn, lo.trans left, eq.symm ▸ hi.trans (chain.leftEnd r).symm⟩

/-- A spanning gap of the interior child fixes the opposite folded
sides of its two neighboring contacts. -/
theorem opposite_contacts_of_spanning_child
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    {j k : Fin n} (next : j.val + 1 = k.val) {p : Gap word}
    (left : x (gapLeft word p) = (chain.component j.succ).spanLeft)
    (right : x (gapRight word p) = (chain.component j.succ).spanRight) :
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := by
  have eq : j.succ = k.castSucc := Fin.ext next
  rw [chain.rightStart j] at left
  rw [eq, chain.leftEnd k] at right
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked left right

/-- A nonterminal port reaching the left ceiling endpoint spans to
the other end of a cut-free first child. -/
theorem left_end_port_spans_of_no_cuts (chain : CeilingSideChain order injective cut true n)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns 0 j.castSucc ∧ chain.Owns 0 j.succ))
    {p : Gap word} (pm : p ∈ chain.columns) (first : p ≠ 0) (last : p ≠ Fin.last word.length)
    (atCeiling : x (gapLeft word p) = x (gapLeft word g)) :
    chain.Owns 0 p ∧ x (gapRight word p) = (chain.component 0).spanRight := by
  obtain ⟨k, own⟩ := chain.mem_columns.mp pm
  have start := (chain.owner_at_ceiling_end checked own).1 atCeiling.le
  subst k
  obtain ⟨_, ⟨j, port, endPoint⟩⟩ := endpoint_cuts_of_nonterminal first last
  have side := ((chain.mem_columns_iff_within_side checked).mp pm).2.2
  change x (gapRight word p) ≤ cut.left at side
  have lo := atCeiling.symm.trans_lt (order.gaps p)
  have hi := side.trans_lt cut.inside.2
  have boundary := chain.leaving_cut_inside_ceiling_at_span_end checked gm highest port own
    (show InGap x (markerPoint j) g by rw [InGap, endPoint]; exact ⟨lo, hi⟩) (noCut j)
  rw [endPoint] at boundary
  exact ⟨own, boundary.resolve_left (fun h => (order.gaps p).not_ge (h ▸ (chain.owner_bounds own).1))⟩

/-- The right-side version of the nonterminal port spanning property. -/
theorem right_end_port_spans_of_no_cuts (chain : CeilingSideChain order injective cut false n)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns (Fin.last n) j.castSucc ∧ chain.Owns (Fin.last n) j.succ))
    {p : Gap word} (pm : p ∈ chain.columns) (first : p ≠ 0) (last : p ≠ Fin.last word.length)
    (atCeiling : x (gapRight word p) = x (gapRight word g)) :
    chain.Owns (Fin.last n) p ∧ x (gapLeft word p) = (chain.component (Fin.last n)).spanLeft := by
  obtain ⟨k, own⟩ := chain.mem_columns.mp pm
  have finish := (chain.owner_at_ceiling_end checked own).2 atCeiling.symm.le
  subst k
  obtain ⟨⟨j, port, endPoint⟩, _⟩ := endpoint_cuts_of_nonterminal first last
  have side := ((chain.mem_columns_iff_within_side checked).mp pm).2.2
  change cut.left < x (gapLeft word p) at side
  have lo := cut.inside.1.trans_lt side
  have hi := (order.gaps p).trans_eq atCeiling
  have boundary := chain.leaving_cut_inside_ceiling_at_span_end checked gm highest port own
    (show InGap x (markerPoint j) g by rw [InGap, endPoint]; exact ⟨lo, hi⟩) (noCut j)
  rw [endPoint] at boundary
  exact ⟨own, boundary.resolve_right (fun h => (order.gaps p).not_ge (h ▸ (chain.owner_bounds own).2))⟩

/-- When each interior child has a spanning gap, the contact sides
alternate. For an empty chain the initial side is arbitrary. -/
theorem exists_phase_of_spanning_children
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (spans : ∀ j k : Fin n, j.val + 1 = k.val → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component j.succ).spanLeft ∧
      x (gapRight word p) = (chain.component j.succ).spanRight) :
    ∃ phase, ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2 := by
  by_cases nonempty : 0 < n
  · let phase := (chain.ray ⟨0, nonempty⟩).val.val % 2
    refine ⟨phase, fun k => ?_⟩
    have alternates (a : Nat) (inside : a < n) :
        (chain.ray ⟨a, inside⟩).val.val % 2 = (phase + a) % 2 := by
      induction a with
      | zero => simp [phase]
      | succ a ih =>
        let l : Fin n := ⟨a, Nat.lt_of_succ_lt inside⟩
        let r : Fin n := ⟨a + 1, inside⟩
        obtain ⟨_, left, right⟩ := spans l r rfl
        have opposite := chain.opposite_contacts_of_spanning_child stations checked (show l.val + 1 = r.val from rfl) left right
        have parity := ih l.isLt
        change (chain.ray l).val.val % 2 = (phase + a) % 2 at parity
        change (chain.ray r).val.val % 2 = (phase + (a + 1)) % 2
        omega
    exact alternates k.val k.isLt
  · exact ⟨0, fun k => (nonempty (Nat.zero_lt_of_lt k.isLt)).elim⟩

end CeilingSideChain

namespace CeilingCut

variable {blocks} (cut : CeilingCut x g)

/-- When the exterior interfaces are aligned, every incident turn
port and every lower exterior port shares the corresponding endpoint
of the ceiling. Its side of the empty cut determines which endpoint. -/
theorem lower_port_at_ceiling_end
    (order : WordDrawingOrder x height)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    {b : Bool} {j : Fin word.length} {p : Gap word}
    (pm : p ∈ cut.sideColumns blocks i b) (port : GapIncident p j)
    (leaving : GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) :
    if b then x (gapLeft word p) = x (gapLeft word g) ∧ x (gapLeft word g) = x (markerPoint j)
    else x (gapRight word p) = x (gapRight word g) ∧ x (gapRight word g) = x (markerPoint j) := by
  obtain ⟨inBlock, ne, side⟩ := cut.mem_sideColumns.mp pm
  have atEnd : (x (gapLeft word p) = x (gapLeft word g) ∧ x (gapLeft word g) = x (markerPoint j)) ∨
      (x (gapRight word p) = x (gapRight word g) ∧ x (gapRight word g) = x (markerPoint j)) := by
    rcases leaving with inc | cross
    · have both : IncidentCut (cut.sideColumns blocks i b) g j := by
        rcases port with rfl | rfl <;> rcases inc with left | right
        · exact (ne left.symm).elim
        · exact Or.inr ⟨right.symm, pm⟩
        · exact Or.inl ⟨left.symm, pm⟩
        · exact (ne right.symm).elim
      have absent : g ∉ cut.sideColumns blocks i b := fun h => (cut.mem_sideColumns.mp h).2.1 rfl
      have enclosing := enclosing_turns_of_lower_gaps order absent
        (fun hp => highest _ (cut.mem_sideColumns.mp hp).1 (cut.mem_sideColumns.mp hp).2.1) j both
      have turn : (word.get j).switchWalls = false := by
        split at enclosing <;> rw [enclosing] <;> rfl
      have overlap := RayStationStack.incident_gaps_overlap_of_turn order turn
      have ov : GapOverlap x p g := by
        rcases port with rfl | rfl <;> rcases inc with left | right
        · exact (ne left.symm).elim
        · exact right ▸ overlap
        · exact left ▸ overlap.symm
        · exact (ne right.symm).elim
      have atP := marker_at_end_of_incident_gap (x := x) port
      have atG := marker_at_end_of_incident_gap (x := x) inc
      rcases atP with pl | pr <;> rcases atG with gl | gr
      · exact Or.inl ⟨pl.symm.trans gl, gl.symm⟩
      · exact (ov.1.ne (pl.symm.trans gr)).elim
      · exact (ov.2.ne (gl.symm.trans pr)).elim
      · exact Or.inr ⟨pr.symm.trans gr, gr.symm⟩
    · have ray := (blocks.atBoundary j cross).1
      obtain ⟨exit, enter⟩ := adjacent_ray_gaps j ray
      have idx := (blocks.mem_columns.mp inBlock).symm
      have incident : p = rightTunnelColumn word j ∨ p = leftTunnelColumn word j := by
        cases dir : goingRight word j.val <;>
          simp only [rightTunnelColumn, leftTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] <;>
          first | exact port | exact port.symm
      rcases incident with eq | eq
      · have endpoint := leftInterface cross (eq ▸ idx)
        exact Or.inl ⟨(congrArg x (eq.symm ▸ enter)).trans endpoint.symm, endpoint⟩
      · have endpoint := rightInterface cross (eq ▸ idx)
        exact Or.inr ⟨(congrArg x (eq.symm ▸ exit)).trans endpoint.symm, endpoint⟩
  cases b
  · exact atEnd.resolve_left (fun h => (side.trans_eq h.1).not_ge cut.inside.1)
  · exact atEnd.resolve_right (fun h => cut.inside.2.not_ge (h.1.symm.trans_le side))

end CeilingCut

namespace CeilingSideChain

variable {blocks} {cut : CeilingCut x g} {onLeft : Bool} {n : Nat}
variable (chain : CeilingSideChain order injective cut onLeft n)

/-- A leaving cut beyond the ceiling must meet the ceiling itself or
leave its maximal component. A cut between two lower children would
instead align with a visible ray strictly inside the ceiling. -/
theorem leaving_cut_outside_ceiling (checked : check (drawWord x height) = true)
    (columns : chain.columns = cut.sideColumns blocks i onLeft)
    {k : Fin (n + 1)} {j : Fin word.length} {p : Gap word}
    (port : GapIncident p j) (own : chain.Owns k p)
    (outside : ¬ InGap x (markerPoint j) g)
    (leaves : ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ := by
  by_contra! neither
  have pm := chain.mem_columns.mpr ⟨k, own⟩
  have block := (cut.mem_sideColumns.mp (columns ▸ pm)).1
  have indexP := blocks.mem_columns.mp block
  have common : i = blocks.index j.castSucc ∧ i = blocks.index j.succ := by
    rcases port with rfl | rfl
    · exact ⟨indexP, indexP.trans neither.2⟩
    · exact ⟨indexP.trans neither.2.symm, indexP⟩
  have atPort : markerPoint j = p.castSucc ∨ markerPoint j = p.succ := by
    rcases port with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have markerSide := chain.word_endpoint_on_side own atPort
  have kept (q : Gap word) (mem : q ∈ blocks.columns i) (inc : GapIncident q j) :
      q ∈ chain.columns := by
    have ne : q ≠ g := fun eq => neither.1 (eq ▸ inc)
    have endpoints := marker_at_end_of_incident_gap (x := x) inc
    have wide := order.gaps q
    have side : if onLeft then x (gapRight word q) ≤ cut.left else cut.left < x (gapLeft word q) := by
      cases onLeft
      · have right : cut.left < x (markerPoint j) := lt_of_not_ge (fun h => Bool.noConfusion (markerSide.mp h))
        exact (cut.excludes q ne).resolve_left (fun h => by rcases endpoints with e | e <;> omega)
      · have left : x (markerPoint j) ≤ cut.left := markerSide.mpr rfl
        exact (cut.excludes q ne).resolve_right (fun h => by rcases endpoints with e | e <;> omega)
    exact columns.symm ▸ cut.mem_sideColumns.mpr ⟨mem, ne, side⟩
  have lm := kept j.castSucc (blocks.mem_columns.mpr common.1) (Or.inl rfl)
  have rm := kept j.succ (blocks.mem_columns.mpr common.2) (Or.inr rfl)
  have distinct : chain.index j.castSucc ≠ chain.index j.succ := by
    intro eq
    rcases port with rfl | rfl
    · have atK := (chain.index_eq_iff_owns checked lm).mpr own
      exact leaves ⟨own, (chain.index_eq_iff_owns checked rm).mp (eq.symm.trans atK)⟩
    · have atK := (chain.index_eq_iff_owns checked rm).mpr own
      exact leaves ⟨(chain.index_eq_iff_owns checked lm).mp (eq.trans atK), own⟩
  obtain ⟨t, _, _, _, align⟩ := chain.contact_of_retained_cut checked ⟨lm, rm⟩ distinct
  exact outside (by simpa only [InGap, align] using (chain.ray t).property.2.1)

private theorem nonterminal_of_other_terminal_owner
    {k : Fin (n + 1)} {p q : Gap word}
    (pOwn : chain.Owns k p) (qOwn : chain.Owns k q)
    (different : p ≠ q) (terminal : q = 0 ∨ q = Fin.last word.length) :
    p ≠ 0 ∧ p ≠ Fin.last word.length := by
  have apart := chain.not_both_terminals k
  rcases terminal with first | last
  · exact ⟨fun eq => different (eq.trans first.symm), fun eq => apart ⟨first ▸ qOwn, eq ▸ pOwn⟩⟩
  · exact ⟨fun eq => apart ⟨eq ▸ pOwn, last ▸ qOwn⟩, fun eq => different (eq.trans last.symm)⟩

/-- If the first child is cut-free and a lower port reaches the
ceiling, some gap spans from that endpoint to the first contact.
The reaching port itself may be terminal. -/
theorem first_contact_has_spanning_gap
    (chain : CeilingSideChain order injective cut true n)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (columns : chain.columns = cut.sideColumns blocks i true) (pos : 0 < n)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns 0 j.castSucc ∧ chain.Owns 0 j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    {p : Gap word} (pm : p ∈ chain.columns) (reaches : x (gapLeft word p) = x (gapLeft word g)) :
    ∃ q : Gap word, chain.Owns 0 q ∧ x (gapLeft word q) = x (gapLeft word g) ∧
      x (gapRight word q) = x (markerPoint (chain.ray ⟨0, pos⟩).val) := by
  let t : Fin n := ⟨0, pos⟩
  let q := leftTunnelColumn word (chain.ray t).val
  have qOwn : chain.Owns 0 q := chain.leftPort t
  have qRight := congrArg x (adjacent_ray_gaps (chain.ray t).val (chain.ray t).property.1).1
  change x (gapRight word q) = x (markerPoint (chain.ray t).val) at qRight
  obtain ⟨k, own⟩ := chain.mem_columns.mp pm
  have atFirst := (chain.owner_at_ceiling_end checked own).1 reaches.le
  have pOwn : chain.Owns 0 p := atFirst ▸ own
  by_cases eq : p = q
  · exact ⟨q, qOwn, eq ▸ reaches, qRight⟩
  by_cases terminal : q = 0 ∨ q = Fin.last word.length
  · obtain ⟨start, finish⟩ := chain.nonterminal_of_other_terminal_owner pOwn qOwn eq terminal
    obtain ⟨_, span⟩ := chain.left_end_port_spans_of_no_cuts checked gm highest noCut pm start finish reaches
    exact ⟨p, pOwn, reaches, span.trans (chain.leftEnd t)⟩
  have start : q ≠ 0 := fun h => terminal (Or.inl h)
  have finish : q ≠ Fin.last word.length := fun h => terminal (Or.inr h)
  obtain ⟨⟨j, port, endpoint⟩, _⟩ := endpoint_cuts_of_nonterminal start finish
  have outside : ¬ InGap x (markerPoint j) g := by
    intro inside
    have ends := chain.leaving_cut_inside_ceiling_at_span_end checked gm highest port qOwn inside (noCut j)
    change x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g) at inside
    have pBound := (chain.owner_bounds pOwn).1
    have width := order.gaps q
    have endAt := congrArg x endpoint
    have span := chain.leftEnd t
    change (chain.component 0).spanRight = x (markerPoint (chain.ray t).val) at span
    rcases ends with left | right <;> omega
  have leaving := chain.leaving_cut_outside_ceiling checked columns port qOwn outside (noCut j)
  have qm := columns ▸ chain.mem_columns.mpr ⟨0, qOwn⟩
  have bound := cut.lower_port_at_ceiling_end order highest leftInterface rightInterface qm port leaving
  exact ⟨q, qOwn, bound.1, qRight⟩

/-- The last child has a spanning gap to the right ceiling endpoint
under the corresponding cut-free and alignment assumptions. -/
theorem last_contact_has_spanning_gap
    (chain : CeilingSideChain order injective cut false n)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (columns : chain.columns = cut.sideColumns blocks i false) (pos : 0 < n)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns (Fin.last n) j.castSucc ∧ chain.Owns (Fin.last n) j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    {p : Gap word} (pm : p ∈ chain.columns) (reaches : x (gapRight word p) = x (gapRight word g)) :
    ∃ q : Gap word, chain.Owns (Fin.last n) q ∧ x (gapRight word q) = x (gapRight word g) ∧
      x (gapLeft word q) = x (markerPoint (chain.ray ⟨n - 1, by omega⟩).val) := by
  let t : Fin n := ⟨n - 1, by omega⟩
  have atLast : t.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
  let q := rightTunnelColumn word (chain.ray t).val
  have qOwn : chain.Owns (Fin.last n) q := atLast ▸ chain.rightPort t
  have qLeft := congrArg x (adjacent_ray_gaps (chain.ray t).val (chain.ray t).property.1).2
  change x (gapLeft word q) = x (markerPoint (chain.ray t).val) at qLeft
  obtain ⟨k, own⟩ := chain.mem_columns.mp pm
  have atEnd := (chain.owner_at_ceiling_end checked own).2 reaches.symm.le
  have pOwn : chain.Owns (Fin.last n) p := atEnd ▸ own
  by_cases eq : p = q
  · exact ⟨q, qOwn, eq ▸ reaches, qLeft⟩
  by_cases terminal : q = 0 ∨ q = Fin.last word.length
  · obtain ⟨start, finish⟩ := chain.nonterminal_of_other_terminal_owner pOwn qOwn eq terminal
    obtain ⟨_, span⟩ := chain.right_end_port_spans_of_no_cuts checked gm highest noCut pm start finish reaches
    have edge := chain.rightStart t
    rw [atLast] at edge
    exact ⟨p, pOwn, reaches, span.trans edge⟩
  have start : q ≠ 0 := fun h => terminal (Or.inl h)
  have finish : q ≠ Fin.last word.length := fun h => terminal (Or.inr h)
  obtain ⟨_, ⟨j, port, endpoint⟩⟩ := endpoint_cuts_of_nonterminal start finish
  have outside : ¬ InGap x (markerPoint j) g := by
    intro inside
    have ends := chain.leaving_cut_inside_ceiling_at_span_end checked gm highest port qOwn inside (noCut j)
    change x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g) at inside
    have pBound := (chain.owner_bounds pOwn).2
    have width := order.gaps q
    have endAt := congrArg x endpoint
    have span := chain.rightStart t
    rw [atLast] at span
    rcases ends with left | right <;> omega
  have leaving := chain.leaving_cut_outside_ceiling checked columns port qOwn outside (noCut j)
  have qm := columns ▸ chain.mem_columns.mpr ⟨Fin.last n, qOwn⟩
  have bound := cut.lower_port_at_ceiling_end order highest leftInterface rightInterface qm port leaving
  exact ⟨q, qOwn, bound.1, qLeft⟩

end CeilingSideChain

namespace CeilingCut

variable {blocks} (cut : CeilingCut x g)

/-- If exterior rays align with ceiling endpoints, every incident
turn is on the opposite folded side from each exterior ray. -/
theorem portsCompatible_of_aligned_interfaces
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    cut.PortsCompatible blocks i height := by
  let lower := cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false
  have core {p : Gap word} (mem : p ∈ lower) : p ∈ blocks.columns i ∧ p ≠ g := by
    rcases Finset.mem_union.mp mem with left | right
    · exact ⟨(cut.mem_sideColumns.mp left).1, (cut.mem_sideColumns.mp left).2.1⟩
    · exact ⟨(cut.mem_sideColumns.mp right).1, (cut.mem_sideColumns.mp right).2.1⟩
  have absent : g ∉ lower := fun h => (core h).2 rfl
  intro j k p turn cross port pm _ same
  have enclosing := enclosing_turns_of_lower_gaps order absent
    (fun hp => highest _ (core hp).1 (core hp).2) j turn
  have jTurn : (word.get j).switchWalls = false := by
    split at enclosing <;> rw [enclosing] <;> rfl
  have kRay := (blocks.atBoundary k cross).1
  have separate := abscissa_ray_ne_turn stations kRay jTurn
  have atJ : GapIncident g j :=
    turn.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have atK : p = rightTunnelColumn word k ∨ p = leftTunnelColumn word k := by
    cases dir : goingRight word k.val <;>
      simp only [rightTunnelColumn, leftTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact port | exact port.symm
  have index := (blocks.mem_columns.mp pm).symm
  exfalso
  rcases atK with pk | pk <;> rcases marker_at_end_of_incident_gap (x := x) atJ with lo | hi
  · exact separate ((leftInterface cross (pk ▸ index)).symm.trans lo.symm)
  · exact Blocks.opposite_sides_of_spanning_gap order injective stations checked (leftInterface cross (pk ▸ index))
      hi.symm same.symm
  · exact Blocks.opposite_sides_of_spanning_gap order injective stations checked lo.symm
      (rightInterface cross (pk ▸ index)) same
  · exact separate ((rightInterface cross (pk ▸ index)).symm.trans hi.symm)

end CeilingCut

namespace CeilingSideChain

variable {blocks} {cut : CeilingCut x g} {b : Bool} {n : Nat}
variable (chain : CeilingSideChain order injective cut b n)

/-- A turn-only child has uniform right-end parity when the chain
contacts alternate and its exterior ports use the exposed end. -/
theorem right_end_parity_of_internal_turns
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (columns : chain.columns = cut.sideColumns blocks i b)
    (phase : Nat)
    (alternates : ∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (k : Fin (n + 1))
    (turns : ∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      (word.get j).switchWalls = false) :
    ∀ p, chain.Owns k p → rightEndParity word p = (phase + k.val) % 2 := by
  have bits (p : Gap word) : rightEndParity word p < 2 := by
    unfold rightEndParity
    split <;> omega
  have atPort {j : Fin word.length} {p : Gap word} (port : GapIncident p j) (own : chain.Owns k p)
      (leaves : ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
      rightEndParity word p = (phase + k.val) % 2 := by
    by_cases inside : InGap x (markerPoint j) g
    · obtain ⟨t, ray, aligned, side⟩ := chain.leaving_cut_inside_ceiling_contact checked gm highest port own inside leaves
      have pointParity := (RayStationStack.aligned_agree order injective stations checked ray
        (chain.ray t).property.1 aligned).2
      have contactParity := alternates t
      have parities := rightEndParity_of_ray ray
      rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change rightEndParity word (leftTunnelColumn word j) = (phase + t.val) % 2
        exact parities.1.trans (pointParity.trans contactParity)
      · change rightEndParity word (rightTunnelColumn word j) = (phase + (t.val + 1)) % 2
        omega
    · have leaving := chain.leaving_cut_outside_ceiling checked columns port own inside leaves
      have pm := columns ▸ chain.mem_columns.mpr ⟨k, own⟩
      have location := cut.lower_port_at_ceiling_end order highest leftInterface rightInterface pm port leaving
      have endPort := ends j pm port leaving
      cases b
      · obtain ⟨atLast, parity⟩ := endPort
        have h := chain.owner_eq_of_overlap checked own atLast ⟨order.gaps p, order.gaps p⟩
        have atRight : gapRight word p = markerPoint j := by
          rcases incident_end port with l | r
          · exact ((order.gaps p).ne (congrArg x l |>.trans (location.1.trans location.2).symm)).elim
          · exact r
        rw [(right_end_iff_parity port).mp atRight, parity, h]
        rfl
      · obtain ⟨atFirst, parity⟩ := endPort
        have h := chain.owner_eq_of_overlap checked own atFirst ⟨order.gaps p, order.gaps p⟩
        have atLeft : gapRight word p ≠ markerPoint j := fun r =>
          (order.gaps p).ne ((location.1.trans location.2).trans (congrArg x r).symm)
        have ne : rightEndParity word p ≠ j.val % 2 := fun eq => atLeft ((right_end_iff_parity port).mpr eq)
        have bound := bits p
        subst k
        change rightEndParity word p = (phase + 0) % 2
        omega
  classical
  let state (p : Gap word) := if chain.Owns k p then rightEndParity word p else (phase + k.val) % 2
  have step (j : Fin word.length) : state j.castSucc = state j.succ := by
    by_cases left : chain.Owns k j.castSucc <;> by_cases right : chain.Owns k j.succ
    · simpa [state, left, right] using rightEndParity_eq_of_turn (turns j left right)
    · simpa [state, left, right] using atPort (Or.inl rfl) left (fun h => right h.2)
    · simpa [state, left, right] using (atPort (Or.inr rfl) right (fun h => left h.1)).symm
    · simp [state, left, right]
  have constant (p : Gap word) : state 0 = state p := by
    induction p using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (step j)
  have absent : ¬ chain.Owns k g := fun h =>
    (cut.mem_sideColumns.mp (columns ▸ chain.mem_columns.mpr ⟨k, h⟩)).2.1 rfl
  intro p own
  simpa [state, own, absent] using (constant p).symm.trans (constant g)

/-- Away from the exterior end of the chain, all leaving ports are
at ray contacts. A turn sweep supplies the order of a turn-only child. -/
theorem child_order_of_turns_away_from_exterior
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (columns : chain.columns = cut.sideColumns blocks i b)
    (phase : Nat)
    (alternates : ∀ t : Fin n, (chain.ray t).val.val % 2 = (phase + t.val) % 2)
    (ends : cut.EndPorts chain blocks i phase)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (k : Fin (n + 1)) (near : if b then 0 < k.val else k.val < n)
    (turns : ∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      (word.get j).switchWalls = false) :
    Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) := by
  refine chain.child_order_of_internal_turns first phase stations checked alternates k turns
    (chain.right_end_parity_of_internal_turns stations checked gm highest columns phase alternates
      ends leftInterface rightInterface k turns) ?_
  intro j p own port leaves
  have inside : InGap x (markerPoint j) g := by
    by_contra outside
    have leaving := chain.leaving_cut_outside_ceiling checked columns port own outside leaves
    have pm := columns ▸ chain.mem_columns.mpr ⟨k, own⟩
    have endPort := ends j pm port leaving
    cases b
    · have h := chain.owner_eq_of_overlap checked own endPort.1 ⟨order.gaps p, order.gaps p⟩
      change k.val < n at near
      rw [h] at near
      exact (Nat.lt_irrefl n) near
    · have h := chain.owner_eq_of_overlap checked own endPort.1 ⟨order.gaps p, order.gaps p⟩
      change 0 < k.val at near
      rw [h] at near
      exact (Nat.lt_irrefl 0) near
  obtain ⟨t, ray, aligned, side⟩ := chain.leaving_cut_inside_ceiling_contact checked gm highest port own inside leaves
  obtain ⟨atRight, atLeft⟩ := adjacent_ray_gaps j ray
  rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun eq => ?_, fun _ q qm => ?_⟩
    · exact ((order.gaps _).ne (congrArg x (eq.trans atRight.symm))).elim
    · exact (chain.owner_bounds qm).2.trans_eq ((chain.leftEnd t).trans aligned.symm)
  · refine ⟨fun _ q qm => ?_, fun eq => ?_⟩
    · exact (aligned.trans (chain.rightStart t).symm).le.trans (chain.owner_bounds qm).1
    · exact ((order.gaps _).ne (congrArg x (atLeft.trans eq.symm))).elim

end CeilingSideChain

/-- A maximal uncovered ceiling with an open chain on each side.
The child orders and the end-port conditions certify the local order.
Alignment with the ceiling certifies opposite exterior interface sides. -/
structure Blocks.UncoveredChainCeiling
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  ceilingMem : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  contacts : Bool → Nat
  phase : Bool → Nat
  chain : ∀ b, CeilingSideChain order injective cut b (contacts b)
  alternates : ∀ b (k : Fin (contacts b)), ((chain b).ray k).val.val % 2 = (phase b + k.val) % 2
  children : ∀ b k, ((chain b).partition first (phase b) stations checked (alternates b)).ChildOrder height k
  ends : ∀ b, cut.EndPorts (chain b) blocks i (phase b)
  leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)

/-- Spanning interior children determine the alternating sides, and a
cut-free outer child determines the phase at its aligned end ports. -/
theorem Blocks.phase_and_end_ports
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (spans : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component k).spanLeft ∧ x (gapRight word p) = (chain.component k).spanRight)
    (outerCutFree : ∀ j : Fin word.length,
      let k : Fin (n + 1) := if b then 0 else Fin.last n
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ phase : Nat, (∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      cut.EndPorts chain blocks i phase := by
  let emptyPhase := if b then (gapLeft word g).val % 2 else ((gapRight word g).val + 1) % 2
  have phases : ∃ phase, (∀ k : Fin (n),
      (chain.ray k).val.val % 2 = (phase + k.val) % 2) ∧
      (n = 0 → phase = emptyPhase) := by
    by_cases empty : n = 0
    · exact ⟨emptyPhase, fun k => False.elim (by have := k.isLt; omega), fun _ => rfl⟩
    · obtain ⟨phase, alternates⟩ := chain.exists_phase_of_spanning_children stations checked (by
        intro j k next
        have before : j.succ.val < n := by rw [Fin.val_succ, next]; exact k.isLt
        exact spans j.succ (Nat.zero_lt_succ _) before)
      exact ⟨phase, alternates, fun h => (empty h).elim⟩
  obtain ⟨phase, alternates, zeroPhase⟩ := phases
  have colEq := CeilingSideChain.columns_eq_sideColumns cut chain checked top gm highest
  refine ⟨phase, alternates, ?_⟩
  intro j p pm port leaving
  have locate := cut.lower_port_at_ceiling_end order highest leftInterface rightInterface pm port leaving
  have member : p ∈ chain.columns := colEq.symm ▸ pm
  obtain ⟨k, own⟩ := chain.mem_columns.mp member
  have reaches := chain.owner_at_ceiling_end checked own
  cases b
  · have atEnd : chain.Owns (Fin.last (n)) p := reaches.2 locate.1.symm.le ▸ own
    refine ⟨atEnd, ?_⟩
    by_cases empty : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapRight word g).val % 2 = (j.val + 1) % 2 at same
      rw [zeroPhase empty, empty]
      change j.val % 2 = (((gapRight word g).val + 1) % 2 + 0) % 2
      omega
    · have pos : 0 < n := Nat.pos_of_ne_zero empty
      obtain ⟨_, _, atRight, spans⟩ := chain.last_contact_has_spanning_gap
        checked gm highest colEq pos outerCutFree leftInterface rightInterface member locate.1
      let t : Fin (n) := ⟨n - 1, by omega⟩
      have unequal := Blocks.opposite_sides_of_spanning_gap order injective stations checked
        spans (atRight.trans locate.2)
      have parity := alternates t
      change (chain.ray t).val.val % 2 ≠ j.val % 2 at unequal
      have tValue : t.val + 1 = n := by dsimp [t]; omega
      omega
  · have atEnd : chain.Owns 0 p := reaches.1 locate.1.le ▸ own
    refine ⟨atEnd, ?_⟩
    by_cases empty : n = 0
    · have same := RayStationStack.coincident_point_parity order injective stations checked locate.2
      change (gapLeft word g).val % 2 = (j.val + 1) % 2 at same
      rw [zeroPhase empty]
      change j.val % 2 = ((gapLeft word g).val % 2 + 1) % 2
      omega
    · have pos : 0 < n := Nat.pos_of_ne_zero empty
      obtain ⟨_, _, atLeft, spans⟩ := chain.first_contact_has_spanning_gap
        checked gm highest colEq pos outerCutFree leftInterface rightInterface member locate.1
      let t : Fin (n) := ⟨0, pos⟩
      have unequal := Blocks.opposite_sides_of_spanning_gap order injective stations checked
        (atLeft.trans locate.2) spans
      have parity := alternates t
      change j.val % 2 ≠ (chain.ray t).val.val % 2 at unequal
      have tValue : t.val = 0 := rfl
      omega

private theorem data_for_cut_free_side
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (noCut : ∀ k (j : Fin word.length), ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2),
      Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) ∧
      cut.EndPorts chain blocks i phase := by
  obtain ⟨phase, alternates, ends⟩ := blocks.phase_and_end_ports order injective stations checked top cut gm highest
    chain (fun k after before => by
      obtain ⟨p, _, lo, hi⟩ := chain.interior_child_has_spanning_gap_of_no_cuts
        checked gm highest after before (noCut k)
      exact ⟨p, lo, hi⟩) (noCut _) leftInterface rightInterface
  exact ⟨phase, alternates, chain.child_orders_of_no_retained_cuts first phase stations checked alternates noCut, ends⟩

private theorem data_for_side_with_internal_turns
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (spans : ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component k).spanLeft ∧ x (gapRight word p) = (chain.component k).spanRight)
    (outerCutFree : ∀ j : Fin word.length,
      let k : Fin (n + 1) := if b then 0 else Fin.last n
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ))
    (turns : ∀ k (j : Fin word.length), chain.Owns k j.castSucc → chain.Owns k j.succ →
      (word.get j).switchWalls = false)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    ∃ (phase : Nat) (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2),
      Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) ∧
      cut.EndPorts chain blocks i phase := by
  obtain ⟨phase, alternates, ends⟩ := blocks.phase_and_end_ports order injective stations checked top cut gm highest
    chain spans outerCutFree leftInterface rightInterface
  have columns := CeilingSideChain.columns_eq_sideColumns cut chain checked top gm highest
  have child (k : Fin (n + 1)) :
      Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) := by
    by_cases outer : k = (if b then 0 else Fin.last n)
    · exact chain.child_order_of_no_retained_cuts first phase stations checked alternates k (outer.symm ▸ outerCutFree)
    · refine chain.child_order_of_turns_away_from_exterior stations checked gm highest columns phase alternates
        ends leftInterface rightInterface k ?_ (turns k)
      cases b
      · simp only [Bool.false_eq_true, ite_false] at outer ⊢
        exact lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (Fin.val_injective.ne outer)
      · simp only [ite_true] at outer ⊢
        exact Nat.pos_of_ne_zero (Fin.val_injective.ne outer)
  exact ⟨phase, alternates, ⟨fun k => Classical.choice (child k)⟩, ends⟩

/-- Cut-free interior children give alternating contacts. Cut-free
outer children give the required exposed ends when each leaving port
there aligns with the ceiling. -/
theorem Blocks.exists_uncovered_chain_ceiling_of_cut_free_children
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (contacts : Bool → Nat) (chain : ∀ b, CeilingSideChain order injective cut b (contacts b))
    (noCut : ∀ b k (j : Fin word.length), ¬ ((chain b).Owns k j.castSucc ∧ (chain b).Owns k j.succ))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) := by
  have data (b : Bool) := data_for_cut_free_side blocks order injective stations checked top cut gm highest
    (chain b) (noCut b) leftInterface rightInterface
  choose phase alternates certificate using data
  exact ⟨⟨g, cut, gm, highest, contacts, phase, chain, alternates,
    fun b => Classical.choice (certificate b).1, fun b => (certificate b).2, leftInterface, rightInterface⟩⟩

/-- An uncovered ceiling with aligned exterior interfaces can be
assembled when the outer children are cut-free, the interior children
have spanning gaps, and the retained junctions within children are turns. -/
theorem Blocks.exists_uncovered_chain_ceiling_of_turn_only_children
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (contacts : Bool → Nat) (chain : ∀ b, CeilingSideChain order injective cut b (contacts b))
    (spans : ∀ b (k : Fin (contacts b + 1)), 0 < k.val → k.val < contacts b → ∃ p : Gap word,
      x (gapLeft word p) = ((chain b).component k).spanLeft ∧
        x (gapRight word p) = ((chain b).component k).spanRight)
    (outerCutFree : ∀ b (j : Fin word.length),
      let k : Fin (contacts b + 1) := if b then 0 else Fin.last (contacts b)
      ¬ ((chain b).Owns k j.castSucc ∧ (chain b).Owns k j.succ))
    (turns : ∀ b k (j : Fin word.length), (chain b).Owns k j.castSucc → (chain b).Owns k j.succ →
      (word.get j).switchWalls = false)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) := by
  have data (b : Bool) := data_for_side_with_internal_turns blocks order injective stations checked top cut gm highest
    (chain b) (spans b) (outerCutFree b) (turns b) leftInterface rightInterface
  choose phase alternates certificate using data
  exact ⟨⟨g, cut, gm, highest, contacts, phase, chain, alternates,
    fun b => Classical.choice (certificate b).1, fun b => (certificate b).2, leftInterface, rightInterface⟩⟩

/-- An empty cut with lower columns on both sides gives an uncovered
ceiling certificate if every lower child is cut-free and the exterior
interfaces are aligned. The chains and their phases are inferred. -/
theorem Blocks.exists_uncovered_chain_ceiling_of_empty_cut
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cut : CeilingCut x g) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (lower : ∀ b, (cut.sideColumns blocks i b).Nonempty)
    (noCut : ∀ (A : CeilingContact (gapSegment order injective g)) (j : Fin word.length),
      ¬ ((gapSegment order injective j.castSucc).Within A.val.val.ofBelowHeight ∧
        (gapSegment order injective j.succ).Within A.val.val.ofBelowHeight))
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j)) :
    Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) := by
  have chains (b : Bool) : ∃ n, Nonempty (CeilingSideChain order injective cut b n) := by
    obtain ⟨p, pm⟩ := lower b
    exact blocks.exists_ceiling_side_chain cut order injective stations checked gm highest b
      (cut.side_nonempty_of_mem_sideColumns checked top gm highest pm)
  choose contacts result using chains
  let chain (b : Bool) := Classical.choice (result b)
  exact blocks.exists_uncovered_chain_ceiling_of_cut_free_children order injective stations checked
    top cut gm highest contacts chain (fun b k j => noCut ((chain b).component k).val j)
    leftInterface rightInterface

/-- The uncovered-chain certificate discharges the local obligation
of the global component soundness theorem. -/
theorem Blocks.UncoveredChainCeiling.withOppositeInterfaces
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : blocks.UncoveredChainCeiling i order injective stations checked)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  refine ⟨shape.cut.exists_local_wall_order_of_chains checked stations top shape.ceilingMem shape.highest
    shape.contacts shape.phase shape.chain shape.alternates shape.children shape.ends
    (shape.cut.portsCompatible_of_aligned_interfaces order injective stations checked shape.highest
      shape.leftInterface shape.rightInterface), ?_⟩
  intro j k jCross kCross enter exit
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enter) (shape.rightInterface kCross exit)

/-- Geometric conditions for an uncovered ceiling whose lower
components retain no cuts. Either physical side can be empty. -/
structure Blocks.CutFreeUncoveredCeiling
    (i : Fin (blocks.boundaries + 1)) (order : WordDrawingOrder x height) (injective : Function.Injective height) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  ceilingMem : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  noCut : ∀ (A : CeilingContact (gapSegment order injective ceiling)) (j : Fin word.length),
    ¬ ((gapSegment order injective j.castSucc).Within A.val.val.ofBelowHeight ∧
      (gapSegment order injective j.succ).Within A.val.val.ofBelowHeight)
  leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)

/-- Cut-free lower components assemble around the ceiling. When one
side is empty, only the other side needs a chain order. -/
theorem Blocks.CutFreeUncoveredCeiling.exists_local_order_with_outermost_ceiling
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : blocks.CutFreeUncoveredCeiling i order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) :
    ∃ result : blocks.LocalWallOrder height i, ∀ p ∈ blocks.columns i, p ≠ shape.ceiling →
      InsideTunnel (coordinateInterval result.order.coord p)
        (coordinateInterval result.order.coord shape.ceiling) := by
  classical
  have side (b : Bool) : Nonempty (CeilingCut.SideWallOrder blocks shape.ceiling height
      (shape.cut.sideColumns blocks i b)) := by
    by_cases nonempty : (shape.cut.sideColumns blocks i b).Nonempty
    · obtain ⟨p, pm⟩ := nonempty
      obtain ⟨n, ⟨chain⟩⟩ := blocks.exists_ceiling_side_chain shape.cut order injective stations checked
        shape.ceilingMem shape.highest b
        (shape.cut.side_nonempty_of_mem_sideColumns checked top shape.ceilingMem shape.highest pm)
      obtain ⟨phase, alternates, ⟨children⟩, ends⟩ := data_for_cut_free_side blocks order injective stations
        checked top shape.cut shape.ceilingMem shape.highest chain
        (fun k j => shape.noCut (chain.component k).val j) shape.leftInterface shape.rightInterface
      exact shape.cut.exists_side_wall_order_of_chain checked stations top shape.ceilingMem shape.highest
        phase chain alternates children ends
    · exact ⟨CeilingCut.SideWallOrder.of_empty (Finset.not_nonempty_iff_eq_empty.mp nonempty)⟩
  let sides b := Classical.choice (side b)
  have compatible : shape.cut.PortsCompatible blocks i height :=
    shape.cut.portsCompatible_of_aligned_interfaces order injective stations checked
    shape.highest shape.leftInterface shape.rightInterface
  obtain ⟨result, _, outer⟩ := shape.cut.exists_local_wall_order_preserving_sides
    order shape.ceilingMem shape.highest
    (fun b => (sides b).order) (fun b => (sides b).nested) (fun b => (sides b).free) compatible
  exact ⟨result, outer⟩

/-- Aligned exterior interfaces can be joined after assembling cut-free lower components. -/
theorem Blocks.CutFreeUncoveredCeiling.withOppositeInterfaces
    {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}
    (shape : blocks.CutFreeUncoveredCeiling i order injective)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) :
    blocks.HasLocalOrderWithOppositeInterfaces height i := by
  obtain ⟨result, _⟩ := shape.exists_local_order_with_outermost_ceiling stations checked top
  refine ⟨⟨result⟩, ?_⟩
  intro j k jCross kCross enter exit
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enter) (shape.rightInterface kCross exit)

end MapFolding.ComponentAssembly
