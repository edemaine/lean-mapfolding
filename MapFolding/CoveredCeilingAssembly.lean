import MapFolding.CeilingComponents
import MapFolding.RayChainAssembly
import MapFolding.ThreeGapRayOrders

/-! A covered ceiling puts its lower components in a balanced ray chain.
Orders exposing the child ports assemble into an order below the ceiling. -/

namespace MapFolding.RayFaceAccounting.CoveredCeilingChain

open GluingCandidate RayDiagram RayDiagram.Segment RayMatching ComponentAssembly
  StackAssembly TunnelWallOrder TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat} (chain : CoveredCeilingChain order injective g m)

/-- The north or south label of a contact with the lower chain. -/
def color (k : Fin m) : Ray :=
  if word.get (chain.ray k).val = .north then .north else .south

private theorem toRay_eq_color (k : Fin m) : toRay (word.get (chain.ray k).val) = some (chain.color k) := by
  have ray := (chain.ray k).property.1
  cases read : word.get (chain.ray k).val <;>
    simp only [read, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals simp only [color, read, reduceCtorEq, ↓reduceIte, toRay]

private theorem colors_balanced (checked : check (drawWord x height) = true)
    (covered : GapCovered x height g) : balance (List.ofFn chain.color) = 0 := by
  have sum (rays : List Ray) : balance rays = (rays.map Ray.turn).sum := by
    induction rays with
    | nil => rfl
    | cons a rest ih => simp [balance, ih]
  have balanced := ((check_iff_indexed_balance order injective).mp checked).2 g covered
  rw [sum, List.map_ofFn, List.sum_ofFn, ← balanced]
  classical
  unfold indexedVisibleBalance
  refine Finset.sum_bij (fun k _ => (chain.ray k).val)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (chain.ray k).property⟩) ?_ ?_ ?_
  · intro a _ b _ eq
    exact chain.ray.injective (Subtype.ext eq)
  · intro j mem
    obtain ⟨k, eq⟩ := chain.ray.surjective ⟨j, (Finset.mem_filter.mp mem).2⟩
    exact ⟨k, Finset.mem_univ _, congrArg Subtype.val eq⟩
  · intro k _
    rw [signedRay, chain.toRay_eq_color k]
    rfl

/-- The parity of the leftmost contact, with zero for the empty chain. -/
def phase : Nat := if h : 0 < m then (chain.ray ⟨0, h⟩).val.val % 2 else 0

/-- Opposite sides at the two interfaces of every interior child force
the ray sides to alternate along the chain. -/
theorem contact_parity
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (k : Fin m) : (chain.ray k).val.val % 2 = (chain.phase + k.val) % 2 := by
  have alternates (i : Nat) (hi : i < m) :
      (chain.ray ⟨i, hi⟩).val.val % 2 = (chain.phase + i) % 2 := by
    induction i with
    | zero => simp [phase, hi]
    | succ i ih =>
      have prior : i < m := Nat.lt_of_succ_lt hi
      have old := ih prior
      have next := opposite ⟨i, prior⟩ ⟨i + 1, hi⟩ rfl
      change (chain.ray ⟨i, prior⟩).val.val % 2 ≠ (chain.ray ⟨i + 1, hi⟩).val.val % 2 at next
      omega
  exact alternates k.val k.isLt

/-- The direction of each joining ray in geometric order. -/
def advance (first : Bool) : Nat → Bool :=
  RayChain.direction (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)

theorem advance_eq (first : Bool)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (k : Fin m) : chain.advance first k.val = RayStationStack.leftBelow first word (chain.ray k).val := by
  have parity := chain.contact_parity opposite k
  have even : decide ((chain.ray k).val.val % 2 = 0) =
      !(decide (chain.phase % 2 = 1) ^^ decide (k.val % 2 = 1)) := by
    by_cases p : chain.phase % 2 = 1 <;> by_cases q : k.val % 2 = 1 <;>
      simp only [p, q, decide_true, decide_false, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false] <;>
      first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
  unfold advance RayChain.direction RayStationStack.leftBelow
  rw [List.getElem?_ofFn, dite_eq_left k.isLt, even]
  have ray := (chain.ray k).property.1
  cases read : word.get (chain.ray k).val <;>
    simp only [read, Junction.switchWalls, Bool.false_eq_true] at ray
  all_goals
    change word[(chain.ray k).val.val] = _ at read
    cases first <;> cases decide (chain.phase % 2 = 1) <;> cases decide (k.val % 2 = 1) <;>
      simp [color, read]

/-- Balance supplies a layer order for the covered chain, with exposure
on the exterior side at both ends. -/
theorem exists_order (first : Bool) (checked : check (drawWord x height) = true)
    (covered : GapCovered x height g) : Nonempty (RayChain.Order m (chain.advance first)) := by
  have result := RayChain.exists_order_of_balance (first ^^ decide (chain.phase % 2 = 1)) _
    (chain.colors_balanced checked covered)
  simpa only [List.length_ofFn, advance] using result

/-- A single child needs no balance condition. -/
theorem exists_order_of_no_contacts (first : Bool) (empty : m = 0) :
    Nonempty (RayChain.Order m (chain.advance first)) := by
  subst m
  have result := RayChain.exists_order_of_balance (first ^^ decide (chain.phase % 2 = 1))
    (List.ofFn chain.color) (by simp [balance])
  simpa only [List.length_ofFn, advance] using result

/-- The gaps in the lower component at a chain index. -/
def Owns (i : Fin (m + 1)) (p : Gap word) : Prop :=
  (gapSegment order injective p).Within (chain.component i).val.val.ofBelowHeight

/-- A single gap reaches both ends of its lower component. -/
def Spans (i : Fin (m + 1)) (p : Gap word) : Prop :=
  chain.Owns i p ∧ x (gapLeft word p) = (chain.component i).val.val.spanLeft ∧
    x (gapRight word p) = (chain.component i).val.val.spanRight

/-- The retained gaps in all components under the ceiling. -/
noncomputable def lowerColumns : Finset (Gap word) := by
  classical
  exact Finset.univ.filter fun p => ∃ i, chain.Owns i p

@[simp] theorem mem_lowerColumns {p : Gap word} :
    p ∈ chain.lowerColumns ↔ ∃ i, chain.Owns i p := by
  classical
  simp [lowerColumns]

private theorem owner_low {i : Fin (m + 1)} {p : Gap word} (own : chain.Owns i p) :
    (gapSegment order injective p).height < (gapSegment order injective g).height :=
  own.height_le.trans_lt (mem_belowHeight.mp (chain.component i).val.val.runMem).2

private theorem owner_bounds (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p : Gap word} (own : chain.Owns i p) :
    (chain.component i).val.val.spanLeft ≤ x (gapLeft word p) ∧
      x (gapRight word p) ≤ (chain.component i).val.val.spanRight :=
  ((chain.component i).val.contains_iff_span checked (chain.owner_low own)).mp own

/-- An open overlap with a child's span is sufficient for ownership
at the lower height cut. -/
theorem owns_iff_span_overlap (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p : Gap word} :
    chain.Owns i p ↔ height (gapRun word p) < height (gapRun word g) ∧
      (chain.component i).val.val.spanLeft < x (gapRight word p) ∧
      x (gapLeft word p) < (chain.component i).val.val.spanRight := by
  constructor
  · intro own
    have low := chain.owner_low own
    exact ⟨by simpa only [Segment.height, gapSegment_height] using low,
      ((chain.component i).val.contains_iff_span_overlap checked low).mp own⟩
  · rintro ⟨low, left, right⟩
    have below : (gapSegment order injective p).height < (gapSegment order injective g).height := by
      simpa only [Segment.height, gapSegment_height] using low
    exact ((chain.component i).val.contains_iff_span_overlap checked below).mpr ⟨left, right⟩

private theorem owns_of_overlap (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p q : Gap word} (own : chain.Owns i p)
    (low : height (gapRun word q) < height (gapRun word g)) (ov : GapOverlap x p q) :
    chain.Owns i q := by
  have bounds := chain.owner_bounds checked own
  exact (chain.owns_iff_span_overlap checked).mpr
    ⟨low, bounds.1.trans_lt ov.1, ov.2.trans_le bounds.2⟩

/-- The cut has exactly one incident column in the given child. -/
def Leaves (i : Fin (m + 1)) (j : Fin word.length) : Prop :=
  (chain.Owns i j.castSucc ∧ ¬ chain.Owns i j.succ) ∨
    (chain.Owns i j.succ ∧ ¬ chain.Owns i j.castSucc)

private theorem marker_in_owned_span (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {j : Fin word.length} {p : Gap word} (own : chain.Owns i p)
    (incident : p = j.castSucc ∨ p = j.succ) :
    (chain.component i).val.val.spanLeft ≤ x (markerPoint j) ∧
      x (markerPoint j) ≤ (chain.component i).val.val.spanRight := by
  have bounds := chain.owner_bounds checked own
  have width := order.gaps p
  rcases incident with rfl | rfl
  · change _ ≤ x j.castSucc.succ ∧ x j.castSucc.succ ≤ _
    cases dir : goingRight word j.castSucc.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at bounds width <;> omega
  · change _ ≤ x j.succ.castSucc ∧ x j.succ.castSucc ≤ _
    cases dir : goingRight word j.succ.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at bounds width <;> omega

private theorem ray_owned_left_exit (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (own : chain.Owns i (leftTunnelColumn word j)) :
    ¬ chain.Owns i (rightTunnelColumn word j) ↔
      (chain.component i).val.val.spanRight = x (markerPoint j) := by
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  obtain ⟨lr, rr⟩ := adjacent_ray_runs j ray
  have higher := (chain.owns_iff_span_overlap checked).mp own
  have wordLow : height (gapRun word (rightTunnelColumn word j)) < height (gapRun word g) :=
    (rr.trans lr.symm).symm ▸ higher.1
  have bounds := chain.owner_bounds checked own
  have width := order.gaps (rightTunnelColumn word j)
  rw [left] at bounds higher
  rw [right] at width
  constructor
  · intro exits
    by_contra eq
    apply exits
    refine (chain.owns_iff_span_overlap checked).mpr ⟨wordLow, ?_, ?_⟩
    · omega
    · rw [right]
      omega
  · intro ends other
    have otherBounds := chain.owner_bounds checked other
    rw [ends] at otherBounds
    omega

private theorem ray_owned_right_exit (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (own : chain.Owns i (rightTunnelColumn word j)) :
    ¬ chain.Owns i (leftTunnelColumn word j) ↔
      (chain.component i).val.val.spanLeft = x (markerPoint j) := by
  obtain ⟨left, right⟩ := adjacent_ray_gaps j ray
  obtain ⟨lr, rr⟩ := adjacent_ray_runs j ray
  have higher := (chain.owns_iff_span_overlap checked).mp own
  have wordLow : height (gapRun word (leftTunnelColumn word j)) < height (gapRun word g) :=
    (lr.trans rr.symm).symm ▸ higher.1
  have bounds := chain.owner_bounds checked own
  have width := order.gaps (leftTunnelColumn word j)
  rw [right] at bounds higher
  rw [left] at width
  constructor
  · intro exits
    by_contra eq
    apply exits
    refine (chain.owns_iff_span_overlap checked).mpr ⟨wordLow, ?_, ?_⟩
    · rw [left]
      omega
    · omega
  · intro ends other
    have otherBounds := chain.owner_bounds checked other
    rw [ends] at otherBounds
    omega

/-- A ray can leave a child only at a span endpoint. The geometric
right column leaves at the left endpoint, and conversely. -/
theorem ray_leaves_iff (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
    chain.Leaves i j ↔
      (chain.Owns i (rightTunnelColumn word j) ∧ (chain.component i).val.val.spanLeft = x (markerPoint j)) ∨
      (chain.Owns i (leftTunnelColumn word j) ∧ (chain.component i).val.val.spanRight = x (markerPoint j)) := by
  have right := fun own => chain.ray_owned_right_exit checked ray (i := i) own
  have left := fun own => chain.ray_owned_left_exit checked ray (i := i) own
  have sides : chain.Leaves i j ↔
      (chain.Owns i (rightTunnelColumn word j) ∧ ¬ chain.Owns i (leftTunnelColumn word j)) ∨
      (chain.Owns i (leftTunnelColumn word j) ∧ ¬ chain.Owns i (rightTunnelColumn word j)) := by
    cases travel : goingRight word j.val <;>
      simp [Leaves, rightTunnelColumn, leftTunnelColumn, travel, or_comm]
  exact sides.trans ⟨fun h => h.imp (fun p => ⟨p.1, (right p.1).mp p.2⟩)
      (fun p => ⟨p.1, (left p.1).mp p.2⟩),
    fun h => h.imp (fun p => ⟨p.1, (right p.1).mpr p.2⟩) (fun p => ⟨p.1, (left p.1).mpr p.2⟩)⟩

private theorem first_of_reaches_left {i : Fin (m + 1)}
    (reaches : (chain.component i).val.val.spanLeft ≤ x (gapLeft word g)) : i = 0 := by
  by_contra ne
  have nonzero : i.val ≠ 0 := fun eq => ne (Fin.ext eq)
  let k : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
  have atI : k.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have start := chain.rightStart k
  rw [atI] at start
  exact (chain.ray k).property.2.1.1.not_ge (start ▸ reaches)

private theorem last_of_reaches_right {i : Fin (m + 1)}
    (reaches : x (gapRight word g) ≤ (chain.component i).val.val.spanRight) : i = Fin.last m := by
  by_contra ne
  have bound : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun eq => ne (Fin.ext eq))
  let k : Fin m := ⟨i.val, bound⟩
  have finish := chain.leftEnd k
  change (chain.component i).val.val.spanRight = x (markerPoint (chain.ray k).val) at finish
  exact (chain.ray k).property.2.1.2.not_ge (finish ▸ reaches)

/-- A turn leaving a lower component reaches the ceiling's height or
higher. Connector clearance puts it beyond an end of the ceiling, in
the first or last child accordingly. -/
theorem turn_leaves_at_end (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (exits : chain.Leaves i j) :
    (i = 0 ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (i = Fin.last m ∧ x (gapRight word g) ≤ x (markerPoint j)) := by
  have stretch := RayStationStack.incident_gaps_overlap_of_turn order turn
  have side {p q : Gap word} (inc : p = j.castSucc ∧ q = j.succ ∨ p = j.succ ∧ q = j.castSucc)
      (own : chain.Owns i p) (out : ¬ chain.Owns i q) (ov : GapOverlap x p q) :
      (i = 0 ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
        (i = Fin.last m ∧ x (gapRight word g) ≤ x (markerPoint j)) := by
    have low := (chain.owns_iff_span_overlap checked).mp own |>.1
    have high := Nat.le_of_not_gt (fun h => out (chain.owns_of_overlap checked own h ov))
    have inside : ¬ InGap x (markerPoint j) g := by
      intro passes
      have simple := (geometryValid_of_check checked).1
      have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
      rcases height_outside_turn_of_through order injective stations clear turn passes with above | below <;>
        rcases inc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have marker := chain.marker_in_owned_span checked own (inc.imp And.left And.left)
    unfold InGap at inside
    by_cases left : x (markerPoint j) ≤ x (gapLeft word g)
    · exact Or.inl ⟨chain.first_of_reaches_left (marker.1.trans left), left⟩
    · have right : x (gapRight word g) ≤ x (markerPoint j) := by omega
      exact Or.inr ⟨chain.last_of_reaches_right (right.trans marker.2), right⟩
  rcases exits with ⟨own, out⟩ | ⟨own, out⟩
  · exact side (Or.inl ⟨rfl, rfl⟩) own out stretch
  · exact side (Or.inr ⟨rfl, rfl⟩) own out stretch.symm

/-- Every exit from an interior child is a ray at one of its two
neighboring visible contacts. -/
theorem interior_exit_at_contact (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} (after : 0 < i.val) (before : i.val < m)
    {j : Fin word.length} (exits : chain.Leaves i j) :
    ∃ k : Fin m, (word.get j).switchWalls = true ∧ x (markerPoint j) = x (markerPoint (chain.ray k).val) ∧
      ((k.succ = i ∧ chain.Owns i (rightTunnelColumn word j)) ∨
        (k.castSucc = i ∧ chain.Owns i (leftTunnelColumn word j))) := by
  have ray : (word.get j).switchWalls = true := by
    by_contra nonray
    have turn := Bool.eq_false_iff.mpr nonray
    rcases chain.turn_leaves_at_end stations checked turn exits with ⟨eq, _⟩ | ⟨eq, _⟩
    · have index := congrArg Fin.val eq
      change i.val = 0 at index
      omega
    · have index := congrArg Fin.val eq
      change i.val = m at index
      omega
  rcases (chain.ray_leaves_iff checked ray).mp exits with ⟨own, starts⟩ | ⟨own, ends⟩
  · let k : Fin m := ⟨i.val - 1, by omega⟩
    have atI : k.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    have atK := chain.rightStart k
    rw [atI] at atK
    exact ⟨k, ray, starts.symm.trans atK, Or.inl ⟨atI, own⟩⟩
  · let k : Fin m := ⟨i.val, before⟩
    exact ⟨k, ray, ends.symm.trans (chain.leftEnd k), Or.inr ⟨rfl, own⟩⟩

/-- A nonterminal gap endpoint is the marker of an incident cut. -/
theorem exists_cut_at_gap_endpoint {p : Gap word} {s : WordPoint word}
    (start : p ≠ 0) (finish : p ≠ Fin.last word.length) (endpt : s = p.castSucc ∨ s = p.succ) :
    ∃ j : Fin word.length, GapIncident p j ∧ markerPoint j = s := by
  rcases endpt with rfl | rfl
  · have nonzero : 0 < p.val := Nat.pos_of_ne_zero (fun eq => start (Fin.ext eq))
    let j : Fin word.length := ⟨p.val - 1, by have := p.isLt; omega⟩
    have same : j.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
    exact ⟨j, Or.inr same.symm, Fin.ext (show j.val + 1 = p.val from congrArg Fin.val same)⟩
  · have bound : p.val < word.length :=
      lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => finish (Fin.ext eq))
    exact ⟨⟨p.val, bound⟩, Or.inl rfl, rfl⟩

private theorem gap_left_is_endpoint (p : Gap word) : gapLeft word p = p.castSucc ∨ gapLeft word p = p.succ := by
  cases dir : goingRight word p.val <;> simp [gapLeft, dir]

private theorem gap_right_is_endpoint (p : Gap word) : gapRight word p = p.castSucc ∨ gapRight word p = p.succ := by
  cases dir : goingRight word p.val <;> simp [gapRight, dir]

/-- An incident cut leaves a child if its other gap is outside the child. -/
theorem leaves_of_incident_no_cut {i : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (own : chain.Owns i p) (inc : GapIncident p j)
    (noCut : ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ)) : chain.Leaves i j := by
  rcases inc with rfl | rfl
  · exact Or.inl ⟨own, fun other => noCut ⟨own, other⟩⟩
  · exact Or.inr ⟨own, fun other => noCut ⟨other, own⟩⟩

/-- A gap incident to a leaving ray reaches the child boundary at that ray. -/
theorem owned_gap_end_at_leaving_ray (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p : Gap word} {j : Fin word.length}
    (own : chain.Owns i p) (ray : (word.get j).switchWalls = true) (leaves : chain.Leaves i j) :
    (x (gapLeft word p) = x (markerPoint j) →
      x (gapLeft word p) = (chain.component i).val.val.spanLeft) ∧
    (x (gapRight word p) = x (markerPoint j) →
      x (gapRight word p) = (chain.component i).val.val.spanRight) := by
  have bounds := chain.owner_bounds checked own
  have wide := order.gaps p
  obtain ⟨_, start⟩ | ⟨_, finish⟩ := (chain.ray_leaves_iff checked ray).mp leaves
  · exact ⟨fun eq => eq.trans start.symm, fun eq => by omega⟩
  · exact ⟨fun eq => by omega, fun eq => eq.trans finish.symm⟩

/-- A gap reaching past a ceiling endpoint belongs to the
corresponding end child. -/
theorem owner_at_ceiling_end (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} {p : Gap word} (own : chain.Owns t p) :
    (x (gapLeft word p) ≤ x (gapLeft word g) → t = 0) ∧
    (x (gapRight word g) ≤ x (gapRight word p) → t = Fin.last m) :=
  ⟨fun left => chain.first_of_reaches_left ((chain.owner_bounds checked own).1.trans left),
    fun right => chain.last_of_reaches_right (right.trans (chain.owner_bounds checked own).2)⟩

/-- A ray that leaves a child is at the extreme endpoint reached by
its owned port. -/
theorem port_bounds_of_leaving_ray (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} {p : Gap word} {j : Fin word.length}
    (own : chain.Owns t p) (ray : (word.get j).switchWalls = true) (leaves : chain.Leaves t j) :
    (gapLeft word p = markerPoint j → ∀ q, chain.Owns t q → x (markerPoint j) ≤ x (gapLeft word q)) ∧
    (gapRight word p = markerPoint j → ∀ q, chain.Owns t q → x (gapRight word q) ≤ x (markerPoint j)) := by
  have ends := chain.owned_gap_end_at_leaving_ray checked own ray leaves
  constructor
  · intro atPort q hq
    have eq := congrArg x atPort
    rw [← eq, ends.1 eq]
    exact (chain.owner_bounds checked hq).1
  · intro atPort q hq
    have eq := congrArg x atPort
    rw [← eq, ends.2 eq]
    exact (chain.owner_bounds checked hq).2

/-- A nonterminal gap in an interior child with no retained cuts spans the child. -/
theorem nonterminal_gap_spans_interior_child
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {i : Fin (m + 1)}
    (after : 0 < i.val) (before : i.val < m)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ))
    {p : Gap word} (own : chain.Owns i p) (start : p ≠ 0) (finish : p ≠ Fin.last word.length) :
    chain.Spans i p := by
  have first : 0 < p.val := Nat.pos_of_ne_zero (fun eq => start (Fin.ext eq))
  have last : p.val < word.length := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun eq => finish (Fin.ext eq))
  let prev : Fin word.length := ⟨p.val - 1, by omega⟩
  let next : Fin word.length := ⟨p.val, last⟩
  have fromPrev : prev.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  have toNext : next.castSucc = p := rfl
  have boundary (j : Fin word.length) (leaves : chain.Leaves i j) :
      x (markerPoint j) = (chain.component i).val.val.spanLeft ∨
        x (markerPoint j) = (chain.component i).val.val.spanRight := by
    obtain ⟨k, ray, _, _⟩ := chain.interior_exit_at_contact stations checked after before leaves
    exact ((chain.ray_leaves_iff checked ray).mp leaves).imp (fun h => h.2.symm) (fun h => h.2.symm)
  have left := boundary prev (Or.inr ⟨fromPrev.symm ▸ own, fun both => noCut prev ⟨both, fromPrev.symm ▸ own⟩⟩)
  have right := boundary next (Or.inl ⟨toNext.symm ▸ own, fun both => noCut next ⟨toNext.symm ▸ own, both⟩⟩)
  have prevPoint : markerPoint prev = p.castSucc := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  have nextPoint : markerPoint next = p.succ := rfl
  rw [prevPoint] at left
  rw [nextPoint] at right
  have bounds := chain.owner_bounds checked own
  have width := order.gaps p
  refine ⟨own, ?_⟩
  cases dir : goingRight word p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at bounds width ⊢ <;> omega

/-- An interior child with no retained cuts has a spanning gap if the
two word endpoints are not both in that child. -/
theorem interior_child_has_spanning_gap (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {i : Fin (m + 1)}
    (after : 0 < i.val) (before : i.val < m)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ))
    (terminals : ¬ (chain.Owns i 0 ∧ chain.Owns i (Fin.last word.length))) :
    ∃ p : Gap word, chain.Spans i p := by
  by_contra none
  have onlyTerminal {p : Gap word} (own : chain.Owns i p) : p = 0 ∨ p = Fin.last word.length := by
    by_contra! avoid
    exact none ⟨p, chain.nonterminal_gap_spans_interior_child stations checked after before noCut
      own avoid.1 avoid.2⟩
  let l : Fin m := ⟨i.val - 1, by omega⟩
  let r : Fin m := ⟨i.val, before⟩
  let p := rightTunnelColumn word (chain.ray l).val
  let q := leftTunnelColumn word (chain.ray r).val
  have atI : l.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
  have pOwn : chain.Owns i p := atI ▸ chain.rightPort l
  have qOwn : chain.Owns i q := chain.leftPort r
  have same : p = q := by
    rcases onlyTerminal pOwn with head | tail <;> rcases onlyTerminal qOwn with head' | tail'
    · exact head.trans head'.symm
    · exact (terminals ⟨head ▸ pOwn, tail' ▸ qOwn⟩).elim
    · exact (terminals ⟨head' ▸ qOwn, tail ▸ pOwn⟩).elim
    · exact tail.trans tail'.symm
  have starts := chain.rightStart l
  rw [atI] at starts
  have pStart := congrArg x (adjacent_ray_gaps (chain.ray l).val (chain.ray l).property.1).2
  have qEnd := congrArg x (adjacent_ray_gaps (chain.ray r).val (chain.ray r).property.1).1
  exact none ⟨p, pOwn, pStart.trans starts.symm, same.symm ▸ qEnd.trans (chain.leftEnd r).symm⟩

/-- The two extremes of an overlap component have opposite word-point parities. -/
def _root_.MapFolding.RayDiagram.Segment.SpanSidesOpposite
    (segment : Segment (drawWord x height)) : Prop :=
  ∀ p q : WordPoint word, x p = segment.spanLeft → x q = segment.spanRight → p.val % 2 ≠ q.val % 2

/-- When the span endpoints are the gap's own endpoints, the
span has the parity of two consecutive points of the word. -/
theorem _root_.MapFolding.RayDiagram.Segment.spanSidesOpposite_of_endpoint_span
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (left : (gapSegment order injective g).spanLeft = x (gapLeft word g))
    (right : (gapSegment order injective g).spanRight = x (gapRight word g)) :
    (gapSegment order injective g).SpanSidesOpposite := by
  intro a b atA atB
  rw [RayStationStack.coincident_point_parity order injective stations checked (atA.trans left),
    RayStationStack.coincident_point_parity order injective stations checked (atB.trans right)]
  cases heading : goingRight word g.val <;> simp [gapLeft,gapRight,heading] <;> omega

/-- A ray at least as high as a gap bounds its overlap component
whenever it lies at an endpoint of the gap. -/
theorem _root_.MapFolding.RayDiagram.Segment.span_edges_of_endpoint_ray
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true)
    (level : height (gapRun word g) ≤ height (gapRun word j.castSucc)) :
    (x (gapLeft word g) = x (markerPoint j) →
      (gapSegment order injective g).spanLeft = x (gapLeft word g)) ∧
    (x (gapRight word g) = x (markerPoint j) →
      (gapSegment order injective g).spanRight = x (gapRight word g)) := by
  let seg := gapSegment order injective
  let roof := seg g
  let atX := x (markerPoint j)
  have barrier (s : Segment (drawWord x height)) (low : s.height ≤ roof.height) :
      ¬ (s.left < atX ∧ atX < s.right) := by
    obtain ⟨p,rfl⟩ := (gapSegment_bijective order injective).2 s
    intro through
    have higher := RayStationStack.through_higher order injective (geometryValid_of_check checked).2
      ray (show InGap x (markerPoint j) p from through)
    have level' : height (gapRun word p) ≤ height (gapRun word g) := by
      simpa only [roof, seg, Segment.height, gapSegment_height] using low
    exact (level'.trans level).not_gt higher
  constructor
  · intro edge
    apply le_antisymm (span_bounds (Within.refl roof)).1
    obtain ⟨left, inside, atLeft⟩ := roof.spanLeft_attained
    rw [← atLeft]
    rw [show roof.left = atX from edge]
    by_contra! before
    have stays := inside.stays_left_of (le_of_not_gt (fun after => barrier left inside.height_le ⟨before,after⟩)) barrier
    exact (order.gaps g).not_ge (stays.trans_eq edge.symm)
  · intro edge
    refine le_antisymm ?_ (span_bounds (Within.refl roof)).2
    obtain ⟨right, inside, atRight⟩ := roof.spanRight_attained
    rw [← atRight]
    rw [edge]
    exact inside.symm.stays_left_of (show roof.right ≤ atX from edge.le) barrier

/-- Two bounding rays fix the span parity without a coverage assumption. -/
theorem _root_.MapFolding.RayDiagram.Segment.spanSidesOpposite_of_ray_endpoints
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {j k : Fin word.length}
    (rayJ : (word.get j).switchWalls = true) (rayK : (word.get k).switchWalls = true)
    (levelJ : height (gapRun word g) ≤ height (gapRun word j.castSucc))
    (levelK : height (gapRun word g) ≤ height (gapRun word k.castSucc))
    (left : x (gapLeft word g) = x (markerPoint j))
    (right : x (gapRight word g) = x (markerPoint k)) :
    (gapSegment order injective g).SpanSidesOpposite :=
  Segment.spanSidesOpposite_of_endpoint_span stations checked
    ((Segment.span_edges_of_endpoint_ray checked rayJ levelJ).1 left)
    ((Segment.span_edges_of_endpoint_ray checked rayK levelK).2 right)

/-- A middle child's span parity determines the sides of its two contacts. -/
theorem opposite_contacts_of_child_span_parity
    (parity : ∀ i, (chain.component i).val.val.ofBelowHeight.SpanSidesOpposite)
    (j k : Fin m) (next : j.val + 1 = k.val) :
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := by
  have same : j.succ = k.castSucc := Fin.ext next
  have left := (spans_ofBelowHeight (chain.component j.succ).val.val).1.trans (chain.rightStart j)
  have right := (spans_ofBelowHeight (chain.component j.succ).val.val).2.trans
    (same ▸ chain.leftEnd k)
  have sides := parity j.succ (markerPoint (chain.ray j).val) (markerPoint (chain.ray k).val)
    left.symm right.symm
  change ((chain.ray j).val.val + 1) % 2 ≠ ((chain.ray k).val.val + 1) % 2 at sides
  omega

/-- A gap that spans the middle child transfers its opposite endpoint
parities to the two adjacent ray contacts. -/
theorem opposite_contacts_of_spanning_children (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (spans : ∀ j k : Fin m, j.val + 1 = k.val → ∃ p : Gap word,
      x (gapLeft word p) = (chain.component j.succ).val.val.spanLeft ∧
      x (gapRight word p) = (chain.component j.succ).val.val.spanRight)
    (j k : Fin m) (next : j.val + 1 = k.val) :
    (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2 := by
  obtain ⟨p, lo, hi⟩ := spans j k next
  have same : j.succ = k.castSucc := Fin.ext next
  rw [chain.rightStart j] at lo
  rw [same, chain.leftEnd k] at hi
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked lo hi

private theorem ray_of_aligned_marker (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    {j k : Fin word.length} (kRay : (word.get k).switchWalls = true)
    (aligned : x (markerPoint j) = x (markerPoint k)) : (word.get j).switchWalls = true := by
  by_contra nonray
  have turn := Bool.eq_false_iff.mpr nonray
  have st : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at turn
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at turn <;>
      simp [IsStation, markerPoint, read]
  exact markerPoint_not_station ((switchWalls_eq_isRay k).symm.trans kRay) (stations st aligned ▸ st)

/-- A cut whose two columns are owned by an interior child lies
strictly between its two ray contacts. -/
theorem internal_marker_between_contacts (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} (after : 0 < i.val) (before : i.val < m) {j : Fin word.length}
    (left : chain.Owns i j.castSucc) (right : chain.Owns i j.succ) :
    (chain.component i).val.val.spanLeft < x (markerPoint j) ∧
      x (markerPoint j) < (chain.component i).val.val.spanRight := by
  have bounds := chain.marker_in_owned_span checked left (Or.inl rfl)
  have both : chain.Owns i (leftTunnelColumn word j) ∧ chain.Owns i (rightTunnelColumn word j) := by
    cases dir : goingRight word j.val <;> simp [leftTunnelColumn, rightTunnelColumn, dir, left, right]
  constructor
  · by_contra! outside
    let k : Fin m := ⟨i.val - 1, by omega⟩
    have atI : k.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    have atK := chain.rightStart k
    rw [atI] at atK
    have same := le_antisymm bounds.1 outside
    have ray := ray_of_aligned_marker stations (chain.ray k).property.1 (same.symm.trans atK)
    exact ((chain.ray_owned_right_exit checked ray both.2).mpr same) both.1
  · by_contra! outside
    let k : Fin m := ⟨i.val, before⟩
    have atK := chain.leftEnd k
    change (chain.component i).val.val.spanRight = x (markerPoint (chain.ray k).val) at atK
    have same := le_antisymm outside bounds.2
    have ray := ray_of_aligned_marker stations (chain.ray k).property.1 (same.symm.trans atK)
    exact ((chain.ray_owned_left_exit checked ray both.1).mpr same) both.2

private theorem different_components {i j : Fin (m + 1)} (ne : i ≠ j) :
    (chain.component i).val ≠ (chain.component j).val :=
  fun eq => ne (chain.component.injective (Subtype.ext eq))

private theorem overlap_same_owner (checked : check (drawWord x height) = true)
    {i j : Fin (m + 1)} {p q : Gap word} (hp : chain.Owns i p) (hq : chain.Owns j q)
    (overlap : GapOverlap x p q) : i = j := by
  by_contra different
  have apart := below_top_spans_separated checked (chain.different_components different)
  have bp := chain.owner_bounds checked hp
  have bq := chain.owner_bounds checked hq
  unfold GapOverlap at overlap
  omega

private noncomputable def index (p : Gap word) : Fin (m + 1) := by
  classical
  exact if h : ∃ i, chain.Owns i p then Classical.choose h else 0

private theorem index_owns {p : Gap word} (mem : p ∈ chain.lowerColumns) : chain.Owns (chain.index p) p := by
  unfold index
  rw [dite_eq_left (chain.mem_lowerColumns.mp mem)]
  exact Classical.choose_spec (chain.mem_lowerColumns.mp mem)

private theorem index_eq_of_owns (checked : check (drawWord x height) = true)
    {p : Gap word} {i : Fin (m + 1)} (own : chain.Owns i p) : chain.index p = i :=
  chain.overlap_same_owner checked (chain.index_owns (chain.mem_lowerColumns.mpr ⟨i, own⟩)) own
    ⟨order.gaps p, order.gaps p⟩

/-- Each lower gap belongs to at most one child. -/
theorem owns_unique (checked : check (drawWord x height) = true)
    {i j : Fin (m + 1)} {p : Gap word} (hp : chain.Owns i p) (hq : chain.Owns j p) :
    i = j :=
  chain.overlap_same_owner checked hp hq ⟨order.gaps p, order.gaps p⟩

/-- Every joining cut of the lower partition is a ray aligned with the
visible contact between its two child components. -/
theorem exists_aligned_contact (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    (mem : TunnelInsertion.RetainedCut chain.lowerColumns j)
    (cross : chain.index j.castSucc ≠ chain.index j.succ) :
    ∃ k : Fin m, (word.get j).switchWalls = true ∧
      chain.index (leftTunnelColumn word j) = k.castSucc ∧
      chain.index (rightTunnelColumn word j) = k.succ ∧ x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  have ray : (word.get j).switchWalls = true := by
    by_contra! turn
    exact cross (chain.overlap_same_owner checked (chain.index_owns mem.1) (chain.index_owns mem.2)
      (RayStationStack.incident_gaps_overlap_of_turn order (Bool.eq_false_iff.mpr turn)))
  let p := leftTunnelColumn word j
  let q := rightTunnelColumn word j
  have pqMem : p ∈ chain.lowerColumns ∧ q ∈ chain.lowerColumns := by
    cases dir : goingRight word j.val <;>
      simp [p, q, leftTunnelColumn, rightTunnelColumn, dir, mem.1, mem.2]
  have pOwn := chain.index_owns pqMem.1
  have qOwn := chain.index_owns pqMem.2
  have pqNe : chain.index p ≠ chain.index q := by
    cases dir : goingRight word j.val <;>
      simpa [p, q, leftTunnelColumn, rightTunnelColumn, dir, ne_comm] using cross
  let A := chain.component (chain.index p)
  let B := chain.component (chain.index q)
  have ab := below_top_spans_separated checked (chain.different_components pqNe)
  have pBound := chain.owner_bounds checked pOwn
  have qBound := chain.owner_bounds checked qOwn
  change A.val.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.val.spanRight at pBound
  change B.val.val.spanLeft ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ B.val.val.spanRight at qBound
  change A.val.val.spanRight ≤ B.val.val.spanLeft ∨ B.val.val.spanRight ≤ A.val.val.spanLeft at ab
  obtain ⟨pEnd, qStart⟩ := adjacent_ray_gaps j ray
  change gapRight word p = markerPoint j at pEnd
  change gapLeft word q = markerPoint j at qStart
  have touch : A.val.val.spanRight = x (markerPoint j) ∧ B.val.val.spanLeft = x (markerPoint j) := by
    have pw := order.gaps p
    have qw := order.gaps q
    rw [pEnd] at pw pBound
    rw [qStart] at qw qBound
    omega
  have inside : InGap x (markerPoint j) g :=
    ⟨touch.1 ▸ A.property.2, touch.2 ▸ B.property.1⟩
  obtain ⟨r, align, visible⟩ := (visible_ray_iff_lower_components_touch order injective stations checked inside).mpr
    ⟨A.val, B.val, touch.1, touch.2⟩
  let k := chain.ray.symm ⟨r, visible⟩
  have atK : (chain.ray k).val = r := congrArg Subtype.val (chain.ray.apply_symm_apply ⟨r, visible⟩)
  have atX := align.symm.trans (congrArg (x ∘ markerPoint) atK.symm)
  have atLeft : A.val.val.spanRight = (chain.component k.castSucc).val.val.spanRight :=
    touch.1.trans (atX.trans (chain.leftEnd k).symm)
  have atRight : B.val.val.spanLeft = (chain.component k.succ).val.val.spanLeft :=
    touch.2.trans (atX.trans (chain.rightStart k).symm)
  have width (C : LowerComponent (gapSegment order injective g)) : C.val.spanLeft < C.val.spanRight := by
    simpa only [(spans_ofBelowHeight C.val).1, (spans_ofBelowHeight C.val).2] using
      C.val.ofBelowHeight.span_nonempty checked
  have leftEq : chain.index p = k.castSucc := by
    by_contra different
    have sep := below_top_spans_separated checked (chain.different_components different)
    have wa := width A.val
    have wl := width (chain.component k.castSucc).val
    change A.val.val.spanRight ≤ (chain.component k.castSucc).val.val.spanLeft ∨
      (chain.component k.castSucc).val.val.spanRight ≤ A.val.val.spanLeft at sep
    omega
  have rightEq : chain.index q = k.succ := by
    by_contra different
    have sep := below_top_spans_separated checked (chain.different_components different)
    have wb := width B.val
    have wr := width (chain.component k.succ).val
    change B.val.val.spanRight ≤ (chain.component k.succ).val.val.spanLeft ∨
      (chain.component k.succ).val.val.spanRight ≤ B.val.val.spanLeft at sep
    omega
  exact ⟨k, ray, leftEq, rightEq, atX⟩

/-- A cut retained below the ceiling stays in one child or is aligned
with a visible ray contact between children. -/
theorem retained_cut_in_child_or_at_contact
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {j : Fin word.length} (mem : RetainedCut chain.lowerColumns j) :
    (∃ t, chain.Owns t j.castSucc ∧ chain.Owns t j.succ) ∨
      (∃ k : Fin m, x (markerPoint j) = x (markerPoint (chain.ray k).val)) := by
  by_cases same : chain.index j.castSucc = chain.index j.succ
  · exact Or.inl ⟨_, chain.index_owns mem.1, same.symm ▸ chain.index_owns mem.2⟩
  · obtain ⟨k, _, _, _, aligned⟩ := chain.exists_aligned_contact stations checked mem same
    exact Or.inr ⟨k, aligned⟩

/-- If children retain only turns, every ray retained below the
ceiling is aligned with one of its visible contacts. -/
theorem exists_aligned_contact_of_no_retained_rays
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (onlyTurns : ∀ t (j : Fin word.length), chain.Owns t j.castSucc → chain.Owns t j.succ →
      (word.get j).switchWalls = false)
    {j : Fin word.length} (mem : RetainedCut chain.lowerColumns j)
    (ray : (word.get j).switchWalls = true) :
    ∃ k : Fin m, x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  rcases chain.retained_cut_in_child_or_at_contact stations checked mem with ⟨t, a, b⟩ | atContact
  · exact Bool.noConfusion (ray.symm.trans (onlyTurns t j a b))
  · exact atContact

/-- If the children retain no cuts, every cut retained below the
ceiling joins at one of its visible ray abscissas. -/
theorem exists_aligned_contact_of_no_retained_cuts
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (noCut : ∀ i (j : Fin word.length), ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ))
    {j : Fin word.length} (mem : RetainedCut chain.lowerColumns j) :
    ∃ k : Fin m, (word.get j).switchWalls = true ∧ x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  have different : chain.index j.castSucc ≠ chain.index j.succ := fun eq =>
    noCut _ j ⟨chain.index_owns mem.1, eq.symm ▸ chain.index_owns mem.2⟩
  obtain ⟨k, ray, _, _, aligned⟩ := chain.exists_aligned_contact stations checked mem different
  exact ⟨k, ray, aligned⟩

/-- The components under a covered ceiling form a geometric chain.
The label and actual folded side at each contact determine its direction. -/
noncomputable def sections (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) :
    RayChainSections first x chain.lowerColumns m where
  index := chain.index
  abscissa k := x (markerPoint (chain.ray k).val)
  advance k :=
    if h : k < m then RayStationStack.leftBelow first word (chain.ray ⟨k,h⟩).val else false
  overlap pm qm ov := chain.overlap_same_owner checked (chain.index_owns pm) (chain.index_owns qm) ov
  contacts j mem cross := by
    obtain ⟨k, ray, left, right, atX⟩ := chain.exists_aligned_contact stations checked mem cross
    have aligned := RayStationStack.aligned_agree order injective stations checked ray (chain.ray k).property.1 atX
    refine ⟨k,ray,left,right,atX,?_⟩
    rw [dite_eq_left k.isLt, RayStationStack.leftBelow, RayStationStack.leftBelow,
      aligned.1, aligned.2]

@[simp] theorem mem_sections_part {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p : Gap word} :
    p ∈ (chain.sections first stations checked).part i ↔ chain.Owns i p := by
  rw [RayChainSections.mem_part]
  change p ∈ chain.lowerColumns ∧ chain.index p = i ↔ chain.Owns i p
  exact ⟨fun h => h.2 ▸ chain.index_owns h.1,
    fun own => ⟨chain.mem_lowerColumns.mpr ⟨i, own⟩, chain.index_eq_of_owns checked own⟩⟩

/-- The lower components, with contact directions and side indices
inherited from the checked drawing. -/
noncomputable def partition (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2) :
    RayChainPartition first x chain.lowerColumns m where
  index := chain.index
  abscissa k := x (markerPoint (chain.ray k).val)
  phase := chain.phase
  advance := chain.advance first
  overlap pm qm ov := chain.overlap_same_owner checked (chain.index_owns pm) (chain.index_owns qm) ov
  contacts j mem cross := by
    obtain ⟨k, ray, left, right, atX⟩ := chain.exists_aligned_contact stations checked mem cross
    have aligned := RayStationStack.aligned_agree order injective stations checked ray (chain.ray k).property.1 atX
    exact ⟨k, ray, left, right, atX, aligned.2.trans (chain.contact_parity opposite k), by
      rw [advance_eq chain first opposite k, RayStationStack.leftBelow, RayStationStack.leftBelow,
        aligned.1, aligned.2]⟩

@[simp] theorem mem_partition_part {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (opposite)
    {i : Fin (m + 1)} {p : Gap word} :
    p ∈ (chain.partition first stations checked opposite).part i ↔ chain.Owns i p := by
  rw [RayChainPartition.mem_part]
  change p ∈ chain.lowerColumns ∧ chain.index p = i ↔ chain.Owns i p
  exact ⟨fun h => h.2 ▸ chain.index_owns h.1,
    fun own => ⟨chain.mem_lowerColumns.mpr ⟨i, own⟩, chain.index_eq_of_owns checked own⟩⟩

/-- Without retained cuts the overlap forest determines a local order
that preserves every ancestor containment. -/
theorem child_order_of_no_retained_cuts_with_containment (first : Bool)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (t : Fin (m + 1))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns t j.castSucc ∧ chain.Owns t j.succ)) :
    ∃ out : (chain.partition first stations checked opposite).ChildOrder height t,
      ∀ {p q : Gap word}, (gapSegment order injective p).Within (gapSegment order injective q) →
        p ≠ q →
        InsideTunnel (coordinateInterval out.order.coord p) (coordinateInterval out.order.coord q) := by
  obtain ⟨wall, injectWalls, ordered, nest, apart, _⟩ :=
    Segment.exists_ordered_component_walls checked (fun _ => false)
  let seg := gapSegment order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  let part := chain.partition first stations checked opposite
  have inj := gapSegment_injective order injective
  have distinct : Function.Injective coord := by
    intro p q eq
    obtain ⟨side, column⟩ := Prod.mk.inj (injectWalls eq)
    exact Prod.ext side (inj column)
  have laminar {p q : Gap word} (different : p ≠ q) :
      LaminarTunnels (coordinateInterval coord p) (coordinateInterval coord q) := by
    by_cases pq : (seg p).Within (seg q)
    · exact Or.inr (Or.inr (Or.inl (nest pq (inj.ne different))))
    by_cases qp : (seg q).Within (seg p)
    · exact Or.inr (Or.inr (Or.inr (nest qp (inj.ne different.symm))))
    exact (apart pq qp).elim Or.inl (fun h => Or.inr (Or.inl h))
  have empty (j : Fin word.length) (kept : RetainedCut (part.part t) j) : False :=
    noCut j ⟨(chain.mem_partition_part stations checked opposite).mp kept.1,
      (chain.mem_partition_part stations checked opposite).mp kept.2⟩
  let layout : PartialWallOrder first word.get (part.part t) :=
    ⟨coord, distinct.injOn, fun p _ => ordered (seg p), fun _ _ ne => laminar ne,
      fun j kept => (empty j kept).elim, fun j _ kept => (empty j kept).elim⟩
  refine ⟨⟨layout, ?_, fun j _ p _ _ a k kept => (empty k kept).elim⟩, ?_⟩
  · intro p q _ _ overlap low
    have h : (seg p).height < (seg q).height := by simpa only [seg, Segment.height, gapSegment_height] using low
    exact nest (Within.of_overlap h.le overlap) (fun eq => h.ne (congrArg Segment.height eq))
  · intro p q within ne
    exact nest within (inj.ne ne)

/-- With no retained cut in a child, overlap nesting supplies its order
and every incident wall is exposed. -/
theorem child_order_of_no_retained_cuts (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (i : Fin (m + 1))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ)) :
    Nonempty ((chain.partition first stations checked opposite).ChildOrder height i) := by
  obtain ⟨order, _⟩ := chain.child_order_of_no_retained_cuts_with_containment first stations checked opposite i noCut
  exact ⟨order⟩

/-- The no-cut order applies independently to every child. -/
theorem child_orders_of_no_retained_cuts (first : Bool)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (noCut : ∀ i (j : Fin word.length), ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ)) :
    Nonempty (∀ i, (chain.partition first stations checked opposite).ChildOrder height i) :=
  ⟨fun i => Classical.choice (chain.child_order_of_no_retained_cuts first stations checked opposite i (noCut i))⟩

/-- Assemble the lower gaps using a strip order with the requested
end exposures. Each exposed end keeps its exterior walls. -/
theorem exists_lower_wall_order_of_end_order {first : Bool} {needStart needFinish : Prop}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (strip : Nonempty (RayChain.EndOrder m (chain.advance first) needStart needFinish))
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ i, (chain.partition first stations checked opposite).ChildOrder height i) :
    ∃ lower : TunnelInsertion.PartialWallOrder first word.get chain.lowerColumns,
      (∀ {p q}, p ∈ chain.lowerColumns → q ∈ chain.lowerColumns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval lower.coord p) (coordinateInterval lower.coord q)) ∧
      (∀ i, SameComparisons ((chain.partition first stations checked opposite).part i)
        lower.coord (children i).order.coord) ∧
      (needStart → ∀ {p : Wall word.length}, chain.Owns 0 p.2 →
        (children 0).order.Exposed ((chain.phase + 1) % 2) p →
        lower.Exposed ((chain.phase + 1) % 2) p) ∧
      (needFinish → ∀ {p : Wall word.length}, chain.Owns (Fin.last m) p.2 →
        (children (Fin.last m)).order.Exposed ((chain.phase + m) % 2) p →
        lower.Exposed ((chain.phase + m) % 2) p) := by
  obtain ⟨strip⟩ := strip
  obtain ⟨lower, contains, compare, start, finish⟩ := (chain.partition first stations checked opposite).assemble
    order injective children strip
  exact ⟨lower, contains, compare,
    fun use {_} mem free => start ((chain.mem_partition_part stations checked opposite).mpr mem) use free,
    fun use {_} mem free => finish ((chain.mem_partition_part stations checked opposite).mpr mem) use free⟩

theorem exists_lower_wall_order {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ i, (chain.partition first stations checked opposite).ChildOrder height i) :
    ∃ lower : TunnelInsertion.PartialWallOrder first word.get chain.lowerColumns,
      (∀ {p q}, p ∈ chain.lowerColumns → q ∈ chain.lowerColumns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval lower.coord p) (coordinateInterval lower.coord q)) ∧
      (∀ i, SameComparisons ((chain.partition first stations checked opposite).part i)
        lower.coord (children i).order.coord) ∧
      (∀ {p : Wall word.length}, chain.Owns 0 p.2 →
        (children 0).order.Exposed ((chain.phase + 1) % 2) p →
        lower.Exposed ((chain.phase + 1) % 2) p) ∧
      (∀ {p : Wall word.length}, chain.Owns (Fin.last m) p.2 →
        (children (Fin.last m)).order.Exposed ((chain.phase + m) % 2) p →
        lower.Exposed ((chain.phase + m) % 2) p) := by
  obtain ⟨strip⟩ := chain.exists_order first checked covered
  obtain ⟨lower, contains, compare, start, finish⟩ :=
    chain.exists_lower_wall_order_of_end_order stations checked ⟨strip.withEndRequirements True True⟩ opposite children
  exact ⟨lower, contains, compare, start trivial, finish trivial⟩

/-- The partition includes exactly the strict descendants of the ceiling
in the overlap forest. -/
theorem mem_lowerColumns_iff_within (checked : check (drawWord x height) = true) {p : Gap word} :
    p ∈ chain.lowerColumns ↔ (gapSegment order injective p).height < (gapSegment order injective g).height ∧
      (gapSegment order injective p).Within (gapSegment order injective g) := by
  let top := gapSegment order injective g
  let s := gapSegment order injective p
  rw [chain.mem_lowerColumns]
  constructor
  · rintro ⟨i, own⟩
    let A := (chain.component i).val
    have meet : MeetsCeiling top A := (chain.component i).property
    obtain ⟨b, h, overlap⟩ := (contact_iff_span_overlap checked A.val).mpr meet
    have upper : A.val.ofBelowHeight.height < top.height := (mem_belowHeight.mp A.val.runMem).2
    have bound : A.val.height ≤ top.height - 1 := by
      change A.val.ofBelowHeight.height ≤ top.height - 1
      omega
    have toTop : A.val.ofBelowHeight.Within top :=
      (connects_to_highest_iff_contact checked).mpr ⟨b, h.symm.mono bound, overlap⟩
    exact ⟨chain.owner_low own, own.trans toTop⟩
  · rintro ⟨low, within⟩
    let a := s.toBelowHeight low
    obtain ⟨A, member⟩ := exists_top_belowHeight checked a
    have aWithin : a.ofBelowHeight.Within top := by simpa only [a, ofBelowHeight_toBelowHeight] using within
    obtain ⟨b, h, overlap⟩ := (connects_to_highest_iff_contact checked).mp aWithin
    have upper : A.val.ofBelowHeight.height < top.height := (mem_belowHeight.mp A.val.runMem).2
    have path := (member.symm.mono (show A.val.height ≤ top.height - 1 from by
      change A.val.ofBelowHeight.height ≤ top.height - 1
      omega)).trans h
    have bMember := A.property.contains_connected path
    have meet : MeetsCeiling top A := (contact_iff_span_overlap checked A.val).mp ⟨b, bMember, overlap⟩
    obtain ⟨i, eq⟩ := chain.component.surjective ⟨A, meet⟩
    refine ⟨i, ?_⟩
    unfold Owns
    rw [eq]
    simpa only [a, ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr member

private theorem mem_lowerColumns_height_lt {p : Gap word} (pm : p ∈ chain.lowerColumns) :
    height (gapRun word p) < height (gapRun word g) := by
  obtain ⟨i, own⟩ := chain.mem_lowerColumns.mp pm
  have low := chain.owner_low own
  simpa only [Segment.height, gapSegment_height] using low

private theorem enclosing : EnclosingTurns chain.lowerColumns g word.get := by
  intro j incident
  rcases incident with ⟨atG, mem⟩ | ⟨atG, mem⟩
  · have low : height (gapRun word j.succ) < height (gapRun word j.castSucc) :=
      atG.symm ▸ chain.mem_lowerColumns_height_lt mem
    rw [ite_eq_left atG]
    cases read : word.get j
    · exact (low.ne' (congrArg height (ray_same_run j (read ▸ rfl)))).elim
    · exact (low.ne' (congrArg height (ray_same_run j (read ▸ rfl)))).elim
    · rfl
    · exact ((order.west j read).not_gt low).elim
  · have low : height (gapRun word j.castSucc) < height (gapRun word j.succ) :=
      atG.symm ▸ chain.mem_lowerColumns_height_lt mem
    have distinct : j.castSucc ≠ g := fun eq => (lt_irrefl _) (eq.symm ▸ atG.symm ▸ low)
    rw [ite_eq_right distinct]
    cases read : word.get j
    · exact (low.ne (congrArg height (ray_same_run j (read ▸ rfl)))).elim
    · exact (low.ne (congrArg height (ray_same_run j (read ▸ rfl)))).elim
    · exact ((order.east j read).not_gt low).elim
    · rfl

/-- The lower port of a turn incident to the ceiling lies in an end
child and shares that geometric endpoint with the ceiling. -/
theorem incident_turn_port_at_end (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    (incident : IncidentCut chain.lowerColumns g j) :
    (chain.Owns 0 (portColumn g j) ∧ x (markerPoint j) = x (gapLeft word g) ∧
      x (gapLeft word (portColumn g j)) = x (markerPoint j)) ∨
    (chain.Owns (Fin.last m) (portColumn g j) ∧ x (markerPoint j) = x (gapRight word g) ∧
      x (gapRight word (portColumn g j)) = x (markerPoint j)) := by
  obtain ⟨i, own⟩ := chain.mem_lowerColumns.mp (port_mem incident)
  have no : ¬ chain.Owns i g := fun own => (lt_irrefl _) (chain.owner_low own)
  have turn : (word.get j).switchWalls = false := by
    have letter := chain.enclosing j incident
    split at letter <;> rw [letter] <;> rfl
  have ov := RayStationStack.incident_gaps_overlap_of_turn order turn
  have distinct : j.castSucc ≠ j.succ := fun eq =>
    (Nat.ne_of_lt (Nat.lt_succ_self j.val)) (congrArg Fin.val eq)
  have info : chain.Leaves i j ∧ GapIncident (portColumn g j) j ∧ GapIncident g j ∧
      GapOverlap x (portColumn g j) g := by
    rcases incident with ⟨eq, _⟩ | ⟨eq, _⟩
    · have port : portColumn g j = j.succ := by simp [portColumn, eq]
      exact ⟨Or.inr ⟨port ▸ own, eq.symm ▸ no⟩, Or.inr port, Or.inl eq.symm, by rw [port, ← eq]; exact ov.symm⟩
    · have notLeft : j.castSucc ≠ g := fun atG => distinct (atG.trans eq.symm)
      have port : portColumn g j = j.castSucc := by simp [portColumn, notLeft]
      exact ⟨Or.inl ⟨port ▸ own, eq.symm ▸ no⟩, Or.inl port, Or.inr eq.symm, by rwa [port, ← eq]⟩
  have pAt := marker_at_end_of_incident_gap (x := x) info.2.1
  have gAt := marker_at_end_of_incident_gap (x := x) info.2.2.1
  have width := order.gaps g
  have overlap := info.2.2.2
  change x (gapLeft word (portColumn g j)) < x (gapRight word g) ∧
    x (gapLeft word g) < x (gapRight word (portColumn g j)) at overlap
  rcases chain.turn_leaves_at_end stations checked turn info.1 with ⟨first, left⟩ | ⟨last, right⟩
  · exact Or.inl ⟨first ▸ own, by omega, by omega⟩
  · exact Or.inr ⟨last ▸ own, by omega, by omega⟩

/-- When the end children retain no cuts, a nonterminal lower port
of a ceiling turn reaches the first or last internal ray contact. -/
theorem nonterminal_turn_port_reaches_contact_of_no_end_cuts
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (noEndCuts : ∀ i : Fin (m + 1), (i = 0 ∨ i = Fin.last m) →
      ∀ k : Fin word.length, ¬ (chain.Owns i k.castSucc ∧ chain.Owns i k.succ))
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j)
    (nonempty : 0 < m) (start : portColumn g j ≠ 0) (finish : portColumn g j ≠ Fin.last word.length) :
    (x (markerPoint j) = x (gapLeft word g) →
      x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word g) →
      x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft) := by
  let p := portColumn g j
  have gWidth := order.gaps g
  have pWidth := order.gaps p
  have apart : (0 : Fin (m + 1)) ≠ Fin.last m :=
    fun eq => nonempty.ne (congrArg Fin.val eq)
  rcases chain.incident_turn_port_at_end stations checked incident with ⟨own, marker, atP⟩ | ⟨own, marker, atP⟩
  · refine ⟨fun _ => ?_, fun impossible => by omega⟩
    obtain ⟨k, inc, point⟩ := exists_cut_at_gap_endpoint start finish (gap_right_is_endpoint p)
    have leaves := chain.leaves_of_incident_no_cut own inc (noEndCuts 0 (Or.inl rfl) k)
    have past : x (gapLeft word g) < x (markerPoint k) :=
      marker.symm.trans_lt (atP.symm.trans_lt (pWidth.trans_eq (congrArg x point).symm))
    have ray : (word.get k).switchWalls = true := by
      by_contra nonray
      have turn := Bool.eq_false_iff.mpr nonray
      rcases chain.turn_leaves_at_end stations checked turn leaves with ⟨_, left⟩ | ⟨last, _⟩
      · exact past.not_ge left
      · exact apart last
    exact (chain.owned_gap_end_at_leaving_ray checked own ray leaves).2 (congrArg x point).symm
  · refine ⟨fun impossible => by omega, fun _ => ?_⟩
    obtain ⟨k, inc, point⟩ := exists_cut_at_gap_endpoint start finish (gap_left_is_endpoint p)
    have leaves := chain.leaves_of_incident_no_cut own inc (noEndCuts _ (Or.inr rfl) k)
    have past : x (markerPoint k) < x (gapRight word g) :=
      (congrArg x point).trans_lt (pWidth.trans_eq (atP.trans marker))
    have ray : (word.get k).switchWalls = true := by
      by_contra nonray
      have turn := Bool.eq_false_iff.mpr nonray
      rcases chain.turn_leaves_at_end stations checked turn leaves with ⟨first, _⟩ | ⟨_, right⟩
      · exact apart first.symm
      · exact past.not_ge right
    exact (chain.owned_gap_end_at_leaving_ray checked own ray leaves).1 (congrArg x point).symm

theorem nonterminal_turn_port_reaches_contact
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (noCut : ∀ i (k : Fin word.length), ¬ (chain.Owns i k.castSucc ∧ chain.Owns i k.succ))
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j)
    (nonempty : 0 < m) (start : portColumn g j ≠ 0) (finish : portColumn g j ≠ Fin.last word.length) :
    (x (markerPoint j) = x (gapLeft word g) →
      x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
    (x (markerPoint j) = x (gapRight word g) →
      x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft) :=
  chain.nonterminal_turn_port_reaches_contact_of_no_end_cuts stations checked (fun i _ => noCut i)
    incident nonempty start finish

/-- With at least one internal contact, a nonterminal exterior
port spans its end child if the child retains no cuts and any turn
incident to the port connects it to the ceiling. -/
theorem nonterminal_exterior_ray_port_spans
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (nonempty : 0 < m)
    {i : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (own : chain.Owns i p) (ray : (word.get j).switchWalls = true)
    (start : p ≠ 0) (finish : p ≠ Fin.last word.length)
    (noCut : ∀ k : Fin word.length, ¬ (chain.Owns i k.castSucc ∧ chain.Owns i k.succ))
    (turns : ∀ k : Fin word.length, GapIncident p k → (word.get k).switchWalls = false →
      IncidentCut chain.lowerColumns g k ∧ portColumn g k = p)
    (boundary : (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j))) :
    chain.Spans i p := by
  have bounds := chain.owner_bounds checked own
  have wide := order.gaps p
  have apart : (0 : Fin (m + 1)) ≠ Fin.last m :=
    fun eq => nonempty.ne (congrArg Fin.val eq)
  have rayAt (point : WordPoint word) (endpt : point = p.castSucc ∨ point = p.succ)
      (aligned : x point = x (markerPoint j)) :
      ∃ k : Fin word.length, (word.get k).switchWalls = true ∧ chain.Leaves i k ∧ markerPoint k = point := by
    obtain ⟨k, inc, eq⟩ := exists_cut_at_gap_endpoint start finish endpt
    exact ⟨k, ray_of_aligned_marker stations ray ((congrArg x eq).trans aligned),
      chain.leaves_of_incident_no_cut own inc (noCut k), eq⟩
  rcases boundary with ⟨left, near⟩ | ⟨right, near⟩
  · have atFirst := chain.first_of_reaches_left (bounds.1.trans (left.trans_le near))
    obtain ⟨l, rayL, leavesL, atL⟩ := rayAt _ (gap_left_is_endpoint p) left
    obtain ⟨r, incR, atR⟩ := exists_cut_at_gap_endpoint start finish (gap_right_is_endpoint p)
    have rayR : (word.get r).switchWalls = true := by
      by_contra notRay
      obtain ⟨incident, port⟩ := turns r incR (Bool.eq_false_iff.mpr notRay)
      have endChild := chain.incident_turn_port_at_end stations checked incident
      rw [port] at endChild
      rcases endChild with ⟨_, _, equal⟩ | ⟨atLast, _, _⟩
      · exact wide.ne (equal.trans (congrArg x atR))
      · exact apart (atFirst.symm.trans (chain.overlap_same_owner checked own atLast ⟨wide, wide⟩))
    have leavesR := chain.leaves_of_incident_no_cut own incR (noCut r)
    exact ⟨own,
      (chain.owned_gap_end_at_leaving_ray checked own rayL leavesL).1 (congrArg x atL).symm,
      (chain.owned_gap_end_at_leaving_ray checked own rayR leavesR).2 (congrArg x atR).symm⟩
  · have atLast := chain.last_of_reaches_right (near.trans (right.symm.trans_le bounds.2))
    obtain ⟨r, rayR, leavesR, atR⟩ := rayAt _ (gap_right_is_endpoint p) right
    obtain ⟨l, incL, atL⟩ := exists_cut_at_gap_endpoint start finish (gap_left_is_endpoint p)
    have rayL : (word.get l).switchWalls = true := by
      by_contra notRay
      obtain ⟨incident, port⟩ := turns l incL (Bool.eq_false_iff.mpr notRay)
      have endChild := chain.incident_turn_port_at_end stations checked incident
      rw [port] at endChild
      rcases endChild with ⟨atFirst, _, _⟩ | ⟨_, _, equal⟩
      · exact apart ((chain.overlap_same_owner checked own atFirst ⟨wide, wide⟩).symm.trans atLast)
      · exact wide.ne (equal.trans (congrArg x atL)).symm
    have leavesL := chain.leaves_of_incident_no_cut own incL (noCut l)
    exact ⟨own,
      (chain.owned_gap_end_at_leaving_ray checked own rayL leavesL).1 (congrArg x atL).symm,
      (chain.owned_gap_end_at_leaving_ray checked own rayR leavesR).2 (congrArg x atR).symm⟩

/-- A turn port that reaches the neighboring internal contact uses
the exposed exterior side of its end child. -/
theorem turn_ports_use_exposed_ends (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (spans : ∀ j, IncidentCut chain.lowerColumns g j → 0 < m →
      (x (markerPoint j) = x (gapLeft word g) →
        x (gapRight word (portColumn g j)) = (chain.component 0).val.val.spanRight) ∧
      (x (markerPoint j) = x (gapRight word g) →
        x (gapLeft word (portColumn g j)) = (chain.component (Fin.last m)).val.val.spanLeft))
    {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
    (chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
    (chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2) := by
  have whereAt := chain.incident_turn_port_at_end stations checked incident
  by_cases empty : m = 0
  · have ends : (0 : Fin (m + 1)) = Fin.last m := Fin.ext empty.symm
    have own : chain.Owns 0 (portColumn g j) :=
      whereAt.elim And.left (fun h => ends.symm ▸ h.1)
    by_cases side : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨own, side⟩
    · exact Or.inr ⟨ends ▸ own, by omega⟩
  have nonempty := Nat.pos_of_ne_zero empty
  obtain ⟨atLeft, atRight⟩ := spans j incident nonempty
  rcases whereAt with ⟨own, marker, port⟩ | ⟨own, marker, port⟩
  · let k : Fin m := ⟨0, nonempty⟩
    have atK := chain.leftEnd k
    change (chain.component 0).val.val.spanRight = x (markerPoint (chain.ray k).val) at atK
    have diff := Blocks.opposite_sides_of_spanning_gap order injective stations checked port
      ((atLeft marker).trans atK)
    have side := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at side
    exact Or.inl ⟨own, by omega⟩
  · let k : Fin m := ⟨m - 1, by omega⟩
    have endIndex : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have atK := chain.rightStart k
    rw [endIndex] at atK
    have diff := Blocks.opposite_sides_of_spanning_gap order injective stations checked
      ((atRight marker).trans atK) port
    have side := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at side
    exact Or.inr ⟨own, by omega⟩

private theorem no_same_side_turn_at_ray_port_endpoint
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    {p : Gap word} {j k : Fin word.length} (turn : (word.get j).switchWalls = false)
    (ray : (word.get k).switchWalls = true) (port : GapIncident p k) (side : j.val % 2 = k.val % 2) :
    x (markerPoint j) ≠ x (gapLeft word p) ∧ x (markerPoint j) ≠ x (gapRight word p) := by
  have different : j ≠ k := fun eq => Bool.false_ne_true (turn.symm.trans (eq ▸ ray))
  have station : IsStation word (markerPoint j) := by
    change word[j.val].switchWalls = false at turn
    cases read : word[j.val] <;> simp [Junction.switchWalls, read] at turn <;> simp [IsStation, markerPoint, read]
  have impossible (q : WordPoint word) (endpoint : q = p.castSucc ∨ q = p.succ)
      (equal : x (markerPoint j) = x q) : False := by
    have same := stations station equal
    have incident : GapIncident p j := by
      rcases endpoint with start | finish
      · exact Or.inr (Fin.ext (congrArg Fin.val (same.trans start)).symm)
      · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg Fin.val (same.trans finish))).symm)
    obtain ⟨ll, lr, rl, rr⟩ := separated_cuts different side
    rcases incident with rfl | rfl <;> rcases port with eq | eq
    exacts [ll eq, lr eq, rl eq, rr eq]
  cases dir : goingRight word p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] <;>
    first | exact ⟨impossible _ (Or.inr rfl), impossible _ (Or.inl rfl)⟩ |
      exact ⟨impossible _ (Or.inl rfl), impossible _ (Or.inr rfl)⟩

/-- If an exterior ray port spans its child, a ceiling turn in that
child on the same folded side encloses the port by overlap nesting. -/
theorem spanning_exterior_port_below_turn (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    {i : Fin (m + 1)} {p : Gap word} {j k : Fin word.length}
    (ray : (word.get k).switchWalls = true) (port : GapIncident p k) (side : j.val % 2 = k.val % 2)
    (incident : IncidentCut chain.lowerColumns g j)
    (pOwn : chain.Owns i p) (qOwn : chain.Owns i (portColumn g j))
    (spanLeft : x (gapLeft word p) = (chain.component i).val.val.spanLeft)
    (spanRight : x (gapRight word p) = (chain.component i).val.val.spanRight) :
    GapOverlap x p (portColumn g j) ∧ height (gapRun word p) < height (gapRun word (portColumn g j)) := by
  have turn : (word.get j).switchWalls = false := by
    have letter := chain.enclosing j incident
    split at letter <;> rw [letter] <;> rfl
  have qInc : GapIncident (portColumn g j) j := by
    unfold portColumn
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have distinct := no_same_side_turn_at_ray_port_endpoint stations turn ray port side
  have spans := chain.marker_in_owned_span checked qOwn qInc
  rw [← spanLeft, ← spanRight] at spans
  have pass : InGap x (markerPoint j) p :=
    ⟨lt_of_le_of_ne spans.1 distinct.1.symm, lt_of_le_of_ne spans.2 distinct.2⟩
  have clear := (simpleCenterline_drawWord_iff_of_order order injective stations).mp
    (geometryValid_of_check checked).1
  have low := ((chain.owns_iff_span_overlap checked).mp pOwn).1
  have overlap : GapOverlap x p (portColumn g j) := by
    apply gap_overlap_at_end pass (order.gaps _)
    rcases qInc with eq | eq
    · rw [eq]; exact Or.inr rfl
    · rw [eq]; exact Or.inl rfl
  have sides := height_outside_turn_of_through order injective stations clear turn pass
  have high : height (gapRun word p) < height (gapRun word j.castSucc) ∧
      height (gapRun word p) < height (gapRun word j.succ) := by
    apply sides.resolve_left
    rcases incident with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact fun h => low.not_gt (eq ▸ h.1)
    · exact fun h => low.not_gt (eq ▸ h.2)
  refine ⟨overlap, ?_⟩
  rcases qInc with eq | eq
  · rw [eq]; exact high.1
  · rw [eq]; exact high.2

/-- A spanning lower port at an exterior ray uses the exposed side
of an end child. If the chain is empty, both sides belong to its only child. -/
theorem spanning_ray_port_uses_exposed_end (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    {i : Fin (m + 1)} {j : Fin word.length} {p : Gap word}
    (spans : chain.Spans i p)
    (boundary : (x (gapLeft word p) = x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapLeft word g)) ∨
      (x (gapRight word p) = x (markerPoint j) ∧ x (gapRight word g) ≤ x (markerPoint j))) :
    (chain.Spans 0 p ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (chain.Spans (Fin.last m) p ∧ j.val % 2 = (chain.phase + m) % 2) := by
  by_cases empty : m = 0
  · have atZero : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (empty ▸ Nat.le_of_lt_succ i.isLt))
    have atLast : i = Fin.last m := Fin.ext (by have := i.isLt; omega)
    by_cases side : j.val % 2 = (chain.phase + 1) % 2
    · exact Or.inl ⟨atZero ▸ spans, side⟩
    · exact Or.inr ⟨atLast ▸ spans, by omega⟩
  have nonempty := Nat.pos_of_ne_zero empty
  have lo := spans.2.1
  have hi := spans.2.2
  rcases boundary with ⟨edge, near⟩ | ⟨edge, near⟩
  · have atZero := chain.first_of_reaches_left (lo.symm.trans_le (edge.trans_le near))
    let k : Fin m := ⟨0, nonempty⟩
    have atK := chain.leftEnd k
    change (chain.component 0).val.val.spanRight = x (markerPoint (chain.ray k).val) at atK
    rw [atZero] at hi
    have diff := Blocks.opposite_sides_of_spanning_gap order injective stations checked edge (hi.trans atK)
    have side := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + 0) % 2 at side
    exact Or.inl ⟨atZero ▸ spans, by omega⟩
  · have atLast := chain.last_of_reaches_right (near.trans (edge.symm.trans_le hi.le))
    let k : Fin m := ⟨m - 1, by omega⟩
    have endIndex : k.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
    have atK := chain.rightStart k
    rw [endIndex] at atK
    rw [atLast] at lo
    have diff := Blocks.opposite_sides_of_spanning_gap order injective stations checked (lo.trans atK) edge
    have side := chain.contact_parity opposite k
    change (chain.ray k).val.val % 2 = (chain.phase + (m - 1)) % 2 at side
    exact Or.inr ⟨atLast ▸ spans, by omega⟩

/-- The child topped by a covered ceiling consists of that ceiling and
all the gaps in its lower components. -/
theorem owns_iff_insert_lowerColumns
    (parent : CoveredCeilingChain order injective g m) {t : Fin (m + 1)}
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (checked : check (drawWord x height) = true)
    (root : gapSegment order injective q = (parent.component t).val.val.ofBelowHeight)
    (p : Gap word) :
    parent.Owns t p ↔ p ∈ insert q child.lowerColumns := by
  change (gapSegment order injective p).Within (parent.component t).val.val.ofBelowHeight ↔ _
  rw [← root, Finset.mem_insert, child.mem_lowerColumns_iff_within checked]
  constructor
  · intro own
    by_cases eq : p = q
    · exact Or.inl eq
    · have strict : (gapSegment order injective p).height < (gapSegment order injective q).height :=
        lt_of_le_of_ne own.height_le (fun same =>
          eq ((gapSegment_bijective order injective).1 (own.eq_of_height_eq checked same)))
      exact Or.inr ⟨strict, own⟩
  · rintro (rfl | ⟨_, own⟩)
    · exact Within.refl _
    · exact own

private theorem incident_ceiling_of_leaving_turn
    (checked : check (drawWord x height) = true) (maximal : (gapSegment order injective g).IsTop)
    {i : Fin (m + 1)} {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (exits : chain.Leaves i j) : IncidentCut chain.lowerColumns g j := by
  let seg := gapSegment order injective
  have eq (p q : Gap word) (own : chain.Owns i p) (outside : ¬ chain.Owns i q)
      (overlap : GapOverlap x p q) : q = g := by
    have above : height (gapRun word g) ≤ height (gapRun word q) :=
      Nat.le_of_not_gt (fun low => outside (chain.owns_of_overlap checked own low overlap))
    have contained : (seg p).Within (seg g) :=
      ((chain.mem_lowerColumns_iff_within checked).mp (chain.mem_lowerColumns.mpr ⟨i, own⟩)).2
    have height : (seg g).height ≤ (seg q).height := by
      simpa only [seg, Segment.height, gapSegment_height] using above
    have joined : (seg g).Within (seg q) :=
      (contained.symm.mono height).trans (Within.of_overlap (contained.height_le.trans height) overlap)
    exact (gapSegment_bijective order injective).1 (maximal _ joined).symm
  have across := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases exits with ⟨own, outside⟩ | ⟨own, outside⟩
  · exact Or.inr ⟨eq _ _ own outside across, chain.mem_lowerColumns.mpr ⟨i, own⟩⟩
  · exact Or.inl ⟨eq _ _ own outside across.symm, chain.mem_lowerColumns.mpr ⟨i, own⟩⟩

/-- A turn leaving a lower component under an interior child must
attach to that child's ceiling. A turn cannot leave the parent child
at an interior position, and every other gap in it is lower. -/
theorem incident_nested_ceiling_of_leaving_turn
    {t : Fin (m + 1)} (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} {n : Nat} (child : CoveredCeilingChain order injective q n)
    (stations : ∀ {p s}, IsStation word p → x p = x s → p = s)
    (checked : check (drawWord x height) = true)
    (root : gapSegment order injective q = (chain.component t).val.val.ofBelowHeight)
    {i : Fin (n + 1)} {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (exits : child.Leaves i j) : IncidentCut child.lowerColumns q j := by
  have parentOwn {p : Gap word} (own : child.Owns i p) : chain.Owns t p :=
    (chain.owns_iff_insert_lowerColumns child checked root p).mpr
      (Finset.mem_insert_of_mem (child.mem_lowerColumns.mpr ⟨i,own⟩))
  have otherInside (outside : chain.Leaves t j) : False := by
    obtain ⟨_,ray,_,_⟩ := chain.interior_exit_at_contact stations checked after before outside
    exact Bool.false_ne_true (turn.symm.trans ray)
  have toRoot {p s : Gap word} (own : child.Owns i p) (outside : ¬ child.Owns i s)
      (overlap : GapOverlap x p s) (parentSide : chain.Owns t s) : s = q := by
    have above : height (gapRun word q) ≤ height (gapRun word s) :=
      Nat.le_of_not_gt (fun low => outside (child.owns_of_overlap checked own low overlap))
    have under : (gapSegment order injective s).Within (gapSegment order injective q) := root.symm ▸ parentSide
    have heights : (gapSegment order injective s).height = (gapSegment order injective q).height :=
      le_antisymm under.height_le (by simpa only [Segment.height,gapSegment_height] using above)
    exact (gapSegment_bijective order injective).1 (under.eq_of_height_eq checked heights)
  have across := RayStationStack.incident_gaps_overlap_of_turn order turn
  rcases exits with ⟨own,outside⟩ | ⟨own,outside⟩
  · have stays : chain.Owns t j.succ := by
      by_contra h
      exact otherInside (Or.inl ⟨parentOwn own,h⟩)
    exact Or.inr ⟨toRoot own outside across stays,child.mem_lowerColumns.mpr ⟨i,own⟩⟩
  · have stays : chain.Owns t j.castSucc := by
      by_contra h
      exact otherInside (Or.inr ⟨parentOwn own,h⟩)
    exact Or.inl ⟨toRoot own outside across.symm stays,child.mem_lowerColumns.mpr ⟨i,own⟩⟩

/-- A cut-free child with neither word endpoint has opposite span sides
when every exiting turn attaches directly to the ceiling. -/
theorem child_spanSidesOpposite_of_no_retained_cuts_of_turn_attachment
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (i : Fin (m + 1))
    (attaches : ∀ {j}, (word.get j).switchWalls = false → chain.Leaves i j →
      IncidentCut chain.lowerColumns g j)
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ))
    (noStart : ¬ chain.Owns i 0) (noFinish : ¬ chain.Owns i (Fin.last word.length)) :
    (chain.component i).val.val.ofBelowHeight.SpanSidesOpposite := by
  let child := (chain.component i).val.val.ofBelowHeight
  have port (p : Gap word) (own : chain.Owns i p) {s : WordPoint word}
      (atEnd : s = p.castSucc ∨ s = p.succ) :
      ∃ j, GapIncident p j ∧ markerPoint j = s ∧ chain.Leaves i j := by
    obtain ⟨j, incident, atJ⟩ := exists_cut_at_gap_endpoint
      (fun h => noStart (h ▸ own)) (fun h => noFinish (h ▸ own)) atEnd
    exact ⟨j, incident, atJ, chain.leaves_of_incident_no_cut own incident (noCut j)⟩
  have turnPort {p : Gap word} {j : Fin word.length} (own : chain.Owns i p) (incident : GapIncident p j)
      (turn : (word.get j).switchWalls = false) (leaves : chain.Leaves i j) :
      (x (markerPoint j) = x (gapLeft word g) ∧ x (gapLeft word p) = x (markerPoint j)) ∨
      (x (markerPoint j) = x (gapRight word g) ∧ x (gapRight word p) = x (markerPoint j)) := by
    have attached := attaches turn leaves
    have different : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ chain.owner_low own)
    have same : portColumn g j = p := by
      rcases attached with ⟨before, _⟩ | ⟨after, _⟩ <;>
        rcases incident with atLeft | atRight
      · exact (different (atLeft.trans before)).elim
      · simp [portColumn, before, atRight]
      · have notLeft : j.castSucc ≠ g := fun eg => different (atLeft.trans eg)
        simp [portColumn, notLeft, atLeft]
      · exact (different (atRight.trans after)).elim
    have ports := chain.incident_turn_port_at_end stations checked attached
    rw [same] at ports
    exact ports.imp And.right And.right
  obtain ⟨s, underLeft, leftEnd⟩ := child.spanLeft_attained
  obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
  obtain ⟨t, underRight, rightEnd⟩ := child.spanRight_attained
  obtain ⟨q, rfl⟩ := (gapSegment_bijective order injective).2 t
  have pOwn : chain.Owns i p := underLeft
  have qOwn : chain.Owns i q := underRight
  have leftRight : x (gapRight word p) = child.spanRight ∨ x (gapRight word p) = x (gapRight word g) := by
    obtain ⟨j, incident, marker, leaves⟩ := port p pOwn (gap_right_is_endpoint p)
    have atJ := congrArg x marker
    by_cases ray : (word.get j).switchWalls = true
    · exact Or.inl (((chain.owned_gap_end_at_leaving_ray checked pOwn ray leaves).2 atJ.symm).trans
        (spans_ofBelowHeight _).2.symm)
    · rcases turnPort pOwn incident (Bool.eq_false_iff.mpr ray) leaves with ⟨_, left⟩ | ⟨right,_⟩
      · exact ((order.gaps p).ne (left.trans atJ)).elim
      · exact Or.inr (atJ.symm.trans right)
  have rightLeft : x (gapLeft word q) = child.spanLeft ∨ x (gapLeft word q) = x (gapLeft word g) := by
    obtain ⟨j, incident, marker, leaves⟩ := port q qOwn (gap_left_is_endpoint q)
    have atJ := congrArg x marker
    by_cases ray : (word.get j).switchWalls = true
    · exact Or.inl (((chain.owned_gap_end_at_leaving_ray checked qOwn ray leaves).1 atJ.symm).trans
        (spans_ofBelowHeight _).1.symm)
    · rcases turnPort qOwn incident (Bool.eq_false_iff.mpr ray) leaves with ⟨left,_⟩ | ⟨_,right⟩
      · exact Or.inr (atJ.symm.trans left)
      · exact ((order.gaps q).ne (atJ.symm.trans right.symm)).elim
  have gapParity (r : Gap word) : (gapLeft word r).val % 2 ≠ (gapRight word r).val % 2 := by
    cases dir : goingRight word r.val <;> simp [gapLeft, gapRight, dir] <;> omega
  have parity := @RayStationStack.coincident_point_parity _ _ _ order injective stations checked
  intro a b atA atB
  have left := parity (atA.trans leftEnd.symm)
  have right := parity (atB.trans rightEnd.symm)
  rcases leftRight with toEdge | toCeiling
  · exact left.symm ▸ (parity (atB.trans toEdge.symm)).symm ▸ gapParity p
  rcases rightLeft with toEdge | toCeiling'
  · exact (parity (atA.trans toEdge.symm)).symm ▸ right.symm ▸ gapParity q
  have capLeft := parity toCeiling'
  have capRight := parity toCeiling
  have pSides := gapParity p
  have qSides := gapParity q
  have capSides := gapParity g
  omega

/-- A cut-free child of a maximal ceiling has opposite span sides
when it contains neither word endpoint. -/
theorem child_spanSidesOpposite_of_no_retained_cuts
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (maximal : (gapSegment order injective g).IsTop)
    (i : Fin (m + 1))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns i j.castSucc ∧ chain.Owns i j.succ))
    (noStart : ¬ chain.Owns i 0) (noFinish : ¬ chain.Owns i (Fin.last word.length)) :
    (chain.component i).val.val.ofBelowHeight.SpanSidesOpposite := by
  exact chain.child_spanSidesOpposite_of_no_retained_cuts_of_turn_attachment stations checked i
    (chain.incident_ceiling_of_leaving_turn checked maximal) noCut noStart noFinish

/-- Both ends of a gap in an interior child lie strictly inside the
ceiling. -/
theorem gap_strictly_inside_ceiling (checked : check (drawWord x height) = true)
    {t : Fin (m + 1)} (after : 0 < t.val) (before : t.val < m)
    {q : Gap word} (own : chain.Owns t q) :
    x (gapLeft word g) < x (gapLeft word q) ∧ x (gapRight word q) < x (gapRight word g) := by
  have bounds := chain.owner_bounds checked own
  let l : Fin m := ⟨t.val - 1, by omega⟩
  let r : Fin m := ⟨t.val, before⟩
  have leftIndex : l.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
  have rightIndex : r.castSucc = t := rfl
  have left := chain.rightStart l
  have right := chain.leftEnd r
  rw [leftIndex] at left
  rw [rightIndex] at right
  exact ⟨((chain.ray l).property.2.1.1.trans_eq left.symm).trans_le bounds.1,
    bounds.2.trans_lt (right.trans_lt (chain.ray r).property.2.1.2)⟩

include chain in
/-- A covered ceiling has an even number of internal contacts. -/
theorem even_contacts (checked : check (drawWord x height) = true) (covered : GapCovered x height g) :
    m % 2 = 0 := by
  simpa only [List.length_ofFn] using RayChain.even_length_of_balance (chain.colors_balanced checked covered)

/-- Insert a ceiling around its lower components, using the exposed
ends of the strip. A requested port must lie inside the attaching
tunnel of each turn on its folded side. -/
theorem exists_wall_order_with_outermost_ceiling_of_end_order {first : Bool} {needStart needFinish : Prop}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (strip : Nonempty (RayChain.EndOrder m (chain.advance first) needStart needFinish))
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ i, (chain.partition first stations checked opposite).ChildOrder height i)
    (atEnd : ∀ j, IncidentCut chain.lowerColumns g j →
      (needStart ∧ chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (needFinish ∧ chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2))
    (ports : Set (Nat × Wall word.length))
    (active : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ insert g chain.lowerColumns)
    (portEnds : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      (needStart ∧ chain.Owns 0 p.2 ∧ parity = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed parity p) ∨
      (needFinish ∧ chain.Owns (Fin.last m) p.2 ∧ parity = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed parity p))
    (compatible : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      ∀ j, IncidentCut chain.lowerColumns g j → j.val % 2 = parity →
        ∃ i, chain.Owns i p.2 ∧ chain.Owns i (portColumn g j) ∧
          (children i).order.coord (false, portColumn g j) ≤ (children i).order.coord p ∧
          (children i).order.coord p ≤ (children i).order.coord (true, portColumn g j)) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ parity p, (parity, p) ∈ ports → combined.Exposed parity p) ∧
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord g) := by
  obtain ⟨lower, contains, compare, atStart, atFinish⟩ :=
    chain.exists_lower_wall_order_of_end_order stations checked strip opposite children
  have absent : g ∉ chain.lowerColumns := fun mem => (lt_irrefl _) (chain.mem_lowerColumns_height_lt mem)
  have oldPort (j : Fin word.length) :
      (portColumn g j = j.castSucc ∨ portColumn g j = j.succ) := by
    unfold portColumn
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have leaves (i : Fin (m + 1)) {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) :
      ¬ RetainedCut ((chain.partition first stations checked opposite).part i) j := by
    intro kept
    have left := ((chain.partition first stations checked opposite).mem_part.mp kept.1).1
    have right := ((chain.partition first stations checked opposite).mem_part.mp kept.2).1
    rcases incident with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact absent (Eq.mp (congrArg (· ∈ chain.lowerColumns) eq) left)
    · exact absent (Eq.mp (congrArg (· ∈ chain.lowerColumns) eq) right)
  have exposed {j : Fin word.length} (incident : IncidentCut chain.lowerColumns g j) (a : Bool) :
      lower.Exposed (j.val % 2) (a, portColumn g j) := by
    rcases atEnd j incident with ⟨use, own, side⟩ | ⟨use, own, side⟩
    · have mem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
      rw [side]
      exact atStart use own (side ▸ (children 0).exposed j (leaves 0 incident) mem (oldPort j) a)
    · have mem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
      rw [side]
      exact atFinish use own (side ▸ (children (Fin.last m)).exposed j (leaves _ incident) mem (oldPort j) a)
  have ready : OutermostExposure lower g ports := by
    refine ⟨fun _ incident a => exposed incident a, ?_⟩
    intro parity p request mem
    constructor
    · rcases portEnds request mem with ⟨use, own, side, free⟩ | ⟨use, own, side, free⟩
      · exact side.symm ▸ atStart use own (side ▸ free)
      · exact side.symm ▸ atFinish use own (side ▸ free)
    · intro j incident side
      obtain ⟨i, pOwn, turnOwn, lo, hi⟩ := compatible request mem j incident side
      have pMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr pOwn
      have tMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr turnOwn
      exact ⟨Nat.le_of_not_gt (fun lt => lo.not_gt ((compare i pMem tMem).mp lt)),
        Nat.le_of_not_gt (fun lt => hi.not_gt ((compare i tMem pMem).mp lt))⟩
  obtain ⟨combined, keep, encloses, free⟩ :=
    (outermost_extension_with_exposure_iff lower absent chain.enclosing ports (fun {_ _} hp => active hp)).mpr ready
  refine ⟨combined, ?_, free, encloses⟩
  · intro p q pm qm ov low
    rcases Finset.mem_insert.mp pm with rfl | pm <;> rcases Finset.mem_insert.mp qm with rfl | qm
    · exact (lt_irrefl _ low).elim
    · exact ((chain.mem_lowerColumns_height_lt qm).not_gt low).elim
    · exact encloses p pm
    · have nest := contains pm qm ov low
      exact ⟨(keep qm pm).mpr nest.1, (keep pm qm).mpr nest.2⟩

theorem exists_wall_order_with_outermost_ceiling {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ i, (chain.partition first stations checked opposite).ChildOrder height i)
    (atEnd : ∀ j, IncidentCut chain.lowerColumns g j →
      (chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2))
    (ports : Set (Nat × Wall word.length))
    (active : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ insert g chain.lowerColumns)
    (portEnds : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      (chain.Owns 0 p.2 ∧ parity = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed parity p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ parity = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed parity p))
    (compatible : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      ∀ j, IncidentCut chain.lowerColumns g j → j.val % 2 = parity →
        ∃ i, chain.Owns i p.2 ∧ chain.Owns i (portColumn g j) ∧
          (children i).order.coord (false, portColumn g j) ≤ (children i).order.coord p ∧
          (children i).order.coord p ≤ (children i).order.coord (true, portColumn g j)) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ parity p, (parity, p) ∈ ports → combined.Exposed parity p) ∧
      ∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord g) := by
  obtain ⟨strip⟩ := chain.exists_order first checked covered
  refine chain.exists_wall_order_with_outermost_ceiling_of_end_order stations checked
    ⟨strip.withEndRequirements True True⟩ opposite children ?_ ports (fun {_ _} => active) ?_
    (fun {_ _} => compatible)
  · intro j incident
    exact (atEnd j incident).imp (fun h => ⟨trivial, h⟩) (fun h => ⟨trivial, h⟩)
  · intro side p tag mem
    exact (portEnds tag mem).imp (fun h => ⟨trivial, h⟩) (fun h => ⟨trivial, h⟩)

/-- Enclosing a lower wall order preserves its local nesting and the
exposure of requested port walls if the ceiling joins no lower cut. -/
theorem extend_outermost_of_no_incident_cut {first : Bool}
    (lower : PartialWallOrder first word.get chain.lowerColumns)
    (contains : ∀ {p q}, p ∈ chain.lowerColumns → q ∈ chain.lowerColumns →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval lower.coord p) (coordinateInterval lower.coord q))
    (noCut : ∀ j, ¬ IncidentCut chain.lowerColumns g j)
    (ports : Set (Nat × Wall word.length))
    (active : ∀ {side p}, (side,p) ∈ ports → p.2 ∈ insert g chain.lowerColumns)
    (exposed : ∀ {side p}, (side,p) ∈ ports → p.2 ∈ chain.lowerColumns → lower.Exposed side p) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord g)) ∧
      ∀ side p, (side,p) ∈ ports → combined.Exposed side p := by
  have absent : g ∉ chain.lowerColumns := fun mem => (lt_irrefl _) (chain.mem_lowerColumns_height_lt mem)
  have ready : OutermostExposure lower g ports :=
    ⟨fun j incident => (noCut j incident).elim,
      fun _ _ request mem => ⟨exposed request mem, fun j incident => (noCut j incident).elim⟩⟩
  obtain ⟨combined, keep, encloses, free⟩ :=
    (outermost_extension_with_exposure_iff lower absent chain.enclosing ports
      (fun {_ _} hp => active hp)).mpr ready
  refine ⟨combined, ?_, encloses, free⟩
  intro p q pm qm ov low
  rcases Finset.mem_insert.mp pm with rfl | pm <;> rcases Finset.mem_insert.mp qm with rfl | qm
  · exact (lt_irrefl _ low).elim
  · exact ((chain.mem_lowerColumns_height_lt qm).not_gt low).elim
  · exact encloses p pm
  · have nest := contains pm qm ov low
    exact ⟨(keep qm pm).mpr nest.1, (keep pm qm).mpr nest.2⟩

/-- A ceiling that meets no retained lower cut can enclose the assembled
lower components. A port entering the first child from the left stays
exposed even when it shares the folded side of the first contact. -/
theorem exists_outermost_order_with_left_ports {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true)
    (children : ∀ i, (chain.sections first stations checked).ChildOrder height i)
    (facing : ∀ i, RayChainSections.ChildOrder.FacingPorts (chain.sections first stations checked) (children i))
    (noCut : ∀ j, ¬ IncidentCut chain.lowerColumns g j)
    (ports : Set (Fin word.length))
    (atStart : ∀ j ∈ ports, rightTunnelColumn word j ∈ (chain.sections first stations checked).part 0 ∧
      ¬ RetainedCut ((chain.sections first stations checked).part 0) j) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ p ∈ chain.lowerColumns,
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord g)) ∧
      ∀ j ∈ ports, ∀ a, combined.Exposed (j.val % 2) (a, rightTunnelColumn word j) := by
  let sections := chain.sections first stations checked
  obtain ⟨lower, contains, _, atFirst, _⟩ := sections.assemble_left_peeling order injective children
    (sections.adjacentPortOrder_of_facing children facing)
  have exposed (j : Fin word.length) (requested : j ∈ ports) (a : Bool) :
      lower.Exposed (j.val % 2) (a, rightTunnelColumn word j) := by
    obtain ⟨jm, jLeaves⟩ := atStart j requested
    have incident : GapIncident (rightTunnelColumn word j) j := by
      cases h : goingRight word j.val <;> simp [rightTunnelColumn, GapIncident, h]
    apply atFirst jm _ ((children 0).exposed j jLeaves jm incident a)
    intro k kept side cross left b
    obtain ⟨i, _, leftAt, _, _, direction⟩ := sections.contacts k kept cross
    have zero : i.val = 0 := congrArg (fun i : Fin (m + 1) => i.val) (leftAt.symm.trans left)
    have low : leftTunnelColumn word k ∈ chain.lowerColumns := by
      cases h : goingRight word k.val
      · simpa [leftTunnelColumn,h] using kept.2
      · simpa [leftTunnelColumn,h] using kept.1
    have km : leftTunnelColumn word k ∈ sections.part 0 := sections.mem_part.mpr ⟨low,left⟩
    have kLeaves : ¬ RetainedCut (sections.part 0) k := fun both =>
      cross ((sections.mem_part.mp both.1).2.trans (sections.mem_part.mp both.2).2.symm)
    rw [zero] at direction
    have portOrder := facing 0 side.symm jLeaves kLeaves jm km
    rw [← direction]
    have jo := (children 0).order.ordered _ jm
    have ko := (children 0).order.ordered _ km
    cases dir : RayStationStack.leftBelow first word k <;>
      simp only [dir, Bool.false_eq_true, ↓reduceIte, BelowTunnel, coordinateInterval] at portOrder ⊢ <;>
      cases a <;> cases b <;> omega
  let requested : Set (Nat × Wall word.length) := {tag | ∃ j ∈ ports, ∃ a : Bool,
    tag = (j.val % 2, (a, rightTunnelColumn word j))}
  have active {parity p} (hp : (parity,p) ∈ requested) : p.2 ∈ insert g chain.lowerColumns := by
    obtain ⟨j,jm,a,eq⟩ := hp
    cases eq
    exact Finset.mem_insert_of_mem ((sections.mem_part.mp (atStart j jm).1).1)
  obtain ⟨combined, nesting, encloses, free⟩ := chain.extend_outermost_of_no_incident_cut
    lower (fun {_ _} => contains) noCut requested (fun {_ _} hp => active hp) (by
      rintro parity p ⟨j,jm,a,eq⟩ _
      cases eq
      exact exposed j jm a)
  exact ⟨combined, nesting, encloses, fun j jm a => free _ _ ⟨j,jm,a,rfl⟩⟩

/-- The span of a covered gap runs from the left edge of its first
child to the right edge of its final child. -/
theorem span_eq_child_ends
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g) :
    (gapSegment order injective g).spanLeft = (chain.component 0).val.val.spanLeft ∧
      (gapSegment order injective g).spanRight = (chain.component (Fin.last m)).val.val.spanRight := by
  let roof := gapSegment order injective g
  let lower (i : Fin (m + 1)) := (chain.component i).val.val
  let first := lower 0
  let last := lower (Fin.last m)
  have leftGap (i : Fin (m + 1)) : (lower i).ofBelowHeight.Within roof := by
    obtain ⟨p, atGap⟩ := (gapSegment_bijective order injective).2 (lower i).ofBelowHeight
    have owned : chain.Owns i p := by
      change (gapSegment order injective p).Within (lower i).ofBelowHeight
      rw [atGap]
      exact Within.refl _
    exact atGap ▸ ((chain.mem_lowerColumns_iff_within checked).mp
      (chain.mem_lowerColumns.mpr ⟨i,owned⟩)).2
  obtain ⟨p,plow,pstart,pfinish⟩ :=
    exists_lower_gap_covering order injective covered (t := x (gapLeft word g)) le_rfl (order.gaps g)
  have width := order.gaps g
  obtain ⟨q,qlow,qstart,qfinish⟩ :=
    exists_lower_gap_covering order injective covered (t := x (gapRight word g) - 1) (by omega) (by omega)
  have roofMember {p : Gap word} (low : height (gapRun word p) < height (gapRun word g))
      (overlap : GapOverlap x p g) : p ∈ chain.lowerColumns :=
    (chain.mem_lowerColumns_iff_within checked).mpr
      ⟨by simpa only [Segment.height,gapSegment_height] using low,
        Within.of_overlap (by simpa only [Segment.height,gapSegment_height] using low.le) overlap⟩
  obtain ⟨i,pOwn⟩ := chain.mem_lowerColumns.mp (roofMember plow (by unfold GapOverlap; omega))
  obtain ⟨j,qOwn⟩ := chain.mem_lowerColumns.mp (roofMember qlow (by unfold GapOverlap; omega))
  have firstIndex := (chain.owner_at_ceiling_end checked pOwn).1 pstart
  have lastIndex := (chain.owner_at_ceiling_end checked qOwn).2 (by omega)
  have firstStarts : first.spanLeft ≤ roof.left := by
    have bounds := chain.owner_bounds checked (firstIndex ▸ pOwn : chain.Owns 0 p)
    exact bounds.1.trans pstart
  have lastEnds : roof.right ≤ last.spanRight := by
    have bounds := chain.owner_bounds checked (lastIndex ▸ qOwn : chain.Owns (Fin.last m) q)
    exact le_trans (by change x (gapRight word g) ≤ x (gapRight word q); omega) bounds.2
  have bounds (i : Fin (m + 1)) : first.spanLeft ≤ (lower i).spanLeft ∧
      (lower i).spanRight ≤ last.spanRight := by
    refine ⟨chain.ordered.monotone (Fin.zero_le i), ?_⟩
    by_cases lastIndex : i = Fin.last m
    · rw [lastIndex]
    · have lt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun eq => lastIndex (Fin.ext eq))
      let k : Fin m := ⟨i.val,lt⟩
      have ends : (lower i).spanRight = x (markerPoint (chain.ray k).val) := chain.leftEnd k
      exact (ends.trans_le (chain.ray k).property.2.1.2.le).trans lastEnds
  have spanBound (s : Segment (drawWord x height)) (under : s.Within roof) :
      first.spanLeft ≤ s.left ∧ s.right ≤ last.spanRight := by
    by_cases eq : s = roof
    · exact eq.symm ▸ ⟨firstStarts,lastEnds⟩
    obtain ⟨p, rfl⟩ := (gapSegment_bijective order injective).2 s
    have low : (gapSegment order injective p).height < roof.height :=
      lt_of_le_of_ne under.height_le (fun levels => eq (under.eq_of_height_eq checked levels))
    obtain ⟨i,own⟩ := chain.mem_lowerColumns.mp ((chain.mem_lowerColumns_iff_within checked).mpr ⟨low,under⟩)
    have sides := chain.owner_bounds checked own
    exact ⟨(bounds i).1.trans sides.1, sides.2.trans (bounds i).2⟩
  have left : roof.spanLeft = first.spanLeft := by
    apply le_antisymm
    · simpa only [spans_ofBelowHeight] using (leftGap 0).span_nested.1
    · obtain ⟨s, hs, atS⟩ := roof.spanLeft_attained
      exact (spanBound s hs).1.trans_eq atS
  have right : roof.spanRight = last.spanRight := by
    apply le_antisymm
    · obtain ⟨s, hs, atS⟩ := roof.spanRight_attained
      exact atS.symm.trans_le (spanBound s hs).2
    · simpa only [spans_ofBelowHeight] using (leftGap (Fin.last m)).span_nested.2
  exact ⟨left,right⟩

/-- Coverage and balance transfer opposite endpoint parities of the
lower components to the span of the covering gap. -/
theorem spanSidesOpposite_of_children
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (parity : ∀ i, (chain.component i).val.val.ofBelowHeight.SpanSidesOpposite) :
    (gapSegment order injective g).SpanSidesOpposite := by
  let roof := gapSegment order injective g
  let lower (i : Fin (m + 1)) := (chain.component i).val.val
  let first := lower 0
  let last := lower (Fin.last m)
  obtain ⟨left,right⟩ := chain.span_eq_child_ends checked covered
  intro a b atA atB
  rw [left] at atA
  rw [right] at atB
  by_cases empty : m = 0
  · have same : (0 : Fin (m + 1)) = Fin.last m := Fin.ext empty.symm
    have lo : x a = (lower 0).ofBelowHeight.spanLeft :=
      atA.trans (spans_ofBelowHeight (lower 0)).1.symm
    have hi : x b = (lower 0).ofBelowHeight.spanRight := by
      simpa only [last, ← same, spans_ofBelowHeight] using atB
    exact parity 0 a b lo hi
  have nonempty := Nat.pos_of_ne_zero empty
  let u : Fin m := ⟨0,nonempty⟩
  let v : Fin m := ⟨m - 1,by omega⟩
  have lastChild : v.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
  have starts : first.spanRight = x (markerPoint (chain.ray u).val) := chain.leftEnd u
  have finishes : last.spanLeft = x (markerPoint (chain.ray v).val) := by
    change (lower (Fin.last m)).spanLeft = _
    rw [← lastChild]
    exact chain.rightStart v
  have leftOpposite := parity 0 a (markerPoint (chain.ray u).val)
    (by simpa only [spans_ofBelowHeight] using atA)
    (by simpa only [spans_ofBelowHeight] using starts.symm)
  have rightOpposite := parity (Fin.last m) (markerPoint (chain.ray v).val) b
    (by simpa only [spans_ofBelowHeight] using finishes.symm)
    (by simpa only [spans_ofBelowHeight] using atB)
  have alternating := chain.opposite_contacts_of_child_span_parity parity
  have firstContact := chain.contact_parity alternating u
  have lastContact := chain.contact_parity alternating v
  have even := chain.even_contacts checked covered
  change (chain.ray u).val.val % 2 = (chain.phase + 0) % 2 at firstContact
  change (chain.ray v).val.val % 2 = (chain.phase + (m - 1)) % 2 at lastContact
  change a.val % 2 ≠ ((chain.ray u).val.val + 1) % 2 at leftOpposite
  change ((chain.ray v).val.val + 1) % 2 ≠ b.val % 2 at rightOpposite
  omega

/-- With only one lower height, each child consists of one gap.
Its endpoint parities therefore give the parity of the covered span. -/
theorem spanSidesOpposite_of_single_lower_height
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (same : ∀ p ∈ chain.lowerColumns, ∀ q ∈ chain.lowerColumns,
      height (gapRun word p) = height (gapRun word q)) :
    (gapSegment order injective g).SpanSidesOpposite := by
  apply chain.spanSidesOpposite_of_children checked covered
  intro k
  let child := (chain.component k).val.val.ofBelowHeight
  obtain ⟨p, atP⟩ := (gapSegment_bijective order injective).2 child
  have pOwn : chain.Owns k p := by
    change (gapSegment order injective p).Within child
    rw [atP]
    exact Within.refl _
  have pm := chain.mem_lowerColumns.mpr ⟨k,pOwn⟩
  have plow := (chain.mem_lowerColumns_iff_within checked).mp pm
  have childLow : child.height < (gapSegment order injective g).height := atP ▸ plow.1
  have underRoof : child.Within (gapSegment order injective g) := atP ▸ plow.2
  have only (s : Segment (drawWord x height)) (under : s.Within child) : s = child := by
    obtain ⟨q,rfl⟩ := (gapSegment_bijective order injective).2 s
    have qm := (chain.mem_lowerColumns_iff_within checked).mpr
      ⟨under.height_le.trans_lt childLow, under.trans underRoof⟩
    have level : (gapSegment order injective q).height = (gapSegment order injective p).height := by
      simpa only [Segment.height,gapSegment_height] using same q qm p pm
    exact under.eq_of_height_eq checked (level.trans (congrArg Segment.height atP))
  have left : child.spanLeft = x (gapLeft word p) := by
    obtain ⟨s,under,edge⟩ := child.spanLeft_attained
    exact edge.symm.trans ((congrArg Segment.left (only s under)).trans (congrArg Segment.left atP.symm))
  have right : child.spanRight = x (gapRight word p) := by
    obtain ⟨s,under,edge⟩ := child.spanRight_attained
    exact edge.symm.trans ((congrArg Segment.right (only s under)).trans (congrArg Segment.right atP.symm))
  change child.SpanSidesOpposite
  rw [← atP]
  exact Segment.spanSidesOpposite_of_endpoint_span stations checked
    ((congrArg Segment.spanLeft atP).trans left) ((congrArg Segment.spanRight atP).trans right)

/-- Inserting the ceiling preserves overlap nesting and the specified
exterior port exposure. -/
theorem exists_wall_order_with_ceiling {first : Bool}
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (covered : GapCovered x height g)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2)
    (children : ∀ i, (chain.partition first stations checked opposite).ChildOrder height i)
    (atEnd : ∀ j, IncidentCut chain.lowerColumns g j →
      (chain.Owns 0 (portColumn g j) ∧ j.val % 2 = (chain.phase + 1) % 2) ∨
      (chain.Owns (Fin.last m) (portColumn g j) ∧ j.val % 2 = (chain.phase + m) % 2))
    (ports : Set (Nat × Wall word.length))
    (active : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ insert g chain.lowerColumns)
    (portEnds : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      (chain.Owns 0 p.2 ∧ parity = (chain.phase + 1) % 2 ∧ (children 0).order.Exposed parity p) ∨
      (chain.Owns (Fin.last m) p.2 ∧ parity = (chain.phase + m) % 2 ∧
        (children (Fin.last m)).order.Exposed parity p))
    (compatible : ∀ {parity p}, (parity, p) ∈ ports → p.2 ∈ chain.lowerColumns →
      ∀ j, IncidentCut chain.lowerColumns g j → j.val % 2 = parity →
        ∃ i, chain.Owns i p.2 ∧ chain.Owns i (portColumn g j) ∧
          (children i).order.coord (false, portColumn g j) ≤ (children i).order.coord p ∧
          (children i).order.coord p ≤ (children i).order.coord (true, portColumn g j)) :
    ∃ combined : PartialWallOrder first word.get (insert g chain.lowerColumns),
      (∀ {p q}, p ∈ insert g chain.lowerColumns → q ∈ insert g chain.lowerColumns →
        GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval combined.coord p) (coordinateInterval combined.coord q)) ∧
      (∀ parity p, (parity, p) ∈ ports → combined.Exposed parity p) := by
  obtain ⟨combined, nested, free, _⟩ := chain.exists_wall_order_with_outermost_ceiling
    stations checked covered opposite children atEnd ports active portEnds compatible
  exact ⟨combined, nested, free⟩

end MapFolding.RayFaceAccounting.CoveredCeilingChain
