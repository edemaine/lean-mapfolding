import MapFolding.CeilingComponents
import MapFolding.RayChainAssembly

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

/-- The gaps in the lower component at a chain index. -/
def Owns (i : Fin (m + 1)) (p : Gap word) : Prop :=
  (gapSegment order injective p).Within (chain.component i).val.val.ofBelowHeight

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

/-- Once the children have local orders exposing their ports and
opposite interface sides, balance assembles all gaps below the ceiling.
The resulting order retains exposure on the exterior side at each end. -/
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
  obtain ⟨lower, contains, compare, start, finish⟩ := (chain.partition first stations checked opposite).assemble
    order injective children (strip.withEndRequirements True True)
  exact ⟨lower, contains, compare,
    fun mem free => start ((chain.mem_partition_part stations checked opposite).mpr mem) trivial free,
    fun mem free => finish ((chain.mem_partition_part stations checked opposite).mpr mem) trivial free⟩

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

/-- Insert the covered ceiling around the lower components. An exterior
port stays exposed when each same-side turn uses a tunnel enclosing that
port within its child order. -/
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
  obtain ⟨lower, contains, compare, atStart, atFinish⟩ :=
    chain.exists_lower_wall_order stations checked covered opposite children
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
    rcases atEnd j incident with ⟨own, side⟩ | ⟨own, side⟩
    · have mem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
      rw [side]
      exact atStart own (side ▸ (children 0).exposed j (leaves 0 incident) mem (oldPort j) a)
    · have mem := (chain.mem_partition_part (first := first) stations checked opposite).mpr own
      rw [side]
      exact atFinish own (side ▸ (children (Fin.last m)).exposed j (leaves _ incident) mem (oldPort j) a)
  have ready : OutermostExposure lower g ports := by
    refine ⟨fun _ incident a => exposed incident a, ?_⟩
    intro parity p request mem
    constructor
    · rcases portEnds request mem with ⟨own, side, free⟩ | ⟨own, side, free⟩
      · exact side.symm ▸ atStart own (side ▸ free)
      · exact side.symm ▸ atFinish own (side ▸ free)
    · intro j incident side
      obtain ⟨i, pOwn, turnOwn, lo, hi⟩ := compatible request mem j incident side
      have pMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr pOwn
      have tMem := (chain.mem_partition_part (first := first) stations checked opposite).mpr turnOwn
      exact ⟨Nat.le_of_not_gt (fun lt => lo.not_gt ((compare i pMem tMem).mp lt)),
        Nat.le_of_not_gt (fun lt => hi.not_gt ((compare i tMem pMem).mp lt))⟩
  obtain ⟨combined, keep, encloses, free⟩ :=
    (outermost_extension_with_exposure_iff lower absent chain.enclosing ports (fun {_ _} hp => active hp)).mpr ready
  refine ⟨combined, ?_, free⟩
  intro p q pm qm ov low
  rcases Finset.mem_insert.mp pm with rfl | pm <;> rcases Finset.mem_insert.mp qm with rfl | qm
  · exact (lt_irrefl _ low).elim
  · exact ((chain.mem_lowerColumns_height_lt qm).not_gt low).elim
  · exact encloses p pm
  · have nest := contains pm qm ov low
    exact ⟨(keep qm pm).mpr nest.1, (keep pm qm).mpr nest.2⟩

end MapFolding.RayFaceAccounting.CoveredCeilingChain
