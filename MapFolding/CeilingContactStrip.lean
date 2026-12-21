import MapFolding.CeilingComponents
import MapFolding.RayChainAssembly

/-! Wall orders for one strip within a ceiling's lower components. -/

namespace MapFolding.RayFaceAccounting
open GluingCandidate RayDiagram RayDiagram.Segment ComponentAssembly RayParity

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word}

/-- A retained cut between distinct lower components is a ray at
the contact of their spans, independently of the other children. -/
theorem lower_spans_touch_at_cut
    (checked : check (drawWord x height) = true) {j : Fin word.length}
    {A B : LowerComponent (gapSegment order injective g)} (different : A ≠ B)
    (left : (gapSegment order injective (leftTunnelColumn word j)).Within A.val.ofBelowHeight)
    (right : (gapSegment order injective (rightTunnelColumn word j)).Within B.val.ofBelowHeight) :
    (word.get j).switchWalls = true ∧
      A.val.spanRight = x (markerPoint j) ∧ B.val.spanLeft = x (markerPoint j) := by
  have lo := span_bounds left
  have hi := span_bounds right
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at lo hi
  have apart := below_top_spans_separated checked different
  have ray : (word.get j).switchWalls = true := by
    by_contra h
    have overlap := RayStationStack.incident_gaps_overlap_of_turn order (Bool.eq_false_iff.mpr h)
    have ov : GapOverlap x (leftTunnelColumn word j) (rightTunnelColumn word j) := by
      cases dir : goingRight word j.val <;> simp only [leftTunnelColumn, rightTunnelColumn, dir,
        Bool.false_eq_true, ↓reduceIte]
      · exact overlap.symm
      · exact overlap
    unfold GapOverlap at ov
    change A.val.spanLeft ≤ x (gapLeft word (leftTunnelColumn word j)) ∧
      x (gapRight word (leftTunnelColumn word j)) ≤ A.val.spanRight at lo
    change B.val.spanLeft ≤ x (gapLeft word (rightTunnelColumn word j)) ∧
      x (gapRight word (rightTunnelColumn word j)) ≤ B.val.spanRight at hi
    omega
  obtain ⟨atLeft, atRight⟩ := adjacent_ray_gaps j ray
  change A.val.spanLeft ≤ x (gapLeft word (leftTunnelColumn word j)) ∧
    x (gapRight word (leftTunnelColumn word j)) ≤ A.val.spanRight at lo
  change B.val.spanLeft ≤ x (gapLeft word (rightTunnelColumn word j)) ∧
    x (gapRight word (rightTunnelColumn word j)) ≤ B.val.spanRight at hi
  have pWidth := order.gaps (leftTunnelColumn word j)
  have qWidth := order.gaps (rightTunnelColumn word j)
  rw [atLeft] at lo pWidth
  rw [atRight] at hi qWidth
  exact ⟨ray, by omega, by omega⟩

end MapFolding.RayFaceAccounting

namespace MapFolding.RayFaceAccounting.CeilingContactStrip

open GluingCandidate RayDiagram RayDiagram.Segment RayMatching ComponentAssembly
  StackAssembly TunnelWallOrder TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {order : WordDrawingOrder x height} {injective : Function.Injective height}
variable {g : Gap word} {m : Nat} (chain : CeilingContactStrip order injective g m)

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

theorem retained_contact (k : Fin m) : RetainedCut chain.lowerColumns (chain.ray k).val := by
  have left := chain.mem_lowerColumns.mpr ⟨k.castSucc, chain.leftPort k⟩
  have right := chain.mem_lowerColumns.mpr ⟨k.succ, chain.rightPort k⟩
  unfold RetainedCut
  cases dir : goingRight word (chain.ray k).val.val <;>
    simp only [leftTunnelColumn, rightTunnelColumn, dir, Bool.false_eq_true, ↓reduceIte] at left right
  · exact ⟨right, left⟩
  · exact ⟨left, right⟩

/-- The north or south label of a contact with the lower chain. -/
def color (k : Fin m) : Ray :=
  if word.get (chain.ray k).val = .north then .north else .south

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

/-- The two extremes of an overlap component have opposite word-point parities. -/
def _root_.MapFolding.RayDiagram.Segment.SpanSidesOpposite
    (segment : Segment (drawWord x height)) : Prop :=
  ∀ p q : WordPoint word, x p = segment.spanLeft → x q = segment.spanRight → p.val % 2 ≠ q.val % 2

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

private theorem bounds_of_owns {i : Fin (m + 1)} {p : Gap word} (own : chain.Owns i p) :
    (chain.component i).val.val.spanLeft ≤ x (gapLeft word p) ∧
      x (gapRight word p) ≤ (chain.component i).val.val.spanRight := by
  have bounds := span_bounds own
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at bounds
  exact bounds

private theorem lower_of_owns {i : Fin (m + 1)} {p : Gap word} (own : chain.Owns i p) :
    (gapSegment order injective p).height < (gapSegment order injective g).height :=
  own.height_le.trans_lt (mem_belowHeight.mp (chain.component i).val.val.runMem).2

private theorem overlap_same_owner (checked : check (drawWord x height) = true)
    {i j : Fin (m + 1)} {p q : Gap word} (hp : chain.Owns i p) (hq : chain.Owns j q)
    (overlap : GapOverlap x p q) : i = j := by
  by_contra distinct
  have different : (chain.component i).val ≠ (chain.component j).val :=
    fun h => distinct (chain.ordered.injective (congrArg (fun a => a.val.spanLeft) h))
  have pBounds := chain.bounds_of_owns hp
  have qBounds := chain.bounds_of_owns hq
  have sep := below_top_spans_separated checked different
  unfold GapOverlap at overlap
  omega

/-- The child containing a retained gap, with a default outside the strip. -/
noncomputable def index (p : Gap word) : Fin (m + 1) := by
  classical
  exact if h : ∃ i, chain.Owns i p then Classical.choose h else 0

private theorem index_owns {p : Gap word} (mem : p ∈ chain.lowerColumns) :
    chain.Owns (chain.index p) p := by
  unfold index
  rw [dite_eq_left (chain.mem_lowerColumns.mp mem)]
  exact Classical.choose_spec (chain.mem_lowerColumns.mp mem)

private theorem same_index (checked : check (drawWord x height) = true) {p : Gap word}
    (mem : p ∈ chain.lowerColumns) {i : Fin (m + 1)} (own : chain.Owns i p) :
    chain.index p = i :=
  chain.overlap_same_owner checked (chain.index_owns mem) own ⟨order.gaps p, order.gaps p⟩

/-- A cut between distinct children of a touching strip is aligned
with the contact between those adjacent children. -/
theorem exists_aligned_contact (checked : check (drawWord x height) = true)
    {j : Fin word.length} (mem : RetainedCut chain.lowerColumns j)
    (cross : chain.index j.castSucc ≠ chain.index j.succ) :
    ∃ k : Fin m, (word.get j).switchWalls = true ∧
      chain.index (leftTunnelColumn word j) = k.castSucc ∧
      chain.index (rightTunnelColumn word j) = k.succ ∧
      x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  let p := leftTunnelColumn word j
  let q := rightTunnelColumn word j
  have pqMem : p ∈ chain.lowerColumns ∧ q ∈ chain.lowerColumns := by
    cases dir : goingRight word j.val <;>
      simp [p, q, leftTunnelColumn, rightTunnelColumn, dir, mem.1, mem.2]
  have pqNe : chain.index p ≠ chain.index q := by
    cases dir : goingRight word j.val
    · simpa [p, q, leftTunnelColumn, rightTunnelColumn, dir] using Ne.symm cross
    · simpa [p, q, leftTunnelColumn, rightTunnelColumn, dir] using cross
  let A := (chain.component (chain.index p)).val
  let B := (chain.component (chain.index q)).val
  have different : A ≠ B :=
    fun eq => pqNe (chain.ordered.injective (congrArg (fun c => c.val.spanLeft) eq))
  obtain ⟨ray, atA, atB⟩ := lower_spans_touch_at_cut checked different
    (chain.index_owns pqMem.1) (chain.index_owns pqMem.2)
  have width := A.val.ofBelowHeight.span_nonempty checked
  rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at width
  have before : chain.index p < chain.index q := chain.ordered.lt_iff_lt.mp (width.trans_eq (atA.trans atB.symm))
  let k : Fin m := ⟨(chain.index p).val, by
    have := (chain.index q).isLt
    change (chain.index p).val < (chain.index q).val at before
    omega⟩
  have low : k.castSucc = chain.index p := Fin.ext rfl
  have sameX : x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
    rw [← chain.leftEnd k, low]
    exact atA.symm
  have high : chain.index q = k.succ := chain.ordered.injective (atB.trans (sameX.trans (chain.rightStart k).symm))
  exact ⟨k, ray, low.symm, high, sameX⟩

/-- Restrict the child partition to the columns of a single strip. -/
noncomputable def partition (first : Bool)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (opposite : ∀ j k : Fin m, j.val + 1 = k.val → (chain.ray j).val.val % 2 ≠ (chain.ray k).val.val % 2) :
    RayChainPartition first x chain.lowerColumns m where
  index := chain.index
  abscissa k := x (markerPoint (chain.ray k).val)
  phase := chain.phase
  advance := chain.advance first
  overlap pm qm ov := chain.overlap_same_owner checked (chain.index_owns pm) (chain.index_owns qm) ov
  contacts _ mem cross := by
    obtain ⟨k, ray, left, right, atX⟩ := chain.exists_aligned_contact checked mem cross
    have aligned := RayStationStack.aligned_agree order injective stations checked ray (chain.ray k).property.1 atX
    exact ⟨k, ray, left, right, atX, aligned.2.trans (chain.contact_parity opposite k), by
      rw [chain.advance_eq first opposite k, RayStationStack.leftBelow, RayStationStack.leftBelow,
        aligned.1, aligned.2]⟩

@[simp] theorem mem_partition_part {first : Bool}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (opposite)
    {i : Fin (m + 1)} {p : Gap word} :
    p ∈ (chain.partition first stations checked opposite).part i ↔ chain.Owns i p := by
  rw [RayChainPartition.mem_part]
  change p ∈ chain.lowerColumns ∧ chain.index p = i ↔ chain.Owns i p
  refine ⟨fun ⟨mem, same⟩ => same ▸ chain.index_owns mem, fun own => ?_⟩
  have mem := chain.mem_lowerColumns.mpr ⟨i, own⟩
  exact ⟨mem, chain.same_index checked mem own⟩

/-- Consecutive child spans cover every point between the two outer
ends of the chain. -/
theorem exists_child_covering_of_between_ends {t : Nat}
    (lo : (chain.component 0).val.val.spanLeft ≤ t)
    (hi : t < (chain.component (Fin.last m)).val.val.spanRight) :
    ∃ k, (chain.component k).val.val.spanLeft ≤ t ∧ t < (chain.component k).val.val.spanRight := by
  let reach (i : Nat) := ∃ h : i < m + 1, t < (chain.component ⟨i, h⟩).val.val.spanRight
  have last : ∃ i, reach i := ⟨m, Nat.lt_succ_self _, hi⟩
  classical
  let i := Nat.find last
  obtain ⟨bound, right⟩ := Nat.find_spec last
  have left : (chain.component ⟨i, bound⟩).val.val.spanLeft ≤ t := by
    by_cases empty : i = 0
    · have eq : (⟨i, bound⟩ : Fin (m + 1)) = 0 := Fin.ext empty
      rw [eq]
      exact lo
    have pred : i - 1 < m := by omega
    let k : Fin m := ⟨i - 1, pred⟩
    have earlier : ¬ reach (i - 1) := Nat.find_min last (by change i - 1 < i; omega)
    have endLe : (chain.component k.castSucc).val.val.spanRight ≤ t :=
      Nat.le_of_not_gt (fun h => earlier ⟨by omega, h⟩)
    have same : k.succ = ⟨i, bound⟩ := Fin.ext (by change i - 1 + 1 = i; omega)
    rw [← same, chain.rightStart k, ← chain.leftEnd k]
    exact endLe
  exact ⟨⟨i, bound⟩, left, right⟩

/-- A strip covers its full span. At any point inside it, a lower gap
in one of the strip's components covers the next unit interval. -/
theorem exists_lower_gap_at_of_between_ends {t : Nat}
    (left : (chain.component 0).val.val.spanLeft ≤ t)
    (right : t < (chain.component (Fin.last m)).val.val.spanRight) :
    ∃ q ∈ chain.lowerColumns, x (gapLeft word q) ≤ t ∧ t < x (gapRight word q) := by
  obtain ⟨k, leftK, rightK⟩ := chain.exists_child_covering_of_between_ends left right
  obtain ⟨s, within, lo, hi⟩ := (chain.component k).val.val.spans_are_covered leftK rightK
  obtain ⟨q, eq⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have owns : chain.Owns k q := by
    change (gapSegment order injective q).Within (chain.component k).val.val.ofBelowHeight
    rw [eq]
    exact within_ofBelowHeight_iff.mpr within
  exact ⟨q, chain.mem_lowerColumns.mpr ⟨k, owns⟩,
    (congrArg Segment.left eq).trans_le lo, hi.trans_eq (congrArg Segment.right eq).symm⟩

/-- An open interval that is clear below the ceiling separates strips.
All gaps retained in one strip lie on the same side of the cut. -/
theorem one_side_of_empty_unit
    (checked : check (drawWord x height) = true) {t : Nat}
    (empty : ∀ p ∈ chain.lowerColumns, ¬ (x (gapLeft word p) ≤ t ∧ t < x (gapRight word p))) :
    (∀ p ∈ chain.lowerColumns, x (gapRight word p) ≤ t) ∨
    (∀ p ∈ chain.lowerColumns, t ≤ x (gapLeft word p)) := by
  by_cases atStart : t ≤ (chain.component 0).val.val.spanLeft
  · right
    intro p pm
    obtain ⟨k, owns⟩ := chain.mem_lowerColumns.mp pm
    have lo := (chain.bounds_of_owns owns).1
    exact atStart.trans ((chain.ordered.monotone (Fin.zero_le k)).trans lo)
  by_cases atEnd : (chain.component (Fin.last m)).val.val.spanRight ≤ t
  · left
    intro p pm
    obtain ⟨k, owns⟩ := chain.mem_lowerColumns.mp pm
    have hi := (chain.bounds_of_owns owns).2
    by_cases endK : k = Fin.last m
    · rw [endK] at hi
      exact hi.trans atEnd
    · have before : k < Fin.last m := lt_of_le_of_ne (Fin.le_last k) endK
      have different : (chain.component k).val ≠ (chain.component (Fin.last m)).val :=
        fun eq => endK (chain.ordered.injective (congrArg (fun a => a.val.spanLeft) eq))
      have apart := below_top_spans_separated checked different
      have wide := (chain.component (Fin.last m)).val.val.ofBelowHeight.span_nonempty checked
      rw [(spans_ofBelowHeight _).1, (spans_ofBelowHeight _).2] at wide
      have early := chain.ordered before
      exact hi.trans ((apart.resolve_right ((early.trans wide).not_ge)).trans (wide.le.trans atEnd))
  · obtain ⟨p, pm, hit⟩ := chain.exists_lower_gap_at_of_between_ends
      (lt_of_not_ge atStart).le (lt_of_not_ge atEnd)
    exact (empty p pm hit).elim

/-- An uncovered ceiling with one chain of lower components overhangs
that chain at one or both of its ends. -/
theorem gapCovered_of_inside_chain_ends
    (lo : (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g))
    (hi : x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight) :
    GapCovered x height g := by
  intro p before after
  obtain ⟨k, left, right⟩ := chain.exists_child_covering_of_between_ends
    (lo.trans before) (after.trans_le hi)
  obtain ⟨s, _, atLeft, atRight⟩ := (chain.component k).val.val.spans_are_covered left right
  obtain ⟨q, root⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have low : s.ofBelowHeight.height < (gapSegment order injective g).height :=
    (mem_belowHeight.mp s.runMem).2
  have lower := congrArg Segment.left root
  have upper := congrArg Segment.right root
  obtain ⟨runLeft, runRight⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps q
  have below := root.symm ▸ low
  refine ⟨q, ?_, runLeft.trans (lower.trans_le atLeft), atRight.trans_le (upper.symm.le.trans runRight)⟩
  simpa only [Segment.height, gapSegment_height] using below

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
        lower.Exposed ((chain.phase + m) % 2) p) ∧
      ∀ i {p : Wall word.length}, chain.Owns i p.2 → ∀ page,
        (children i).order.Exposed page p →
        (∀ k : Fin m, (chain.ray k).val.val % 2 ≠ page) →
        lower.Exposed page p := by
  obtain ⟨strip⟩ := strip
  obtain ⟨lower, contains, compare, _, start, finish, expose⟩ :=
    (chain.partition first stations checked opposite).assemble_with_rank_comparisons order injective children strip
  refine ⟨lower, contains, compare,
    fun use {_} mem free => start ((chain.mem_partition_part stations checked opposite).mpr mem) use free,
    fun use {_} mem free => finish ((chain.mem_partition_part stations checked opposite).mpr mem) use free, ?_⟩
  intro i p owns page free noContact
  apply expose i ((chain.mem_partition_part stations checked opposite).mpr owns) page free
  intro j k kept side crosses left _
  obtain ⟨t, ray, atLeft, _, aligned⟩ := chain.exists_aligned_contact checked kept crosses
  have eq : t = k := Fin.castSucc_injective _ (atLeft.symm.trans left)
  subst t
  exact (noContact k ((RayStationStack.aligned_agree order injective stations checked ray
    (chain.ray k).property.1 aligned).2.symm.trans side)).elim

/-- Whether the strip must keep ports on its exterior left page. -/
def NeedsStart : Prop :=
  m = 0 ∨ (chain.component 0).val.val.spanLeft ≤ x (gapLeft word g)

/-- Whether the strip must keep ports on its exterior right page. -/
def NeedsFinish : Prop :=
  m = 0 ∨ x (gapRight word g) ≤ (chain.component (Fin.last m)).val.val.spanRight

/-- An uncovered ceiling requires at most one end of a nonsingleton
strip. The labels of its joining rays can be arbitrary. -/
theorem exists_order_of_uncovered (first : Bool) (uncovered : ¬ GapCovered x height g) :
    Nonempty (RayChain.EndOrder m (chain.advance first) chain.NeedsStart chain.NeedsFinish) := by
  by_cases empty : m = 0
  · subst m
    have result := RayChain.exists_order_of_balance (first ^^ decide (chain.phase % 2 = 1))
      (List.ofFn chain.color) (by simp [balance])
    rw [List.length_ofFn] at result
    obtain ⟨strip⟩ := result
    exact ⟨strip.withEndRequirements _ _⟩
  by_cases left : chain.NeedsStart
  · have noRight : ¬ chain.NeedsFinish := fun right =>
      uncovered (chain.gapCovered_of_inside_chain_ends (left.resolve_left empty) (right.resolve_left empty))
    obtain ⟨strip⟩ := RayChain.exists_order_with_start_exposed
      (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
    rw [List.length_ofFn] at strip
    exact ⟨strip.weaken (fun _ => trivial) (fun h => (noRight h).elim)⟩
  · obtain ⟨strip⟩ := RayChain.exists_order_with_finish_exposed
      (first ^^ decide (chain.phase % 2 = 1)) (List.ofFn chain.color)
    rw [List.length_ofFn] at strip
    exact ⟨strip.weaken (fun h => (left h).elim) (fun _ => trivial)⟩

end MapFolding.RayFaceAccounting.CeilingContactStrip
