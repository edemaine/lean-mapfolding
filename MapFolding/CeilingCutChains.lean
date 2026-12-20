import MapFolding.TurnSweepAssembly

/-! A vertical cut crossed only by the highest gap separates the word
there. On each side of the cut, the lower components meeting the gap
form a chain of touching spans. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word}

/-- A cut between consecutive integer abscissas crossed by exactly one gap. -/
structure CeilingCut (x : WordPoint word → Nat) (g : Gap word) where
  left : Nat
  inside : x (gapLeft word g) ≤ left ∧ left < x (gapRight word g)
  excludes : ∀ p : Gap word, p ≠ g → x (gapRight word p) ≤ left ∨ left < x (gapLeft word p)

namespace CeilingCut

variable (cut : CeilingCut x g)

/-- A cut crossed only by `g` places the word points strictly before
and after that gap on opposite sides. -/
theorem word_point_le_iff (order : WordDrawingOrder x height) (p : WordPoint word) :
    x p ≤ cut.left ↔ if goingRight word g.val then p.val ≤ g.val else g.val < p.val := by
  have step (a : Gap word) (ne : a ≠ g) :
      x a.castSucc ≤ cut.left ↔ x a.succ ≤ cut.left := by
    have width := order.gaps a
    have out := cut.excludes a ne
    cases dir : goingRight word a.val <;>
      simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width out <;>
      rcases out with hl | hr <;> omega
  have same (a b : WordPoint word) (ab : a ≤ b)
      (avoid : ∀ j : Gap word, a.val ≤ j.val → j.val < b.val → j ≠ g) :
      x a ≤ cut.left ↔ x b ≤ cut.left := by
    induction b using Fin.induction with
    | zero =>
      have eq : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ab)
      simp only [eq]
    | succ j ih =>
      by_cases eq : a = j.succ
      · rw [eq]
      · have before : a ≤ j.castSucc := by
          have ne := fun h => eq (Fin.ext h)
          change a.val ≤ j.val + 1 at ab
          change a.val ≠ j.val + 1 at ne
          exact show a.val ≤ j.val by omega
        exact (ih before (fun k aK kb => avoid k aK (kb.trans (Nat.lt_succ_self _)))).trans
          (step j (avoid j before (Nat.lt_succ_self _)))
  have sides := cut.inside
  cases dir : goingRight word g.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at sides ⊢
  · by_cases before : p.val ≤ g.val
    · have relative := same p g.castSucc before (fun j _ hi eq => hi.ne (congrArg Fin.val eq))
      exact ⟨fun h => (sides.2.not_ge (relative.mp h)).elim, fun h => (h.not_ge before).elim⟩
    · have after : g.succ ≤ p := Nat.succ_le_of_lt (lt_of_not_ge before)
      have relative := same g.succ p after (by rintro j lo _ rfl; exact (Nat.lt_succ_self _).not_ge lo)
      exact ⟨fun _ => lt_of_not_ge before, fun _ => relative.mp sides.1⟩
  · by_cases before : p.val ≤ g.val
    · have relative := same p g.castSucc before (fun j _ hi eq => hi.ne (congrArg Fin.val eq))
      exact ⟨fun _ => before, fun _ => relative.mpr sides.1⟩
    · have after : g.succ ≤ p := Nat.succ_le_of_lt (lt_of_not_ge before)
      have relative := same g.succ p after (by rintro j lo _ rfl; exact (Nat.lt_succ_self _).not_ge lo)
      exact ⟨fun h => (sides.2.not_ge (relative.mpr h)).elim, fun h => (before h).elim⟩

/-- Two cuts crossed by the same single gap give the same classification
of every word point. -/
theorem same_word_points (other : CeilingCut x g) (order : WordDrawingOrder x height) (p : WordPoint word) :
    x p ≤ cut.left ↔ x p ≤ other.left :=
  (cut.word_point_le_iff order p).trans (other.word_point_le_iff order p).symm

end CeilingCut

variable {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}

/-- An uncovered highest gap has a vertical cut that it alone crosses. -/
theorem Blocks.exists_ceiling_cut_of_uncovered
    (order : WordDrawingOrder x height) (gm : g ∈ blocks.columns i) (uncovered : ¬ GapCovered x height g)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    Nonempty (CeilingCut x g) := by
  obtain ⟨c, lo, hi, other⟩ := blocks.exists_cut_crossed_only_by_uncovered_ceiling order gm uncovered highest
  exact ⟨⟨c, ⟨lo, hi⟩, other⟩⟩

/-- Inside a highest gap, a cut separating a word point from the
empty cut on its side must be crossed by a lower gap. -/
theorem Blocks.lower_gap_at_cut_between_word_point_and_empty_cut
    (cut : CeilingCut x g) (order : WordDrawingOrder x height)
    (gm : g ∈ blocks.columns i) {s : WordPoint word} {t : Nat}
    (inside : x (gapLeft word g) ≤ t ∧ t < x (gapRight word g))
    (separated : (x s ≤ cut.left ∧ t < x s) ∨ (cut.left < x s ∧ x s ≤ t)) :
    ∃ p : Gap word, p ∈ blocks.columns i ∧ p ≠ g ∧ x (gapLeft word p) ≤ t ∧ t < x (gapRight word p) := by
  by_contra none
  let other : CeilingCut x g := ⟨t, inside, fun p ne => by
    by_contra! through
    have overlap : GapOverlap x g p := ⟨inside.1.trans_lt through.1, through.2.trans_lt inside.2⟩
    have pm := blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans (blocks.overlaps overlap))
    exact none ⟨p, pm, ne, through.2, through.1⟩⟩
  have side := cut.same_word_points other order s
  rcases separated with left | right
  · exact left.2.not_ge (side.mp left.1)
  · exact right.1.not_ge (side.mpr right.2)

/-- The lower components whose spans meet the ceiling and are on the
specified side of its empty cut. -/
def CeilingSide (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (cut : CeilingCut x g) (onLeft : Bool) :=
  {A : CeilingContact (gapSegment order injective g) //
    if onLeft then A.val.val.spanRight ≤ cut.left else cut.left < A.val.val.spanLeft}

namespace CeilingCut

variable (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
variable (checked : check (drawWord x height) = true)

/-- A lower overlap component cannot have a span crossing the empty cut. -/
theorem lower_span_on_one_side (A : LowerComponent (gapSegment order injective g)) :
    A.val.spanRight ≤ cut.left ∨ cut.left < A.val.spanLeft := by
  by_contra! through
  obtain ⟨s, _, lo, hi⟩ := A.val.spans_are_covered through.2 through.1
  obtain ⟨p, eq⟩ := (gapSegment_bijective order injective).2 s.ofBelowHeight
  have low : height (gapRun word p) < height (gapRun word g) := by
    have lowered := (mem_belowHeight.mp s.runMem).2
    change s.ofBelowHeight.height < (gapSegment order injective g).height at lowered
    rw [← eq] at lowered
    simpa only [Segment.height, gapSegment_height] using lowered
  have ne : p ≠ g := fun eq => (lt_irrefl _) (eq ▸ low)
  have pLo : x (gapLeft word p) ≤ cut.left := (congrArg Segment.left eq).trans_le lo
  have pHi : cut.left < x (gapRight word p) := hi.trans_eq (congrArg Segment.right eq).symm
  exact (cut.excludes p ne).elim pHi.not_ge pLo.not_gt

end CeilingCut

private theorem lower_covers_unit (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {p : Gap word} (pm : p ∈ blocks.columns i) (ne : p ≠ g) {t : Nat}
    (left : x (gapLeft word p) ≤ t) (right : t < x (gapRight word p))
    (inCeiling : x (gapLeft word g) ≤ t ∧ t < x (gapRight word g)) :
    ∃ A : CeilingContact (gapSegment order injective g), A.val.val.spanLeft ≤ t ∧ t < A.val.val.spanRight := by
  let seg := gapSegment order injective
  have low : (seg p).height < (seg g).height := by
    simpa only [seg, Segment.height, gapSegment_height] using highest p pm ne
  obtain ⟨A, within⟩ := exists_top_belowHeight checked ((seg p).toBelowHeight low)
  have bounds := span_bounds within
  change A.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.spanRight at bounds
  have atA := bounds.1.trans left
  have atB := right.trans_le bounds.2
  exact ⟨⟨A, atA.trans_lt inCeiling.2, inCeiling.1.trans_lt atB⟩, atA, atB⟩

variable {order : WordDrawingOrder x height} {injective : Function.Injective height}

namespace CeilingSide

variable {cut : CeilingCut x g} {onLeft : Bool}

abbrev lower (A : CeilingSide order injective cut onLeft) : LowerComponent (gapSegment order injective g) :=
  A.val.val

noncomputable abbrev spanLeft (A : CeilingSide order injective cut onLeft) : Nat := A.lower.val.spanLeft

noncomputable abbrev spanRight (A : CeilingSide order injective cut onLeft) : Nat := A.lower.val.spanRight

end CeilingSide

private theorem lower_span_nonempty (checked : check (drawWord x height) = true)
    (A : LowerComponent (gapSegment order injective g)) : A.val.spanLeft < A.val.spanRight := by
  have width := A.val.ofBelowHeight.span_nonempty checked
  simpa only [(spans_ofBelowHeight A.val).1, (spans_ofBelowHeight A.val).2] using width

private theorem lower_spanLeft_word_point
    (A : LowerComponent (gapSegment order injective g)) : ∃ s : WordPoint word, x s = A.val.spanLeft := by
  obtain ⟨a, _, eq⟩ := A.val.spanLeft_attained
  obtain ⟨p, gp⟩ := (gapSegment_bijective order injective).2 a.ofBelowHeight
  exact ⟨gapLeft word p, (congrArg Segment.left gp).trans eq⟩

private theorem lower_spanRight_word_point
    (A : LowerComponent (gapSegment order injective g)) : ∃ s : WordPoint word, x s = A.val.spanRight := by
  obtain ⟨a, _, eq⟩ := A.val.spanRight_attained
  obtain ⟨p, gp⟩ := (gapSegment_bijective order injective).2 a.ofBelowHeight
  exact ⟨gapRight word p, (congrArg Segment.right gp).trans eq⟩

open Classical in
private theorem ceilingSideEquiv (cut : CeilingCut x g) (onLeft : Bool)
    (checked : check (drawWord x height) = true) :
    ∃ n, ∃ f : Fin n ≃ CeilingSide order injective cut onLeft,
      StrictMono (fun t => (f t).spanLeft) := by
  let Side := CeilingSide order injective cut onLeft
  let seg := Equiv.ofBijective (gapSegment order injective) (gapSegment_bijective order injective)
  let index (A : Side) : Gap word := seg.symm A.lower.val.ofBelowHeight
  have eqOf {A B : Side} (eq : A.lower = B.lower) : A = B := Subtype.ext (Subtype.ext eq)
  have indexInj : Function.Injective index := fun _ _ eq =>
    eqOf (Subtype.ext (ofBelowHeight_injective (seg.symm.injective eq)))
  let : Fintype Side := Fintype.ofInjective index indexInj
  have keyInj : Function.Injective (CeilingSide.spanLeft : Side → Nat) := by
    intro A B eq
    by_contra ne
    have apart := below_top_spans_separated checked (fun h => ne (eqOf h))
    have al := lower_span_nonempty checked A.lower
    have bl := lower_span_nonempty checked B.lower
    change A.lower.val.spanLeft = B.lower.val.spanLeft at eq
    omega
  obtain ⟨rank, rankInj, cmp⟩ := exists_rank_of_coordinates rfl keyInj
  let e := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankInj, (Fintype.card_fin _).symm⟩)
  refine ⟨_, e.symm, fun a b before => (cmp _ _).mp ?_⟩
  change e (e.symm a) < e (e.symm b)
  simpa only [Equiv.apply_symm_apply] using before

/-- On either side of an empty cut, consecutive lower components
meeting the ceiling have touching spans. -/
theorem Blocks.ceiling_side_consecutive_touch
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {onLeft : Bool} {A B : CeilingSide order injective cut onLeft} (before : A.spanLeft < B.spanLeft)
    (consecutive : ∀ C : CeilingSide order injective cut onLeft, ¬ (A.spanLeft < C.spanLeft ∧ C.spanLeft < B.spanLeft)) :
    A.spanRight = B.spanLeft := by
  have different : A.lower ≠ B.lower := fun eq => before.ne (congrArg (fun a : LowerComponent (gapSegment order injective g) => a.val.spanLeft) eq)
  have apart := below_top_spans_separated checked different
  have aWidth := lower_span_nonempty checked A.lower
  have bWidth := lower_span_nonempty checked B.lower
  change A.lower.val.spanLeft < B.lower.val.spanLeft at before
  change A.lower.val.spanRight = B.lower.val.spanLeft
  have bound : A.lower.val.spanRight ≤ B.lower.val.spanLeft := by omega
  by_contra neq
  have gap := lt_of_le_of_ne bound neq
  have inside : x (gapLeft word g) ≤ A.spanRight ∧ A.spanRight < x (gapRight word g) :=
    ⟨A.val.property.2.le, gap.trans B.val.property.1⟩
  have witness : ∃ s : WordPoint word,
      (x s ≤ cut.left ∧ A.spanRight < x s) ∨ (cut.left < x s ∧ x s ≤ A.spanRight) := by
    cases onLeft
    · obtain ⟨s, eq⟩ := lower_spanRight_word_point A.lower
      exact ⟨s, Or.inr ⟨eq.symm ▸ A.property.trans aWidth, eq.le⟩⟩
    · obtain ⟨s, eq⟩ := lower_spanLeft_word_point B.lower
      exact ⟨s, Or.inl ⟨eq.trans_le (bWidth.le.trans B.property), eq.symm ▸ gap⟩⟩
  obtain ⟨s, separated⟩ := witness
  obtain ⟨p, pm, ne, lo, hi⟩ := blocks.lower_gap_at_cut_between_word_point_and_empty_cut cut order gm inside separated
  obtain ⟨C, cLo, cHi⟩ := lower_covers_unit blocks order injective checked highest pm ne lo hi inside
  have aDiff : A.lower ≠ C.val := fun eq => (lt_irrefl _) (eq.symm ▸ cHi)
  have separated := below_top_spans_separated checked aDiff
  change A.lower.val.spanRight < C.val.val.spanRight at cHi
  have afterA : A.lower.val.spanLeft < C.val.val.spanLeft := by omega
  have beforeB : C.val.val.spanLeft < B.lower.val.spanLeft := cLo.trans_lt gap
  have side : if onLeft then C.val.val.spanRight ≤ cut.left else cut.left < C.val.val.spanLeft := by
    have one := cut.lower_span_on_one_side order injective C.val
    cases onLeft
    · exact one.resolve_left (fun h => ((A.property.trans aWidth).trans cHi).not_ge h)
    · exact one.resolve_right (fun h => (h.trans beforeB).not_ge (bWidth.le.trans B.property))
  exact consecutive ⟨C, side⟩ ⟨afterA, beforeB⟩

/-- The lower components on one side of an empty cut, in geometric
order, with a visible ray at every contact. -/
structure CeilingSideChain (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (cut : CeilingCut x g) (onLeft : Bool) (n : Nat) where
  component : Fin (n + 1) ≃ CeilingSide order injective cut onLeft
  ray : Fin n → {j : Fin word.length // VisibleToGap x height j g}
  ordered : StrictMono fun k => (component k).spanLeft
  leftEnd : ∀ k, (component k.castSucc).spanRight = x (markerPoint (ray k).val)
  rightStart : ∀ k, (component k.succ).spanLeft = x (markerPoint (ray k).val)
  leftPort : ∀ k, (gapSegment order injective (leftTunnelColumn word (ray k).val)).Within
    (component k.castSucc).lower.val.ofBelowHeight
  rightPort : ∀ k, (gapSegment order injective (rightTunnelColumn word (ray k).val)).Within
    (component k.succ).lower.val.ofBelowHeight

/-- Each nonempty side of an empty cut through the highest gap
admits an enumeration as a ray chain. -/
theorem Blocks.exists_ceiling_side_chain
    (cut : CeilingCut x g) (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {p q}, IsStation word p → x p = x q → p = q)
    (checked : check (drawWord x height) = true) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (onLeft : Bool) (nonempty : Nonempty (CeilingSide order injective cut onLeft)) :
    ∃ n, Nonempty (CeilingSideChain order injective cut onLeft n) := by
  classical
  obtain ⟨n, group, sorted⟩ := ceilingSideEquiv (order := order) (injective := injective) cut onLeft checked
  cases n with
  | zero =>
    obtain ⟨A⟩ := nonempty
    exact Fin.elim0 (group.symm A)
  | succ n =>
    have touch (k : Fin n) : (group k.castSucc).spanRight = (group k.succ).spanLeft := by
      apply blocks.ceiling_side_consecutive_touch cut order injective checked gm highest (sorted k.castSucc_lt_succ)
      intro C between
      let l := group.symm C
      have eq : group l = C := group.apply_symm_apply C
      have a : k.castSucc < l := by
        by_contra! late
        exact between.1.not_ge (eq ▸ sorted.monotone late)
      have b : l < k.succ := by
        by_contra! early
        exact between.2.not_ge (eq ▸ sorted.monotone early)
      change k.val < l.val at a
      change l.val < k.val + 1 at b
      omega
    have visible (k : Fin n) :
        ∃ j : Fin word.length, x (markerPoint j) = (group k.castSucc).spanRight ∧ VisibleToGap x height j g := by
      have lo := (group k.castSucc).val.property.2
      have hi := (group k.succ).val.property.1
      change x (gapLeft word g) < (group k.castSucc).spanRight at lo
      change (group k.succ).spanLeft < x (gapRight word g) at hi
      exact (visible_ray_iff_lower_components_touch order injective stations checked
        ⟨lo, (touch k).trans_lt hi⟩).mpr ⟨(group k.castSucc).lower, (group k.succ).lower, rfl, (touch k).symm⟩
    choose j aligned sees using visible
    have leftAt (k : Fin n) : (group k.castSucc).spanRight = x (markerPoint (j k)) := (aligned k).symm
    have rightAt (k : Fin n) : (group k.succ).spanLeft = x (markerPoint (j k)) := (touch k).symm.trans (leftAt k)
    refine ⟨n, ⟨⟨group, (fun k => ⟨j k, sees k⟩), sorted, leftAt, rightAt, ?_, ?_⟩⟩⟩
    · intro k
      have port := (adjacent_ray_gaps (j k) (sees k).1).1
      have level := (adjacent_ray_runs (j k) (sees k).1).1
      have low : (gapSegment order injective (leftTunnelColumn word (j k))).height <
          (gapSegment order injective g).height := by
        simpa only [Segment.height, gapSegment_height, level] using (sees k).2.2.1
      have endAt := congrArg x port
      apply ((group k.castSucc).lower.contains_iff_span_overlap checked low).mpr
      change (group k.castSucc).spanLeft < x (gapRight word (leftTunnelColumn word (j k))) ∧
        x (gapLeft word (leftTunnelColumn word (j k))) < (group k.castSucc).spanRight
      rw [leftAt, endAt]
      exact ⟨lower_span_nonempty checked (group k.castSucc).lower |>.trans_eq (leftAt k),
        (order.gaps (leftTunnelColumn word (j k))).trans_eq endAt⟩
    · intro k
      have port := (adjacent_ray_gaps (j k) (sees k).1).2
      have level := (adjacent_ray_runs (j k) (sees k).1).2
      have low : (gapSegment order injective (rightTunnelColumn word (j k))).height <
          (gapSegment order injective g).height := by
        simpa only [Segment.height, gapSegment_height, level] using (sees k).2.2.1
      have startAt := congrArg x port
      apply ((group k.succ).lower.contains_iff_span_overlap checked low).mpr
      change (group k.succ).spanLeft < x (gapRight word (rightTunnelColumn word (j k))) ∧
        x (gapLeft word (rightTunnelColumn word (j k))) < (group k.succ).spanRight
      rw [rightAt, startAt]
      exact ⟨startAt.symm.trans_lt (order.gaps (rightTunnelColumn word (j k))),
        (rightAt k).symm.trans_lt (lower_span_nonempty checked (group k.succ).lower)⟩

namespace CeilingSideChain

variable {blocks}
variable {cut : CeilingCut x g} {onLeft : Bool} {n : Nat}
variable (chain : CeilingSideChain order injective cut onLeft n)

/-- A lower gap is owned by the child whose overlap span contains it. -/
def Owns (k : Fin (n + 1)) (p : Gap word) : Prop :=
  (gapSegment order injective p).Within (chain.component k).lower.val.ofBelowHeight

/-- The columns in this side of the empty cut. -/
noncomputable def columns : Finset (Gap word) := by
  classical
  exact Finset.univ.filter fun p => ∃ k, chain.Owns k p

@[simp] theorem mem_columns {p : Gap word} : p ∈ chain.columns ↔ ∃ k, chain.Owns k p := by
  classical
  simp [columns]

theorem gap_is_lower {p : Gap word} {k : Fin (n + 1)} (own : chain.Owns k p) :
    height (gapRun word p) < height (gapRun word g) := by
  have low := (mem_belowHeight.mp (chain.component k).lower.val.runMem).2
  have below := own.height_le.trans_lt low
  simpa only [Segment.height, gapSegment_height] using below

theorem owner_bounds {p : Gap word} {k : Fin (n + 1)} (own : chain.Owns k p) :
    (chain.component k).spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ (chain.component k).spanRight := by
  have bounds := span_bounds own
  rw [(spans_ofBelowHeight (chain.component k).lower.val).1,
    (spans_ofBelowHeight (chain.component k).lower.val).2] at bounds
  exact bounds

theorem component_span_nonempty (checked : check (drawWord x height) = true) (k : Fin (n + 1)) :
    (chain.component k).spanLeft < (chain.component k).spanRight :=
  lower_span_nonempty checked (chain.component k).lower

theorem owner_eq_of_overlap (checked : check (drawWord x height) = true)
    {a b : Fin (n + 1)} {p q : Gap word} (hp : chain.Owns a p) (hq : chain.Owns b q) (ov : GapOverlap x p q) :
    a = b := by
  by_contra ne
  have unequal : (chain.component a).lower ≠ (chain.component b).lower :=
    fun eq => ne (chain.component.injective (Subtype.ext (Subtype.ext eq)))
  have apart := below_top_spans_separated checked unequal
  change (chain.component a).spanRight ≤ (chain.component b).spanLeft ∨
    (chain.component b).spanRight ≤ (chain.component a).spanLeft at apart
  have pa := chain.owner_bounds hp
  have qb := chain.owner_bounds hq
  unfold GapOverlap at ov
  omega

noncomputable def index (p : Gap word) : Fin (n + 1) := by
  classical
  exact if h : ∃ k, chain.Owns k p then Classical.choose h else 0

private theorem owns_index {p : Gap word} (pm : p ∈ chain.columns) : chain.Owns (chain.index p) p := by
  rw [index, dite_eq_left (chain.mem_columns.mp pm)]
  exact Classical.choose_spec (chain.mem_columns.mp pm)

theorem index_eq_iff_owns (checked : check (drawWord x height) = true)
    {p : Gap word} {k : Fin (n + 1)} (pm : p ∈ chain.columns) :
    chain.index p = k ↔ chain.Owns k p :=
  ⟨fun h => h ▸ chain.owns_index pm, fun h => chain.owner_eq_of_overlap checked (chain.owns_index pm) h
    ⟨order.gaps p, order.gaps p⟩⟩

/-- Every retained cut crossing between children occurs at one of this
chain's visible contacts. -/
theorem contact_of_retained_cut (checked : check (drawWord x height) = true)
    {j : Fin word.length} (kept : RetainedCut chain.columns j)
    (different : chain.index j.castSucc ≠ chain.index j.succ) :
    ∃ k : Fin n, (word.get j).switchWalls = true ∧
      chain.index (leftTunnelColumn word j) = k.castSucc ∧
      chain.index (rightTunnelColumn word j) = k.succ ∧
      x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  have ray : (word.get j).switchWalls = true := by
    by_contra nonray
    exact different (chain.owner_eq_of_overlap checked (chain.owns_index kept.1)
      (chain.owns_index kept.2) (RayStationStack.incident_gaps_overlap_of_turn order (Bool.eq_false_iff.mpr nonray)))
  let p := leftTunnelColumn word j
  let q := rightTunnelColumn word j
  have pm : p ∈ chain.columns := by
    cases dir : goingRight word j.val <;> simp [p, leftTunnelColumn, dir, kept.1, kept.2]
  have qm : q ∈ chain.columns := by
    cases dir : goingRight word j.val <;> simp [q, rightTunnelColumn, dir, kept.1, kept.2]
  have ne : chain.index p ≠ chain.index q := by
    cases dir : goingRight word j.val <;>
      simpa [p, q, leftTunnelColumn, rightTunnelColumn, dir, ne_comm] using different
  let a := chain.index p
  let b := chain.index q
  obtain ⟨endP, startQ⟩ := adjacent_ray_gaps j ray
  have left := congrArg x endP
  have right := congrArg x startQ
  have pBound := chain.owner_bounds (chain.owns_index pm)
  have qBound := chain.owner_bounds (chain.owns_index qm)
  have pWidth := order.gaps p
  have qWidth := order.gaps q
  have pLow : (gapSegment order injective p).height < (gapSegment order injective g).height := by
    simpa only [Segment.height, gapSegment_height] using chain.gap_is_lower (chain.owns_index pm)
  have qLow : (gapSegment order injective q).height < (gapSegment order injective g).height := by
    simpa only [Segment.height, gapSegment_height] using chain.gap_is_lower (chain.owns_index qm)
  have leftEnd : (chain.component a).spanRight = x (markerPoint j) := by
    change (chain.component a).spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ (chain.component a).spanRight at pBound
    change x (gapRight word p) = x (markerPoint j) at left
    change x (gapLeft word q) = x (markerPoint j) at right
    apply le_antisymm _ (left ▸ pBound.2)
    by_contra! far
    have spans : (chain.component a).spanLeft < x (gapRight word q) ∧
        x (gapLeft word q) < (chain.component a).spanRight := by omega
    have own : chain.Owns a q := ((chain.component a).lower.contains_iff_span_overlap checked qLow).mpr spans
    exact ne ((chain.index_eq_iff_owns checked qm).mpr own).symm
  have startRight : (chain.component b).spanLeft = x (markerPoint j) := by
    change (chain.component b).spanLeft ≤ x (gapLeft word q) ∧ x (gapRight word q) ≤ (chain.component b).spanRight at qBound
    change x (gapRight word p) = x (markerPoint j) at left
    change x (gapLeft word q) = x (markerPoint j) at right
    apply le_antisymm (right ▸ qBound.1)
    by_contra! far
    have spans : (chain.component b).spanLeft < x (gapRight word p) ∧
        x (gapLeft word p) < (chain.component b).spanRight := by omega
    have own : chain.Owns b p := ((chain.component b).lower.contains_iff_span_overlap checked pLow).mpr spans
    exact ne ((chain.index_eq_iff_owns checked pm).mpr own)
  have widthA := lower_span_nonempty checked (chain.component a).lower
  have before : a < b := chain.ordered.lt_iff_lt.mp (widthA.trans_le (leftEnd.trans startRight.symm).le)
  have aBound : a.val < n := by have := b.isLt; change a.val < b.val at before; omega
  let k : Fin n := ⟨a.val, aBound⟩
  have neighbor : k.succ = b := by
    have le : k.succ ≤ b := Nat.succ_le_of_lt before
    by_contra notEqual
    have lo := chain.ordered (show a < k.succ from Nat.lt_succ_self _)
    have hi := chain.ordered (lt_of_le_of_ne le notEqual)
    have gap := below_top_spans_separated checked
      (show (chain.component a).lower ≠ (chain.component k.succ).lower from
        fun eq => lo.ne (congrArg (fun c : LowerComponent (gapSegment order injective g) => c.val.spanLeft) eq))
    have widthNext := lower_span_nonempty checked (chain.component k.succ).lower
    change (chain.component a).lower.val.spanLeft < (chain.component k.succ).lower.val.spanLeft at lo
    change (chain.component k.succ).lower.val.spanLeft < (chain.component b).lower.val.spanLeft at hi
    change (chain.component a).lower.val.spanRight = x (markerPoint j) at leftEnd
    change (chain.component b).lower.val.spanLeft = x (markerPoint j) at startRight
    omega
  exact ⟨k, ray, rfl, neighbor.symm, leftEnd.symm.trans (chain.leftEnd k)⟩

/-- Identify the adjacent children at a visible ray retained by the chain. -/
theorem contact_indices_of_visible_ray (checked : check (drawWord x height) = true)
    {j : Fin word.length} (kept : RetainedCut chain.columns j) (visible : VisibleToGap x height j g) :
    ∃ k : Fin n, chain.index (leftTunnelColumn word j) = k.castSucc ∧
      chain.index (rightTunnelColumn word j) = k.succ ∧
      x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  have different : chain.index j.castSucc ≠ chain.index j.succ := by
    intro eq
    let k := chain.index j.castSucc
    let A := (chain.component k).lower.val
    have pj : (gapSegment order injective j.castSucc).Within A.ofBelowHeight := chain.owns_index kept.1
    have qj : (gapSegment order injective j.succ).Within A.ofBelowHeight :=
      (chain.index_eq_iff_owns checked kept.2).mp eq.symm
    have low := (mem_belowHeight.mp A.runMem).2
    change A.ofBelowHeight.height < (gapSegment order injective g).height at low
    have same : (gapSegment order injective j.castSucc).ConnectedBelow
        ((gapSegment order injective g).height - 1) (gapSegment order injective j.succ) :=
      (ConnectedBelow.trans pj qj.symm).mono (Nat.le_pred_of_lt low)
    apply (visible_ceiling_joins_lower_components order injective checked visible).2.2
    unfold SameLowerComponent
    cases h : goingRight word j.val <;>
      simp only [leftTunnelColumn, rightTunnelColumn, h, Bool.false_eq_true, ↓reduceIte]
    · exact same.symm
    · exact same
  obtain ⟨k, _, left, right, aligned⟩ := chain.contact_of_retained_cut checked kept different
  exact ⟨k, left, right, aligned⟩

/-- A visible ray whose ports are retained by this side occurs at one
of its chain contacts, possibly aligned with the chosen representative. -/
theorem contact_of_visible_ray (checked : check (drawWord x height) = true)
    {j : Fin word.length} (kept : RetainedCut chain.columns j) (visible : VisibleToGap x height j g) :
    ∃ k : Fin n, x (markerPoint j) = x (markerPoint (chain.ray k).val) := by
  obtain ⟨k,_,_,aligned⟩ := chain.contact_indices_of_visible_ray checked kept visible
  exact ⟨k,aligned⟩

/-- The abscissas of the chain's contacts are strictly increasing. -/
theorem ray_abscissa_strictMono : StrictMono (fun k => x (markerPoint (chain.ray k).val)) := by
  intro j k before
  change x (markerPoint (chain.ray j).val) < x (markerPoint (chain.ray k).val)
  rw [← chain.rightStart j, ← chain.rightStart k]
  exact chain.ordered (Fin.succ_lt_succ_iff.mpr before)

/-- Ports that reach the corresponding end of the ceiling belong to
the child at the outer end of this side chain. -/
theorem owner_at_ceiling_end (checked : check (drawWord x height) = true)
    {k : Fin (n + 1)} {p : Gap word} (own : chain.Owns k p) :
    (x (gapLeft word p) ≤ x (gapLeft word g) → k = 0) ∧
    (x (gapRight word g) ≤ x (gapRight word p) → k = Fin.last n) := by
  have bounds := chain.owner_bounds own
  constructor
  · intro left
    by_contra ne
    have before : (0 : Fin (n + 1)) < k := Fin.pos_iff_ne_zero.mpr ne
    have lt := chain.ordered before
    have separated := below_top_spans_separated checked
      (show (chain.component 0).lower ≠ (chain.component k).lower from
        fun eq => lt.ne (congrArg (fun A : LowerComponent (gapSegment order injective g) => A.val.spanLeft) eq))
    have meets := (chain.component 0).val.property.2
    have width := lower_span_nonempty checked (chain.component k).lower
    change (chain.component 0).lower.val.spanLeft < (chain.component k).lower.val.spanLeft at lt
    change x (gapLeft word g) < (chain.component 0).lower.val.spanRight at meets
    have bound := bounds.1
    change (chain.component k).lower.val.spanLeft ≤ x (gapLeft word p) at bound
    omega
  · intro right
    by_contra ne
    have before : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) ne
    have lt := chain.ordered before
    have separated := below_top_spans_separated checked
      (show (chain.component k).lower ≠ (chain.component (Fin.last n)).lower from
        fun eq => lt.ne (congrArg (fun A : LowerComponent (gapSegment order injective g) => A.val.spanLeft) eq))
    have meets := (chain.component (Fin.last n)).val.property.1
    have width := lower_span_nonempty checked (chain.component (Fin.last n)).lower
    change (chain.component k).lower.val.spanLeft < (chain.component (Fin.last n)).lower.val.spanLeft at lt
    change (chain.component (Fin.last n)).lower.val.spanLeft < x (gapRight word g) at meets
    have bound := bounds.2
    change x (gapRight word p) ≤ (chain.component k).lower.val.spanRight at bound
    omega

/-- Every strict descendant on one side of the empty cut has a
lower component on that side meeting the ceiling. -/
theorem _root_.MapFolding.ComponentAssembly.CeilingCut.exists_side_owner
    (cut : CeilingCut x g) (checked : check (drawWord x height) = true)
    {p : Gap word} {onLeft : Bool}
    (low : (gapSegment order injective p).height < (gapSegment order injective g).height)
    (within : (gapSegment order injective p).Within (gapSegment order injective g))
    (side : if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) :
    ∃ A : CeilingSide order injective cut onLeft,
      (gapSegment order injective p).Within A.lower.val.ofBelowHeight := by
  let top := gapSegment order injective g
  let s := gapSegment order injective p
  let a := s.toBelowHeight low
  obtain ⟨A, member⟩ := exists_top_belowHeight checked a
  have owned : s.Within A.val.ofBelowHeight := by
    simpa only [a, ofBelowHeight_toBelowHeight] using within_ofBelowHeight_iff.mpr member
  have aWithin : a.ofBelowHeight.Within top := by
    simpa only [a, ofBelowHeight_toBelowHeight] using within
  obtain ⟨b, h, overlap⟩ := (connects_to_highest_iff_contact checked).mp aWithin
  have upper : A.val.ofBelowHeight.height < top.height := (mem_belowHeight.mp A.val.runMem).2
  have bound : A.val.height ≤ top.height - 1 := Nat.le_pred_of_lt upper
  have path := (member.symm.mono bound).trans h
  have bMember := A.property.contains_connected path
  have meet : MeetsCeiling top A := (contact_iff_span_overlap checked A.val).mp ⟨b, bMember, overlap⟩
  have sides := cut.lower_span_on_one_side order injective A
  have bounds := span_bounds member
  change A.val.spanLeft ≤ x (gapLeft word p) ∧ x (gapRight word p) ≤ A.val.spanRight at bounds
  have width := order.gaps p
  have correctSide : if onLeft then A.val.spanRight ≤ cut.left else cut.left < A.val.spanLeft := by
    cases onLeft
    · exact sides.resolve_left (fun hl => (side.trans_le (width.le.trans (bounds.2.trans hl))).false)
    · exact sides.resolve_right (fun hr => (hr.trans_le (bounds.1.trans (width.le.trans side))).false)
  exact ⟨⟨⟨A, meet⟩, correctSide⟩, owned⟩

/-- The chain retains exactly the strict descendants of the ceiling
on the designated side of the empty cut. -/
theorem mem_columns_iff_within_side (checked : check (drawWord x height) = true) {p : Gap word} :
    p ∈ chain.columns ↔
      (gapSegment order injective p).height < (gapSegment order injective g).height ∧
      (gapSegment order injective p).Within (gapSegment order injective g) ∧
      (if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) := by
  let top := gapSegment order injective g
  let s := gapSegment order injective p
  rw [mem_columns]
  constructor
  · rintro ⟨k, own⟩
    let A := (chain.component k).lower
    have meet : MeetsCeiling top A := (chain.component k).val.property
    obtain ⟨b, h, overlap⟩ := (contact_iff_span_overlap checked A.val).mpr meet
    have upper : A.val.ofBelowHeight.height < top.height := (mem_belowHeight.mp A.val.runMem).2
    have bound : A.val.height ≤ top.height - 1 := Nat.le_pred_of_lt upper
    have toTop : A.val.ofBelowHeight.Within top :=
      (connects_to_highest_iff_contact checked).mpr ⟨b, h.symm.mono bound, overlap⟩
    have low : s.height < top.height := own.height_le.trans_lt upper
    have edges := chain.owner_bounds own
    have side := (chain.component k).property
    refine ⟨low, own.trans toTop, ?_⟩
    cases onLeft
    · exact side.trans_le edges.1
    · exact edges.2.trans side
  · rintro ⟨low, within, side⟩
    obtain ⟨A, owned⟩ := cut.exists_side_owner checked low within side
    obtain ⟨k, eq⟩ := chain.component.surjective A
    refine ⟨k, ?_⟩
    change s.Within (chain.component k).lower.val.ofBelowHeight
    rw [eq]
    exact owned

private def color (k : Fin n) : RayMatching.Ray :=
  if word.get (chain.ray k).val = .north then .north else .south

private def advance (first : Bool) (phase : Nat) : Nat → Bool :=
  RayChain.direction (first ^^ decide (phase % 2 = 1)) (List.ofFn chain.color)

private theorem advance_eq (first : Bool) (phase : Nat)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) (k : Fin n) :
    chain.advance first phase k.val = RayStationStack.leftBelow first word (chain.ray k).val := by
  have parity := alternates k
  have even : decide ((chain.ray k).val.val % 2 = 0) =
      !(decide (phase % 2 = 1) ^^ decide (k.val % 2 = 1)) := by
    by_cases p : phase % 2 = 1 <;> by_cases q : k.val % 2 = 1 <;>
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
    cases first <;> cases decide (phase % 2 = 1) <;> cases decide (k.val % 2 = 1) <;>
      simp [color, read]

/-- The ray chain on this side can be assembled if consecutive
contacts alternate folded sides. -/
noncomputable def partition (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2) :
    RayChainPartition first x chain.columns n where
  index := chain.index
  abscissa k := x (markerPoint (chain.ray k).val)
  phase := phase
  advance := chain.advance first phase
  overlap pm qm ov := chain.owner_eq_of_overlap checked (chain.owns_index pm) (chain.owns_index qm) ov
  contacts j kept different := by
    obtain ⟨k, ray, l, r, aligned⟩ := chain.contact_of_retained_cut checked kept different
    have ⟨label, parity⟩ := RayStationStack.aligned_agree order injective stations checked ray
      (chain.ray k).property.1 aligned
    refine ⟨k, ray, l, r, aligned, parity.trans (alternates k), ?_⟩
    rw [chain.advance_eq first phase alternates k]
    unfold RayStationStack.leftBelow
    rw [label, parity]

theorem mem_partition_part (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    {k : Fin (n + 1)} {p : Gap word} :
    p ∈ (chain.partition first phase stations checked alternates).part k ↔ chain.Owns k p := by
  rw [RayChainPartition.mem_part]
  change p ∈ chain.columns ∧ chain.index p = k ↔ chain.Owns k p
  exact ⟨fun h => (chain.index_eq_iff_owns checked h.1).mp h.2,
    fun own => have pm := chain.mem_columns.mpr ⟨k, own⟩
      ⟨pm, (chain.index_eq_iff_owns checked pm).mpr own⟩⟩

/-- A cut-free child gets its nested order from the drawing. With no
retained links, all its ports are exposed. -/
theorem child_order_of_no_retained_cuts (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (k : Fin (n + 1))
    (noCut : ∀ j : Fin word.length, ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) := by
  obtain ⟨coord, distinct, ordered, laminar, contains, step, _⟩ :=
    RayStationStack.exists_laminar_coordinates first order injective stations checked
  have empty (j : Fin word.length) :
      ¬ RetainedCut ((chain.partition first phase stations checked alternates).part k) j := by
    intro keep
    rw [RetainedCut, chain.mem_partition_part, chain.mem_partition_part] at keep
    exact noCut j keep
  exact ⟨⟨⟨coord, distinct.injOn, fun p _ => ordered p, fun _ _ ne => laminar ne,
    fun j _ => step j, fun j _ kept => (empty j kept).elim⟩, fun _ _ ov low => contains ov low,
    fun _ _ _ _ _ _ j kept => (empty j kept).elim⟩⟩

theorem child_orders_of_no_retained_cuts (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (noCut : ∀ k (j : Fin word.length), ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ)) :
    Nonempty (∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) :=
  ⟨fun k => Classical.choice (chain.child_order_of_no_retained_cuts first phase stations checked alternates k (noCut k))⟩

/-- The turn sweep supplies a child order if the child has uniform
right-end parity and every leaving port is at the end of its span. -/
theorem child_order_of_internal_turns (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (k : Fin (n + 1))
    (onlyTurns : ∀ j : Fin word.length, chain.Owns k j.castSucc → chain.Owns k j.succ →
      (word.get j).switchWalls = false)
    {parity : Nat} (uniform : ∀ p, chain.Owns k p → rightEndParity word p = parity)
    (spanEnds : ∀ {j p}, chain.Owns k p → GapIncident p j →
      ¬ (chain.Owns k j.castSucc ∧ chain.Owns k j.succ) →
      (gapLeft word p = markerPoint j → ∀ q, chain.Owns k q → x (markerPoint j) ≤ x (gapLeft word q)) ∧
      (gapRight word p = markerPoint j → ∀ q, chain.Owns k q → x (gapRight word q) ≤ x (markerPoint j))) :
    Nonempty ((chain.partition first phase stations checked alternates).ChildOrder height k) := by
  let part := (chain.partition first phase stations checked alternates).part k
  have mem {p : Gap word} : p ∈ part ↔ chain.Owns k p :=
    chain.mem_partition_part first phase stations checked alternates
  let leaves (j : Fin word.length) : Prop := ¬ RetainedCut part j
  have turns (j : Fin word.length) (kept : RetainedCut part j) : (word.get j).switchWalls = false :=
    onlyTurns j (mem.mp kept.1) (mem.mp kept.2)
  obtain ⟨forest, contains⟩ := exists_turn_forest_of_ports_at_span_ends (leaves := leaves)
    order injective stations checked turns (fun _ h => h) (fun p pm => uniform p (mem.mp pm)) (by
      intro j p leave pm inc
      have ends := spanEnds (mem.mp pm) inc (fun h => leave ⟨mem.mpr h.1, mem.mpr h.2⟩)
      exact ⟨fun eq q qm => ends.1 eq q (mem.mp qm), fun eq q qm => ends.2 eq q (mem.mp qm)⟩)
  obtain ⟨walls, nested, exposed⟩ := contains.exists_wall_order (first := first) turns (fun _ h => h)
  exact ⟨⟨walls, nested, fun j leave _ pm inc a => exposed j leave inc pm a⟩⟩

/-- A side of an uncovered ceiling can be assembled from its child
orders. The chain exposes its end farthest from the empty cut. -/
theorem exists_open_wall_order (first : Bool) (phase : Nat)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (children : ∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k) :
    ∃ lower : PartialWallOrder first word.get chain.columns,
      (∀ {p q}, p ∈ chain.columns → q ∈ chain.columns → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval lower.coord p) (coordinateInterval lower.coord q)) ∧
      (∀ k, SameComparisons ((chain.partition first phase stations checked alternates).part k)
        lower.coord (children k).order.coord) ∧
      (onLeft = true → ∀ {p : Wall word.length}, chain.Owns 0 p.2 →
        (children 0).order.Exposed ((phase + 1) % 2) p → lower.Exposed ((phase + 1) % 2) p) ∧
      (onLeft = false → ∀ {p : Wall word.length}, chain.Owns (Fin.last n) p.2 →
        (children (Fin.last n)).order.Exposed ((phase + n) % 2) p → lower.Exposed ((phase + n) % 2) p) := by
  have strip : Nonempty (RayChain.EndOrder n (chain.advance first phase) (onLeft = true) (onLeft = false)) := by
    cases onLeft
    · obtain ⟨o⟩ := RayChain.exists_order_with_finish_exposed
        (first ^^ decide (phase % 2 = 1)) (List.ofFn chain.color)
      rw [List.length_ofFn] at o
      exact ⟨o.weaken (by simp) (fun _ => trivial)⟩
    · obtain ⟨o⟩ := RayChain.exists_order_with_start_exposed
        (first ^^ decide (phase % 2 = 1)) (List.ofFn chain.color)
      rw [List.length_ofFn] at o
      exact ⟨o.weaken (fun _ => trivial) (by simp)⟩
  obtain ⟨o⟩ := strip
  obtain ⟨lower, contains, compare, start, finish⟩ :=
    (chain.partition first phase stations checked alternates).assemble order injective children o
  exact ⟨lower, contains, compare,
    fun h {_} mem free => start ((chain.mem_partition_part first phase stations checked alternates).mpr mem) h free,
    fun h {_} mem free => finish ((chain.mem_partition_part first phase stations checked alternates).mpr mem) h free⟩

end CeilingSideChain

namespace CeilingCut

variable (cut : CeilingCut x g)

/-- The columns of a block strictly below its ceiling on the given side. -/
noncomputable def sideColumns (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1))
    (onLeft : Bool) : Finset (Gap word) := by
  classical
  exact ((blocks.columns i).erase g).filter fun p =>
    if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)

variable {blocks}

@[simp] theorem mem_sideColumns {p : Gap word} {onLeft : Bool} :
    p ∈ cut.sideColumns blocks i onLeft ↔ p ∈ blocks.columns i ∧ p ≠ g ∧
      (if onLeft then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)) := by
  classical
  rw [sideColumns, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem insert_union_sideColumns (gm : g ∈ blocks.columns i) :
    insert g (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) = blocks.columns i := by
  ext p
  rw [Finset.mem_insert, Finset.mem_union, cut.mem_sideColumns, cut.mem_sideColumns]
  refine ⟨fun hp => hp.elim (fun eq => eq.symm ▸ gm) (fun both => both.elim And.left And.left), ?_⟩
  intro pm
  by_cases eq : p = g
  · exact Or.inl eq
  · exact Or.inr ((cut.excludes p eq).imp (fun h => ⟨pm, eq, h⟩) (fun h => ⟨pm, eq, h⟩))

/-- A side chain contains exactly the columns of the maximal block
below the ceiling and on the same side of its empty cut. -/
theorem _root_.MapFolding.ComponentAssembly.CeilingSideChain.columns_eq_sideColumns
    {n : Nat} {onLeft : Bool} (chain : CeilingSideChain order injective cut onLeft n)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g)) :
    chain.columns = cut.sideColumns blocks i onLeft := by
  have root := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  ext p
  rw [chain.mem_columns_iff_within_side checked, cut.mem_sideColumns]
  constructor
  · rintro ⟨low, within, side⟩
    have same := topComponent_eq_of_within checked (root ▸ within)
    exact ⟨blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top p g).mpr same).symm),
      fun eq => low.ne (congrArg Segment.height (congrArg (gapSegment order injective) eq)), side⟩
  · rintro ⟨pm, ne, side⟩
    have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
    refine ⟨?_, ?_, side⟩
    · simpa only [Segment.height, gapSegment_height] using highest p pm ne
    · rw [root, ← same]
      exact within_topComponent checked _

/-- A side of the empty cut has a lower component if it contains a
column of the maximal block below the ceiling. -/
theorem side_nonempty_of_mem_sideColumns
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {p : Gap word} {onLeft : Bool} (mem : p ∈ cut.sideColumns blocks i onLeft) :
    Nonempty (CeilingSide order injective cut onLeft) := by
  obtain ⟨pm, ne, side⟩ := cut.mem_sideColumns.mp mem
  have low : (gapSegment order injective p).height < (gapSegment order injective g).height := by
    simpa only [Segment.height, gapSegment_height] using highest p pm ne
  have root := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
  have within : (gapSegment order injective p).Within (gapSegment order injective g) := by
    rw [root, ← same]
    exact within_topComponent checked _
  obtain ⟨A, _⟩ := cut.exists_side_owner checked low within side
  exact ⟨A⟩

private theorem separate_columns (order : WordDrawingOrder x height) :
    Disjoint (cut.sideColumns blocks i true) (cut.sideColumns blocks i false) := by
  rw [Finset.disjoint_left]
  intro p pl pr
  have left := (cut.mem_sideColumns.mp pl).2.2
  have right := (cut.mem_sideColumns.mp pr).2.2
  exact right.not_ge ((order.gaps p).le.trans left)

private theorem separate_retained_cuts
    (order : WordDrawingOrder x height) (j : Fin word.length)
    (kept : RetainedCut (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) j) :
    RetainedCut (cut.sideColumns blocks i true) j ∨ RetainedCut (cut.sideColumns blocks i false) j := by
  have h (p : Gap word) (endAt : markerPoint j = p.castSucc ∨ markerPoint j = p.succ) :
      (p ∈ cut.sideColumns blocks i true → x (markerPoint j) ≤ cut.left) ∧
      (p ∈ cut.sideColumns blocks i false → cut.left < x (markerPoint j)) := by
    have width := order.gaps p
    constructor
    · intro pm
      have left : x (gapRight word p) ≤ cut.left := (cut.mem_sideColumns.mp pm).2.2
      rcases endAt with endAt | endAt <;> rw [endAt] <;> cases dir : goingRight word p.val <;>
        simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width left <;> omega
    · intro pm
      have right : cut.left < x (gapLeft word p) := (cut.mem_sideColumns.mp pm).2.2
      rcases endAt with endAt | endAt <;> rw [endAt] <;> cases dir : goingRight word p.val <;>
        simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at width right <;> omega
  have ha := h j.castSucc (Or.inr rfl)
  have hb := h j.succ (Or.inl rfl)
  rcases Finset.mem_union.mp kept.1 with hl | hr <;> rcases Finset.mem_union.mp kept.2 with hl' | hr'
  · exact Or.inl ⟨hl, hl'⟩
  · exact ((hb.2 hr').not_ge (ha.1 hl)).elim
  · exact ((ha.2 hr).not_ge (hb.1 hl')).elim
  · exact Or.inr ⟨hr, hr'⟩

/-- Compatibility of lower exterior ports with same-side incident turns
when the ceiling is inserted around both sides. -/
def PortsCompatible (cut : CeilingCut x g) (blocks : Blocks first x)
    (i : Fin (blocks.boundaries + 1)) (height : RunIndex word → Nat) : Prop :=
  ∀ {j k : Fin word.length} {p : Gap word},
      IncidentCut ((cut.sideColumns blocks i true) ∪ (cut.sideColumns blocks i false)) g j →
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k → p ∈ blocks.columns i → p ≠ g →
      j.val % 2 = k.val % 2 →
      p = portColumn g j ∨ (GapOverlap x p (portColumn g j) ∧
        height (gapRun word p) < height (gapRun word (portColumn g j)))

/-- Assemble both sides of an empty cut and then insert its ceiling.
The side orders supply exposure at incident turns and exterior rays.
An exterior port on the same folded side as an incident turn must be
the turn's lower port or lie inside it in the side order. -/
theorem exists_local_wall_order_of_compatible_side_orders
    (order : WordDrawingOrder x height) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (leftFirst : Bool) (sides : ∀ b : Bool, PartialWallOrder first word.get (cut.sideColumns blocks i b))
    (nested : ∀ b {p q : Gap word}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (sides b).coord p) (coordinateInterval (sides b).coord q))
    (free : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      (GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) →
      ∀ a, (sides b).Exposed (j.val % 2) (a, p))
    (compatible : ∀ {j k : Fin word.length} {p : Gap word},
      IncidentCut (cut.sideColumns blocks i true ∪ cut.sideColumns blocks i false) g j →
      blocks.index k.castSucc ≠ blocks.index k.succ → GapIncident p k → p ∈ blocks.columns i → p ≠ g →
      j.val % 2 = k.val % 2 → p = portColumn g j ∨ ∃ b,
        p ∈ cut.sideColumns blocks i b ∧ portColumn g j ∈ cut.sideColumns blocks i b ∧
        InsideTunnel (coordinateInterval (sides b).coord p)
          (coordinateInterval (sides b).coord (portColumn g j))) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (sides b).coord) ∧
      (∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g)) ∧
      ∀ {p q : Wall word.length}, p.2 ∈ cut.sideColumns blocks i true → q.2 ∈ cut.sideColumns blocks i false →
        if leftFirst then result.order.coord p < result.order.coord q else result.order.coord q < result.order.coord p := by
  let left := cut.sideColumns blocks i true
  let right := cut.sideColumns blocks i false
  let lower := left ∪ right
  have columns : insert g lower = blocks.columns i := cut.insert_union_sideColumns gm
  have absent : g ∉ lower := by
    intro pm
    rcases Finset.mem_union.mp pm with pm | pm <;> exact (cut.mem_sideColumns.mp pm).2.1 rfl
  have low {p : Gap word} (pm : p ∈ lower) : height (gapRun word p) < height (gapRun word g) :=
    highest p (columns ▸ Finset.mem_insert_of_mem pm) (fun eq => absent (eq ▸ pm))
  obtain ⟨old, leftCmp, rightCmp, leftKeeps, rightKeeps, across⟩ :=
    order_union_of_separate_cuts_in_direction (sides true) (sides false)
      (cut.separate_columns order) (cut.separate_retained_cuts order) leftFirst
  have nestOld {p q : Gap word} (pm : p ∈ lower) (qm : q ∈ lower) (ov : GapOverlap x p q)
      (below : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
    have carry (b : Bool) (cmp : SameComparisons (cut.sideColumns blocks i b) old.coord (sides b).coord)
        (pb : p ∈ cut.sideColumns blocks i b) (qb : q ∈ cut.sideColumns blocks i b) :
        InsideTunnel (coordinateInterval old.coord p) (coordinateInterval old.coord q) := by
      have h := nested b pb qb ov below
      exact ⟨(cmp qb pb).mpr h.1, (cmp pb qb).mpr h.2⟩
    rcases Finset.mem_union.mp pm with pl | pr <;> rcases Finset.mem_union.mp qm with ql | qr
    · exact carry true leftCmp pl ql
    · exact (ov.2.not_ge (((cut.mem_sideColumns.mp pl).2.2).trans (cut.mem_sideColumns.mp qr).2.2.le)).elim
    · exact (ov.1.not_ge (((cut.mem_sideColumns.mp ql).2.2).trans (cut.mem_sideColumns.mp pr).2.2.le)).elim
    · exact carry false rightCmp pr qr
  have freeOld {j : Fin word.length} {p : Gap word} (pm : p ∈ lower) (port : GapIncident p j)
      (atCut : GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) (a : Bool) :
      old.Exposed (j.val % 2) (a, p) := by
    rcases Finset.mem_union.mp pm with pl | pr
    · exact leftKeeps pl (free true j pl port atCut a)
    · exact rightKeeps pr (free false j pr port atCut a)
  let ports : Set (Nat × Wall word.length) := {w | ∃ j : Fin word.length,
    blocks.index j.castSucc ≠ blocks.index j.succ ∧ GapIncident w.2.2 j ∧
      w.2.2 ∈ blocks.columns i ∧ w.1 = j.val % 2}
  have active {s p} (hp : (s, p) ∈ ports) : p.2 ∈ insert g lower := by
    obtain ⟨_, _, _, pm, _⟩ := hp
    exact columns.symm ▸ pm
  have insertion : OutermostExposure old g ports := by
    constructor
    · intro j turn a
      have inc : GapIncident g j := turn.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      have port : GapIncident (portColumn g j) j := by
        unfold portColumn
        split <;> first | exact Or.inl rfl | exact Or.inr rfl
      exact freeOld (port_mem turn) port (Or.inl inc) a
    · rintro _ p ⟨k, cross, port, pm, rfl⟩ oldMem
      refine ⟨freeOld oldMem port (Or.inr cross) p.1, ?_⟩
      intro j turn same
      have pair := old.ordered p.2 oldMem
      rcases compatible turn cross port pm (fun eq => absent (eq ▸ oldMem)) same with eq | ⟨b, pb, qb, nestedPort⟩
      · rcases p with ⟨a, p⟩
        change p = portColumn g j at eq
        subst p
        cases a
        · exact ⟨le_rfl, pair.le⟩
        · exact ⟨pair.le, le_rfl⟩
      · have comparisons : SameComparisons (cut.sideColumns blocks i b) old.coord (sides b).coord := by
          cases b
          · exact rightCmp
          · exact leftCmp
        have h : InsideTunnel (coordinateInterval old.coord p.2)
            (coordinateInterval old.coord (portColumn g j)) :=
          ⟨(comparisons (p := (false, portColumn g j)) (q := (false, p.2)) qb pb).mpr nestedPort.1,
            (comparisons (p := (true, p.2)) (q := (true, portColumn g j)) pb qb).mpr nestedPort.2⟩
        rcases p with ⟨a, p⟩
        cases a
        · exact ⟨h.1.le, (pair.trans h.2).le⟩
        · exact ⟨(h.1.trans pair).le, h.2.le⟩
  obtain ⟨extended, compare, inside, expose⟩ :=
    (outermost_extension_with_exposure_iff old absent
      (enclosing_turns_of_lower_gaps order absent (fun hp => low hp)) ports (fun {_ _} h => active h)).mpr insertion
  have nested' {p q : Gap word} (pm : p ∈ insert g lower) (qm : q ∈ insert g lower) (ov : GapOverlap x p q)
      (below : height (gapRun word p) < height (gapRun word q)) :
      InsideTunnel (coordinateInterval extended.coord p) (coordinateInterval extended.coord q) := by
    rcases Finset.mem_insert.mp qm with rfl | qm
    · exact inside p ((Finset.mem_insert.mp pm).resolve_left (fun eq => below.ne (congrArg (height ∘ gapRun word) eq)))
    · have pl := (Finset.mem_insert.mp pm).resolve_left (fun eq => below.not_gt (eq.symm ▸ low qm))
      have h := nestOld pl qm ov below
      exact ⟨(compare qm pl).mpr h.1, (compare pl qm).mpr h.2⟩
  have coordEq : (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord =
      extended.coord := by generalize blocks.columns i = target at columns; subst target; rfl
  let result : blocks.LocalWallOrder height i := ⟨columns ▸ extended, by
    intro p q pm qm ov below
    rw [coordEq]
    exact nested' (columns.symm ▸ pm) (columns.symm ▸ qm) ov below, by
    intro j cross p port pm a
    have h := expose (j.val % 2) (a, p) ⟨j, cross, port, pm, rfl⟩
    generalize blocks.columns i = target at columns
    subst target
    exact h⟩
  refine ⟨result, ?_, ?_, ?_⟩
  · intro b p q pm qm
    change ((columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord p <
      (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord q ↔ _)
    rw [coordEq]
    cases b
    · exact (compare (Finset.mem_union_right _ pm) (Finset.mem_union_right _ qm)).trans (rightCmp pm qm)
    · exact (compare (Finset.mem_union_left _ pm) (Finset.mem_union_left _ qm)).trans (leftCmp pm qm)
  · intro p pm ne
    change InsideTunnel
      (coordinateInterval (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord p)
      (coordinateInterval (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord g)
    rw [coordEq]
    exact inside p ((Finset.mem_insert.mp (columns.symm ▸ pm)).resolve_left ne)
  · intro p q pm qm
    change if leftFirst then (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord p <
      (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord q
      else (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord q <
        (columns ▸ extended : PartialWallOrder first word.get (blocks.columns i)).coord p
    rw [coordEq]
    have pl := Finset.mem_union_left right pm
    have qr := Finset.mem_union_right left qm
    cases leftFirst
    · exact (compare qr pl).mpr (across pm qm)
    · exact (compare pl qr).mpr (across pm qm)

/-- Geometric port containment is sufficient for reassembling
the two side orders at an uncovered ceiling. -/
theorem exists_local_wall_order_preserving_sides
    (order : WordDrawingOrder x height) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (sides : ∀ b : Bool, PartialWallOrder first word.get (cut.sideColumns blocks i b))
    (nested : ∀ b {p q : Gap word}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (sides b).coord p) (coordinateInterval (sides b).coord q))
    (free : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      (GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) →
      ∀ a, (sides b).Exposed (j.val % 2) (a, p))
    (compatible : cut.PortsCompatible blocks i height) :
    ∃ result : blocks.LocalWallOrder height i,
      (∀ b, SameComparisons (cut.sideColumns blocks i b) result.order.coord (sides b).coord) ∧
      ∀ p ∈ blocks.columns i, p ≠ g →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g) := by
  obtain ⟨result, compare, enclosed, _⟩ := cut.exists_local_wall_order_of_compatible_side_orders
    order gm highest true sides nested free (by
      intro j k p turn cross incident pm ne parity
      rcases compatible turn cross incident pm ne parity with eq | ⟨overlap, low⟩
      · exact Or.inl eq
      · have port := port_mem turn
        rcases cut.excludes p ne with pl | pr <;> rcases Finset.mem_union.mp port with ql | qr
        · have pb : p ∈ cut.sideColumns blocks i true := cut.mem_sideColumns.mpr ⟨pm, ne, pl⟩
          exact Or.inr ⟨true, pb, ql, nested true pb ql overlap low⟩
        · exact (overlap.2.not_ge (pl.trans (cut.mem_sideColumns.mp qr).2.2.le)).elim
        · exact (overlap.1.not_ge ((cut.mem_sideColumns.mp ql).2.2.trans pr.le)).elim
        · have pb : p ∈ cut.sideColumns blocks i false := cut.mem_sideColumns.mpr ⟨pm, ne, pr⟩
          exact Or.inr ⟨false, pb, qr, nested false pb qr overlap low⟩)
  exact ⟨result, compare, enclosed⟩

/-- Both sides with the required port exposure give a local order
for the full component. -/
theorem exists_local_wall_order_of_sides
    (order : WordDrawingOrder x height) (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (sides : ∀ b : Bool, PartialWallOrder first word.get (cut.sideColumns blocks i b))
    (nested : ∀ b {p q : Gap word}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b →
      GapOverlap x p q → height (gapRun word p) < height (gapRun word q) →
      InsideTunnel (coordinateInterval (sides b).coord p) (coordinateInterval (sides b).coord q))
    (free : ∀ b (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
      (GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) →
      ∀ a, (sides b).Exposed (j.val % 2) (a, p))
    (compatible : cut.PortsCompatible blocks i height) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨result, _, _⟩ := cut.exists_local_wall_order_preserving_sides order gm highest sides nested free compatible
  exact ⟨result⟩

/-- An order for columns on one side of a ceiling, including exposure
at turns incident to the ceiling and at exterior rays. -/
structure SideWallOrder (blocks : Blocks first x) (g : Gap word)
    (height : RunIndex word → Nat) (columns : Finset (Gap word)) where
  order : PartialWallOrder first word.get columns
  nested : ∀ {p q}, p ∈ columns → q ∈ columns → GapOverlap x p q →
    height (gapRun word p) < height (gapRun word q) →
    InsideTunnel (coordinateInterval order.coord p) (coordinateInterval order.coord q)
  free : ∀ (j : Fin word.length) {p : Gap word}, p ∈ columns → GapIncident p j →
    (GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) →
    ∀ a, order.Exposed (j.val % 2) (a, p)

def SideWallOrder.of_empty {columns : Finset (Gap word)} (empty : columns = ∅) :
    SideWallOrder blocks g height columns := by
  subst columns
  refine ⟨⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p pm
    exact (Finset.notMem_empty _ pm).elim
  · intro p pm
    exact (Finset.notMem_empty _ pm).elim
  · intro p q pm
    exact (Finset.notMem_empty _ pm).elim
  · intro j kept
    exact (Finset.notMem_empty _ kept.1).elim
  · intro j k kept
    exact (Finset.notMem_empty _ kept.1).elim
  · intro p q pm
    exact (Finset.notMem_empty _ pm).elim
  · intro j p pm
    exact (Finset.notMem_empty _ pm).elim

/-- Every relevant port uses the exposed end and folded side of this
chain, farthest from the empty cut. -/
def EndPorts {b : Bool} {n : Nat} (chain : CeilingSideChain order injective cut b n)
    (blocks : Blocks first x) (i : Fin (blocks.boundaries + 1)) (phase : Nat) : Prop :=
  ∀ (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
    (GapIncident g j ∨ blocks.index j.castSucc ≠ blocks.index j.succ) →
    if b then chain.Owns 0 p ∧ j.val % 2 = (phase + 1) % 2
    else chain.Owns (Fin.last n) p ∧ j.val % 2 = (phase + n) % 2

/-- Assemble one open chain, preserving its port exposure at the
exterior end of the side. -/
theorem exists_side_wall_order_of_chain_with_comparisons
    (checked : check (drawWord x height) = true)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {n : Nat} (phase : Nat) (chain : CeilingSideChain order injective cut b n)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (children : ∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k)
    (ends : cut.EndPorts chain blocks i phase) :
    ∃ out : SideWallOrder blocks g height (cut.sideColumns blocks i b), ∀ k,
      SameComparisons ((chain.partition first phase stations checked alternates).part k)
        out.order.coord (children k).order.coord := by
  obtain ⟨lower, nesting, compare, start, finish⟩ := chain.exists_open_wall_order first phase stations
    checked alternates children
  have eq := CeilingSideChain.columns_eq_sideColumns cut chain checked top gm highest
  have transfer {cols col : Finset (Gap word)} (eq : cols = col) (o : PartialWallOrder first word.get cols) :
      (eq ▸ o : PartialWallOrder first word.get col).coord = o.coord := by subst col; rfl
  refine ⟨⟨eq ▸ lower, ?_, ?_⟩,?_⟩
  · intro p q pm qm ov low
    rw [transfer]
    exact nesting (eq.symm ▸ pm) (eq.symm ▸ qm) ov low
  · intro j p pm port atCut a
    have notKept : ¬ RetainedCut chain.columns j := by
      intro keep
      have mem (q : Gap word) (qm : q ∈ chain.columns) :=
        (cut.mem_sideColumns.mp (eq ▸ qm))
      have left := mem _ keep.1
      have right := mem _ keep.2
      rcases atCut with atG | cross
      · exact atG.elim (fun h => left.2.1 h.symm) (fun h => right.2.1 h.symm)
      · exact cross ((blocks.mem_columns.mp left.1).symm.trans (blocks.mem_columns.mp right.1))
    have childExposed {k : Fin (n + 1)} (own : chain.Owns k p) :
        (children k).order.Exposed (j.val % 2) (a, p) := by
      let partition := chain.partition first phase stations checked alternates
      have pOwn := (chain.mem_partition_part first phase stations checked alternates).mpr own
      exact (children k).exposed j
        (fun keep => notKept ⟨(partition.mem_part.mp keep.1).1, (partition.mem_part.mp keep.2).1⟩) pOwn port a
    have endPort := ends j pm port atCut
    have lowers : lower.Exposed (j.val % 2) (a, p) := by
      cases b
      · obtain ⟨own, parity⟩ := endPort
        rw [parity]
        exact finish rfl own (parity ▸ childExposed own)
      · obtain ⟨own, parity⟩ := endPort
        rw [parity]
        exact start rfl own (parity ▸ childExposed own)
    generalize cut.sideColumns blocks i b = target at eq
    subst target
    exact lowers

  · intro k p q pm qm
    simpa only [transfer] using compare k pm qm

/-- Assemble an open chain with the requested end ports exposed. -/
theorem exists_side_wall_order_of_chain
    (checked : check (drawWord x height) = true)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {b : Bool} {n : Nat} (phase : Nat) (chain : CeilingSideChain order injective cut b n)
    (alternates : ∀ k : Fin n, (chain.ray k).val.val % 2 = (phase + k.val) % 2)
    (children : ∀ k, (chain.partition first phase stations checked alternates).ChildOrder height k)
    (ends : cut.EndPorts chain blocks i phase) :
    Nonempty (SideWallOrder blocks g height (cut.sideColumns blocks i b)) := by
  obtain ⟨out,_⟩ := cut.exists_side_wall_order_of_chain_with_comparisons
    checked stations top gm highest phase chain alternates children ends
  exact ⟨out⟩

/-- Two open chains assemble a local component order when its incident
turns and lower exterior ports use their exposed ends. -/
theorem exists_local_wall_order_with_outermost_ceiling_of_chains
    (checked : check (drawWord x height) = true)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (contacts phase : Bool → Nat)
    (chain : ∀ b, CeilingSideChain order injective cut b (contacts b))
    (alternates : ∀ b (k : Fin (contacts b)), ((chain b).ray k).val.val % 2 = (phase b + k.val) % 2)
    (children : ∀ b k, ((chain b).partition first (phase b) stations checked (alternates b)).ChildOrder height k)
    (ends : ∀ b, cut.EndPorts (chain b) blocks i (phase b))
    (compatible : cut.PortsCompatible blocks i height) :
    ∃ result : blocks.LocalWallOrder height i, ∀ p ∈ blocks.columns i, p ≠ g →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g) := by
  let sides (b : Bool) := Classical.choice
    (cut.exists_side_wall_order_of_chain checked stations top gm highest (phase b)
      (chain b) (alternates b) (children b) (ends b))
  obtain ⟨result, _, outer⟩ := cut.exists_local_wall_order_preserving_sides order gm highest
    (fun b => (sides b).order) (fun b => (sides b).nested) (fun b => (sides b).free) compatible
  exact ⟨result, outer⟩

/-- The two open chains supply a local wall order. -/
theorem exists_local_wall_order_of_chains
    (checked : check (drawWord x height) = true)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (contacts phase : Bool → Nat)
    (chain : ∀ b, CeilingSideChain order injective cut b (contacts b))
    (alternates : ∀ b (k : Fin (contacts b)), ((chain b).ray k).val.val % 2 = (phase b + k.val) % 2)
    (children : ∀ b k, ((chain b).partition first (phase b) stations checked (alternates b)).ChildOrder height k)
    (ends : ∀ b, cut.EndPorts (chain b) blocks i (phase b))
    (compatible : cut.PortsCompatible blocks i height) :
    Nonempty (blocks.LocalWallOrder height i) := by
  obtain ⟨result, _⟩ := cut.exists_local_wall_order_with_outermost_ceiling_of_chains
    checked stations top gm highest contacts phase chain alternates children ends compatible
  exact ⟨result⟩

end CeilingCut

end MapFolding.ComponentAssembly
