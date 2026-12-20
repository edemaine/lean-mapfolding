import MapFolding.CeilingHalfOrders

/-! A cut through an uncovered ceiling produces smaller checked
instances whose component wall orders can be used for reassembly. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting
  StackAssembly TunnelInsertion

/-- Same-side walls at opposite exterior interfaces must lie in the
order required for joining this component to its neighbors. -/
def Blocks.ExteriorPortOrder {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x)
    {i : Fin (blocks.boundaries + 1)} (result : blocks.LocalWallOrder height i) : Prop :=
  ∀ {j k : Fin word.length}, j.val % 2 = k.val % 2 →
    blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index k.castSucc ≠ blocks.index k.succ →
    blocks.index (rightTunnelColumn word j) = i →
    blocks.index (leftTunnelColumn word k) = i →
    if RayStationStack.leftBelow first word k then
      BelowTunnel (coordinateInterval result.order.coord (rightTunnelColumn word j))
        (coordinateInterval result.order.coord (leftTunnelColumn word k))
    else BelowTunnel (coordinateInterval result.order.coord (leftTunnelColumn word k))
      (coordinateInterval result.order.coord (rightTunnelColumn word j))

/-- The maximum gap encloses its component, and its exterior
interfaces can be joined while preserving overlap nesting. -/
def Blocks.HasCheckedComponentOrder {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ result : blocks.LocalWallOrder height i,
    (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
      (gapSegment order injective q).IsTop →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q)) ∧
    blocks.ExteriorPortOrder result

/-- The component-order induction property for checked drawings of a
given word. -/
def CheckedComponentOrders (word : List Junction) : Prop :=
  ∀ first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true) (blocks : Blocks first x),
    (∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
    ∀ i, blocks.HasCheckedComponentOrder order injective i

/-- A local order that encloses the component in its highest gap
and satisfies the exterior port order satisfies the induction property. -/
theorem Blocks.hasCheckedComponentOrder_of_outermost_and_ports
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i)
    (enclosed : ∀ p ∈ blocks.columns i, p ≠ g →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g))
    (ports : blocks.ExteriorPortOrder result) :
    blocks.HasCheckedComponentOrder order injective i := by
  have roof := blocks.highest_gap_eq_top_root checked top gm highest
  refine ⟨result, ?_, ports⟩
  · intro p q pm qm ne maximal
    have same := (top q g).mp ((blocks.mem_columns.mp qm).symm.trans (blocks.mem_columns.mp gm))
    have withinRoof : (gapSegment order injective q).Within (gapSegment order injective g) := by
      rw [roof, ← same]
      exact within_topComponent checked _
    have eq := gapSegment_injective order injective (maximal _ withinRoof)
    subst q
    exact enclosed p pm ne

/-- For opposite exterior sides the compatibility condition is vacuous. -/
theorem Blocks.hasCheckedComponentOrder_of_outermost
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    {g : Gap word} (gm : g ∈ blocks.columns i)
    (highest : ∀ {p}, p ∈ blocks.columns i → p ≠ g → height (gapRun word p) < height (gapRun word g))
    (result : blocks.LocalWallOrder height i)
    (enclosed : ∀ p ∈ blocks.columns i, p ≠ g →
      InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord g))
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2) :
    blocks.HasCheckedComponentOrder order injective i := by
  apply blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm highest result enclosed
  intro j k same jCross kCross enters exits
  exact (opposite jCross kCross enters exits same).elim

namespace CeilingCut

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
variable {g : Gap word} (cut : CeilingCut x g)

def normalizedSlice (height : RunIndex word → Nat) (bound : Nat) (b : Bool) : List Run :=
  let window := cut.doubledWindow bound b
  orientRight (slice (drawWord (fun p => 2 * x p) height) window.1 window.2) (2 * bound)

theorem word_normalizedSlice (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound)
    (b : Bool) :
    RayDiagram.word (cut.normalizedSlice height bound b) =
      if b == goingRight word g.val then word.take g.val else word.drop g.val := by
  unfold normalizedSlice
  rw [word_orientRight]
  have read := cut.doubled_words order injective checked within
  cases b <;> cases travel : goingRight word g.val <;>
    simp [doubledWindow, travel] at read ⊢ <;> first | exact read.1 | exact read.2

/-- The original interval read by the normalized slice, including
the ceiling gap at its clipped end. -/
def normalizedSliceInterval (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    JunctionInterval word.length (RayDiagram.word (cut.normalizedSlice height bound b)).length where
  start := if b == goingRight word g.val then 0 else g.val
  fits := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split <;> simp [List.length_take, List.length_drop, Nat.add_sub_of_le (Nat.le_of_lt_succ g.isLt)]

theorem normalizedSliceInterval_letters (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true) {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    (cut.normalizedSliceInterval order injective checked within b).letters word.get =
      (RayDiagram.word (cut.normalizedSlice height bound b)).get := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  have read := cut.word_normalizedSlice order injective checked within b
  funext j
  let k := (cut.normalizedSliceInterval order injective checked within b).junction j
  have compare (i : Nat) (position : k.val = i) (letter : short[j.val]? = word[i]?) :
      word.get k = short.get j := by
    change word[k.val] = short[j.val]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem k.isLt, ← List.getElem?_eq_getElem j.isLt, position, letter]
  have letter := congrArg (fun w : List Junction => w[j.val]?) read
  change short[j.val]? = (if b == goingRight word g.val then word.take g.val else word.drop g.val)[j.val]? at letter
  have index : j.val < short.length := j.isLt
  by_cases before : (b == goingRight word g.val) = true
  · have bound : j.val < g.val := by
      rw [show short = word.take g.val by simpa [short, before] using read] at index
      have len : (word.take g.val).length ≤ g.val := by simp
      exact index.trans_le len
    refine compare j.val ?_ (by simpa only [before, ite_true, List.getElem?_take_of_lt bound] using letter)
    simp [k, JunctionInterval.junction, normalizedSliceInterval, before]
  · refine compare (g.val + j.val) ?_ ?_
    · simp [k, JunctionInterval.junction, normalizedSliceInterval, before]
    · simpa only [before, Bool.false_eq_true, ite_false, List.getElem?_drop] using letter

theorem normalizedSliceInterval_retains (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (q : Gap (RayDiagram.word (cut.normalizedSlice height bound b))) :
    let p := (cut.normalizedSliceInterval order injective checked within b).gap q
    p = g ∨ if b then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p) := by
  let interval := cut.normalizedSliceInterval order injective checked within b
  let p := interval.gap q
  have read := cut.word_normalizedSlice order injective checked within b
  have start := cut.word_point_le_iff order p.castSucc
  have finish := cut.word_point_le_iff order p.succ
  change (x p.castSucc ≤ cut.left ↔
    if goingRight word g.val then p.val ≤ g.val else g.val < p.val) at start
  change (x p.succ ≤ cut.left ↔
    if goingRight word g.val then p.val + 1 ≤ g.val else g.val < p.val + 1) at finish
  change p = g ∨ if b then x (gapRight word p) ≤ cut.left else cut.left < x (gapLeft word p)
  by_cases eq : p = g
  · exact Or.inl eq
  · refine Or.inr ?_
    have value : p.val = (if b == goingRight word g.val then 0 else g.val) + q.val := rfl
    have bound := q.isLt
    have gBound : g.val ≤ word.length := Nat.le_of_lt_succ g.isLt
    have ne := Fin.val_injective.ne eq
    cases b <;> cases dir : goingRight word g.val <;> cases travel : goingRight word p.val <;>
      simp [dir, travel, read, List.length_take, List.length_drop, Nat.min_eq_left gBound, gapLeft, gapRight]
        at value bound start finish ⊢ <;> omega

private theorem cast_gapSegment_eq_ofColumn {short : List Junction} {runs : List Run}
    {x : WordPoint short → Nat} {height : RunIndex short → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check runs = true) (drawing : drawWord x height = runs) (q : Gap short) :
    cast (congrArg Segment drawing) (gapSegment order injective q) =
      Segment.ofColumn checked (Fin.cast
        (congrArg (fun w : List Junction => w.length + 1)
          ((word_drawWord_of_order order).symm.trans (congrArg RayDiagram.word drawing))) q) := by
  subst runs
  exact gapSegment_eq_ofColumn order injective checked q

/-- The normalized half reads its original interval, preserving the
component containment relation under the embedding of its gap indices. -/
theorem exists_normalizedSlice_geometry (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) :
    let short := RayDiagram.word (cut.normalizedSlice height bound b)
    let interval := cut.normalizedSliceInterval order injective checked within b
    ∃ (xs : WordPoint short → Nat) (hs : RunIndex short → Nat)
      (ord : WordDrawingOrder xs hs) (inj : Function.Injective hs),
      (∀ {s t}, IsStation short s → xs s = xs t → s = t) ∧
      check (drawWord xs hs) = true ∧
      (∀ p q : Gap short, (gapSegment ord inj p).Within (gapSegment ord inj q) ↔
        (gapSegment order injective (interval.gap p)).Within (gapSegment order injective (interval.gap q))) ∧
      (∀ p q : Gap short, GapOverlap xs p q ↔ GapOverlap x (interval.gap p) (interval.gap q)) ∧
      ∀ p : Gap short, hs (gapRun short p) = height (gapRun word (interval.gap p)) := by
  let normalized := cut.normalizedSlice height bound b
  let short := RayDiagram.word normalized
  let interval := cut.normalizedSliceInterval order injective checked within b
  have valid : check normalized = true := cut.doubled_slice_orientRight_checked order injective checked within b
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨e, levels, overlaps, relates, columns⟩ := cut.doubled_slice_orientRight_equiv order injective checked within b
  let old := fun p => gapSegment order injective (interval.gap p)
  let validOld := RunConditions.of_check (doubled_drawing_checked checked)
  have keeps (p : Gap short) : interval.gap p = g ∨
      if b then x (gapRight word (interval.gap p)) ≤ cut.left else cut.left < x (gapLeft word (interval.gap p)) :=
    cut.normalizedSliceInterval_retains order injective checked within b p
  let piece (p : Gap short) := Segment.clip validOld
    (cut.doubled_retained_gap order injective within b (interval.gap p) (keeps p))
  have atColumn (p : Gap short) :
      cast (congrArg Segment drawing) (gapSegment ord inj p) = e (piece p) := by
    have oldCol := cast_gapSegment_eq_ofColumn ord inj valid drawing p
    obtain ⟨j, value, atJ⟩ := columns (interval.gap p) (keeps p)
    have pv : (interval.gap p).val = (if b == goingRight word g.val then 0 else g.val) + p.val := rfl
    have same : j = p := by
      apply Fin.ext
      rw [value, pv]
      split <;> simp
    subst j
    exact oldCol.trans atJ.symm
  refine ⟨xs, hs, ord, inj, stations, drawing.symm ▸ valid, ?_, ?_, ?_⟩
  · intro p q
    have castWithin {rs ts : List Run} (eq : rs = ts) (s t : Segment rs) :
        (cast (congrArg Segment eq) s).Within (cast (congrArg Segment eq) t) ↔ s.Within t := by
      cases eq
      rfl
    rw [← castWithin drawing, atColumn p, atColumn q]
    refine (relates (piece p) (piece q)).trans ?_
    change (piece p).Within (piece q) ↔ (old p).Within (old q)
    have equivalent := cut.doubled_retained_gap_connectedBelow_iff order injective checked within b
      (old q).height (keeps p) (keeps q)
    unfold Segment.Within piece
    rw [Segment.clip_height]
    simpa only [doubled_retained_gap, Segment.height, gapSegment_height, old] using equivalent

  · intro p q
    have castOverlaps {rs ts : List Run} (eq : rs = ts) (s t : Segment rs) :
        (cast (congrArg Segment eq) s).Overlaps (cast (congrArg Segment eq) t) ↔ s.Overlaps t := by
      cases eq
      rfl
    change (gapSegment ord inj p).Overlaps (gapSegment ord inj q) ↔ _
    rw [← castOverlaps drawing, atColumn p, atColumn q]
    exact (overlaps (piece p) (piece q)).trans (by
      unfold piece
      rw [Segment.overlaps_clip_iff]
      change 2 * x (gapLeft word (interval.gap p)) < 2 * x (gapRight word (interval.gap q)) ∧
        2 * x (gapLeft word (interval.gap q)) < 2 * x (gapRight word (interval.gap p)) ↔
          x (gapLeft word (interval.gap p)) < x (gapRight word (interval.gap q)) ∧
            x (gapLeft word (interval.gap q)) < x (gapRight word (interval.gap p))
      omega)
  · intro p
    have castHeight {rs ts : List Run} (eq : rs = ts) (s : Segment rs) :
        (cast (congrArg Segment eq) s : Segment ts).height = s.height := by
      cases eq
      rfl
    have hp := (castHeight drawing (gapSegment ord inj p)).symm.trans
      ((congrArg Segment.height (atColumn p)).trans (levels (piece p)))
    unfold piece at hp
    rw [Segment.clip_height] at hp
    have values : (gapSegment ord inj p).height = hs (gapRun short p) := gapSegment_height ord inj p
    have original : (cut.doubled_retained_gap order injective within b (interval.gap p) (keeps p)).val.height =
        height (gapRun word (interval.gap p)) := by
      simp only [doubled_retained_gap, Segment.height, gapSegment_height]
    exact values.symm.trans (hp.trans original)

theorem normalizedSliceInterval_mem (order : WordDrawingOrder x height)
    (injective : Function.Injective height) (checked : check (drawWord x height) = true)
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool) (p : Gap word) :
    p ∈ (cut.normalizedSliceInterval order injective checked within b).columns ↔
      if b == goingRight word g.val then p.val ≤ g.val else g.val ≤ p.val := by
  rw [JunctionInterval.mem_columns_iff_bounds]
  have read := cut.word_normalizedSlice order injective checked within b
  have boundG : g.val ≤ word.length := Nat.le_of_lt_succ g.isLt
  by_cases before : (b == goingRight word g.val) = true
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.take g.val by
      simpa only [before, ite_true] using read)
    simp [normalizedSliceInterval, before, length, List.length_take, Nat.min_eq_left boundG]
  · have length := congrArg List.length (show RayDiagram.word (cut.normalizedSlice height bound b) = word.drop g.val by
      simpa only [before, Bool.false_eq_true, ite_false] using read)
    simp [normalizedSliceInterval, before, length, List.length_drop, Nat.add_sub_of_le boundG,
      Nat.le_of_lt_succ p.isLt]

variable {first : Bool} {blocks : Blocks first x} {i : Fin (blocks.boundaries + 1)}

/-- The order of the ceiling's component in a normalized half
transports to the corresponding columns of the original component. -/
theorem exists_half_order_of_shorter_components
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    {bound : Nat} (within : ∀ p, x p ≤ bound) (b : Bool)
    (smaller : CheckedComponentOrders (RayDiagram.word (cut.normalizedSlice height bound b))) :
    ∃ result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)),
      (∀ p ∈ cut.sideColumns blocks i b,
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord g)) ∧
      (∀ {p q}, p ∈ cut.sideColumns blocks i b → q ∈ cut.sideColumns blocks i b → GapOverlap x p q →
        height (gapRun word p) < height (gapRun word q) →
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord q)) ∧
      ∀ (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
        blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, result.Exposed (j.val % 2) (a, p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let initial := tunnelPhase first word.get (interval.gap 0)
  obtain ⟨xs, hs, ord, inj, stations, valid, related, overlaps, levels⟩ :=
    cut.exists_normalizedSlice_geometry order injective checked within b
  let seg := gapSegment order injective
  let subSeg := gapSegment ord inj
  obtain ⟨partition, indexed⟩ := exists_blocks initial ord inj stations valid
  have includes : insert g (cut.sideColumns blocks i b) ⊆ interval.columns := by
    intro p pm
    apply (cut.normalizedSliceInterval_mem order injective checked within b p).mpr
    rcases Finset.mem_insert.mp pm with rfl | lower
    · split <;> exact le_rfl
    · have le := cut.side_columns_before_after order lower
      by_cases before : (b == goingRight word g.val) = true <;>
        simp only [before, ite_true, ite_false, Bool.false_eq_true] at le ⊢ <;> exact le.le
  obtain ⟨root, atRoot⟩ := interval.mem_columns.mp (includes (Finset.mem_insert_self _ _))
  let smallBlock := partition.index root
  have oldRoot := blocks.highest_gap_eq_top_root checked top gm (fun {_} => highest _)
  have topRoot : (seg g).IsTop := by
    change (gapSegment order injective g).IsTop
    rw [oldRoot]
    exact (topComponent checked (seg g)).property
  have rootCoord : seg (interval.gap root) = seg g := congrArg seg atRoot
  have topShort : (subSeg root).IsTop := by
    intro s hs
    obtain ⟨q, rfl⟩ := (gapSegment_bijective ord inj).2 s
    have h : (seg g).Within (seg (interval.gap q)) := by
      rw [← rootCoord]
      exact (related root q).mp hs
    have equal := (gapSegment_bijective order injective).1 (topRoot _ h)
    have same : root = q := interval.gapEmbedding.injective (atRoot.trans equal)
    exact congrArg subSeg same
  have rootTop : topComponent valid (subSeg root) = ⟨subSeg root, topShort⟩ := by
    apply Subtype.ext
    exact (topShort _ (within_topComponent valid _)).symm
  have inOld (p : Gap word) : (seg p).Within (seg g) ↔ p ∈ blocks.columns i := by
    rw [show seg g = (topComponent checked (seg g)).val from oldRoot]
    constructor
    · intro h
      have same := topComponent_eq_of_within checked h
      exact blocks.mem_columns.mpr ((blocks.mem_columns.mp gm).trans ((top p g).mpr same).symm)
    · intro pm
      have same := (top p g).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))
      rw [← same]
      exact within_topComponent checked _
  have identifies (p : Gap short) :
      p ∈ partition.columns smallBlock ↔ interval.gap p ∈ blocks.columns i := by
    have small : p ∈ partition.columns smallBlock ↔ (subSeg p).Within (subSeg root) := by
      constructor
      · intro pm
        have same := (indexed p root).mp ((partition.mem_columns.mp pm).symm)
        have h := within_topComponent valid (subSeg p)
        change (subSeg p).Within (topComponent valid (subSeg p)).val at h
        rw [same, rootTop] at h
        exact h
      · intro hp
        have eq := topComponent_eq_of_within valid
          (show (subSeg p).Within (⟨subSeg root, topShort⟩ : TopComponent _) from hp)
        rw [← rootTop] at eq
        exact partition.mem_columns.mpr ((indexed p root).mpr eq).symm
    refine small.trans ((related p root).trans ?_)
    change (seg (interval.gap p)).Within (seg (interval.gap root)) ↔ _
    rw [rootCoord]
    exact inOld _
  have image : (partition.columns smallBlock).map interval.gapEmbedding = insert g (cut.sideColumns blocks i b) := by
    ext p
    constructor
    · intro pm
      obtain ⟨q, qm, rfl⟩ := Finset.mem_map.mp pm
      rcases cut.normalizedSliceInterval_retains order injective checked within b q with eq | side
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · by_cases eq : interval.gap q = g
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (cut.mem_sideColumns.mpr ⟨(identifies q).mp qm, eq, side⟩)
    · intro pm
      obtain ⟨q, rfl⟩ := interval.mem_columns.mp (includes pm)
      refine Finset.mem_map.mpr ⟨q, (identifies q).mpr ?_, rfl⟩
      rcases Finset.mem_insert.mp pm with eq | side
      · exact eq.symm ▸ gm
      · exact (cut.mem_sideColumns.mp side).1
  obtain ⟨subOrder, subContains, _⟩ := smaller initial xs hs ord inj stations valid partition indexed smallBlock
  have sameLetters : interval.letters word.get = short.get := cut.normalizedSliceInterval_letters order injective checked within b
  let adjusted : PartialWallOrder initial (interval.letters word.get) (partition.columns smallBlock) :=
    sameLetters.symm ▸ subOrder.order
  obtain ⟨transferred, rank, exposure⟩ := interval.exists_transferred_partial_wall_order adjusted
  let result : PartialWallOrder first word.get (insert g (cut.sideColumns blocks i b)) := image ▸ transferred
  have coords : result.coord = transferred.coord := by
    dsimp only [result]
    generalize insert g (cut.sideColumns blocks i b) = targets at image
    subst targets
    rfl
  have adjustedCoords : adjusted.coord = subOrder.order.coord := by
    dsimp only [adjusted]
    generalize interval.letters word.get = letters at sameLetters
    subst letters
    rfl
  have tunnel (p : Gap short) (pm : p ∈ partition.columns smallBlock) :
      coordinateInterval result.coord (interval.gap p) = coordinateInterval subOrder.order.coord p := by
    rw [coords]
    exact Prod.ext ((rank (false, p) pm).trans (congrFun adjustedCoords _))
      ((rank (true, p) pm).trans (congrFun adjustedCoords _))
  refine ⟨result, ?_, ?_, ?_⟩
  · intro p pm
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    have ne := (cut.mem_sideColumns.mp pm).2.1
    have inside := subContains um (partition.mem_columns.mpr rfl) (fun same => ne ((congrArg interval.gap same).trans atRoot))
      topShort
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord g)
    have atCeiling := congrArg (coordinateInterval result.coord) atRoot
    rw [← atCeiling, tunnel u um, tunnel root (partition.mem_columns.mpr rfl)]
    exact inside
  · intro p q pm qm overlap low
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem qm)
    have lower : hs (gapRun short u) < hs (gapRun short v) := by
      have lu : hs (gapRun short u) = height (gapRun word (interval.gap u)) := levels u
      have lv : hs (gapRun short v) = height (gapRun word (interval.gap v)) := levels v
      rw [lu, lv]
      exact low
    change InsideTunnel (coordinateInterval result.coord (interval.gap u)) (coordinateInterval result.coord (interval.gap v))
    rw [tunnel u um, tunnel v vm]
    exact subOrder.contains um vm ((overlaps u v).mpr overlap) lower
  · intro j p pm port cross a
    have includesJ : RetainedCut interval.columns j := by
      have side := cut.side_columns_before_after order pm
      have atPort : p.val = j.val ∨ p.val = j.val + 1 := port.imp (congrArg Fin.val) (congrArg Fin.val)
      have left := cut.normalizedSliceInterval_mem order injective checked within b j.castSucc
      have right := cut.normalizedSliceInterval_mem order injective checked within b j.succ
      change j.castSucc ∈ interval.columns ↔ _ at left
      change j.succ ∈ interval.columns ↔ _ at right
      refine ⟨left.mpr ?_, right.mpr ?_⟩
      all_goals
        by_cases before : (b == goingRight word g.val) = true <;>
          simp only [before, ite_true, ite_false, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ] at side ⊢ <;> omega
    obtain ⟨k, rfl⟩ := interval.junction_of_retained includesJ
    obtain ⟨q, qm, eq⟩ := Finset.mem_map.mp (image.symm ▸ Finset.mem_insert_of_mem pm)
    change interval.gap q = p at eq
    have shortPort : GapIncident q k := by
      rcases port with left | right
      · exact Or.inl (interval.gapEmbedding.injective (eq.trans (left.trans (interval.gap_castSucc k).symm)))
      · exact Or.inr (interval.gapEmbedding.injective (eq.trans (right.trans (interval.gap_succ k).symm)))
    have shortCross : partition.index k.castSucc ≠ partition.index k.succ := by
      intro same
      have both : k.castSucc ∈ partition.columns smallBlock ∧ k.succ ∈ partition.columns smallBlock := by
        rcases shortPort with rfl | rfl
        · exact ⟨qm, partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same)⟩
        · exact ⟨partition.mem_columns.mpr ((partition.mem_columns.mp qm).trans same.symm), qm⟩
      have l := (identifies k.castSucc).mp both.1
      have r := (identifies k.succ).mp both.2
      rw [interval.gap_castSucc] at l
      rw [interval.gap_succ] at r
      exact cross ((blocks.mem_columns.mp l).symm.trans (blocks.mem_columns.mp r))
    have free := subOrder.exposed shortCross shortPort qm a
    have castWord {w v : Fin short.length → Junction} (eq : w = v)
        (o : PartialWallOrder initial w (partition.columns smallBlock)) (side : Nat) (p : Wall short.length) :
        (eq ▸ o : PartialWallOrder initial v (partition.columns smallBlock)).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have source : adjusted.Exposed (k.val % 2) (a, q) := (castWord sameLetters.symm subOrder.order _ _).mpr free
    have transferredFree := exposure k (a, q) qm source
    have castCols {us vs : Finset (Gap word)} (eq : us = vs)
        (o : PartialWallOrder first word.get us) (side : Nat) (p : Wall word.length) :
        (eq ▸ o : PartialWallOrder first word.get vs).Exposed side p ↔ o.Exposed side p := by
      cases eq
      rfl
    have lifted := (castCols image transferred _ _).mpr transferredFree
    have wallEq : interval.wall (a, q) = (a, p) := Prod.ext rfl eq
    exact wallEq ▸ lifted

/-- An empty cut at a nonterminal ceiling reduces its component to
the component-order property on strictly shorter checked words. -/
theorem assemble_of_shorter_component_orders_with_ordered_ports (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ g ∧ leftTunnelColumn word k ≠ g)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  let bound := Finset.univ.sup x
  have within (p : WordPoint word) : x p ≤ bound := Finset.le_sup (Finset.mem_univ p)
  have shorter (b : Bool) : (RayDiagram.word (cut.normalizedSlice height bound b)).length < word.length := by
    rw [cut.word_normalizedSlice order injective checked within b]
    split
    · exact (show (word.take g.val).length ≤ g.val by simp).trans_lt nonterminal.2
    · simp only [List.length_drop]
      omega
  have halves (b : Bool) :=
    cut.exists_half_order_of_shorter_components order injective checked top gm highest within b
      (smaller _ (shorter b))
  choose orderHalf specifications using halves
  obtain ⟨leftFirst, direction⟩ := exists_exit_direction blocks i
  obtain ⟨result, _, enclosed, across⟩ := cut.assemble_halves_in_direction order leftFirst gm highest
    orderHalf (fun b => (specifications b).1) (fun b => (specifications b).2.1)
    (fun b => (specifications b).2.2) shareSide
  apply blocks.hasCheckedComponentOrder_of_outermost_and_ports top gm (fun {_} => highest _) result enclosed
  intro j k same jCross kCross enters exits
  obtain ⟨leftNe, rightNe⟩ := lowerPorts jCross kCross enters exits same
  have left := cut.entering_port_mem_left gm jCross enters leftNe
  have right := cut.exiting_port_mem_right gm kCross exits rightNe
  rw [direction kCross exits]
  cases leftFirst
  · exact across (p := (false, rightTunnelColumn word j)) (q := (true, leftTunnelColumn word k)) left right
  · exact across (p := (true, rightTunnelColumn word j)) (q := (false, leftTunnelColumn word k)) left right

/-- With opposite exterior sides the additional port comparison is
vacuous. -/
theorem assemble_of_shorter_component_orders_of_port_separation (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (shareSide : cut.SameSideExteriorTurns blocks i)
    (opposite : ∀ {j k : Fin word.length},
      blocks.index j.castSucc ≠ blocks.index j.succ → blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 ≠ k.val % 2)
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  refine cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
    gm highest nonterminal shareSide ?_ smaller
  intro j k jCross kCross enters exits same
  exact (opposite jCross kCross enters exits same).elim

/-- Reassemble the aligned nonterminal case by shorter-word induction. -/
theorem assemble_of_shorter_component_orders (cut : CeilingCut x g)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (gm : g ∈ blocks.columns i)
    (highest : ∀ p ∈ blocks.columns i, p ≠ g → height (gapRun word p) < height (gapRun word g))
    (nonterminal : 0 < g.val ∧ g.val < word.length)
    (leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (rightTunnelColumn word j) = i → x (gapLeft word g) = x (markerPoint j))
    (rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index (leftTunnelColumn word j) = i → x (gapRight word g) = x (markerPoint j))
    (smaller : ∀ short : List Junction, short.length < word.length → CheckedComponentOrders short) :
    blocks.HasCheckedComponentOrder order injective i := by
  exact cut.assemble_of_shorter_component_orders_of_port_separation order injective stations checked top
    gm highest nonterminal
    (cut.sameSideExteriorTurns_of_aligned_interfaces order injective stations checked
      highest leftInterface rightInterface)
    (fun {_ _} jCross kCross enters exits =>
      Blocks.opposite_sides_of_spanning_gap order injective stations checked
        (leftInterface jCross enters) (rightInterface kCross exits)) smaller

end CeilingCut
/-- The geometric hypotheses for the shorter-word induction at an
uncovered ceiling. -/
structure Blocks.AlignedNonterminalCeiling {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  leftInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (rightTunnelColumn word j) = i → x (gapLeft word ceiling) = x (markerPoint j)
  rightInterface : ∀ {j : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
    blocks.index (leftTunnelColumn word j) = i → x (gapRight word ceiling) = x (markerPoint j)

/-- A nonterminal uncovered ceiling with compatible half ports. -/
structure Blocks.NonterminalCeilingWithSeparatedPorts {word : List Junction} {x : WordPoint word → Nat}
    {first : Bool} (blocks : Blocks first x) (height : RunIndex word → Nat)
    (i : Fin (blocks.boundaries + 1)) where
  ceiling : Gap word
  cut : CeilingCut x ceiling
  member : ceiling ∈ blocks.columns i
  highest : ∀ p ∈ blocks.columns i, p ≠ ceiling → height (gapRun word p) < height (gapRun word ceiling)
  nonterminal : 0 < ceiling.val ∧ ceiling.val < word.length
  shareSide : cut.SameSideExteriorTurns blocks i
  lowerPorts : ∀ {j k : Fin word.length}, blocks.index j.castSucc ≠ blocks.index j.succ →
      blocks.index k.castSucc ≠ blocks.index k.succ →
      blocks.index (rightTunnelColumn word j) = i → blocks.index (leftTunnelColumn word k) = i →
      j.val % 2 = k.val % 2 → rightTunnelColumn word j ≠ ceiling ∧ leftTunnelColumn word k ≠ ceiling

/-- A set with no retained cuts admits a wall order realizing strict
containment in the drawing. -/
theorem exists_wall_order_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (first : Bool) (columns : Finset (Gap word))
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : check (drawWord x height) = true)
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut columns j) :
    ∃ walls : PartialWallOrder first word.get columns,
      ∀ {p q}, p ≠ q → (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval walls.coord p) (coordinateInterval walls.coord q) := by
  obtain ⟨wall, distinct, ordered, nesting, separated, _⟩ :=
    Segment.exists_ordered_component_walls checked (RayStationStack.rayDirection first x)
  let seg := gapSegment order injective
  let coord (p : Wall word.length) := wall (p.1, seg p.2)
  have nested {p q : Gap word} (ne : p ≠ q) (inside : (seg p).Within (seg q)) :
      InsideTunnel (coordinateInterval coord p) (coordinateInterval coord q) :=
    nesting inside (fun eq => ne ((gapSegment_injective order injective) eq))
  let walls : PartialWallOrder first word.get columns := ⟨coord, by
    rintro ⟨a, p⟩ _ ⟨b, q⟩ _ equal
    obtain ⟨side, columns⟩ := Prod.mk.inj (distinct equal)
    exact Prod.ext side (gapSegment_injective order injective columns), fun p _ => ordered (seg p), by
    intro p q _ _ ne
    by_cases forward : (seg p).Within (seg q)
    · exact Or.inr (Or.inr (Or.inl (nested ne forward)))
    · by_cases backward : (seg q).Within (seg p)
      · exact Or.inr (Or.inr (Or.inr (nested ne.symm backward)))
      · exact (separated forward backward).imp id (fun h => Or.inl h),
    fun j kept => (cutFree j kept).elim, fun j _ kept => (cutFree j kept).elim⟩
  exact ⟨walls, nested⟩

/-- If a component retains no junctions, the geometric containment
forest already supplies all required comparisons and exposed walls. -/
theorem Blocks.hasCheckedComponentOrder_of_no_retained_cuts
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (cutFree : ∀ j : Fin word.length, ¬ RetainedCut (blocks.columns i) j) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨walls, nested⟩ := exists_wall_order_of_no_retained_cuts first (blocks.columns i)
    order injective checked cutFree
  let seg := gapSegment order injective
  let result : blocks.LocalWallOrder height i := ⟨walls, by
    intro p q _ _ overlap low
    have ne : p ≠ q := fun eq => low.ne (congrArg (height ∘ gapRun word) eq)
    have levels : (seg p).height ≤ (seg q).height := by
      simpa only [seg, Segment.height, gapSegment_height] using low.le
    exact nested ne (Within.of_overlap levels overlap), by
    intro _ _ _ _ _ _ j kept
    exact (cutFree j kept).elim⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have same := (top p q).mp ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp qm))
    have root := maximal _ (within_topComponent checked (seg q))
    have inside := within_topComponent checked (seg p)
    change (seg p).Within (topComponent checked (seg p)).val at inside
    rw [same, ← root] at inside
    exact nested ne inside
  intro j k same jCross kCross enters exits
  obtain ⟨t, _, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side order injective
    stations checked jCross kCross (enters.trans exits.symm) same
  exact (cutFree t
    ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
      blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩).elim

/-- In a turn-only component the sweep can put the geometric
maximum outside all other tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_internal_turns
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (onlyTurns : blocks.InternalTurns i) :
    blocks.HasCheckedComponentOrder order injective i := by
  by_cases nonempty : (blocks.columns i).Nonempty
  swap
  · exact blocks.hasCheckedComponentOrder_of_no_retained_cuts order injective stations checked top
      (fun j kept => nonempty ⟨j.castSucc, kept.1⟩)
  obtain ⟨start, startMem⟩ := nonempty
  let seg := gapSegment order injective
  let root := topComponent checked (seg start)
  obtain ⟨g, atRoot⟩ := (gapSegment_bijective order injective).2 root.val
  have sameRoot : topComponent checked (seg g) = root :=
    topComponent_eq_of_within checked (atRoot.symm ▸ Within.refl root.val)
  have gm : g ∈ blocks.columns i :=
    blocks.mem_columns.mpr ((blocks.mem_columns.mp startMem).trans ((top g start).mpr sameRoot).symm)
  have inside {p} (pm : p ∈ blocks.columns i) : (seg p).Within (seg g) := by
    rw [show seg g = root.val from atRoot, ← sameRoot, ← (top p g).mp
      ((blocks.mem_columns.mp pm).symm.trans (blocks.mem_columns.mp gm))]
    exact within_topComponent checked (seg p)
  have highest (p) (pm : p ∈ blocks.columns i) (ne : p ≠ g) :
      height (gapRun word p) < height (gapRun word g) := by
    have own := inside pm
    have lt := lt_of_le_of_ne own.height_le
      (fun eq => ne (gapSegment_injective order injective (own.eq_of_height_eq checked eq)))
    simpa only [seg, Segment.height, gapSegment_height] using lt
  obtain ⟨forest, contains, outer⟩ := blocks.exists_turn_forest_of_internal_turns_with_maximum
    order injective stations checked onlyTurns (some g)
    (fun selected p pm ne => by cases Option.some.inj selected; exact highest p pm ne)
  have notRetained (j : Fin word.length) (crosses : blocks.index j.castSucc ≠ blocks.index j.succ)
      (kept : RetainedCut (blocks.columns i) j) : False :=
    crosses ((blocks.mem_columns.mp kept.1).symm.trans (blocks.mem_columns.mp kept.2))
  obtain ⟨walls, overlap, exposed, nested⟩ :=
    ComponentAssembly.TurnContainments.exists_wall_order_preserving_forest
      (first := first) contains onlyTurns notRetained
  let result : blocks.LocalWallOrder height i := ⟨walls, overlap,
    fun {j} crosses {p} port mem => exposed j crosses (p := p) port mem⟩
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne maximal
    have eq := gapSegment_injective order injective (maximal _ (inside qm))
    subst q
    exact nested (outer rfl gm pm ne)
  · intro j k side jCross kCross enters exits
    obtain ⟨c, ray, left, right, _, _⟩ := blocks.nonterminal_ray_of_adjacent_interfaces_same_side
      order injective stations checked jCross kCross (enters.trans exits.symm) side
    have kept : RetainedCut (blocks.columns i) c :=
      ⟨blocks.mem_columns.mpr (enters.symm.trans left.symm),
        blocks.mem_columns.mpr (enters.symm.trans right.symm)⟩
    exact Bool.noConfusion ((onlyTurns c kept).symm.trans ray)

/-- A spanning covered-ceiling certificate supplies the local
order and puts the highest gap outside all its lower tunnels. -/
theorem Blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.SpanningCoveredCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, ceiling⟩ := blocks.exists_local_order_with_covered_ceiling_outermost shape.chain
    stations checked shape.covered shape.columns shape.opposite shape.children shape.turns shape.exterior_spans_of_incident
  have gm : shape.ceiling ∈ blocks.columns i := shape.columns.symm ▸ Finset.mem_insert_self _ _
  have highest {p} (pm : p ∈ blocks.columns i) (ne : p ≠ shape.ceiling) :
      height (gapRun word p) < height (gapRun word shape.ceiling) := by
    have lower := (Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne
    have h := ((shape.chain.mem_lowerColumns_iff_within checked).mp lower).1
    simpa only [Segment.height, gapSegment_height] using h
  exact blocks.hasCheckedComponentOrder_of_outermost top gm highest result
    (fun p pm ne => ceiling p ((Finset.mem_insert.mp (shape.columns ▸ pm)).resolve_left ne))
    (blocks.opposite_interfaces_of_covered_ceiling_chain shape.chain stations checked shape.covered
      shape.columns shape.opposite shape.exterior)

/-- An uncovered ceiling can enclose its component when both open
chains supply orders for their children and exposed end ports. -/
theorem Blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    {stations : ∀ {s t}, IsStation word s → x s = x t → s = t}
    {checked : check (drawWord x height) = true}
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.UncoveredChainCeiling i order injective stations checked) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.cut.exists_local_wall_order_with_outermost_ceiling_of_chains
    checked stations top shape.ceilingMem shape.highest shape.contacts shape.phase shape.chain shape.alternates
    shape.children shape.ends (shape.cut.portsCompatible_of_aligned_interfaces order injective stations checked
      shape.highest shape.leftInterface shape.rightInterface)
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

/-- The cut-free construction also covers a terminal maximum and
permits one of the two sides to be empty. -/
theorem Blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling
    {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    {first : Bool} (blocks : Blocks first x) {i : Fin (blocks.boundaries + 1)}
    {order : WordDrawingOrder x height} {injective : Function.Injective height}
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : check (drawWord x height) = true)
    (top : ∀ a b : Gap word, blocks.index a = blocks.index b ↔
      topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b))
    (shape : blocks.CutFreeUncoveredCeiling i order injective) :
    blocks.HasCheckedComponentOrder order injective i := by
  obtain ⟨result, enclosed⟩ := shape.exists_local_order_with_outermost_ceiling stations checked top
  apply blocks.hasCheckedComponentOrder_of_outermost top shape.ceilingMem (fun {_} => shape.highest _) result enclosed
  intro j k jCross kCross enters exits
  exact Blocks.opposite_sides_of_spanning_gap order injective stations checked
    (shape.leftInterface jCross enters) (shape.rightInterface kCross exits)

/-- The induction needs only components with retained rays that
have neither a covered or uncovered chain certificate nor an
empty cut at a nonterminal maximum with compatible ports. -/
theorem checkedComponentOrders_of_remaining
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ blocks.InternalTurns i →
        ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) →
        ¬ Nonempty (blocks.UncoveredChainCeiling i order injective _stations checked) →
        ¬ Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  intro word
  induction word using (measure (fun word : List Junction => word.length)).wf.induction with
  | h word ih =>
    intro first x height order injective stations checked blocks top i
    by_cases turns : blocks.InternalTurns i
    · exact blocks.hasCheckedComponentOrder_of_internal_turns order injective stations checked top turns
    by_cases covered : Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)
    · obtain ⟨shape⟩ := covered
      exact blocks.hasCheckedComponentOrder_of_spanning_covered_ceiling top shape
    by_cases cutFree : Nonempty (blocks.CutFreeUncoveredCeiling i order injective)
    · obtain ⟨shape⟩ := cutFree
      exact blocks.hasCheckedComponentOrder_of_cut_free_uncovered_ceiling stations checked top shape
    by_cases chain : Nonempty (blocks.UncoveredChainCeiling i order injective stations checked)
    · obtain ⟨shape⟩ := chain
      exact blocks.hasCheckedComponentOrder_of_uncovered_chain_ceiling top shape
    by_cases ceiling : Nonempty (blocks.NonterminalCeilingWithSeparatedPorts height i)
    · obtain ⟨c⟩ := ceiling
      exact c.cut.assemble_of_shorter_component_orders_with_ordered_ports order injective stations checked top
        c.member c.highest c.nonterminal c.shareSide c.lowerPorts ih
    · exact remaining word first x height order injective stations checked blocks top i
        turns covered cutFree chain ceiling

/-- The component-order property on a word suffices for soundness of
the cached gluing search on that word. -/
theorem solveWordCached_sound_of_checkedComponentOrders {word : List Junction}
    (orders : CheckedComponentOrders word) (accepted : solveWordCached word = true) :
    FlatFoldable (Assignment.fromJunctions false word.get) := by
  obtain ⟨x, height, order, injective, stations, checked⟩ :=
    (AcceptedGap.solveWordCached_iff_indexed_diagram word).mp accepted
  obtain ⟨blocks, top⟩ := exists_blocks false order injective stations checked
  have components := orders false x height order injective stations checked blocks top
  choose result properties using components
  obtain ⟨layout, _⟩ := blocks.exists_layout_of_local_wall_orders injective result (by
    intro j k parity jCross kCross face
    exact (properties (blocks.index (rightTunnelColumn word j))).2 parity jCross kCross rfl face.symm)
  exact (flatFoldable_iff_tunnelWallOrder false word.get).mpr ⟨layout⟩

/-- Component orders certify the public decision procedure for
mountain–valley-labeled two-row maps. -/
theorem solveAssignment_sound_of_checkedComponentOrders
    (orders : ∀ word, CheckedComponentOrders word) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv :=
  solveAssignment_sound_iff_word.mpr (fun w => solveWordCached_sound_of_checkedComponentOrders (orders w))

end MapFolding.ComponentAssembly
