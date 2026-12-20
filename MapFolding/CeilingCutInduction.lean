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

/-- A component order realizes strict geometric containment and its
exterior interfaces, as well as ordinary overlap nesting. -/
def Blocks.HasCheckedComponentOrder {word : List Junction} {x : WordPoint word → Nat}
    {height : RunIndex word → Nat} {first : Bool} (blocks : Blocks first x)
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (i : Fin (blocks.boundaries + 1)) : Prop :=
  ∃ result : blocks.LocalWallOrder height i,
    (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
      (gapSegment order injective p).Within (gapSegment order injective q) →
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
      ∀ p q : Gap short, (gapSegment ord inj p).Within (gapSegment ord inj q) ↔
        (gapSegment order injective (interval.gap p)).Within (gapSegment order injective (interval.gap q)) := by
  let normalized := cut.normalizedSlice height bound b
  let short := RayDiagram.word normalized
  let interval := cut.normalizedSliceInterval order injective checked within b
  have valid : check normalized = true := cut.doubled_slice_orientRight_checked order injective checked within b
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨e, relates, columns⟩ := cut.doubled_slice_orientRight_equiv order injective checked within b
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
  refine ⟨xs, hs, ord, inj, stations, drawing.symm ▸ valid, ?_⟩
  intro p q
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
      (∀ {p q}, p ∈ insert g (cut.sideColumns blocks i b) → q ∈ insert g (cut.sideColumns blocks i b) →
        p ≠ q → (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval result.coord p) (coordinateInterval result.coord q)) ∧
      ∀ (j : Fin word.length) {p : Gap word}, p ∈ cut.sideColumns blocks i b → GapIncident p j →
        blocks.index j.castSucc ≠ blocks.index j.succ → ∀ a, result.Exposed (j.val % 2) (a, p) := by
  let short := RayDiagram.word (cut.normalizedSlice height bound b)
  let interval := cut.normalizedSliceInterval order injective checked within b
  let initial := tunnelPhase first word.get (interval.gap 0)
  obtain ⟨xs, hs, ord, inj, stations, valid, related⟩ :=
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
  refine ⟨result, ?_, ?_⟩
  · intro p q pm qm ne contains
    obtain ⟨u, um, rfl⟩ := Finset.mem_map.mp (image.symm ▸ pm)
    obtain ⟨v, vm, rfl⟩ := Finset.mem_map.mp (image.symm ▸ qm)
    have nested := subContains um vm (fun eq => ne (congrArg interval.gap eq)) ((related u v).mpr contains)
    have transfer (p : Gap short) (pm : p ∈ partition.columns smallBlock) :
        coordinateInterval result.coord (interval.gap p) = coordinateInterval subOrder.order.coord p := by
      rw [coords]
      exact Prod.ext ((rank (false, p) pm).trans (congrFun adjustedCoords _))
        ((rank (true, p) pm).trans (congrFun adjustedCoords _))
    rw [show interval.gapEmbedding u = interval.gap u from rfl, show interval.gapEmbedding v = interval.gap v from rfl,
      transfer u um, transfer v vm]
    exact nested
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
    ∃ result : blocks.LocalWallOrder height i,
      (∀ {p q}, p ∈ blocks.columns i → q ∈ blocks.columns i → p ≠ q →
        (gapSegment order injective p).Within (gapSegment order injective q) →
        InsideTunnel (coordinateInterval result.order.coord p) (coordinateInterval result.order.coord q)) ∧
      blocks.HasLocalOrderWithOppositeInterfaces height i := by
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
  refine cut.assemble_halves_preserving_slice_containment order injective stations checked top gm highest within
    orderHalf ?_ (fun b => (specifications b).2) leftInterface rightInterface
  intro b p q pm qm ne connected
  exact (specifications b).1 pm qm ne ((cut.halfSegment_within_iff order injective checked within b pm qm).mp connected)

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

/-- The component-order induction only needs cases without an aligned
empty cut through a nonterminal maximal gap. -/
theorem checkedComponentOrders_of_remaining
    (remaining : ∀ (word : List Junction) first (x : WordPoint word → Nat) (height : RunIndex word → Nat)
      (order : WordDrawingOrder x height) (injective : Function.Injective height)
      (_stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
      (checked : check (drawWord x height) = true) (blocks : Blocks first x),
      (∀ a b : Gap word, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) = topComponent checked (gapSegment order injective b)) →
      ∀ i, ¬ Nonempty (blocks.AlignedNonterminalCeiling height i) →
        blocks.HasCheckedComponentOrder order injective i) :
    ∀ word, CheckedComponentOrders word := by
  intro word
  induction word using (measure (fun word : List Junction => word.length)).wf.induction with
  | h word ih =>
    intro first x height order injective stations checked blocks top i
    by_cases ceiling : Nonempty (blocks.AlignedNonterminalCeiling height i)
    · obtain ⟨c⟩ := ceiling
      obtain ⟨result, contains, opposite⟩ := c.cut.assemble_of_shorter_component_orders order injective stations
        checked top c.member c.highest c.nonterminal c.leftInterface c.rightInterface ih
      refine ⟨result, contains, ?_⟩
      intro j k same jCross kCross enter exit
      exact (opposite.2 jCross kCross enter exit same).elim
    · exact remaining word first x height order injective stations checked blocks top i ceiling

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
