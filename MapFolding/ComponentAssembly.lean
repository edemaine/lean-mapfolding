import MapFolding.TopComponents
import MapFolding.RayStationStack
import MapFolding.StripStack
import MapFolding.HeightCut
import MapFolding.TunnelInsertion

/-! Maximal overlap components give a path of geometric blocks. The
components can be put in layer order as blocks before choosing the
orders of the walls inside them. -/

namespace MapFolding.ComponentAssembly

open GluingCandidate StackAssembly

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

abbrev Gap (word : List Junction) := Fin (word.length + 1)

/-- Components are indexed in geometric order. The chain of their
interfaces prescribes which of each successive pair lies lower. -/
structure Blocks (first : Bool) (x : WordPoint word → Nat) where
  boundaries : Nat
  index : Gap word → Fin (boundaries + 1)
  direction : Fin boundaries → Bool
  overlaps : ∀ {g k}, GapOverlap x g k → index g = index k
  geometricOrder : ∀ {g k}, index g < index k → x (gapRight word g) ≤ x (gapLeft word k)
  atBoundary : ∀ j, index j.castSucc ≠ index j.succ →
    (word.get j).switchWalls = true ∧ DiagramSeparator x (x (markerPoint j)) ∧
    ∃ i : Fin boundaries,
      index (leftTunnelColumn word j) = i.castSucc ∧
      index (rightTunnelColumn word j) = i.succ ∧
      direction i = RayStationStack.leftBelow first word j

/-- Every checked diagram has maximal geometric blocks with successive
indices at each ray joining different blocks. -/
theorem exists_blocks (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∃ blocks : Blocks first x, ∀ g k,
      blocks.index g = blocks.index k ↔
        RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective g) =
          RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective k) := by
  open RayDiagram.Segment in
  let seg := RayFaceAccounting.gapSegment order injective
  let top (g : Gap word) := topComponent checked (seg g)
  obtain ⟨m, index, compare, adjacent⟩ := exists_indexed_topComponents checked
  let block (g : Gap word) := index (top g)
  have common {g k : Gap word} (overlap : GapOverlap x g k) : block g = block k := by
    apply congrArg index
    change topComponent checked (seg g) = topComponent checked (seg k)
    rw [topComponent_eq_iff_common_container]
    rcases le_total (seg g).height (seg k).height with low | high
    · exact ⟨seg k, Within.of_overlap low overlap, Within.refl _⟩
    · exact ⟨seg g, Within.refl _, Within.of_overlap high overlap.symm⟩
  let sign (i : Fin m) := RayStationStack.rayDirection first x (index.symm i.castSucc).val.spanRight
  have geometric {g k : Gap word} (lt : block g < block k) : x (gapRight word g) ≤ x (gapLeft word k) := by
    have starts := (compare (top g) (top k)).mp lt
    have ne : top g ≠ top k := fun eq => lt.ne (congrArg index eq)
    have gk : ¬ (top g).val.Within (top k).val := fun h => ne (Subtype.ext ((top g).property _ h))
    have kg : ¬ (top k).val.Within (top g).val := fun h => ne (Subtype.ext ((top k).property _ h).symm)
    obtain before | after := spans_separated checked gk kg
    · exact (span_bounds (within_topComponent checked (seg g))).2.trans
        (before.trans (span_bounds (within_topComponent checked (seg k))).1)
    · exact ((starts.trans ((top k).val.span_nonempty checked)).not_ge after).elim
  refine ⟨⟨m, block, sign, common, geometric, ?_⟩, fun _ _ => index.injective.eq_iff⟩
  intro j different
  have ray : (word.get j).switchWalls = true := by
    by_contra noRay
    exact different (common (RayStationStack.incident_gaps_overlap_of_turn order (Bool.eq_false_iff.mpr noRay)))
  let a := leftTunnelColumn word j
  let b := rightTunnelColumn word j
  have orderOfGaps :
      (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc) := by
    cases dir : goingRight word j.val <;> simp [a, b, leftTunnelColumn, rightTunnelColumn, dir]
  have separate : top a ≠ top b := by
    intro same
    have eq : block a = block b := congrArg index same
    rcases orderOfGaps with ⟨left, right⟩ | ⟨left, right⟩ <;> rw [left, right] at eq
    · exact different eq
    · exact different eq.symm
  obtain ⟨leftEnd, rightEnd⟩ := adjacent_ray_gaps j ray
  have ax : (seg a).right = x (markerPoint j) := congrArg x leftEnd
  have bx : (seg b).left = x (markerPoint j) := congrArg x rightEnd
  have successor : (block b).val = (block a).val + 1 := adjacent ax bx separate
  let i : Fin m := ⟨(block a).val, by have := (block b).isLt; omega⟩
  have low : block a = i.castSucc := rfl
  have high : block b = i.succ := Fin.ext successor
  have separator : DiagramSeparator x (x (markerPoint j)) :=
    ⟨order.gaps, fun g => separates_of_topComponent_touch checked ax bx separate (seg g)⟩
  refine ⟨ray, separator, i, low, high, ?_⟩
  have AB : ¬ (top a).val.Within (top b).val := fun p =>
    separate (Subtype.ext ((top a).property _ p))
  have BA : ¬ (top b).val.Within (top a).val := fun p =>
    separate (Subtype.ext ((top b).property _ p).symm)
  have atX := (spans_touch checked (within_topComponent checked (seg a))
    (within_topComponent checked (seg b)) _ ax bx AB BA).1
  have root : index.symm i.castSucc = top a :=
    index.symm_apply_eq.mpr low.symm
  exact (congrArg (RayStationStack.rayDirection first x) (by
    rw [root]
    exact atX)).trans (RayStationStack.rayDirection_eq first order injective stations checked ray)

namespace Blocks

variable {first : Bool} (blocks : Blocks first x)

/-- If two gaps are in different components, the traversal contains
a ray that separates the diagram into two nonempty sides. -/
theorem exists_separator_of_distinct (g k : Gap word) (different : blocks.index g ≠ blocks.index k) :
    ∃ j : Fin word.length,
      blocks.index j.castSucc ≠ blocks.index j.succ ∧
        (word.get j).switchWalls = true ∧ DiagramSeparator x (x (markerPoint j)) := by
  by_contra none
  have edge (j : Fin word.length) : blocks.index j.castSucc = blocks.index j.succ := by
    by_contra ne
    obtain ⟨ray, separator, _⟩ := blocks.atBoundary j ne
    exact none ⟨j, ne, ray, separator⟩
  have fromZero (i : Gap word) : blocks.index 0 = blocks.index i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (edge j)
  exact different ((fromZero g).symm.trans (fromZero k))

/-- Give each component a disjoint layer range in the prescribed
strip order. The ranks within each component stay in their input order. -/
def coordinate (rank : WallRanks word.length) (p : Wall word.length) : Nat :=
  (stripRank blocks.direction (blocks.index p.2)).val * (2 * (word.length + 1)) + (rank p).val

theorem coordinate_lt_within (rank : WallRanks word.length) {p q : Wall word.length}
    (same : blocks.index p.2 = blocks.index q.2) :
    blocks.coordinate rank p < blocks.coordinate rank q ↔ rank p < rank q := by
  simp only [coordinate, same, Nat.add_lt_add_iff_left, Fin.lt_def]

private theorem coordinate_lt_of_layer (rank : WallRanks word.length) {p q : Wall word.length}
    (before : stripRank blocks.direction (blocks.index p.2) < stripRank blocks.direction (blocks.index q.2)) :
    blocks.coordinate rank p < blocks.coordinate rank q := by
  let size := 2 * (word.length + 1)
  have next : blocks.coordinate rank p < ((stripRank blocks.direction (blocks.index p.2)).val + 1) * size := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (rank p).isLt _
  exact next.trans_le ((Nat.mul_le_mul_right size before).trans (Nat.le_add_right _ _))

theorem coordinate_lt_across (rank : WallRanks word.length) {p q : Wall word.length}
    (different : blocks.index p.2 ≠ blocks.index q.2) :
    blocks.coordinate rank p < blocks.coordinate rank q ↔
      stripRank blocks.direction (blocks.index p.2) < stripRank blocks.direction (blocks.index q.2) := by
  refine ⟨fun lt => ?_, blocks.coordinate_lt_of_layer rank⟩
  rcases lt_or_gt_of_ne (fun same => different (stripRank_injective blocks.direction same)) with before | after
  · exact before
  · exact ((blocks.coordinate_lt_of_layer rank after).not_gt lt).elim

/-- Every crease that joins different components has its prescribed
local direction in the concatenated order, independently of the
ranks used within the components. -/
theorem step_at_boundary (rank : WallRanks word.length) {j : Fin word.length}
    (different : blocks.index j.castSucc ≠ blocks.index j.succ) :
    TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
      (coordinateInterval (blocks.coordinate rank) j.castSucc) (coordinateInterval (blocks.coordinate rank) j.succ) := by
  obtain ⟨ray, _, i, left, right, direction⟩ := blocks.atBoundary j different
  apply RayStationStack.step_of_ray_order first ray
  have bound : i.castSucc.val < blocks.boundaries := i.isLt
  have forward : i.castSucc < i.succ := Nat.lt_succ_self _
  have cmp := stripRank_lt_of_lt blocks.direction forward bound
  cases shift : RayStationStack.leftBelow first word j
  · simp only [Bool.false_eq_true, ↓reduceIte, BelowTunnel, coordinateInterval]
    apply blocks.coordinate_lt_of_layer rank
    rw [left, right]
    have ne := stripRank_injective blocks.direction
    apply lt_of_le_of_ne
    · simpa [direction, shift] using cmp
    · exact fun eq => forward.ne (ne eq).symm
  · simp only [↓reduceIte, BelowTunnel, coordinateInterval]
    apply blocks.coordinate_lt_of_layer rank
    rw [left, right]
    exact cmp.mpr (direction.trans shift)

/-- Nonadjacent interfaces never produce crossing links. This holds
regardless of the internal ranks, and on either folded side. -/
theorem links_noncrossing_of_ordered_interfaces (rank : WallRanks word.length) {j k : Fin word.length}
    (earlier : ∀ g ∈ [j.castSucc, j.succ], ∀ h ∈ [k.castSucc, k.succ], blocks.index g < blocks.index h)
    (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  have compare {p q r : Wall word.length} (pq : blocks.index p.2 < blocks.index q.2)
      (pr : blocks.index p.2 < blocks.index r.2) :
      blocks.coordinate rank p < blocks.coordinate rank q ↔
        blocks.coordinate rank p < blocks.coordinate rank r := by
    have bound : (blocks.index p.2).val < blocks.boundaries := by
      have := (blocks.index q.2).isLt
      omega
    rw [blocks.coordinate_lt_across rank pq.ne, blocks.coordinate_lt_across rank pr.ne,
      stripRank_lt_of_lt blocks.direction pq bound, stripRank_lt_of_lt blocks.direction pr bound]
  have fromLeft := compare (p := (link word.get j a).1) (q := (link word.get k b).1) (r := (link word.get k b).2)
    (earlier j.castSucc (by simp) k.castSucc (by simp))
    (earlier j.castSucc (by simp) k.succ (by simp))
  have fromRight := compare (p := (link word.get j a).2) (q := (link word.get k b).1) (r := (link word.get k b).2)
    (earlier j.succ (by simp) k.castSucc (by simp))
    (earlier j.succ (by simp) k.succ (by simp))
  unfold linkCrosses Alternates
  omega

/-- If two interfaces share no component, one lies entirely before
the other in geometric order. -/
theorem links_noncrossing_of_disjoint_interfaces (rank : WallRanks word.length) {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (disjoint : ∀ g ∈ [j.castSucc, j.succ], ∀ h ∈ [k.castSucc, k.succ], blocks.index g ≠ blocks.index h)
    (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  obtain ⟨_, _, i, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨_, _, t, kl, kr, _⟩ := blocks.atBoundary k kCross
  have orderedPair (p : Fin word.length) :
      [p.castSucc, p.succ].Perm [leftTunnelColumn word p, rightTunnelColumn word p] := by
    cases travel : goingRight word p.val
    · simpa [leftTunnelColumn, rightTunnelColumn, travel] using
        (List.Perm.swap p.succ p.castSucc [])
    · simp [leftTunnelColumn, rightTunnelColumn, travel]
  have beforeOf {g h : Gap word} (hg : g ∈ [j.castSucc, j.succ]) (hh : h ∈ [k.castSucc, k.succ]) :
      ((blocks.index g).val = i.val ∨ (blocks.index g).val = i.val + 1) ∧
      ((blocks.index h).val = t.val ∨ (blocks.index h).val = t.val + 1) := by
    have gi := (orderedPair j).mem_iff.mp hg
    have ht := (orderedPair k).mem_iff.mp hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at gi ht
    exact ⟨gi.imp (fun eq => by simp only [eq, jl, Fin.val_castSucc])
        (fun eq => by simp only [eq, jr, Fin.val_succ]),
      ht.imp (fun eq => by simp only [eq, kl, Fin.val_castSucc])
        (fun eq => by simp only [eq, kr, Fin.val_succ])⟩
  have apart : i.val + 1 < t.val ∨ t.val + 1 < i.val := by
    have leftAt (p : Fin word.length) : leftTunnelColumn word p ∈ [p.castSucc, p.succ] :=
      (orderedPair p).mem_iff.mpr (by simp)
    have rightAt (p : Fin word.length) : rightTunnelColumn word p ∈ [p.castSucc, p.succ] :=
      (orderedPair p).mem_iff.mpr (by simp)
    have ll := disjoint _ (leftAt j) _ (leftAt k)
    have lr := disjoint _ (leftAt j) _ (rightAt k)
    have rl := disjoint _ (rightAt j) _ (leftAt k)
    rw [jl, kl] at ll
    rw [jl, kr] at lr
    rw [jr, kl] at rl
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at ll lr rl
    omega
  rcases apart with earlier | later
  · apply blocks.links_noncrossing_of_ordered_interfaces rank _ a b
    intro g hg h hh
    obtain ⟨gi, ht⟩ := beforeOf hg hh
    change (blocks.index g).val < (blocks.index h).val
    omega
  · have reverse : ∀ g ∈ [k.castSucc, k.succ], ∀ h ∈ [j.castSucc, j.succ], blocks.index g < blocks.index h := by
      intro g hg h hh
      obtain ⟨hi, gt⟩ := beforeOf hh hg
      change (blocks.index g).val < (blocks.index h).val
      omega
    have no := blocks.links_noncrossing_of_ordered_interfaces rank reverse b a
    intro crossing
    exact no (Or.symm crossing)

/-- All cuts crossing the same interface have the same abscissa. -/
theorem eq_marker_of_same_interface {j k : Fin word.length}
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (sameLeft : blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (sameRight : blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)) :
    x (markerPoint j) = x (markerPoint k) := by
  obtain ⟨jRay, _, l, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨kRay, _, _⟩ := blocks.atBoundary k kCross
  have before : blocks.index (leftTunnelColumn word j) < blocks.index (rightTunnelColumn word j) := by
    rw [jl, jr]
    exact Nat.lt_succ_self _
  have jk := blocks.geometricOrder (g := leftTunnelColumn word j) (k := rightTunnelColumn word k)
    (sameRight ▸ before)
  have kj := blocks.geometricOrder (g := leftTunnelColumn word k) (k := rightTunnelColumn word j)
    (sameLeft ▸ before)
  rw [(adjacent_ray_gaps j jRay).1, (adjacent_ray_gaps k kRay).2] at jk
  rw [(adjacent_ray_gaps k kRay).1, (adjacent_ray_gaps j jRay).2] at kj
  exact le_antisymm jk kj

/-- Links joining the same two neighboring components are noncrossing
when the internal wall order preserves the nesting of overlapping gaps. -/
theorem links_noncrossing_of_same_interface
    (rank : WallRanks word.length) (injective : Function.Injective height)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    {j k : Fin word.length} (different : j ≠ k)
    (jCross : blocks.index j.castSucc ≠ blocks.index j.succ)
    (kCross : blocks.index k.castSucc ≠ blocks.index k.succ)
    (sameLeft : blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k))
    (sameRight : blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k))
    (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  obtain ⟨jRay, separator, i, jl, jr, _⟩ := blocks.atBoundary j jCross
  obtain ⟨kRay, _, _⟩ := blocks.atBoundary k kCross
  have sameX := blocks.eq_marker_of_same_interface jCross kCross sameLeft sameRight
  have joinJ := separator.joinsBlocks_iff.mpr ⟨jRay, rfl⟩
  have joinK := separator.joinsBlocks_iff.mpr ⟨kRay, sameX.symm⟩
  have orderOfEnds := separator.joiningLinksNoncrossing injective ordered contains different joinJ joinK a b
  let coord := blocks.coordinate rank
  let J := joiningEnds (DiagramSeparator.rightBlock x (x (markerPoint j))) (link word.get j a)
  let K := joiningEnds (DiagramSeparator.rightBlock x (x (markerPoint j))) (link word.get k b)
  have jm := separator.joiningEnds_at_ray joinJ a
  have km := separator.joiningEnds_at_ray joinK b
  have left : blocks.index J.1.2 = blocks.index K.1.2 := by
    change blocks.index (joiningEnds _ _).1.2 = blocks.index (joiningEnds _ _).1.2
    rw [jm, km]
    exact sameLeft
  have right : blocks.index J.2.2 = blocks.index K.2.2 := by
    change blocks.index (joiningEnds _ _).2.2 = blocks.index (joiningEnds _ _).2.2
    rw [jm, km]
    exact sameRight
  have blockEnds : blocks.index J.1.2 ≠ blocks.index J.2.2 := by
    change blocks.index (joiningEnds _ _).1.2 ≠ blocks.index (joiningEnds _ _).2.2
    rw [jm]
    rw [jl, jr]
    exact (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have noParallel : ¬ ((coord J.1 < coord K.1 ∧ coord J.2 < coord K.2) ∨
      (coord K.1 < coord J.1 ∧ coord K.2 < coord J.2)) := by
    change ¬ ((rank J.1 < rank K.1 ∧ rank J.2 < rank K.2) ∨
        (rank K.1 < rank J.1 ∧ rank K.2 < rank J.2)) at orderOfEnds
    exact fun h => orderOfEnds (h.imp
      (And.imp (blocks.coordinate_lt_within rank left).mp (blocks.coordinate_lt_within rank right).mp)
      (And.imp (blocks.coordinate_lt_within rank left.symm).mp (blocks.coordinate_lt_within rank right.symm).mp))
  have noCross : ¬ linkCrosses coord J K := by
    have comparison := blocks.coordinate_lt_across rank (p := J.1) (q := J.2) blockEnds
    have diff := fun eq => blockEnds (stripRank_injective blocks.direction eq)
    rcases lt_or_gt_of_ne diff with lt | lt
    · have jj : coord J.1 < coord J.2 := comparison.mpr lt
      have kk : coord K.1 < coord K.2 :=
        blocks.coordinate_lt_of_layer rank (p := K.1) (q := K.2) (by rwa [← left, ← right])
      unfold linkCrosses Alternates
      simp only [min_eq_left jj.le, max_eq_right jj.le, min_eq_left kk.le, max_eq_right kk.le]
      omega
    · have jj : coord J.2 < coord J.1 := blocks.coordinate_lt_of_layer rank lt
      have kk : coord K.2 < coord K.1 :=
        blocks.coordinate_lt_of_layer rank (p := K.2) (q := K.1) (by rwa [← left, ← right])
      unfold linkCrosses Alternates
      simp only [min_eq_right jj.le, max_eq_left jj.le, min_eq_right kk.le, max_eq_left kk.le]
      omega
  intro crossing
  apply noCross
  unfold J K joiningEnds
  split <;> split <;> simpa only [linkCrosses, Alternates, min_comm, max_comm] using crossing

private theorem internal_link_noncrossing (rank : WallRanks word.length) {j k : Fin word.length}
    (same : blocks.index j.castSucc = blocks.index j.succ)
    (awayJ : blocks.index j.castSucc ≠ blocks.index k.castSucc)
    (awayK : blocks.index j.castSucc ≠ blocks.index k.succ) (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  let p := (link word.get j a).1
  let q := (link word.get j a).2
  let r := (link word.get k b).1
  let s := (link word.get k b).2
  have eq : blocks.index p.2 = blocks.index q.2 := same
  have outside (u : Wall word.length) (away : blocks.index p.2 ≠ blocks.index u.2) :
      ¬ TunnelWallOrder.BetweenWalls (blocks.coordinate rank p) (blocks.coordinate rank q)
        (blocks.coordinate rank u) := by
    have away' : blocks.index q.2 ≠ blocks.index u.2 := eq ▸ away
    have compareLeft := blocks.coordinate_lt_across rank away (p := p) (q := u)
    have compareRight := blocks.coordinate_lt_across rank away' (p := q) (q := u)
    rw [eq] at compareLeft
    unfold TunnelWallOrder.BetweenWalls
    omega
  have rOutside := outside r awayJ
  have sOutside := outside s awayK
  change ¬ Alternates (blocks.coordinate rank p) (blocks.coordinate rank q)
    (blocks.coordinate rank r) (blocks.coordinate rank s)
  unfold Alternates
  unfold TunnelWallOrder.BetweenWalls at rOutside sOutside
  omega

/-- Links with no component in common cannot cross. -/
theorem links_noncrossing_of_disjoint_components (rank : WallRanks word.length) {j k : Fin word.length}
    (disjoint : ∀ g ∈ [j.castSucc, j.succ], ∀ h ∈ [k.castSucc, k.succ], blocks.index g ≠ blocks.index h)
    (a b : Bool) :
    ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b) := by
  by_cases jInternal : blocks.index j.castSucc = blocks.index j.succ
  · exact blocks.internal_link_noncrossing rank jInternal
      (disjoint _ (by simp) _ (by simp)) (disjoint _ (by simp) _ (by simp)) a b
  by_cases kInternal : blocks.index k.castSucc = blocks.index k.succ
  · have no := blocks.internal_link_noncrossing rank kInternal
      (disjoint j.castSucc (by simp) k.castSucc (by simp)).symm
      (disjoint j.succ (by simp) k.castSucc (by simp)).symm b a
    intro crossing
    exact no (Or.symm crossing)
  · exact blocks.links_noncrossing_of_disjoint_interfaces rank jInternal kInternal disjoint a b

/-- Assemble a full layout from orders inside the maximal overlap
components. Links across the same interface and links sharing no
component are noncrossing. The remaining comparisons are between
same-side links that share a component. -/
theorem exists_layout_with_coordinate_comparisons (rank : WallRanks word.length) (injectiveHeight : Function.Injective height)
    (distinct : ∀ {p q : Wall word.length}, blocks.index p.2 = blocks.index q.2 → rank p = rank q → p = q)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (laminar : ∀ {g k}, g ≠ k → blocks.index g = blocks.index k →
      LaminarTunnels (wallInterval rank g) (wallInterval rank k))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    (internalStep : ∀ j, blocks.index j.castSucc = blocks.index j.succ →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (sharedLinks : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
      (∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h) →
      ¬ (blocks.index j.castSucc ≠ blocks.index j.succ ∧
        blocks.index k.castSucc ≠ blocks.index k.succ ∧
        blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∧
        blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)) →
      ∀ a b, ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      ∀ p q, layout.wallRank p < layout.wallRank q ↔ blocks.coordinate rank p < blocks.coordinate rank q := by
  let coord := blocks.coordinate rank
  let interval := coordinateInterval coord
  have cmp {p q : Wall word.length} (same : blocks.index p.2 = blocks.index q.2) :
      coord p < coord q ↔ (rank p).val < (rank q).val := blocks.coordinate_lt_within rank same
  have injective : Function.Injective coord := by
    intro p q eq
    by_cases same : blocks.index p.2 = blocks.index q.2
    · apply distinct same
      apply Fin.ext
      simpa only [coord, coordinate, same, Nat.add_left_cancel_iff] using eq
    have different : stripRank blocks.direction (blocks.index p.2) ≠
        stripRank blocks.direction (blocks.index q.2) := fun eq => same (stripRank_injective blocks.direction eq)
    rcases lt_or_gt_of_ne different with lt | lt
    · exact ((blocks.coordinate_lt_of_layer rank lt).ne eq).elim
    · exact ((blocks.coordinate_lt_of_layer rank lt).ne eq.symm).elim
  have withinInside {g k : Gap word} (same : blocks.index g = blocks.index k) :
      InsideTunnel (interval g) (interval k) ↔ InsideTunnel (wallInterval rank g) (wallInterval rank k) :=
    and_congr (cmp (p := (false, k)) (q := (false, g)) same.symm)
      (cmp (p := (true, g)) (q := (true, k)) same)
  have withinBelow {g k : Gap word} (same : blocks.index g = blocks.index k) :
      BelowTunnel (interval g) (interval k) ↔ BelowTunnel (wallInterval rank g) (wallInterval rank k) :=
    cmp (p := (true, g)) (q := (false, k)) same
  have layers : ∀ {g k}, g ≠ k → LaminarTunnels (interval g) (interval k) := by
    intro g k ne
    by_cases same : blocks.index g = blocks.index k
    · simpa only [LaminarTunnels, withinInside same, withinInside same.symm, withinBelow same, withinBelow same.symm]
        using laminar ne same
    have different : stripRank blocks.direction (blocks.index g) ≠ stripRank blocks.direction (blocks.index k) :=
      fun eq => same (stripRank_injective blocks.direction eq)
    rcases lt_or_gt_of_ne different with lt | lt
    · exact Or.inl (blocks.coordinate_lt_of_layer rank (p := (true, g)) (q := (false, k)) lt)
    · exact Or.inr (Or.inl (blocks.coordinate_lt_of_layer rank (p := (true, k)) (q := (false, g)) lt))
  have steps (j : Fin word.length) :
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc) (interval j.castSucc) (interval j.succ) := by
    by_cases same : blocks.index j.castSucc = blocks.index j.succ
    · have step := internalStep j same
      cases read : word.get j <;> cases phase : tunnelPhase first word.get j.castSucc <;>
        simpa only [read, phase, TunnelStep, withinInside same, withinInside same.symm,
          withinBelow same, withinBelow same.symm] using step
    · exact blocks.step_at_boundary rank same
  have links (j k : Fin word.length) (different : j ≠ k) (parity : j.val % 2 = k.val % 2) (a b : Bool) :
      ¬ linkCrosses coord (link word.get j a) (link word.get k b) := by
    classical
    by_cases sameInterface : blocks.index j.castSucc ≠ blocks.index j.succ ∧
        blocks.index k.castSucc ≠ blocks.index k.succ ∧
        blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∧
        blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)
    · obtain ⟨jCross, kCross, left, right⟩ := sameInterface
      exact blocks.links_noncrossing_of_same_interface rank injectiveHeight ordered contains
        different jCross kCross left right a b
    by_cases share : ∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h
    · exact sharedLinks j k different parity share sameInterface a b
    · exact blocks.links_noncrossing_of_disjoint_components rank
        (fun g hg h hh same => share ⟨g, hg, h, hh, same⟩) a b
  obtain ⟨layout, compare⟩ := exists_wall_order_of_coordinates coord injective
    (fun g => (cmp (p := (false, g)) (q := (true, g)) rfl).mpr (ordered g)) layers steps links
  have preserved (p q : Wall word.length) (same : blocks.index p.2 = blocks.index q.2) :
      layout.wallRank p < layout.wallRank q ↔ rank p < rank q :=
    (compare p q).trans (blocks.coordinate_lt_within rank same)
  refine ⟨layout, ?_, compare⟩
  intro g k lower overlap
  obtain ⟨lo, hi⟩ := contains lower overlap
  have same := blocks.overlaps overlap
  exact ⟨(preserved (false, k) (false, g) same.symm).mpr lo, (preserved (true, g) (true, k) same).mpr hi⟩

/-- The coordinate construction preserves comparisons within each block. -/
theorem exists_layout (rank : WallRanks word.length) (injectiveHeight : Function.Injective height)
    (distinct : ∀ {p q : Wall word.length}, blocks.index p.2 = blocks.index q.2 → rank p = rank q → p = q)
    (ordered : ∀ g, rank (false, g) < rank (true, g))
    (laminar : ∀ {g k}, g ≠ k → blocks.index g = blocks.index k →
      LaminarTunnels (wallInterval rank g) (wallInterval rank k))
    (contains : ∀ {g k}, height (gapRun word g) < height (gapRun word k) → GapOverlap x g k →
      InsideTunnel (wallInterval rank g) (wallInterval rank k))
    (internalStep : ∀ j, blocks.index j.castSucc = blocks.index j.succ →
      TunnelStep (word.get j) (tunnelPhase first word.get j.castSucc)
        (wallInterval rank j.castSucc) (wallInterval rank j.succ))
    (sharedLinks : ∀ j k : Fin word.length, j ≠ k → j.val % 2 = k.val % 2 →
      (∃ g ∈ [j.castSucc, j.succ], ∃ h ∈ [k.castSucc, k.succ], blocks.index g = blocks.index h) →
      ¬ (blocks.index j.castSucc ≠ blocks.index j.succ ∧
        blocks.index k.castSucc ≠ blocks.index k.succ ∧
        blocks.index (leftTunnelColumn word j) = blocks.index (leftTunnelColumn word k) ∧
        blocks.index (rightTunnelColumn word j) = blocks.index (rightTunnelColumn word k)) →
      ∀ a b, ¬ linkCrosses (blocks.coordinate rank) (link word.get j a) (link word.get k b)) :
    ∃ layout : TunnelWallOrder first word.get, RespectsTunnelNesting layout x height ∧
      (∀ p q : Wall word.length, blocks.index p.2 = blocks.index q.2 →
        (layout.wallRank p < layout.wallRank q ↔ rank p < rank q)) := by
  obtain ⟨layout, nesting, compare⟩ := blocks.exists_layout_with_coordinate_comparisons
    rank injectiveHeight distinct ordered laminar contains internalStep sharedLinks
  exact ⟨layout, nesting, fun p q same => (compare p q).trans (blocks.coordinate_lt_within rank same)⟩


end Blocks

/-- Without a ray separator, all gaps belong to the same top component. -/
theorem single_top_component_of_no_separator (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (noSeparator : ∀ j : Fin word.length, (word.get j).switchWalls = true →
      ¬ DiagramSeparator x (x (markerPoint j))) :
    Subsingleton (RayDiagram.Segment.TopComponent (RayDiagram.drawWord x height)) := by
  open RayDiagram.Segment in
  let seg := RayFaceAccounting.gapSegment order injective
  have bijective : Function.Bijective seg := RayFaceAccounting.gapSegment_bijective order injective
  obtain ⟨blocks, sameComponent⟩ := exists_blocks false order injective stations checked
  have oneBlock (g k : Gap word) : blocks.index g = blocks.index k := by
    by_contra different
    obtain ⟨j, _, ray, sep⟩ := blocks.exists_separator_of_distinct g k different
    exact noSeparator j ray sep
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, ag⟩ := bijective.2 a.val
  obtain ⟨k, bk⟩ := bijective.2 b.val
  have eqA : topComponent checked (seg g) = a :=
    topComponent_eq_of_within checked (by rw [ag]; exact Within.refl _)
  have eqB : topComponent checked (seg k) = b :=
    topComponent_eq_of_within checked (by rw [bk]; exact Within.refl _)
  exact eqA.symm.trans (((sameComponent g k).mp (oneBlock g k)).trans eqB)

/-- If no ray abscissa separates the diagram, its highest column
consists of one gap. The lower runs keep their run conditions and
every lower maximal component meets that gap. -/
theorem highest_gap_decomposition (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (noSeparator : ∀ j : Fin word.length, (word.get j).switchWalls = true →
      ¬ DiagramSeparator x (x (markerPoint j))) :
    ∃ g : Gap word,
      let top := RayFaceAccounting.gapSegment order injective g
      let lower := RayDiagram.belowHeight (RayDiagram.drawWord x height) top.height
      top.run.marks = [] ∧
        (∀ k : Gap word, k ≠ g → height (gapRun word k) < height (gapRun word g)) ∧
        RayDiagram.RunConditions lower ∧
        ∀ a : RayDiagram.Segment.TopComponent lower,
          ∃ b : RayDiagram.Segment lower, b.Within a.val ∧ b.ofBelowHeight.Overlaps top := by
  open RayDiagram.Segment in
  let seg := RayFaceAccounting.gapSegment order injective
  have bijective : Function.Bijective seg := RayFaceAccounting.gapSegment_bijective order injective
  have single := single_top_component_of_no_separator order injective stations checked noSeparator
  obtain ⟨top, unmarked, contains, highest⟩ := exists_highest_gap checked single
  obtain ⟨g, same⟩ := bijective.2 top
  refine ⟨g, ?_, ?_, (RayDiagram.RunConditions.of_check checked).belowHeight (seg g).height, ?_⟩
  · change (seg g).run.marks = []
    rw [same]
    exact unmarked
  · intro k ne
    have different : seg k ≠ top := fun eq => ne (bijective.1 (eq.trans same.symm))
    have lower : (seg k).height < (seg g).height := by rw [same]; exact highest _ different
    simpa only [RayDiagram.Segment.height, seg, RayFaceAccounting.gapSegment_height] using lower
  · change ∀ a : TopComponent (RayDiagram.belowHeight (RayDiagram.drawWord x height) (seg g).height),
      ∃ b : RayDiagram.Segment (RayDiagram.belowHeight (RayDiagram.drawWord x height) (seg g).height),
        b.Within a.val ∧ b.ofBelowHeight.Overlaps (seg g)
    rw [same]
    exact lower_top_has_contact checked contains

/-- The incoming junction of a unique highest column is an upward
turn, and the outgoing junction is a downward turn. -/
theorem highest_column_incident_turns (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} (highest : ∀ k : Gap word, k ≠ g → height (gapRun word k) < height (gapRun word g)) :
    (∀ j : Fin word.length, j.succ = g → word.get j = .west) ∧
      (∀ j : Fin word.length, j.castSucc = g → word.get j = .east) := by
  have distinct (j : Fin word.length) : j.castSucc ≠ j.succ := by
    intro eq
    have impossible := congrArg (fun k : Gap word => k.val) eq
    change j.val = j.val + 1 at impossible
    omega
  have asc {j : Fin word.length} (lt : height (gapRun word j.castSucc) < height (gapRun word j.succ)) :
      word.get j = .west := by
    have noRay : (word.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
      lt.ne (congrArg height (ray_same_run j ray))
    cases kind : word.get j with
    | north => rw [kind] at noRay; cases noRay
    | south => rw [kind] at noRay; cases noRay
    | east => exact (lt.not_gt (order.east j kind)).elim
    | west => rfl
  have desc {j : Fin word.length} (lt : height (gapRun word j.succ) < height (gapRun word j.castSucc)) :
      word.get j = .east := by
    have noRay : (word.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray =>
      lt.ne (congrArg height (ray_same_run j ray)).symm
    cases kind : word.get j with
    | north => rw [kind] at noRay; cases noRay
    | south => rw [kind] at noRay; cases noRay
    | east => rfl
    | west => exact (lt.not_gt (order.west j kind)).elim
  exact ⟨fun j atG => asc (by subst g; exact highest _ (distinct j)),
    fun j atG => desc (by subst g; exact highest _ (distinct j).symm)⟩

theorem highest_column_enclosing_turns (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} {columns : Finset (Gap word)} (absent : g ∉ columns)
    (highest : ∀ k : Gap word, k ≠ g → height (gapRun word k) < height (gapRun word g)) :
    TunnelInsertion.EnclosingTurns columns g word.get := by
  intro j h
  obtain ⟨incoming, outgoing⟩ := highest_column_incident_turns order highest
  rcases h with ⟨same, _⟩ | ⟨same, retained⟩
  · simpa only [same, ↓reduceIte] using outgoing j same
  · have different : j.castSucc ≠ g := fun eq => absent (eq ▸ retained)
    simpa only [different, ↓reduceIte] using incoming j same

/-- All other gaps that overlap the gap being inserted. -/
noncomputable def highestGapContacts (x : WordPoint word → Nat) (g : Gap word) : Finset (Gap word) := by
  classical
  exact Finset.univ.filter (fun i => i ≠ g ∧ GapOverlap x i g)

@[simp] theorem mem_highestGapContacts {g i : Gap word} :
    i ∈ highestGapContacts x g ↔ i ≠ g ∧ GapOverlap x i g := by
  classical
  simp [highestGapContacts]

open TunnelInsertion in
/-- A fixed order below the highest gap extends with the specified
walls exposed exactly when its two slots meet the corresponding
overlap, link, and exposure constraints. -/
theorem highest_gap_extension_iff_slots_with_exposure (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} (highest : ∀ k : Gap word, k ≠ g → height (gapRun word k) < height (gapRun word g))
    (old : PartialWallOrder first word.get (Finset.univ.erase g))
    (oldContains : ∀ {i k}, i ≠ g → k ≠ g →
      height (gapRun word i) < height (gapRun word k) → GapOverlap x i k →
        InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord k))
    (ports : Set (Nat × Wall word.length)) :
    (∃ layout : TunnelWallOrder first word.get,
      RespectsTunnelNesting layout x height ∧
      SameComparisons (Finset.univ.erase g) (fun p => (layout.wallRank p).val) old.coord ∧
      ∀ parity p, (parity, p) ∈ ports → (PartialWallOrder.restrict layout Finset.univ).Exposed parity p) ↔
    ∃ lo hi, InsertionSlots old g (highestGapContacts x g) lo hi ∧
      ∀ parity p, (parity, p) ∈ ports → ExposureSlots old g lo hi parity p := by
  have absent : g ∉ (Finset.univ.erase g : Finset (Gap word)) := Finset.notMem_erase g _
  have kept : highestGapContacts x g ⊆ Finset.univ.erase g := by
    intro i h
    exact Finset.mem_erase.mpr ⟨(mem_highestGapContacts.mp h).1, Finset.mem_univ _⟩
  have full : insert g (Finset.univ.erase g) = Finset.univ := Finset.insert_erase (Finset.mem_univ g)
  have all (i : Gap word) : i ∈ insert g (Finset.univ.erase g) := full.symm ▸ Finset.mem_univ i
  have turns := highest_column_enclosing_turns order absent highest
  have slotsIff := exists_extension_iff_slots_with_exposure old absent turns kept ports
    (fun {_ p} _ => all p.2)
  constructor
  · rintro ⟨layout, contains, preserved, exposed⟩
    apply slotsIff.mp
    refine ⟨PartialWallOrder.restrict layout _, preserved, ?_, ?_⟩
    · intro i mem
      obtain ⟨ne, overlap⟩ := mem_highestGapContacts.mp mem
      exact contains i g (highest i ne) overlap
    · simpa only [PartialWallOrder.Exposed, PartialWallOrder.restrict, full] using exposed
  · intro slots
    obtain ⟨extension, preserved, inside, exposed⟩ := slotsIff.mpr slots
    obtain ⟨layout, compare⟩ := extension.complete all
    have keepCompare {a b : Wall word.length} (aOld : a.2 ∈ Finset.univ.erase g)
        (bOld : b.2 ∈ Finset.univ.erase g) :
        (layout.wallRank a).val < (layout.wallRank b).val ↔ old.coord a < old.coord b :=
      (compare (all _) (all _)).trans (preserved aOld bOld)
    refine ⟨layout, ?_, fun {_ _} aOld bOld => keepCompare aOld bOld, ?_⟩
    · intro i k lower overlap
      by_cases kTop : k = g
      · subst k
        have different : i ≠ g := fun eq => by rw [eq] at lower; exact (lt_irrefl _ lower)
        have contained := inside i (mem_highestGapContacts.mpr ⟨different, overlap⟩)
        exact ⟨(compare (all g) (all i)).mpr contained.1, (compare (all i) (all g)).mpr contained.2⟩
      have iNotTop : i ≠ g := fun eq => by rw [eq] at lower; exact lower.not_gt (highest k kTop)
      have iOld : i ∈ Finset.univ.erase g := Finset.mem_erase.mpr ⟨iNotTop, Finset.mem_univ _⟩
      have kOld : k ∈ Finset.univ.erase g := Finset.mem_erase.mpr ⟨kTop, Finset.mem_univ _⟩
      have contains := oldContains iNotTop kTop lower overlap
      exact ⟨(keepCompare kOld iOld).mpr contains.1, (keepCompare iOld kOld).mpr contains.2⟩
    · intro parity p hp
      have preservedExposure := (SameComparisons.exposed_iff
        (f := PartialWallOrder.restrict layout _) (h := extension) compare (all p.2) parity).mpr
          (exposed parity p hp)
      simpa only [PartialWallOrder.Exposed, PartialWallOrder.restrict, full] using preservedExposure

/-- A fixed lower order extends to an overlap-respecting stack exactly
when it has two compatible slots for the highest gap. -/
theorem highest_gap_extension_iff_slots (first : Bool)
    (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} (highest : ∀ k : Gap word, k ≠ g → height (gapRun word k) < height (gapRun word g))
    (old : TunnelInsertion.PartialWallOrder first word.get (Finset.univ.erase g))
    (oldContains : ∀ {i k}, i ≠ g → k ≠ g →
      height (gapRun word i) < height (gapRun word k) → GapOverlap x i k →
        InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord k)) :
    (∃ layout : TunnelWallOrder first word.get,
      RespectsTunnelNesting layout x height ∧
      TunnelInsertion.SameComparisons (Finset.univ.erase g) (fun p => (layout.wallRank p).val) old.coord) ↔
    ∃ lo hi, TunnelInsertion.InsertionSlots old g (highestGapContacts x g) lo hi := by
  simpa using highest_gap_extension_iff_slots_with_exposure first order highest old oldContains ∅

/-- The gaps are connected by overlaps strictly below the height of the cut gap. -/
def SameLowerComponent (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) (g i j : Gap word) : Prop :=
  let seg := RayFaceAccounting.gapSegment order injective
  RayDiagram.Segment.ConnectedBelow ((seg g).height - 1) (seg i) (seg j)

/-- A turn connecting a lower port to a run above the current gap must
lie beyond one end of that gap. If its lower port is in the component
of the current gap, it shares the lower component of any port reaching
that same end from below. -/
theorem higher_turn_port_at_boundary_component
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    {g p : Gap word} {j : Fin word.length} (port : p = j.castSucc ∨ p = j.succ)
    (low : height (gapRun word p) < height (gapRun word g))
    (high : height (gapRun word g) < max (height (gapRun word j.castSucc)) (height (gapRun word j.succ)))
    (within : (RayFaceAccounting.gapSegment order injective p).Within
      (RayFaceAccounting.gapSegment order injective g)) :
    let seg := RayFaceAccounting.gapSegment order injective
    (x (markerPoint j) ≤ x (gapLeft word g) ∧
      ∀ i : Gap word, (seg i).height < (seg g).height → (seg i).Within (seg g) →
        x (gapLeft word i) ≤ x (gapLeft word g) → SameLowerComponent order injective g p i) ∨
    (x (gapRight word g) ≤ x (markerPoint j) ∧
      ∀ i : Gap word, (seg i).height < (seg g).height → (seg i).Within (seg g) →
        x (gapRight word g) ≤ x (gapRight word i) → SameLowerComponent order injective g p i) := by
  let seg := RayFaceAccounting.gapSegment order injective
  have lower : (seg p).height < (seg g).height := by
    simpa only [seg, RayDiagram.Segment.height, RayFaceAccounting.gapSegment_height] using low
  have turn : (word.get j).switchWalls = false := Bool.eq_false_iff.mpr fun ray => by
    have equal := congrArg height (ray_same_run j ray)
    rcases port with rfl | rfl <;> omega
  have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp simple
  have outside : ¬ InGap x (markerPoint j) g := by
    intro inGap
    rcases RayDiagram.height_outside_turn_of_through order injective stations clear turn inGap with
      above | below
    · omega
    · rcases port with rfl | rfl <;> omega
  have endpoints : x (gapLeft word p) ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (gapRight word p) := by
    have ends : markerPoint j = p.castSucc ∨ markerPoint j = p.succ := by
      rcases port with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    have ordered := order.gaps p
    rcases ends with eq | eq <;> rw [eq] <;>
      cases direction : goingRight word p.val <;>
      simp only [gapLeft, gapRight, direction, Bool.false_eq_true, ↓reduceIte] at ordered ⊢ <;> omega
  by_cases left : x (markerPoint j) ≤ x (gapLeft word g)
  · refine Or.inl ⟨left, fun i iLow iWithin atBoundary => ?_⟩
    exact RayDiagram.Segment.connected_below_of_same_boundary checked lower iLow within iWithin
      (Or.inl ⟨endpoints.1.trans left, atBoundary⟩)
  · have right : x (gapRight word g) ≤ x (markerPoint j) := by unfold InGap at outside; omega
    refine Or.inr ⟨right, fun i iLow iWithin atBoundary => ?_⟩
    exact RayDiagram.Segment.connected_below_of_same_boundary checked lower iLow within iWithin
      (Or.inr ⟨right.trans endpoints.2, atBoundary⟩)

/-- With several lower components in separate layer blocks, a highest
gap encloses the whole stack whenever the order respects the diagram. -/
theorem highest_gap_encloses_separate_components
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (single : Subsingleton (RayDiagram.Segment.TopComponent (RayDiagram.drawWord x height)))
    {g : Gap word} (highest : ∀ i, i ≠ g → height (gapRun word i) < height (gapRun word g))
    (multiple : ∃ i j : Gap word, i ≠ g ∧ j ≠ g ∧ ¬ SameLowerComponent order injective g i j)
    {first : Bool} (layout : TunnelWallOrder first word.get)
    (contains : RespectsTunnelNesting layout x height)
    (separate : ∀ {i j}, i ≠ g → j ≠ g → ¬ SameLowerComponent order injective g i j →
      BelowTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j) ∨
        BelowTunnel (wallInterval layout.wallRank j) (wallInterval layout.wallRank i)) :
    ∀ i, i ≠ g → InsideTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank g) := by
  open RayDiagram.Segment in
  classical
  let seg := Equiv.ofBijective (RayFaceAccounting.gapSegment order injective)
    (RayFaceAccounting.gapSegment_bijective order injective)
  have level (i : Gap word) : (seg i).height = height (gapRun word i) :=
    RayFaceAccounting.gapSegment_height order injective i
  obtain ⟨top, _, within, maximum⟩ := exists_highest_gap checked single
  have topEq : seg g = top := by
    obtain ⟨k, hk⟩ := seg.surjective top
    by_cases same : k = g
    · simpa only [same] using hk
    · have ne : seg g ≠ top := fun eq => same (seg.injective (hk.trans eq.symm))
      have low := maximum (seg g) ne
      rw [← hk, level, level] at low
      exact (low.not_gt (highest k same)).elim
  let wall (s : RayDiagram.Segment (RayDiagram.drawWord x height)) :=
    wallInterval layout.wallRank (seg.symm s)
  have wallOf (i : Gap word) : wall (seg i) = wallInterval layout.wallRank i := by
    simp only [wall, Equiv.symm_apply_apply]
  have ordered (s : RayDiagram.Segment (RayDiagram.drawWord x height)) : (wall s).1 < (wall s).2 :=
    layout.ordered (seg.symm s)
  have laminar {a b : RayDiagram.Segment (RayDiagram.drawWord x height)} (ne : a ≠ b) :
      LaminarTunnels (wall a) (wall b) :=
    layout.laminar (fun eq => ne (seg.symm.injective eq))
  have respects {a b : RayDiagram.Segment (RayDiagram.drawWord x height)}
      (low : a.height < b.height) (overlap : a.Overlaps b) : InsideTunnel (wall a) (wall b) := by
    obtain ⟨i, rfl⟩ := seg.surjective a
    obtain ⟨j, rfl⟩ := seg.surjective b
    rw [level, level] at low
    simpa only [wallOf] using contains i j low overlap
  have split {a b : RayDiagram.Segment (RayDiagram.drawWord x height)}
      (aLow : a.height < (seg g).height) (bLow : b.height < (seg g).height)
      (apart : ¬ ConnectedBelow ((seg g).height - 1) a b) :
      BelowTunnel (wall a) (wall b) ∨ BelowTunnel (wall b) (wall a) := by
    obtain ⟨i, rfl⟩ := seg.surjective a
    obtain ⟨j, rfl⟩ := seg.surjective b
    have ne {k : Gap word} (low : (seg k).height < (seg g).height) : k ≠ g :=
      fun eq => by subst k; exact lt_irrefl _ low
    simpa only [wallOf] using separate (ne aLow) (ne bLow) apart
  have several : ∃ a b : RayDiagram.Segment (RayDiagram.drawWord x height),
      a.height < (seg g).height ∧ b.height < (seg g).height ∧
      ¬ ConnectedBelow ((seg g).height - 1) a b := by
    obtain ⟨i, j, iNe, jNe, apart⟩ := multiple
    refine ⟨seg i, seg j, ?_, ?_, apart⟩
    · simpa only [level] using highest i iNe
    · simpa only [level] using highest j jNe
  have allWithin : ∀ s : RayDiagram.Segment (RayDiagram.drawWord x height), s.Within (seg g) := by
    rw [topEq]
    exact within
  intro i ne
  have enclosed := encloses_lower_of_separate_components checked allWithin wall ordered laminar
    respects split several (seg i) (fun eq => ne (seg.injective eq))
  simpa only [wallOf] using enclosed

open TunnelInsertion in
/-- With several disjoint lower layer blocks, the highest gap uses
outermost slots. Exposure for later joins is therefore decided by the
lower order, independently of the new wall coordinates. -/
theorem highest_gap_extension_with_exposure_iff_of_separated_components
    (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (noSeparator : ∀ j : Fin word.length, (word.get j).switchWalls = true →
      ¬ DiagramSeparator x (x (markerPoint j)))
    {g : Gap word} (highest : ∀ i, i ≠ g → height (gapRun word i) < height (gapRun word g))
    (multiple : ∃ i j : Gap word, i ≠ g ∧ j ≠ g ∧ ¬ SameLowerComponent order injective g i j)
    (old : PartialWallOrder first word.get (Finset.univ.erase g))
    (oldContains : ∀ {i k}, i ≠ g → k ≠ g →
      height (gapRun word i) < height (gapRun word k) → GapOverlap x i k →
        InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord k))
    (separate : ∀ {i j}, i ≠ g → j ≠ g → ¬ SameLowerComponent order injective g i j →
      BelowTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j) ∨
        BelowTunnel (coordinateInterval old.coord j) (coordinateInterval old.coord i))
    (ports : Set (Nat × Wall word.length)) :
    (∃ layout : TunnelWallOrder first word.get,
      RespectsTunnelNesting layout x height ∧
      SameComparisons (Finset.univ.erase g) (fun p => (layout.wallRank p).val) old.coord ∧
      ∀ parity p, (parity, p) ∈ ports → (PartialWallOrder.restrict layout Finset.univ).Exposed parity p) ↔
    OutermostExposure old g ports := by
  have absent : g ∉ (Finset.univ.erase g : Finset (Gap word)) := Finset.notMem_erase g _
  have turns := highest_column_enclosing_turns order absent highest
  have full : insert g (Finset.univ.erase g) = Finset.univ := Finset.insert_erase (Finset.mem_univ g)
  have active (p : Wall word.length) : p.2 ∈ insert g (Finset.univ.erase g) :=
    full.symm ▸ Finset.mem_univ p.2
  have outerIff := outermost_extension_with_exposure_iff old absent turns ports
    (fun {_ p} _ => active p)
  have retained {i : Gap word} (ne : i ≠ g) : i ∈ Finset.univ.erase g :=
    Finset.mem_erase.mpr ⟨ne, Finset.mem_univ i⟩
  constructor
  · rintro ⟨layout, contains, preserved, exposed⟩
    have layoutSeparate {i j : Gap word} (iNe : i ≠ g) (jNe : j ≠ g)
        (apart : ¬ SameLowerComponent order injective g i j) :
        BelowTunnel (wallInterval layout.wallRank i) (wallInterval layout.wallRank j) ∨
          BelowTunnel (wallInterval layout.wallRank j) (wallInterval layout.wallRank i) := by
      rcases separate iNe jNe apart with below | above
      · exact Or.inl ((preserved (p := (true, i)) (q := (false, j)) (retained iNe) (retained jNe)).mpr below)
      · exact Or.inr ((preserved (p := (true, j)) (q := (false, i)) (retained jNe) (retained iNe)).mpr above)
    have single := single_top_component_of_no_separator order injective stations checked noSeparator
    have enclosed := highest_gap_encloses_separate_components order injective checked single
      highest multiple layout contains layoutSeparate
    exact outerIff.mp ⟨PartialWallOrder.restrict layout _, preserved,
      fun i mem => enclosed i (Finset.mem_erase.mp mem).1,
      by simpa only [PartialWallOrder.Exposed, PartialWallOrder.restrict, full] using exposed⟩
  · intro exposed
    obtain ⟨extension, preserved, enclosed, require⟩ := outerIff.mpr exposed
    have kept : highestGapContacts x g ⊆ Finset.univ.erase g :=
      fun _ mem => retained (mem_highestGapContacts.mp mem).1
    apply (highest_gap_extension_iff_slots_with_exposure first order highest old oldContains ports).mpr
    exact (exists_extension_iff_slots_with_exposure old absent turns kept ports
      (fun {_ p} _ => active p)).mp ⟨extension, preserved, fun i mem => enclosed i (kept mem), require⟩

open TunnelInsertion in
/-- For several disjoint lower layer blocks, preserving a fixed lower order
is possible exactly when both walls of each incident port are exposed to
the new highest gap on the folded side of the turn. -/
theorem highest_gap_extension_iff_exposed_of_separated_components
    (first : Bool) (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (noSeparator : ∀ j : Fin word.length, (word.get j).switchWalls = true →
      ¬ DiagramSeparator x (x (markerPoint j)))
    {g : Gap word} (highest : ∀ i, i ≠ g → height (gapRun word i) < height (gapRun word g))
    (multiple : ∃ i j : Gap word, i ≠ g ∧ j ≠ g ∧ ¬ SameLowerComponent order injective g i j)
    (old : PartialWallOrder first word.get (Finset.univ.erase g))
    (oldContains : ∀ {i k}, i ≠ g → k ≠ g →
      height (gapRun word i) < height (gapRun word k) → GapOverlap x i k →
        InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord k))
    (separate : ∀ {i j}, i ≠ g → j ≠ g → ¬ SameLowerComponent order injective g i j →
      BelowTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j) ∨
        BelowTunnel (coordinateInterval old.coord j) (coordinateInterval old.coord i)) :
    (∃ layout : TunnelWallOrder first word.get,
      RespectsTunnelNesting layout x height ∧
      SameComparisons (Finset.univ.erase g) (fun p => (layout.wallRank p).val) old.coord) ↔
    (∀ j k : Fin word.length, IncidentCut (Finset.univ.erase g) g j →
      RetainedCut (Finset.univ.erase g) k → j.val % 2 = k.val % 2 →
      ∀ a b, let e := link word.get k b
        ¬ TunnelWallOrder.BetweenWalls
          (old.coord e.1) (old.coord e.2) (old.coord (a, portColumn g j))) := by
  have extensionIff := highest_gap_extension_with_exposure_iff_of_separated_components
    first order injective stations checked noSeparator highest multiple old oldContains separate ∅
  constructor
  · rintro ⟨layout, contains, preserved⟩ j k hj hk same a b
    exact (extensionIff.mp ⟨layout, contains, preserved, by simp⟩).1 j hj a k hk same.symm b
  · intro exposed
    obtain ⟨layout, contains, preserved, _⟩ := extensionIff.mpr
      ⟨fun j hj a k hk same b => exposed j k hj hk same.symm a b, by simp⟩
    exact ⟨layout, contains, preserved⟩

end MapFolding.ComponentAssembly
