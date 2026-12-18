import MapFolding.RayGeometry
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalFaces

/-! The faces of a checked ray diagram, read as regions in the complement of its drawing. -/

namespace MapFolding.RayFaces

open GluingCandidate RayParity RayGeometry Cslib.Complexity Graph

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- The original word path connects every vertex of the ray-contact graph. -/
theorem preconnected : (graph x height).induced.Preconnected := by
  let G := graph x height
  let point (i : Nat) (hi : i < word.length + 2) : {v // v ∈ G.vertices} :=
    ⟨i, List.mem_range.mpr hi⟩
  have fromZero : ∀ i (hi : i < word.length + 2), G.induced.Reachable (point 0 (by omega)) (point i hi) := by
    intro i
    induction i with
    | zero => intro; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have before : i < word.length + 2 := by omega
      obtain ⟨e, edge, _⟩ := path_at (x := x) (height := height) (i := i) (by omega)
      have adjacent : G.induced.Adj (point i before) (point (i + 1) hi) := by
        rw [induced_adj, toSimpleGraph_adj]
        exact ⟨Nat.ne_of_lt (Nat.lt_succ_self i), Or.inl (edge ▸ List.getElem_mem e.isLt)⟩
      exact (ih before).trans adjacent.reachable
  intro a b
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  exact (fromZero a (List.mem_range.mp ha)).symm.trans (fromZero b (List.mem_range.mp hb))

/-- The graph always has a path edge, including for the empty word. -/
theorem edges_ne_nil : (graph x height).edges ≠ [] := by
  obtain ⟨e, _, _⟩ := path_at (x := x) (height := height) (i := 0) (by omega)
  exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt e.isLt)

/-- Face orbits are precisely the connected regions of the complement. The
orbit of each dart lies on its right along every segment of the route. -/
theorem exists_face_equiv (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height)) :
    let hd := isPlanarDrawing_of_geometry order injective stations checked
    let D := hd.polygonalDrawing
    let r := hd.isEmbedding_polygonalDrawing.rotation
    ∃ faces : r.Face ≃ {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C},
      ∀ (d : Dart (graph x height)) (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (faces (Quotient.mk _ d)).val := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  exact hd.isEmbedding_polygonalDrawing.exists_face_equiv_complement
    hd.isEmbedding_polygonalDrawing.realizes_rotation incidence_declared preconnected edges_ne_nil

private def columnPoint (a t : ℝ) : ℂ := ⟨a, t⟩

private theorem continuous_columnPoint (a : ℝ) : Continuous (columnPoint a) := by
  change Continuous (fun t : ℝ => Complex.equivRealProdCLM.symm (a, t))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

private theorem open_column_preconnected (a low high : ℝ) :
    IsPreconnected {z : ℂ | z.re = a ∧ low < z.im ∧ z.im < high} := by
  have eq : {z : ℂ | z.re = a ∧ low < z.im ∧ z.im < high} =
      columnPoint a '' Set.Ioo low high := by
    ext ⟨re, im⟩
    constructor
    · rintro ⟨rfl, lo, hi⟩
      exact ⟨im, ⟨lo, hi⟩, rfl⟩
    · rintro ⟨t, ht, eq⟩
      rw [← eq]
      exact ⟨rfl, ht.1, ht.2⟩
  rw [eq]
  exact isPreconnected_Ioo.image _ (continuous_columnPoint a).continuousOn

private theorem horizontal_parameter {a b col : ℝ}
    (span : min a b < col ∧ col < max a b) (different : a ≠ b) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, t * (b - a) + a = col := by
  have den : b - a ≠ 0 := sub_ne_zero.mpr different.symm
  refine ⟨(col - a) / (b - a), ?_, ?_⟩
  · rcases lt_or_gt_of_ne different with right | left
    · rw [min_eq_left right.le, max_eq_right right.le] at span
      exact ⟨div_pos (sub_pos.mpr span.1) (sub_pos.mpr right),
        (div_lt_iff₀ (sub_pos.mpr right)).mpr (by linarith [span.2])⟩
    · rw [min_eq_right left.le, max_eq_left left.le] at span
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr span.2) (sub_neg.mpr left),
        (div_lt_iff_of_neg (sub_neg.mpr left)).mpr (by linarith [span.1])⟩
  · rw [div_mul_cancel₀ _ den, sub_add_cancel]

/-- A clear vertical interval incident to the interior of a horizontal
segment lies in the face on that side of the segment. -/
theorem component_eq_of_horizontal {G : Cslib.Complexity.Graph} {D : PolygonalDrawing G}
    {i : D.SegmentIndex} {a b level col low high sign : ℝ} {face : Set ℂ}
    (first : D.segmentStart i = ⟨a, level⟩) (last : D.segmentFinish i = ⟨b, level⟩)
    (span : min a b < col ∧ col < max a b)
    (orientation : (level = high ∧ sign * (b - a) < 0) ∨
      (level = low ∧ 0 < sign * (b - a)))
    (side : D.IsSegmentSideComponent i sign face)
    (clear : ∀ z : ℂ, z.re = col → low < z.im → z.im < high → z ∉ D.support)
    {q : ℂ} (qx : q.re = col) (qlo : low < q.im) (qhi : q.im < high) :
    connectedComponentIn D.supportᶜ q = face := by
  have different : a ≠ b := by
    intro eq
    simp [eq] at orientation
  obtain ⟨t, ht, xt⟩ := horizontal_parameter span different
  have evalAt : (D.route i.edge).eval i.segment t = columnPoint col level := by
    change AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) t = _
    rw [first, last, AffineMap.lineMap_apply_module']
    exact Complex.ext (by simpa [columnPoint] using xt) (by simp [columnPoint])
  obtain ⟨ε, hε, incident⟩ := side.2 t ht
  let δ := min (ε / 2) ((high - low) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have δlt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have δwidth : δ < high - low := (min_le_right _ _).trans_lt (by linarith)
  have near (y : ℝ) (hy : |y - level| < ε) :
      columnPoint col y ∈ Metric.ball ((D.route i.edge).eval i.segment t) ε := by
    rw [evalAt, Metric.mem_ball]
    change dist (Complex.mk col y) (Complex.mk col level) < ε
    simpa [Complex.dist_mk, Real.sqrt_sq_eq_abs] using hy
  have asReal : D.segmentFinish i - D.segmentStart i = ((b - a : ℝ) : ℂ) := by
    rw [first, last]
    exact Complex.ext (by simp) (by simp)
  have sideValue (y : ℝ) : D.segmentSide i (columnPoint col y) = (y - level) / (b - a) := by
    rw [PolygonalDrawing.segmentSide, asReal, Complex.div_ofReal_im, first]
    rfl
  obtain ⟨y, ylo, yhi, close, signAt⟩ : ∃ y, low < y ∧ y < high ∧ |y - level| < ε ∧
      0 < D.segmentSide i (columnPoint col y) * sign := by
    rcases orientation with ⟨eq, oriented⟩ | ⟨eq, oriented⟩
    · refine ⟨level - δ, by linarith, by linarith, ?_, ?_⟩
      · simpa [abs_of_pos hδ] using δlt
      · rw [sideValue, show level - δ - level = -δ by ring]
        rcases mul_neg_iff.mp oriented with ⟨ps, nd⟩ | ⟨ns, pd⟩
        · exact mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos hδ) nd) ps
        · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) pd) ns
    · refine ⟨level + δ, by linarith, by linarith, ?_, ?_⟩
      · simpa [abs_of_pos hδ] using δlt
      · rw [sideValue, show level + δ - level = δ by ring]
        rcases mul_pos_iff.mp oriented with ⟨ps, pd⟩ | ⟨ns, nd⟩
        · exact mul_pos (div_pos hδ pd) ps
        · exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hδ nd) ns
  let w := columnPoint col y
  have faceAt := incident w ⟨near y close, clear w rfl ylo yhi⟩ signAt
  have same := (open_column_preconnected col low high).subset_connectedComponentIn
    (x := w) (F := D.supportᶜ) ⟨rfl, ylo, yhi⟩ (fun z hz => clear z hz.1 hz.2.1 hz.2.2)
    (show q ∈ {z : ℂ | z.re = col ∧ low < z.im ∧ z.im < high} from ⟨qx, qlo, qhi⟩)
  exact (connectedComponentIn_eq same).symm.trans faceAt

/-- The exterior component is the region containing the point immediately
below the origin. -/
noncomputable def exteriorRegion {G : Cslib.Complexity.Graph} (D : PolygonalDrawing G) : Set ℂ :=
  connectedComponentIn D.supportᶜ ⟨0, -1⟩

private theorem below_axis_component {G : Cslib.Complexity.Graph} {D : PolygonalDrawing G}
    (nonnegative : ∀ z ∈ D.support, 0 ≤ z.im) {z : ℂ} (below : z.im < 0) :
    connectedComponentIn D.supportᶜ z = exteriorRegion D := by
  have inside : {p : ℂ | p.im < 0} ⊆ D.supportᶜ :=
    fun p hp hmem => (not_lt_of_ge (nonnegative p hmem)) hp
  have convex : Convex ℝ {p : ℂ | p.im < 0} := convex_halfSpace_lt Complex.imLm.isLinear 0
  have h : (⟨0, -1⟩ : ℂ) ∈ connectedComponentIn D.supportᶜ z :=
    convex.isPreconnected.subset_connectedComponentIn below inside (by norm_num)
  exact connectedComponentIn_eq h

private theorem above_drawing_component {G : Cslib.Complexity.Graph} {D : PolygonalDrawing G}
    (reNonnegative : ∀ z ∈ D.support, 0 ≤ z.re)
    (imNonnegative : ∀ z ∈ D.support, 0 ≤ z.im)
    {bound : ℝ} (bounded : ∀ z ∈ D.support, z.im ≤ bound) {z : ℂ} (above : bound < z.im) :
    connectedComponentIn D.supportᶜ z = exteriorRegion D := by
  let w : ℂ := ⟨-1, z.im⟩
  let p : ℂ := ⟨-1, -1⟩
  have upper : {u : ℂ | bound < u.im} ⊆ D.supportᶜ :=
    fun u h hu => (not_lt_of_ge (bounded u hu)) h
  have left : {u : ℂ | u.re < 0} ⊆ D.supportᶜ :=
    fun u h hu => (not_lt_of_ge (reNonnegative u hu)) h
  have upperConvex : Convex ℝ {u : ℂ | bound < u.im} := convex_halfSpace_gt Complex.imLm.isLinear bound
  have leftConvex : Convex ℝ {u : ℂ | u.re < 0} := convex_halfSpace_lt Complex.reLm.isLinear 0
  have hw : w ∈ connectedComponentIn D.supportᶜ z :=
    upperConvex.isPreconnected.subset_connectedComponentIn above upper above
  have hp : p ∈ connectedComponentIn D.supportᶜ w :=
    leftConvex.isPreconnected.subset_connectedComponentIn (by norm_num [w]) left (by norm_num [p])
  exact (connectedComponentIn_eq hw).trans <| (connectedComponentIn_eq hp).trans
    (below_axis_component imNonnegative (by norm_num [p]))

private theorem half_integer_ne_nat (k n : Nat) : (k : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro eq
  have lo : k < n := by exact_mod_cast (show (k : ℝ) < n by linarith)
  have hi : n < k + 1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 by linarith)
  omega

private theorem run_bounds_at_half_integer {a b k : Nat}
    (left : (a : ℝ) ≤ (k : ℝ) + 1 / 2) (right : (k : ℝ) + 1 / 2 ≤ (b : ℝ)) :
    a ≤ k ∧ k < b := by
  constructor
  · by_contra! reverse
    have bound : (k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast reverse
    linarith
  · by_contra! reverse
    have bound : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr reverse
    linarith

private theorem half_integer_gap (order : RayDiagram.WordDrawingOrder x height)
    {g : Fin (word.length + 1)} {k : Nat}
    (lo : x (gapLeft word g) ≤ k) (hi : k < x (gapRight word g)) :
    let col : ℝ := (k : ℝ) + 1 / 2
    (min (x g.castSucc : ℝ) (x g.succ : ℝ) < col ∧
      col < max (x g.castSucc : ℝ) (x g.succ : ℝ)) ∧
    (if goingRight word g.val then (-1 : ℝ) else 1) *
      ((x g.succ : ℝ) - (x g.castSucc : ℝ)) < 0 := by
  let col := (k : ℝ) + 1 / 2
  have xlo : (x (gapLeft word g) : ℝ) < col := by
    have h : (x (gapLeft word g) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr lo
    dsimp [col]
    linarith
  have xhi : col < (x (gapRight word g) : ℝ) := by
    have h : (k : ℝ) + 1 ≤ (x (gapRight word g) : ℝ) := by exact_mod_cast hi
    dsimp [col]
    linarith
  have gap := order.gaps g
  refine ⟨?_, ?_⟩
  · cases dir : goingRight word g.val
    · simp [gapLeft, gapRight, dir] at xlo xhi
      have h : (x g.succ : ℝ) ≤ (x g.castSucc : ℝ) := (xlo.trans xhi).le
      simpa [col, min_eq_right h, max_eq_left h] using And.intro xlo xhi
    · simp [gapLeft, gapRight, dir] at xlo xhi
      have h : (x g.castSucc : ℝ) ≤ (x g.succ : ℝ) := (xlo.trans xhi).le
      simpa [col, min_eq_left h, max_eq_right h] using And.intro xlo xhi
  · cases dir : goingRight word g.val
    · simp [gapLeft, gapRight, dir] at gap
      simpa [dir, sub_neg] using gap
    · simp [gapLeft, gapRight, dir] at gap
      simpa [dir, sub_pos] using gap

/-- Every horizontal gap bounding a nonexterior face from above is covered
by lower runs across its entire width. -/
theorem constrained_of_nonexterior (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {g : Fin (word.length + 1)} {e : Fin (graph x height).edges.length} (index : e.val = g.val)
    {face : Set ℂ} (bounded : face ≠ exteriorRegion hd.polygonalDrawing)
    (side : ∀ i : Fin (hd.polygonalDrawing.route e).segments,
      hd.polygonalDrawing.IsSegmentSideComponent ⟨e, i⟩ (if goingRight word g.val then -1 else 1) face)
    {r : RayDiagram.Run} (level_eq : r.height = height (gapRun word g)) :
    RayDiagram.constrained (RayDiagram.drawWord x height) r (x (gapLeft word g)) (x (gapRight word g)) = true := by
  apply (RayDiagram.constrained_iff _ _ _ _).mpr
  intro k lo hi
  by_contra absent
  let col := (k : ℝ) + 1 / 2
  let level := (height (gapRun word g) : ℝ)
  let D := hd.polygonalDrawing
  have clear : ∀ z : ℂ, z.re = col → -2 < z.im → z.im < level → z ∉ D.support := by
    intro z zx _ lower mem
    obtain ⟨s, smem, h, xl, xr⟩ := run_of_support_off_grid order injective stations hd mem
      (fun n => zx ▸ half_integer_ne_nat k n)
    apply absent
    rw [h] at lower
    have below : s.height < r.height := by
      rw [level_eq]
      dsimp [level] at lower
      exact_mod_cast lower
    rw [zx] at xl xr
    have bounds := run_bounds_at_half_integer xl xr
    exact ⟨s, smem, below, bounds.1, bounds.2⟩
  obtain ⟨span, orientation⟩ := half_integer_gap order lo hi
  obtain ⟨i, first, last⟩ := polygonal_path_segment order injective stations hd index
  let q : ℂ := ⟨col, -1⟩
  have faceAt := component_eq_of_horizontal first last span (.inl ⟨rfl, orientation⟩) (side i) clear
    (q := q) rfl (by norm_num [q]) (by dsimp [q, level]; linarith [Nat.cast_nonneg (α := ℝ) (height (gapRun word g))])
  have outside := below_axis_component (D := D) (fun z hz => support_im_nonneg order injective stations hd hz)
    (z := q) (by norm_num [q])
  exact bounded (faceAt.symm.trans outside)

private theorem visible_column_clear (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {lower upper : RayDiagram.Run} {marker k : Nat}
    (visible : RayDiagram.visible (RayDiagram.drawWord x height) lower upper marker = true)
    (neighbor : marker = k ∨ marker = k + 1) {z : ℂ}
    (column : z.re = (k : ℝ) + 1 / 2) (above : (lower.height : ℝ) < z.im)
    (below : z.im < (upper.height : ℝ)) : z ∉ hd.polygonalDrawing.support := by
  intro mem
  obtain ⟨s, smem, level, lo, hi⟩ := run_of_support_off_grid order injective stations hd mem
    (fun n => column ▸ half_integer_ne_nat k n)
  rw [level] at above below
  rw [column] at lo hi
  obtain ⟨sl, sr⟩ := run_bounds_at_half_integer lo hi
  have cover : s.covers marker = true := by
    have a : s.left ≤ marker := by omega
    have b : marker ≤ s.right := by omega
    simp [RayDiagram.Run.covers, a, b]
  have loY : lower.height < s.height := by exact_mod_cast above
  have hiY : s.height < upper.height := by exact_mod_cast below
  have mid : ((RayDiagram.drawWord x height).any fun r =>
      lower.height < r.height && r.height < upper.height && r.covers marker) = true :=
    List.any_eq_true.mpr ⟨s, smem, by simp [loY, hiY, cover]⟩
  simp [RayDiagram.visible, mid] at visible

/-- A visible ray marker and the interior of its ceiling segment border the
same region. The floor gap can be either of the marker's adjacent gaps. -/
theorem same_face_of_visible (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {lower upper : RayDiagram.Run} {marker : Nat}
    (visible : RayDiagram.visible (RayDiagram.drawWord x height) lower upper marker = true)
    {floor ceil : Fin (word.length + 1)}
    (atFloor : marker = x (gapLeft word floor) ∨ marker = x (gapRight word floor))
    (insideCeil : x (gapLeft word ceil) < marker ∧ marker < x (gapRight word ceil))
    (lowerHeight : height (gapRun word floor) = lower.height)
    (upperHeight : height (gapRun word ceil) = upper.height)
    {e f : Fin (graph x height).edges.length} (eIndex : e.val = floor.val) (fIndex : f.val = ceil.val)
    {floorFace ceilFace : Set ℂ}
    (onFloor : ∀ i : Fin (hd.polygonalDrawing.route e).segments,
      hd.polygonalDrawing.IsSegmentSideComponent ⟨e, i⟩ (if goingRight word floor.val then 1 else -1) floorFace)
    (onCeil : ∀ i : Fin (hd.polygonalDrawing.route f).segments,
      hd.polygonalDrawing.IsSegmentSideComponent ⟨f, i⟩ (if goingRight word ceil.val then -1 else 1) ceilFace) :
    floorFace = ceilFace := by
  have positive := order.gaps floor
  obtain ⟨k, neighbor, floorL, floorR, ceilL, ceilR⟩ :
      ∃ k, (marker = k ∨ marker = k + 1) ∧
        x (gapLeft word floor) ≤ k ∧ k < x (gapRight word floor) ∧
        x (gapLeft word ceil) ≤ k ∧ k < x (gapRight word ceil) := by
    rcases atFloor with left | right
    · exact ⟨marker, Or.inl rfl, by omega, by omega, insideCeil.1.le, insideCeil.2⟩
    · exact ⟨marker - 1, Or.inr (by omega), by omega, by omega, by omega, by omega⟩
  obtain ⟨floorSpan, belowFloor⟩ := half_integer_gap order floorL floorR
  obtain ⟨ceilSpan, belowCeil⟩ := half_integer_gap order ceilL ceilR
  have aboveFloor : 0 < (if goingRight word floor.val then (1 : ℝ) else -1) *
      ((x floor.succ : ℝ) - (x floor.castSucc : ℝ)) := by
    have opposite : (if goingRight word floor.val then (1 : ℝ) else -1) =
        -(if goingRight word floor.val then (-1 : ℝ) else 1) := by
      cases dir : goingRight word floor.val <;> norm_num [dir]
    rw [opposite, neg_mul]
    exact neg_pos.mpr belowFloor
  obtain ⟨i, iStart, iFinish⟩ := polygonal_path_segment order injective stations hd eIndex
  obtain ⟨j, jStart, jFinish⟩ := polygonal_path_segment order injective stations hd fIndex
  rw [lowerHeight] at iStart iFinish
  rw [upperHeight] at jStart jFinish
  have lowerUpper : (lower.height : ℝ) < (upper.height : ℝ) := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp visible).1).1
    exact_mod_cast of_decide_eq_true h
  let q : ℂ := ⟨(k : ℝ) + 1 / 2, ((lower.height : ℝ) + (upper.height : ℝ)) / 2⟩
  have qlo : (lower.height : ℝ) < q.im := by dsimp [q]; linarith
  have qhi : q.im < (upper.height : ℝ) := by dsimp [q]; linarith
  have clear := fun z zx za zb => visible_column_clear order injective stations hd visible neighbor (z := z) zx za zb
  have fromFloor := component_eq_of_horizontal iStart iFinish floorSpan (.inr ⟨rfl, aboveFloor⟩)
    (onFloor i) clear (q := q) rfl qlo qhi
  have fromCeil := component_eq_of_horizontal jStart jFinish ceilSpan (.inl ⟨rfl, belowCeil⟩)
    (onCeil j) clear (q := q) rfl qlo qhi
  exact fromFloor.symm.trans fromCeil

/-- A visible marker strictly inside its ceiling gap has no ray-contact
edge going upward. -/
theorem not_contact_above_of_visible (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} {lower : RayDiagram.Run}
    (ceiling : RayDiagram.Segment (RayDiagram.drawWord x height))
    (level : lower.height = height (gapRun word j.castSucc))
    (inside : ceiling.left < x (markerPoint j) ∧ x (markerPoint j) < ceiling.right)
    (visible : RayDiagram.visible (RayDiagram.drawWord x height) lower ceiling.run (x (markerPoint j)) = true)
    (top : Fin word.length) : ¬ Contact x height top j := by
  intro contact
  have above := contact.1.2.2.1
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay top).symm.trans contact.1.1)
  obtain ⟨r, hr, y, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  have xx := contact.1.2.2.2
  rcases lt_trichotomy r.height ceiling.run.height with lowerTop | same | upperTop
  · have h : lower.height < r.height := by rw [level, y]; exact above
    have cover : r.covers (x (markerPoint j)) = true := by
      rw [← xx]
      have point : x (markerPoint top) ∈ r.points :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mark))
      have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r hr
      obtain ⟨left, right⟩ := r.point_between_edges ordered point
      simp [RayDiagram.Run.covers, left, right]
    have bad : ((RayDiagram.drawWord x height).any fun s => lower.height < s.height &&
        s.height < ceiling.run.height && s.covers (x (markerPoint j))) = true :=
      List.any_eq_true.mpr ⟨r, hr, by simp [h, lowerTop, cover]⟩
    simp [RayDiagram.visible, bad] at visible
  · have eq := RayDiagram.drawWord_run_eq_of_height injective hr ceiling.runMem same
    rw [eq, xx] at mark
    have point : x (markerPoint j) ∈ ceiling.run.points :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mark))
    have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 ceiling.run ceiling.runMem
    exact ceiling.run.no_point_inside_segment ordered ceiling.segmentMem point inside
  · have covers := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp visible).1).2
    have below := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp visible).1).1
    have clear := contact_clear order matched contact ceiling.runMem (y ▸ upperTop) (level ▸ below)
    rw [xx, covers] at clear
    contradiction

private theorem contact_below_of_aligned {j b : Fin word.length} (aligned : Aligned x height j b) :
    ∃ k, Contact x height j k := by
  classical
  let gap (k : Fin word.length) := height (gapRun word j.castSucc) - height (gapRun word k.castSucc)
  have existsGap : ∃ n, ∃ k, Aligned x height j k ∧ gap k = n := ⟨gap b, b, aligned, rfl⟩
  obtain ⟨k, a, dist⟩ := Nat.find_spec existsGap
  refine ⟨k, a, ?_⟩
  rintro ⟨m, above, below⟩
  have minimal := Nat.find_min' existsGap ⟨m, above, rfl⟩
  have yk := a.2.2.1
  have ym := below.2.2.1
  dsimp [gap] at dist minimal
  omega

/-- A matching ray with a covering lower run has a downward contact. -/
theorem contact_below_of_covering (order : RayDiagram.WordDrawingOrder x height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {lower : RayDiagram.Run} (mem : lower ∈ RayDiagram.drawWord x height)
    (below : lower.height < height (gapRun word j.castSucc))
    (covers : lower.covers (x (markerPoint j)) = true) :
    ∃ b, Contact x height j b := by
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨top, ht, topY, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  have matchedMark := RayDiagram.match_of_matchingRays matched ht mem mark (topY ▸ below) covers
  obtain ⟨b, c, atB, bottomY, eq⟩ := RayDiagram.drawWord_mark_origin_of_order order mem matchedMark
  have bRay : (word.get b).switchWalls = true := by
    rw [switchWalls_eq_isRay, show toRay (word.get b) = some c from atB]
    rfl
  exact contact_below_of_aligned ⟨ray, bRay, bottomY ▸ below, congrArg Prod.fst eq⟩

/-- When a ray has no upward contact, its first covering upper run meets
the ray's abscissa strictly inside a ceiling segment. -/
theorem visible_ceiling_of_covering (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (noContact : ∀ top, ¬ Contact x height top j)
    (covering : ∃ upper ∈ RayDiagram.drawWord x height,
      height (gapRun word j.castSucc) < upper.height ∧ upper.covers (x (markerPoint j)) = true) :
    ∃ (ceiling : RayDiagram.Segment (RayDiagram.drawWord x height)) (lower : RayDiagram.Run)
      (color : RayMatching.Ray),
      lower ∈ RayDiagram.drawWord x height ∧ (x (markerPoint j), color) ∈ lower.marks ∧
      lower.height = height (gapRun word j.castSucc) ∧
      ceiling.left < x (markerPoint j) ∧ x (markerPoint j) < ceiling.right ∧
      RayDiagram.visible (RayDiagram.drawWord x height) lower ceiling.run (x (markerPoint j)) = true := by
  classical
  let X := x (markerPoint j)
  let y := height (gapRun word j.castSucc)
  let coversAbove (r : RayDiagram.Run) := r ∈ RayDiagram.drawWord x height ∧ y < r.height ∧ r.covers X = true
  have someHeight : ∃ n, ∃ r, coversAbove r ∧ r.height = n := by
    obtain ⟨r, h⟩ := covering
    exact ⟨r.height, r, h, rfl⟩
  obtain ⟨upper, ⟨umem, above, cover⟩, minHeight⟩ := Nat.find_spec someHeight
  have noMiddle (r : RayDiagram.Run) (mem : r ∈ RayDiagram.drawWord x height)
      (higher : y < r.height) (below : r.height < upper.height) (cov : r.covers X = true) : False :=
    (not_lt_of_ge (minHeight ▸ Nat.find_min' someHeight ⟨r, ⟨mem, higher, cov⟩, rfl⟩)) below
  have notStation := markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
  have noPoint : X ∉ upper.points := by
    intro point
    rcases List.mem_cons.mp point with start | rest
    · obtain ⟨g, _, eq, _⟩ := RayDiagram.drawWord_run_endpoints umem
      exact notStation (stations (firstRunGap_isStation g) (eq.symm.trans start.symm) ▸ firstRunGap_isStation g)
    · rcases List.mem_append.mp rest with mark | finish
      · obtain ⟨m, hmark, atX⟩ := List.mem_map.mp mark
        obtain ⟨top, c, read, uY, eq⟩ := RayDiagram.drawWord_mark_origin_of_order order umem hmark
        have topRay : (word.get top).switchWalls = true := by
          rw [switchWalls_eq_isRay, show toRay (word.get top) = some c from read]
          rfl
        have sameX := (congrArg Prod.fst eq).symm.trans atX
        apply noContact top
        refine ⟨⟨topRay, ray, uY ▸ above, sameX⟩, ?_⟩
        rintro ⟨middle, high, low⟩
        obtain ⟨d, getD⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay middle).symm.trans low.1)
        obtain ⟨r, mem, my, mMark⟩ := RayDiagram.drawWord_mark_of_order order getD
        have rCov : r.covers X = true := by
          have point : X ∈ r.points := by
            change x (markerPoint j) ∈ r.points
            rw [← low.2.2.2]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mMark))
          have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem
          obtain ⟨l, u⟩ := r.point_between_edges ordered point
          simp [RayDiagram.Run.covers, l, u]
        exact noMiddle r mem (my ▸ low.2.2.1) (by rw [my, uY]; exact high.2.2.1) rCov
      · obtain ⟨g, _, _, eq⟩ := RayDiagram.drawWord_run_endpoints umem
        exact notStation (stations (lastRunGap_isStation g)
          (eq.symm.trans (List.mem_singleton.mp finish).symm) ▸ lastRunGap_isStation g)
  obtain ⟨base, baseY, left, right⟩ := RayDiagram.drawWord_run_span_of_gaps order.gaps umem
  simp only [RayDiagram.Run.covers, Bool.and_eq_true] at cover
  obtain ⟨g, same, gl, gr⟩ := covered_run_has_ordered_gap order.gaps base
    ⟨left ▸ of_decide_eq_true cover.1, right ▸ of_decide_eq_true cover.2⟩
  have level := baseY.trans (congrArg height same).symm
  obtain ⟨lo, hi⟩ := run_endpoints_eq same
  have segment := DiagramSeparator.gap_segment order injective umem level
    (left.trans (congrArg (fun p => x p.val) lo).symm)
    (right.trans (congrArg (fun p => x p.val) hi).symm)
  obtain ⟨pointL, pointR⟩ := RayDiagram.Run.segment_endpoints_mem segment
  let ceiling : RayDiagram.Segment (RayDiagram.drawWord x height) :=
    ⟨upper, x (gapLeft word g), x (gapRight word g), umem, segment⟩
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨lower, lmem, ly, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  have noIntervening :
      ((RayDiagram.drawWord x height).any fun r =>
        lower.height < r.height && r.height < upper.height && r.covers X) = false := by
    apply Bool.eq_false_iff.mpr
    intro existsMiddle
    obtain ⟨r, mem, cond⟩ := List.any_eq_true.mp existsMiddle
    have bounds := Bool.and_eq_true_iff.mp cond
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp bounds.1
    have aboveLower : lower.height < r.height := of_decide_eq_true a
    have yl : lower.height = y := ly
    exact noMiddle r mem (yl ▸ aboveLower) (of_decide_eq_true b) bounds.2
  have insideL : x (gapLeft word g) < X := lt_of_le_of_ne gl (fun h => noPoint (h ▸ pointL))
  have insideR : X < x (gapRight word g) := lt_of_le_of_ne gr (fun h => noPoint (h.symm ▸ pointR))
  refine ⟨ceiling, lower, color, lmem, mark, ly, insideL, insideR, ?_⟩
  have higher : lower.height < upper.height := ly.symm ▸ above
  have covers : upper.covers X = true := Bool.and_eq_true_iff.mpr cover
  change RayDiagram.visible (RayDiagram.drawWord x height) lower upper X = true
  simp [RayDiagram.visible, higher, covers, noIntervening]

section FaceRegions

variable (order : RayDiagram.WordDrawingOrder x height)
variable (injective : Function.Injective height)
variable (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
variable (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))

/-- The orbit of each dart corresponds to a unique complement region. -/
noncomputable def faceEquiv :
    let hd := isPlanarDrawing_of_geometry order injective stations checked
    let D := hd.polygonalDrawing
    hd.isEmbedding_polygonalDrawing.rotation.Face ≃
      {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
  Classical.choose (exists_face_equiv order injective stations checked)

/-- The orbit-to-region equivalence selects the right side of every dart. -/
theorem faceEquiv_side :
    let hd := isPlanarDrawing_of_geometry order injective stations checked
    let D := hd.polygonalDrawing
    ∀ (d : Dart (graph x height)) (i : Fin (D.route d.1).segments),
      D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1)
        ((faceEquiv order injective stations checked) (Quotient.mk _ d)).val :=
  Classical.choose_spec (exists_face_equiv order injective stations checked)

/-- The unique face containing the region below the horizontal axis. -/
noncomputable def exteriorFace :
    (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.Face :=
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  (faceEquiv order injective stations checked).symm
    ⟨exteriorRegion hd.polygonalDrawing, ⟨⟨0, -1⟩,
      fun h => (not_lt_of_ge (support_im_nonneg order injective stations hd h)) (by norm_num), rfl⟩⟩

/-- A gap on the ceiling of a nonexterior orbit satisfies the coverage check. -/
theorem ceiling_constrained {g : Fin (word.length + 1)}
    (bounded : Quotient.mk _ (ceilingDart x height g) ≠ exteriorFace order injective stations checked)
    {r : RayDiagram.Run} (h : r.height = height (gapRun word g)) :
    RayDiagram.constrained (RayDiagram.drawWord x height) r (x (gapLeft word g)) (x (gapRight word g)) = true := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let face := (faceEquiv order injective stations checked) (Quotient.mk _ (ceilingDart x height g))
  have notExterior : face.val ≠ exteriorRegion hd.polygonalDrawing := by
    intro eq
    apply bounded
    apply (faceEquiv order injective stations checked).injective
    unfold exteriorFace
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext eq
  apply constrained_of_nonexterior order injective stations hd
    (e := (ceilingDart x height g).1) rfl notExterior _ h
  intro i
  have side := faceEquiv_side order injective stations checked (ceilingDart x height g) i
  have sign : (if (ceilingDart x height g).2 then (1 : ℝ) else -1) =
      (if goingRight word g.val then (-1 : ℝ) else 1) := by
    cases dir : goingRight word g.val <;> simp [ceilingDart, gapDart, dir]
  rw [sign] at side
  exact side

/-- A floor gap of a nonexterior face has a covering upper run at its
left endpoint. A clear upward column would reach the exterior. -/
theorem covering_above_floor {g : Fin (word.length + 1)}
    (bounded : Quotient.mk _ (floorDart x height g) ≠ exteriorFace order injective stations checked) :
    ∃ upper ∈ RayDiagram.drawWord x height,
      height (gapRun word g) < upper.height ∧ upper.covers (x (gapLeft word g)) = true := by
  by_contra none
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let D := hd.polygonalDrawing
  let k := x (gapLeft word g)
  let col := (k : ℝ) + 1 / 2
  let level := (height (gapRun word g) : ℝ)
  let face := (faceEquiv order injective stations checked) (Quotient.mk _ (floorDart x height g))
  have notExterior : face.val ≠ exteriorRegion D := by
    intro eq
    apply bounded
    apply (faceEquiv order injective stations checked).injective
    unfold exteriorFace
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext eq
  obtain ⟨B, high⟩ : BddAbove (Complex.im '' D.support) :=
    D.isCompact_support.bddAbove_image Complex.continuous_im.continuousOn
  have bound (z : ℂ) (mem : z ∈ D.support) : z.im ≤ B := high (Set.mem_image_of_mem _ mem)
  let middle := max B level + 1
  have midAbove : B < middle := by dsimp [middle]; linarith [le_max_left B level]
  have midLevel : level < middle := by dsimp [middle]; linarith [le_max_right B level]
  have clear : ∀ z : ℂ, z.re = col → level < z.im → z.im < middle + 1 → z ∉ D.support := by
    intro z zx above _ mem
    obtain ⟨upper, humem, uh, lo, hi⟩ := run_of_support_off_grid order injective stations hd mem
      (fun n => zx ▸ half_integer_ne_nat k n)
    rw [zx] at lo hi
    obtain ⟨left, right⟩ := run_bounds_at_half_integer lo hi
    apply none
    have taller : height (gapRun word g) < upper.height := by
      rw [uh] at above
      dsimp [level] at above
      exact_mod_cast above
    refine ⟨upper, humem, taller, ?_⟩
    change upper.covers k = true
    simp [RayDiagram.Run.covers, left, right.le]
  obtain ⟨span, orientation⟩ := half_integer_gap order (g := g) (k := k) (by rfl) (order.gaps g)
  have aboveOrientation : 0 < (if goingRight word g.val then (1 : ℝ) else -1) *
      ((x g.succ : ℝ) - (x g.castSucc : ℝ)) := by
    have opposite : (if goingRight word g.val then (1 : ℝ) else -1) =
        -(if goingRight word g.val then (-1 : ℝ) else 1) := by
      cases dir : goingRight word g.val <;> norm_num [dir]
    rw [opposite, neg_mul]
    exact neg_pos.mpr orientation
  let e := floorDart x height g
  obtain ⟨i, first, last⟩ := polygonal_path_segment order injective stations hd (e := e.1) (g := g) rfl
  let q : ℂ := ⟨col, middle⟩
  have faceAt := component_eq_of_horizontal first last span (.inr ⟨rfl, aboveOrientation⟩)
    (faceEquiv_side order injective stations checked e i) clear (q := q) rfl midLevel (by dsimp [q]; linarith)
  have outside := above_drawing_component (D := D)
    (fun z hz => support_re_nonneg order injective stations hd hz)
    (fun z hz => support_im_nonneg order injective stations hd hz) bound (z := q) midAbove
  exact notExterior (faceAt.symm.trans outside)

/-- A straight event on any nonexterior face is westward at a ray with
no upward contact. An eastward event would require a lower run by ceiling
coverage, and hence a downward contact by matching. -/
theorem bounded_straightEvent_at_ray {d : Dart (graph x height)}
    (straight : straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation d = true)
    (bounded : Quotient.mk _ d ≠ exteriorFace order injective stations checked) :
    ∃ j : Fin word.length, (word.get j).switchWalls = true ∧
      d = floorIncoming x height j ∧ ∀ top, ¬ Contact x height top j := by
  obtain ⟨j, ray, floor | ceiling⟩ := straightEvent_at_ray order injective stations checked straight
  · exact ⟨j, ray, floor⟩
  · exfalso
    let g := leftTunnelColumn word j
    have boundedCeil : Quotient.mk _ (ceilingDart x height g) ≠ exteriorFace order injective stations checked :=
      ceiling.1 ▸ bounded
    obtain ⟨r, _, level, _, _⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
    have covered := ceiling_constrained order injective stations checked boundedCeil level
    have check := (RayDiagram.constrained_iff _ _ _ _).mp covered
    have endpoint : gapRight word g = markerPoint j := (adjacent_ray_gaps j ray).1
    have gap := order.gaps g
    let k := x (markerPoint j) - 1
    rw [endpoint] at gap check
    have kl : x (gapLeft word g) ≤ k := by dsimp [k]; omega
    have kr : k < x (markerPoint j) := by dsimp [k]; omega
    obtain ⟨lower, mem, low, left, right⟩ := check k kl kr
    have lowAt : lower.height < height (gapRun word j.castSucc) := by
      rw [level] at low
      change lower.height < height (gapRun word (leftTunnelColumn word j)) at low
      rwa [(adjacent_ray_runs j ray).1] at low
    have covers : lower.covers (x (markerPoint j)) = true := by
      have hleft := left.trans kr.le
      have hright : x (markerPoint j) ≤ lower.right := by dsimp [k] at right; omega
      simp [RayDiagram.Run.covers, hleft, hright]
    have matched := checked.2
    obtain ⟨b, contact⟩ := contact_below_of_covering order matched ray mem lowAt covers
    exact ceiling.2 b contact

/-- A ray with a visible ceiling above it borders the same face as the
ceiling gap. -/
theorem floor_face_eq_visible_ceiling {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {g : Fin (word.length + 1)} {lower upper : RayDiagram.Run}
    (lowerAt : lower.height = height (gapRun word j.castSucc))
    (upperAt : upper.height = height (gapRun word g))
    (insideCeil : x (gapLeft word g) < x (markerPoint j) ∧ x (markerPoint j) < x (gapRight word g))
    (visible : RayDiagram.visible (RayDiagram.drawWord x height) lower upper (x (markerPoint j)) = true) :
    (Quotient.mk _ (floorDart x height j.succ) :
      (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.Face) =
      Quotient.mk _ (ceilingDart x height g) := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let e := floorDart x height j.succ
  let f := ceilingDart x height g
  let regions := faceEquiv order injective stations checked
  apply regions.injective
  apply Subtype.ext
  have lowerLevel := lowerAt.trans (congrArg height (ray_same_run j ray))
  have atFloor : x (markerPoint j) = x (gapLeft word j.succ) ∨
      x (markerPoint j) = x (gapRight word j.succ) := by
    cases dir : goingRight word j.succ.val
    · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr rfl
    · simp only [gapLeft, gapRight, dir, ↓reduceIte]
      exact Or.inl rfl
  apply same_face_of_visible order injective stations hd visible atFloor insideCeil
    lowerLevel.symm upperAt.symm (e := e.1) (f := f.1) rfl rfl
  · exact faceEquiv_side order injective stations checked e
  · intro i
    have side := faceEquiv_side order injective stations checked f i
    have sign : (if f.2 then (1 : ℝ) else -1) = (if goingRight word g.val then (-1 : ℝ) else 1) := by
      cases dir : goingRight word g.val <;> simp [f, ceilingDart, gapDart, dir]
    rw [sign] at side
    exact side

/-- A visible marker occurrence from a specified lower run gives the
straight event of its indexed ray on the ceiling's face. -/
theorem visible_occurrence_straight_event
    (ceiling : RayDiagram.Segment (RayDiagram.drawWord x height))
    {g : Fin (word.length + 1)}
    (gh : ceiling.run.height = height (gapRun word g))
    (gl : ceiling.left = x (gapLeft word g)) (gr : ceiling.right = x (gapRight word g))
    {lower : RayDiagram.Run} (lowerMem : lower ∈ RayDiagram.drawWord x height)
    {mark : Nat × RayMatching.Ray} (inRun : mark ∈ lower.marks)
    (left : ceiling.left < mark.1) (right : mark.1 < ceiling.right)
    (visible : RayDiagram.visible (RayDiagram.drawWord x height) lower ceiling.run mark.1 = true) :
    ∃ j : Fin word.length,
      (word.get j).switchWalls = true ∧ x (markerPoint j) = mark.1 ∧
      lower.height = height (gapRun word j.castSucc) ∧ toRay (word.get j) = some mark.2 ∧
      (∀ top, ¬ Contact x height top j) ∧
      straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
        (floorIncoming x height j) = true ∧
      (Quotient.mk _ (floorIncoming x height j) :
        (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.Face) =
        Quotient.mk _ (ceilingDart x height g) := by
  obtain ⟨j, c, read, lowerAt, markEq⟩ := RayDiagram.drawWord_mark_origin_of_order order lowerMem inRun
  have ray : (word.get j).switchWalls = true := by
    rw [switchWalls_eq_isRay, show toRay (word.get j) = some c from read]
    rfl
  have xx : mark.1 = x (markerPoint j) := congrArg Prod.fst markEq
  have color : toRay (word.get j) = some mark.2 := read.trans (congrArg (fun r => some r.2) markEq.symm)
  rw [xx] at visible left right
  have matched := checked.2
  have absent := not_contact_above_of_visible order injective matched ceiling lowerAt ⟨left, right⟩ visible
  refine ⟨j, ray, xx.symm, lowerAt, color, absent,
    straightEvent_floorIncoming order injective stations checked ray absent, ?_⟩
  rw [floorIncoming_face_eq order injective stations checked ray absent]
  apply floor_face_eq_visible_ceiling order injective stations checked ray lowerAt gh _ visible
  rw [← gl, ← gr]
  exact ⟨left, right⟩

/-- Each visible marker inside a ceiling segment gives a straight event
on the face whose boundary contains that ceiling. -/
theorem visible_mark_straight_event (ceiling : RayDiagram.Segment (RayDiagram.drawWord x height))
    {mark : Nat × RayMatching.Ray}
    (mem : mark ∈ RayDiagram.visibleMarks (RayDiagram.drawWord x height) ceiling.run ceiling.left ceiling.right) :
    ∃ (j : Fin word.length) (g : Fin (word.length + 1)),
      (word.get j).switchWalls = true ∧ x (markerPoint j) = mark.1 ∧
      (∀ top, ¬ Contact x height top j) ∧
      ceiling.run.height = height (gapRun word g) ∧
      ceiling.left = x (gapLeft word g) ∧ ceiling.right = x (gapRight word g) ∧
      straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
        (floorIncoming x height j) = true ∧
      (Quotient.mk _ (floorIncoming x height j) :
        (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.Face) =
        Quotient.mk _ (ceilingDart x height g) := by
  obtain ⟨lower, lowerMem, hmark⟩ := List.mem_flatMap.mp mem
  obtain ⟨inRun, hpred⟩ := List.mem_filter.mp hmark
  simp only [Bool.and_eq_true] at hpred
  obtain ⟨⟨left, right⟩, visible⟩ := hpred
  obtain ⟨g, gh, gl, gr⟩ := DiagramSeparator.gap_of_segment order injective ceiling.runMem ceiling.segmentMem
  obtain ⟨j, ray, xx, _, _, noUp, straight, face⟩ :=
    visible_occurrence_straight_event order injective stations checked ceiling gh gl gr lowerMem inRun
      (of_decide_eq_true left) (of_decide_eq_true right) visible
  exact ⟨j, g, ray, xx, noUp, gh, gl, gr, straight, face⟩

/-- Every straight event on a nonexterior face comes from a visible ray
marker below an interior ceiling segment of that same face. -/
theorem bounded_straightEvent_visible {d : Dart (graph x height)}
    (straight : straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation d = true)
    (bounded : Quotient.mk _ d ≠ exteriorFace order injective stations checked) :
    ∃ (j : Fin word.length) (g : Fin (word.length + 1))
      (ceiling : RayDiagram.Segment (RayDiagram.drawWord x height)) (lower : RayDiagram.Run) (color : RayMatching.Ray),
      (word.get j).switchWalls = true ∧ d = floorIncoming x height j ∧
      ceiling.run.height = height (gapRun word g) ∧
      ceiling.left = x (gapLeft word g) ∧ ceiling.right = x (gapRight word g) ∧
      lower ∈ RayDiagram.drawWord x height ∧ lower.height = height (gapRun word j.castSucc) ∧
      (x (markerPoint j), color) ∈ lower.marks ∧
      ceiling.left < x (markerPoint j) ∧ x (markerPoint j) < ceiling.right ∧
      RayDiagram.visible (RayDiagram.drawWord x height) lower ceiling.run (x (markerPoint j)) = true ∧
      (Quotient.mk _ d :
        (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.Face) =
        Quotient.mk _ (ceilingDart x height g) := by
  obtain ⟨j, ray, rfl, noContact⟩ := bounded_straightEvent_at_ray order injective stations checked straight bounded
  rw [floorIncoming_eq_right_gap ray] at bounded
  have covering := covering_above_floor order injective stations checked bounded
  rw [(adjacent_ray_runs j ray).2, (adjacent_ray_gaps j ray).2] at covering
  obtain ⟨ceiling, lower, color, lowerMem, mark, lowerAt, left, right, visible⟩ :=
    visible_ceiling_of_covering order injective stations ray noContact covering
  obtain ⟨g, gh, gl, gr⟩ := DiagramSeparator.gap_of_segment order injective ceiling.runMem ceiling.segmentMem
  refine ⟨j, g, ceiling, lower, color, ray, rfl, gh, gl, gr, lowerMem, lowerAt, mark, left, right, visible, ?_⟩
  rw [floorIncoming_face_eq order injective stations checked ray noContact]
  apply floor_face_eq_visible_ceiling order injective stations checked ray lowerAt gh _ visible
  rw [← gl, ← gr]
  exact ⟨left, right⟩

end FaceRegions

end MapFolding.RayFaces
