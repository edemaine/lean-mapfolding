import MapFolding.RayPairRoutes

/-! Join opposite visible rays by adding their pairing edges to the
ray-contact drawing. The underlying graph and its rotation can then be
used without retaining the numerical coordinates of the bridge heights. -/

namespace MapFolding.RayFaceAccounting

open GluingCandidate RayParity Cslib Cslib.Orthogonal Cslib.Complexity Graph

private def scalePoint (s : Nat) (p : Point) : Point := (p.1, (s : Int) * p.2)

private noncomputable def divideHeight (s : Nat) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 / (s : ℝ))

private theorem scalePoint_injective {s : Nat} (pos : 0 < s) : Function.Injective (scalePoint s) := by
  intro p q eq
  have nz : (s : Int) ≠ 0 := by exact_mod_cast pos.ne'
  exact Prod.ext (show (scalePoint s p).1 = (scalePoint s q).1 from congrArg Prod.fst eq) (mul_left_cancel₀ nz (congrArg Prod.snd eq))

private theorem divideHeight_injective {s : Nat} (pos : 0 < s) : Function.Injective (divideHeight s) := by
  intro p q eq
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  exact Prod.ext (show (divideHeight s p).1 = (divideHeight s q).1 from congrArg Prod.fst eq)
    ((div_left_inj₀ nz).mp (congrArg Prod.snd eq))

private theorem divideHeight_realPoint {s : Nat} (pos : 0 < s) (p : Point) :
    divideHeight s (realPoint (scalePoint s p)) = realPoint p := by
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  simp [divideHeight, scalePoint, realPoint, mul_div_cancel_left₀ _ nz]

private theorem mem_scaled_segment {s : Nat} (pos : 0 < s) {a b : Point} {p : ℝ × ℝ} :
    p ∈ Orthogonal.segment (scalePoint s a) (scalePoint s b) ↔
      divideHeight s p ∈ Orthogonal.segment a b := by
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have line (t : ℝ) :
      divideHeight s (AffineMap.lineMap (realPoint (scalePoint s a)) (realPoint (scalePoint s b)) t) =
        AffineMap.lineMap (realPoint a) (realPoint b) t := by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    apply Prod.ext
    · rfl
    · change ((1-t) * ((s : Int) * a.2 : Int) + t * ((s : Int) * b.2 : Int)) / (s : ℝ) =
        (1-t) * (a.2 : ℝ) + t * (b.2 : ℝ)
      push_cast
      apply (div_eq_iff nz).mpr
      ring
  simp only [Orthogonal.segment, segment_eq_image_lineMap, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (line t).symm⟩
  · rintro ⟨t, ht, eq⟩
    exact ⟨t, ht, divideHeight_injective pos ((line t).trans eq)⟩

private theorem mem_scaled_support {s : Nat} (pos : 0 < s) (r : Route) (p : ℝ × ℝ) :
    p ∈ support (r.map (scalePoint s)) ↔ divideHeight s p ∈ support r := by
  simp only [support, Set.mem_ofPred_eq, List.mem_map, List.consecutivePairs_map]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hp⟩)
    · exact Or.inl ⟨a, ha, divideHeight_realPoint pos a⟩
    · exact Or.inr ⟨e, he, (mem_scaled_segment pos).mp hp⟩
  · rintro (⟨a, ha, hp⟩ | ⟨e, he, hp⟩)
    · exact Or.inl ⟨scalePoint s a, ⟨a, ha, rfl⟩,
        divideHeight_injective pos (hp.trans (divideHeight_realPoint pos a).symm)⟩
    · exact Or.inr ⟨_, ⟨e, he, rfl⟩, (mem_scaled_segment pos).mpr hp⟩

private theorem orthogonal_scaled {s : Nat} (pos : 0 < s) {r : Route}
    (orthogonal : IsOrthogonal r) : IsOrthogonal (r.map (scalePoint s)) := by
  intro e he
  rw [List.consecutivePairs_map] at he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨axis, ne⟩ := orthogonal f hf
  exact ⟨axis.imp id (congrArg ((s : Int) * ·)), (scalePoint_injective pos).ne ne⟩

private theorem simple_scaled {s : Nat} (pos : 0 < s) {r : Route}
    (simple : IsSimple r) : IsSimple (r.map (scalePoint s)) := by
  refine ⟨simple.1.map (scalePoint_injective pos), ?_⟩
  intro e he f hf ne p pe pf
  rw [List.consecutivePairs_map] at he hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
  have contacts := simple.2 a ha b hb (fun eq => ne (congrArg (fun k => (scalePoint s k.1, scalePoint s k.2)) eq))
    (divideHeight s p) ((mem_scaled_segment pos).mp pe) ((mem_scaled_segment pos).mp pf)
  have atPoint {q} (eq : divideHeight s p = realPoint q) : p = realPoint (scalePoint s q) :=
    divideHeight_injective pos (eq.trans (divideHeight_realPoint pos q).symm)
  exact ⟨contacts.1.imp atPoint atPoint, contacts.2.imp atPoint atPoint⟩

private def scaleDrawing (s : Nat) (d : OrthogonalDrawing) : OrthogonalDrawing :=
  ⟨d.positions.map (scalePoint s), d.routes.map (List.map (scalePoint s))⟩

private theorem scaleDrawing_position (s : Nat) (G : Graph) (d : OrthogonalDrawing) (v : Nat) :
    drawingPosition G (scaleDrawing s d) v = scalePoint s (drawingPosition G d v) := by
  unfold drawingPosition scaleDrawing
  simpa only [scalePoint, Int.mul_zero] using
    (List.getD_map d.positions (0, 0) (n := G.vertices.idxOf v) (scalePoint s))

private theorem scaleDrawing_route (s : Nat) (d : OrthogonalDrawing) (i : Nat) :
    (scaleDrawing s d).routes.getD i [] = (d.routes.getD i []).map (scalePoint s) :=
  List.getD_map _ [] _

private theorem isPlanar_scaleDrawing {G : Graph} {d : OrthogonalDrawing} {s : Nat}
    (positive : 0 < s) (planar : IsPlanarOrthogonalDrawing G d) :
    IsPlanarOrthogonalDrawing G (scaleDrawing s d) where
  vertexCount := by simpa [scaleDrawing] using planar.vertexCount
  edgeCount := by simpa [scaleDrawing] using planar.edgeCount
  labelsNodup := planar.labelsNodup
  positionsNodup := planar.positionsNodup.map (scalePoint_injective positive)
  endpointsDeclared := planar.endpointsDeclared
  loopless := planar.loopless
  endpoints := by
    intro i hi
    dsimp only
    simp only [scaleDrawing_route, scaleDrawing_position, List.head?_map, List.getLast?_map]
    rcases planar.endpoints i hi with ⟨h, l⟩ | ⟨h, l⟩
    · exact Or.inl ⟨congrArg (Option.map (scalePoint s)) h, congrArg (Option.map (scalePoint s)) l⟩
    · exact Or.inr ⟨congrArg (Option.map (scalePoint s)) h, congrArg (Option.map (scalePoint s)) l⟩
  orthogonal := by
    intro i hi
    rw [scaleDrawing_route]
    exact orthogonal_scaled positive (planar.orthogonal i hi)
  simple := by
    intro i hi
    rw [scaleDrawing_route]
    exact simple_scaled positive (planar.simple i hi)
  avoidsVertices := by
    intro i hi v hv on
    rw [scaleDrawing_route, scaleDrawing_position, mem_scaled_support positive,
      divideHeight_realPoint positive] at on
    exact planar.avoidsVertices i hi v hv on
  contacts := by
    intro i hi j hj distinct p pi pj
    rw [scaleDrawing_route, mem_scaled_support positive] at pi pj
    obtain ⟨v, hv, vi, vj, eq⟩ := planar.contacts i hi j hj distinct (divideHeight s p) pi pj
    refine ⟨v, hv, vi, vj, divideHeight_injective positive ?_⟩
    rwa [scaleDrawing_position, divideHeight_realPoint positive]

private abbrev DrawnEdge := (Nat × Nat) × Route

private def extendGraph (G : Graph) (extra : List DrawnEdge) : Graph :=
  ⟨G.vertices, G.edges ++ extra.map Prod.fst⟩

private def extendDrawing (d : OrthogonalDrawing) (extra : List DrawnEdge) : OrthogonalDrawing :=
  ⟨d.positions, d.routes ++ extra.map Prod.snd⟩

private def onVertex (e : Nat × Nat) (v : Nat) : Prop := v = e.1 ∨ v = e.2

private theorem isPlanar_extendDrawing {G : Graph} {d : OrthogonalDrawing} {extra : List DrawnEdge}
    (base : IsPlanarOrthogonalDrawing G d)
    (declared : ∀ a ∈ extra, a.1.1 ∈ G.vertices ∧ a.1.2 ∈ G.vertices ∧ a.1.1 ≠ a.1.2)
    (routed : ∀ a ∈ extra, a.2.head? = some (drawingPosition G d a.1.1) ∧
      a.2.getLast? = some (drawingPosition G d a.1.2) ∧ IsOrthogonal a.2 ∧ IsSimple a.2)
    (avoids : ∀ a ∈ extra, ∀ v ∈ G.vertices,
      realPoint (drawingPosition G d v) ∈ support a.2 → onVertex a.1 v)
    (contacts : ∀ a ∈ extra, ∀ i (hi : i < G.edges.length), ∀ p ∈ support a.2,
      p ∈ support (d.routes.getD i []) →
        ∃ v ∈ G.vertices, onVertex a.1 v ∧ onVertex G.edges[i] v ∧ p = realPoint (drawingPosition G d v))
    (separate : extra.Pairwise fun a b => Disjoint (support a.2) (support b.2)) :
    IsPlanarOrthogonalDrawing (extendGraph G extra) (extendDrawing d extra) := by
  let E := extendGraph G extra
  let D := extendDrawing d extra
  change IsPlanarOrthogonalDrawing E D
  have count : E.edges.length = G.edges.length + extra.length := by simp [E, extendGraph]
  have readOld {i : Nat} (hi : i < E.edges.length) (old : i < G.edges.length) :
      E.edges[i] = G.edges[i] ∧ D.routes.getD i [] = d.routes.getD i [] :=
    ⟨List.getElem_append_left old, List.getD_append _ _ _ _ (base.edgeCount.symm ▸ old)⟩
  have extraBound {i : Nat} (hi : i < E.edges.length) (new : G.edges.length ≤ i) :
      i - G.edges.length < extra.length := by omega
  have readNew {i : Nat} (hi : i < E.edges.length) (new : G.edges.length ≤ i) :
      E.edges[i] = (extra[i - G.edges.length]'(extraBound hi new)).1 ∧
      D.routes.getD i [] = (extra[i - G.edges.length]'(extraBound hi new)).2 := by
    have e := List.getElem_append_right (as := G.edges) (bs := extra.map Prod.fst) new
      (h₂ := show i < (G.edges ++ extra.map Prod.fst).length from hi)
    rw [List.getElem_map] at e
    refine ⟨e, ?_⟩
    change (d.routes ++ extra.map Prod.snd).getD i [] = _
    rw [List.getD_append_right _ _ _ _ (base.edgeCount.symm ▸ new), base.edgeCount]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using extraBound hi new), List.getElem_map]
  have newContact {i j : Nat} (hi : i < E.edges.length) (hj : j < E.edges.length)
      (inew : G.edges.length ≤ i) (jnew : G.edges.length ≤ j) (ne : i ≠ j) :
      Disjoint (support (D.routes.getD i [])) (support (D.routes.getD j [])) := by
    rw [(readNew hi inew).2, (readNew hj jnew).2]
    rcases lt_or_gt_of_ne ne with before | after
    · exact List.pairwise_iff_getElem.mp separate _ _ (extraBound hi inew) (extraBound hj jnew) (by omega)
    · exact (List.pairwise_iff_getElem.mp separate _ _ (extraBound hj jnew) (extraBound hi inew) (by omega)).symm
  refine ⟨base.vertexCount, ?_, base.labelsNodup, base.positionsNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [D, extendDrawing, base.edgeCount, count]
  · intro e he
    rcases List.mem_append.mp he with old | new
    · exact base.endpointsDeclared e old
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp new
      exact ⟨(declared a ha).1, (declared a ha).2.1⟩
  · intro e he
    rcases List.mem_append.mp he with old | new
    · exact base.loopless e old
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp new
      exact (declared a ha).2.2
  · intro i hi
    by_cases old : i < G.edges.length
    · obtain ⟨edge, route⟩ := readOld hi old
      dsimp only
      rw [edge, route]
      exact base.endpoints i old
    · obtain ⟨edge, route⟩ := readNew hi (Nat.le_of_not_gt old)
      dsimp only
      rw [edge, route]
      have ok := routed _ (List.getElem_mem (extraBound hi (Nat.le_of_not_gt old)))
      exact Or.inl ⟨ok.1, ok.2.1⟩
  · intro i hi
    by_cases old : i < G.edges.length
    · rw [(readOld hi old).2]
      exact base.orthogonal i old
    · rw [(readNew hi (Nat.le_of_not_gt old)).2]
      exact (routed _ (List.getElem_mem (extraBound hi (Nat.le_of_not_gt old)))).2.2.1
  · intro i hi
    by_cases old : i < G.edges.length
    · rw [(readOld hi old).2]
      exact base.simple i old
    · rw [(readNew hi (Nat.le_of_not_gt old)).2]
      exact (routed _ (List.getElem_mem (extraBound hi (Nat.le_of_not_gt old)))).2.2.2
  · intro i hi v hv hvRoute
    by_cases old : i < G.edges.length
    · obtain ⟨edge, route⟩ := readOld hi old
      rw [edge]
      rw [route] at hvRoute
      exact base.avoidsVertices i old v hv hvRoute
    · obtain ⟨edge, route⟩ := readNew hi (Nat.le_of_not_gt old)
      rw [edge]
      rw [route] at hvRoute
      exact avoids _ (List.getElem_mem (extraBound hi (Nat.le_of_not_gt old))) v hv hvRoute
  · intro i hi j hj ne p pi pj
    by_cases iold : i < G.edges.length <;> by_cases jold : j < G.edges.length
    · obtain ⟨ei, ri⟩ := readOld hi iold
      obtain ⟨ej, rj⟩ := readOld hj jold
      rw [ei, ej]
      rw [ri] at pi
      rw [rj] at pj
      exact base.contacts i iold j jold ne p pi pj
    · obtain ⟨ei, ri⟩ := readOld hi iold
      obtain ⟨ej, rj⟩ := readNew hj (Nat.le_of_not_gt jold)
      rw [ei, ej]
      rw [ri] at pi
      rw [rj] at pj
      obtain ⟨v, hv, vj, vi, eq⟩ :=
        contacts _ (List.getElem_mem (extraBound hj (Nat.le_of_not_gt jold))) i iold p pj pi
      exact ⟨v, hv, vi, vj, eq⟩
    · obtain ⟨ei, ri⟩ := readNew hi (Nat.le_of_not_gt iold)
      obtain ⟨ej, rj⟩ := readOld hj jold
      rw [ei, ej]
      rw [ri] at pi
      rw [rj] at pj
      exact contacts _ (List.getElem_mem (extraBound hi (Nat.le_of_not_gt iold))) j jold p pi pj
    · exact (Set.disjoint_left.mp (newContact hi hj (Nat.le_of_not_gt iold) (Nat.le_of_not_gt jold) ne) pi pj).elim

open RayGeometry (vertex position_eq drawing_route)

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- The opposite-ray pairs selected at each gap, in that gap's local order. -/
abbrev GapRayPairs (word : List Junction) :=
  Fin (word.length + 1) → List (Fin word.length × Fin word.length)

private def pairLabels (p : Fin word.length × Fin word.length) : Nat × Nat :=
  ((markerPoint p.1).val, (markerPoint p.2).val)

private def pairEdges (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (scale : Nat) (pairs : GapRayPairs word) : List DrawnEdge :=
  (List.finRange (word.length + 1)).flatMap fun g =>
    (pairs g).map fun p => (pairLabels p, rayPairRoute x height scale g p)

/-- Append the pairing edges to the ray-contact graph, retaining all old
vertices and the order of the old edges. -/
def pairedGraph (x : WordPoint word → Nat) (height : RunIndex word → Nat) (pairs : GapRayPairs word) : Graph :=
  ⟨(graph x height).vertices, (graph x height).edges ++
    (List.finRange (word.length + 1)).flatMap fun g => (pairs g).map pairLabels⟩

/-- Draw the pairing edges in the strips below their respective ceilings. -/
def pairedDrawing (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (scale : Nat) (pairs : GapRayPairs word) : OrthogonalDrawing :=
  extendDrawing (scaleDrawing scale (RayGeometry.drawing x height)) (pairEdges x height scale pairs)

private theorem pairedGraph_eq_extend (scale : Nat) (pairs : GapRayPairs word) :
    pairedGraph x height pairs = extendGraph (graph x height) (pairEdges x height scale pairs) := by
  simp [pairedGraph, extendGraph, pairEdges, List.map_flatMap, List.map_map, Function.comp_def]

private theorem pair_mem_edges {scale : Nat} {pairs : GapRayPairs word} {a : DrawnEdge}
    (ha : a ∈ pairEdges x height scale pairs) :
    ∃ g, ∃ p ∈ pairs g, (pairLabels p, rayPairRoute x height scale g p) = a := by
  obtain ⟨g, _, rest⟩ := List.mem_flatMap.mp ha
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp rest
  exact ⟨g, p, hp, eq⟩

/-- Each chord of the augmented graph joins two ray markers if the
appended edges all join ray markers. -/
theorem paired_chord_endpoints {pairs : GapRayPairs word}
    (rayEnds : ∀ g p, p ∈ pairs g →
      (word.get p.1).switchWalls = true ∧ (word.get p.2).switchWalls = true)
    {e : Fin (pairedGraph x height pairs).edges.length} (chord : word.length + 1 ≤ e.val) :
    ∃ a b : Fin word.length,
      (word.get a).switchWalls = true ∧ (word.get b).switchWalls = true ∧
        (pairedGraph x height pairs).edges[e.val] = ((markerPoint a).val, (markerPoint b).val) := by
  by_cases old : e.val < (graph x height).edges.length
  · let f : Fin (graph x height).edges.length := ⟨e.val, old⟩
    have marked : weight x height f = false := by
      exact decide_eq_false (Nat.not_lt_of_ge chord)
    obtain ⟨a, b, contact, read⟩ := contact_endpoints marked
    exact ⟨a, b, contact.1.1, contact.1.2.1, (List.getElem_append_left old).trans read⟩
  · have length := Nat.le_of_not_gt old
    let added := (List.finRange (word.length + 1)).flatMap fun g => (pairs g).map pairLabels
    have size : e.val < ((graph x height).edges ++ added).length := e.isLt
    have atExtra : e.val - (graph x height).edges.length < added.length := by
      rw [List.length_append] at size
      omega
    have read := List.getElem_append_right (as := (graph x height).edges) (bs := added) length (h₂ := size)
    have extraMem : added[e.val - (graph x height).edges.length] ∈ added := List.getElem_mem atExtra
    obtain ⟨g, _, atG⟩ := List.mem_flatMap.mp extraMem
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp atG
    exact ⟨p.1, p.2, (rayEnds g p hp).1, (rayEnds g p hp).2, read.trans eq.symm⟩

private theorem paired_position (s : Nat) (j : Fin word.length) :
    drawingPosition (graph x height) (scaleDrawing s (RayGeometry.drawing x height)) (markerPoint j).val =
      scaledRayPoint x height s j := by
  rw [scaleDrawing_position, position_eq]
  change scalePoint s (vertex x height j.castSucc.succ) = _
  simp [vertex, scalePoint, scaledRayPoint, vertexPoint_succ, markerPoint]

/-- Visible pairs with disjoint routes at each ceiling can be appended
simultaneously to the ray-contact graph. -/
theorem isPlanar_pairedDrawing
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {a b}, IsStation word a → x a = x b → a = b)
    (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    (scale : Nat) (positive : 0 < scale)
    (wide : ∀ g, x (gapRight word g) < x (gapLeft word g) + scale)
    (pairs : GapRayPairs word)
    (visible : ∀ g p, p ∈ pairs g → VisibleToGap x height p.1 g ∧ VisibleToGap x height p.2 g)
    (oriented : ∀ g p, p ∈ pairs g → x (markerPoint p.1) < x (markerPoint p.2) ∧
      IsOrthogonal (rayPairRoute x height scale g p) ∧ IsSimple (rayPairRoute x height scale g p))
    (disjoint : ∀ g, (pairs g).Pairwise fun p q => Disjoint (support (rayPairRoute x height scale g p))
      (support (rayPairRoute x height scale g q))) :
    IsPlanarOrthogonalDrawing (pairedGraph x height pairs) (pairedDrawing x height scale pairs) := by
  let G := graph x height
  let d := RayGeometry.drawing x height
  let D := scaleDrawing scale d
  have base := isPlanar_scaleDrawing positive (RayGeometry.isPlanarDrawing_of_geometry order injective stations geometry)
  have declared (j : Fin word.length) : (markerPoint j).val ∈ G.vertices :=
    List.mem_range.mpr (markerPoint j).isLt
  have read (e : Fin G.edges.length) : D.routes.getD e.val [] = (RayGeometry.route x height e).map (scalePoint scale) := by
    rw [scaleDrawing_route, drawing_route]
  have meet {g p} (hp : p ∈ pairs g) {e : Fin G.edges.length} {z : ℝ × ℝ}
      (onPair : z ∈ support (rayPairRoute x height scale g p)) (onBase : z ∈ support (D.routes.getD e.val [])) :
      z = realPoint (drawingPosition G D (pairLabels p).1) ∨
        z = realPoint (drawingPosition G D (pairLabels p).2) := by
    rw [read e, mem_scaled_support positive] at onBase
    obtain ⟨left, right⟩ := visible g p hp
    change z = realPoint (drawingPosition G D (markerPoint p.1).val) ∨
      z = realPoint (drawingPosition G D (markerPoint p.2).val)
    rw [paired_position, paired_position]
    exact rayPairRoute_meets_graph_only_at_markers order injective stations geometry left right
      (oriented g p hp).1 (wide g) onPair onBase
  rw [pairedGraph_eq_extend scale pairs]
  unfold pairedDrawing
  apply isPlanar_extendDrawing base
  · intro a ha
    obtain ⟨g, p, hp, rfl⟩ := pair_mem_edges ha
    refine ⟨declared p.1, declared p.2, fun eq => (oriented g p hp).1.ne ?_⟩
    exact congrArg x (Fin.ext eq)
  · intro a ha
    obtain ⟨g, p, hp, rfl⟩ := pair_mem_edges ha
    refine ⟨?_, ?_, (oriented g p hp).2⟩
    · change (rayPairRoute x height scale g p).head? = some (drawingPosition G D (markerPoint p.1).val)
      rw [paired_position]
      rfl
    · change (rayPairRoute x height scale g p).getLast? = some (drawingPosition G D (markerPoint p.2).val)
      rw [paired_position]
      rfl
  · intro a ha v hv onPair
    obtain ⟨g, p, hp, rfl⟩ := pair_mem_edges ha
    let q : WordPoint word := ⟨v, List.mem_range.mp hv⟩
    obtain ⟨e, on⟩ := RayGeometry.exists_route_through_vertex (x := x) (height := height) q
    have onBase : realPoint (drawingPosition G D v) ∈ support (D.routes.getD e.val []) := by
      rw [read e, mem_scaled_support positive, scaleDrawing_position, divideHeight_realPoint positive]
      rwa [show v = q.val from rfl, position_eq]
    exact (meet hp onPair onBase).imp
      (fun eq => OrthogonalDrawing.drawingPosition_injOn base hv (declared p.1) (realPoint_injective eq))
      (fun eq => OrthogonalDrawing.drawingPosition_injOn base hv (declared p.2) (realPoint_injective eq))
  · intro a ha i hi z onPair onBase
    obtain ⟨g, p, hp, rfl⟩ := pair_mem_edges ha
    rcases meet (e := ⟨i, hi⟩) hp onPair onBase with left | right
    · refine ⟨(markerPoint p.1).val, declared p.1, Or.inl rfl, ?_, left⟩
      exact base.avoidsVertices i hi _ (declared p.1) (left ▸ onBase)
    · refine ⟨(markerPoint p.2).val, declared p.2, Or.inr rfl, ?_, right⟩
      exact base.avoidsVertices i hi _ (declared p.2) (right ▸ onBase)
  · unfold pairEdges
    rw [List.pairwise_flatMap]
    refine ⟨fun g _ => List.pairwise_map.mpr (disjoint g), ?_⟩
    apply (List.nodup_finRange (word.length + 1)).imp
    intro g k ne a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact rayPairRoute_disjoint_of_gap_ne order injective ne (wide g) (wide k)
      (visible g p hp).1 (visible g p hp).2 (visible k q hq).1 (visible k q hq).2
      (oriented g p hp).1 (oriented k q hq).1

/-- The balance check allows all opposite visible rays at covered gaps
to be joined at once in a planar orthogonal extension. Every constrained
ray occurs exactly once among the endpoints of the added edges. -/
theorem exists_planar_pairing
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (stations : ∀ {a b}, IsStation word a → x a = x b → a = b)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∃ (scale : Nat) (pairs : GapRayPairs word),
      IsPlanarOrthogonalDrawing (pairedGraph x height pairs) (pairedDrawing x height scale pairs) ∧
      (∀ g j, j ∈ (pairs g).flatMap (fun p => [p.1, p.2]) ↔ GapCovered x height g ∧ VisibleToGap x height j g) ∧
      (∀ g p, p ∈ pairs g → signedRay (word.get p.1) = -signedRay (word.get p.2)) ∧
      ((List.finRange (word.length + 1)).flatMap fun g => (pairs g).flatMap (fun p => [p.1, p.2])).Nodup := by
  classical
  let scale := Finset.univ.sup x + 1
  have wide (g : Fin (word.length + 1)) : x (gapRight word g) < x (gapLeft word g) + scale := by
    have bound : x (gapRight word g) ≤ Finset.univ.sup x := Finset.le_sup (Finset.mem_univ _)
    omega
  obtain ⟨geometry, balance⟩ := (check_iff_indexed_balance order injective).mp checked
  have perGap (g : Fin (word.length + 1)) : ∃ ps : List (Fin word.length × Fin word.length),
      (∀ j, j ∈ ps.flatMap (fun p => [p.1, p.2]) ↔ GapCovered x height g ∧ VisibleToGap x height j g) ∧
      (∀ p ∈ ps, x (markerPoint p.1) < x (markerPoint p.2) ∧
        signedRay (word.get p.1) = -signedRay (word.get p.2) ∧
        IsOrthogonal (rayPairRoute x height scale g p) ∧ IsSimple (rayPairRoute x height scale g p)) ∧
      ps.Pairwise (fun p q => Disjoint (support (rayPairRoute x height scale g p)) (support (rayPairRoute x height scale g q))) ∧
      (ps.flatMap (fun p => [p.1, p.2])).Nodup := by
    by_cases covered : GapCovered x height g
    · obtain ⟨ps, nodup, sees, sound, apart⟩ :=
        exists_disjoint_visible_ray_routes order injective g (balance g covered) scale (wide g)
      refine ⟨ps, fun j => by simpa only [covered, true_and] using sees j,
        fun p hp => ?_, apart, nodup⟩
      obtain ⟨lt, sign, orthogonal, simple, _, _⟩ := sound p hp
      exact ⟨lt, sign, orthogonal, simple⟩
    · exact ⟨[], by simp [covered]⟩
  choose pairs members attrs apart nodup using perGap
  have seen {g p} (hp : p ∈ pairs g) : VisibleToGap x height p.1 g ∧ VisibleToGap x height p.2 g := by
    constructor
    · exact ((members g p.1).mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)).2
    · exact ((members g p.2).mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)).2
  refine ⟨scale, pairs, isPlanar_pairedDrawing order injective stations geometry scale (Nat.succ_pos _) wide pairs
    (fun _ _ => seen) (fun g p hp => ⟨(attrs g p hp).1, (attrs g p hp).2.2⟩) apart,
    members, fun g p hp => (attrs g p hp).2.1, ?_⟩
  apply List.nodup_flatMap.mpr
  refine ⟨fun g _ => nodup g, (List.nodup_finRange _).imp ?_⟩
  intro g k different j hj hk
  exact different (VisibleToGap.unique order injective ((members g j).mp hj).2 ((members k j).mp hk).2)

end MapFolding.RayFaceAccounting
