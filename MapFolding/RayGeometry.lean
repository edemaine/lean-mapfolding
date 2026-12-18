import MapFolding.RayParity
import MapFolding.DiagramSeparation
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.RotationCorrectness
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation

/-! An orthogonal drawing of the ray-contact graph. The vertical part of a
turn belongs to the outgoing path edge. Ray contacts are straight edges. -/

namespace MapFolding.RayDiagram

/-- Simplicity and ray matching, the two checks needed to embed the
ray-contact graph in the plane. -/
def GeometryValid (runs : List Run) : Prop :=
  simpleCenterline runs = true ∧ matchingRays runs = true

theorem geometryValid_of_check {runs : List Run} (checked : check runs = true) :
    GeometryValid runs :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1

end MapFolding.RayDiagram

namespace MapFolding.RayGeometry

open GluingCandidate RayParity Cslib Cslib.Complexity Graph Orthogonal

variable {word : List Junction} {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- The position of a word vertex in the integer drawing. -/
def vertex (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (p : WordPoint word) : Point :=
  ((vertexPoint x height p).1, (vertexPoint x height p).2)

private theorem vertex_succ (g : Fin (word.length + 1)) :
    vertex x height g.succ = (↑(x g.succ), ↑(height (gapRun word g))) := by
  simp [vertex]

private def bend (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Point :=
  (↑(x g.castSucc), ↑(height (gapRun word g)))

private def pathRoute (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Route :=
  if vertex x height g.castSucc = bend x height g then
    [bend x height g, vertex x height g.succ]
  else
    [vertex x height g.castSucc, bend x height g, vertex x height g.succ]

private def vertexAt (x : WordPoint word → Nat) (height : RunIndex word → Nat) (v : Nat) : Point :=
  if h : v < word.length + 2 then vertex x height ⟨v, h⟩ else (0, 0)

private theorem vertexAt_val (v : WordPoint word) :
    vertexAt x height v.val = vertex x height v := by
  simp [vertexAt, v.isLt]

/-- Route for the indicated edge occurrence, in graph endpoint order. -/
def route (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (e : Fin (graph x height).edges.length) : Route :=
  if h : e.val < word.length + 1 then pathRoute x height ⟨e.val, h⟩
  else [vertexAt x height (graph x height).edges[e.val].1,
    vertexAt x height (graph x height).edges[e.val].2]

/-- The geometric data indexed in the declared vertex and edge orders. -/
def drawing (x : WordPoint word → Nat) (height : RunIndex word → Nat) : OrthogonalDrawing where
  positions := List.ofFn (vertex x height)
  routes := List.ofFn (route x height)

private theorem route_path {e : Fin (graph x height).edges.length} (h : e.val < word.length + 1) :
    route x height e = pathRoute x height ⟨e.val, h⟩ := dite_eq_left h

private theorem route_contact {e : Fin (graph x height).edges.length}
    (h : ¬ e.val < word.length + 1) {top bottom : Fin word.length}
    (read : (graph x height).edges[e.val] = ((markerPoint top).val, (markerPoint bottom).val)) :
    route x height e = [vertex x height (markerPoint top), vertex x height (markerPoint bottom)] := by
  rw [route, dite_eq_right h, read, vertexAt_val, vertexAt_val]

private theorem gap_x_ne (order : RayDiagram.WordDrawingOrder x height)
    (g : Fin (word.length + 1)) : x g.castSucc ≠ x g.succ := by
  have h := order.gaps g
  cases go : goingRight word g.val <;> simp [gapLeft, gapRight, go] at h <;> omega

private theorem bend_valid {a b y z : ℤ} (hx : a ≠ b) (hy : y ≠ z) :
    IsOrthogonal [(a, y), (a, z), (b, z)] ∧ IsSimple [(a, y), (a, z), (b, z)] := by
  refine ⟨?_, isSimple_of_segmentContactCheck ?_ ?_⟩
  · simp [IsOrthogonal, List.consecutivePairs, AxisAligned, hx, hy]
  · simp [hx, hy]
  · simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) _ (rfl | rfl) h <;> try exact (h rfl).elim
    all_goals
      rcases lt_or_gt_of_ne hx with ab | ab <;>
      rcases lt_or_gt_of_ne hy with yz | yz <;>
      simp [segmentContactCheck, consecutiveContact, ab, yz, le_of_lt, Ne.symm hx, Ne.symm hy]

private theorem pathRoute_valid (order : RayDiagram.WordDrawingOrder x height)
    (g : Fin (word.length + 1)) :
    IsOrthogonal (pathRoute x height g) ∧ IsSimple (pathRoute x height g) := by
  have hx : (x g.castSucc : ℤ) ≠ (x g.succ : ℤ) := by
    exact_mod_cast gap_x_ne order g
  unfold pathRoute
  split
  · rw [vertex_succ]
    apply pair_valid
    simp [bend, AxisAligned, hx]
  · rename_i different
    rw [vertex_succ]
    apply bend_valid hx
    intro same
    apply different
    exact Prod.ext rfl same

private theorem contactRoute_valid {top bottom : Fin word.length} (h : Contact x height top bottom) :
    let r := [vertex x height (markerPoint top), vertex x height (markerPoint bottom)]
    IsOrthogonal r ∧ IsSimple r := by
  change IsOrthogonal [vertex x height top.castSucc.succ, vertex x height bottom.castSucc.succ] ∧
    IsSimple [vertex x height top.castSucc.succ, vertex x height bottom.castSucc.succ]
  rw [vertex_succ, vertex_succ]
  apply pair_valid
  have different := ne_of_gt h.1.2.2.1
  have same : x top.castSucc.succ = x bottom.castSucc.succ := h.1.2.2.2
  simp [AxisAligned, same, different]

/-- Every listed edge has a simple, nondegenerate orthogonal route. -/
theorem route_valid (order : RayDiagram.WordDrawingOrder x height)
    (e : Fin (graph x height).edges.length) :
    IsOrthogonal (route x height e) ∧ IsSimple (route x height e) := by
  by_cases h : e.val < word.length + 1
  · rw [route_path h]
    exact pathRoute_valid order _
  · obtain ⟨top, bottom, contact, read⟩ := contact_endpoints (decide_eq_false h)
    rw [route_contact h read]
    exact contactRoute_valid contact

private abbrev Gap (w : List Junction) := Fin (w.length + 1)

private theorem start_height_of_ray {g : Gap word} (notStation : ¬ IsStation word g.castSucc) :
    vertex x height g.castSucc = bend x height g := by
  obtain ⟨j, eq, ray⟩ := exists_ray_of_not_station notStation
  have next : j.succ = g := Fin.ext (congrArg (fun p : WordPoint word => p.val) eq)
  change j.castSucc.succ = g.castSucc at eq
  rw [← eq, vertex_succ, ← next]
  unfold bend
  rw [ray_same_run j ray]
  rfl

private theorem horizontal_endpoint {g : Gap word} {p : WordPoint word}
    (endp : p = g.castSucc ∨ p = g.succ) (notStation : ¬ IsStation word p) :
    vertex x height p = (↑(x p), ↑(height (gapRun word g))) := by
  rcases endp with rfl | rfl
  · exact start_height_of_ray notStation
  · exact vertex_succ g

private theorem endpoint_of_bounds {g : Gap word} {a : Nat}
    (lo : x (gapLeft word g) ≤ a) (hi : a ≤ x (gapRight word g))
    (inside : ¬ (x (gapLeft word g) < a ∧ a < x (gapRight word g))) :
    ∃ p : WordPoint word, (p = g.castSucc ∨ p = g.succ) ∧ x p = a := by
  have edge : x (gapLeft word g) = a ∨ x (gapRight word g) = a := by omega
  cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir] at edge
  · exact edge.elim (fun h => ⟨_, Or.inr rfl, h⟩) (fun h => ⟨_, Or.inl rfl, h⟩)
  · exact edge.elim (fun h => ⟨_, Or.inl rfl, h⟩) (fun h => ⟨_, Or.inr rfl, h⟩)

private theorem cover_of_gap_bounds (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} {r : RayDiagram.Run}
    (left : r.left = x (runLeftPoint g).val) (right : r.right = x (runRightPoint g).val)
    {a : Nat} (lo : x (gapLeft word g) ≤ a) (hi : a ≤ x (gapRight word g)) :
    r.covers a = true := by
  have span := Horizontal.gap_in_run_span_of_gaps order.gaps g
  simp [RayDiagram.Run.covers, left, right, span.1.trans lo, hi.trans span.2]

private theorem ray_gap_endpoint (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {g : Gap word} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (atHeight : height (gapRun word j.castSucc) = height (gapRun word g))
    (lo : x (gapLeft word g) ≤ x (markerPoint j))
    (hi : x (markerPoint j) ≤ x (gapRight word g)) :
    markerPoint j = g.castSucc ∨ markerPoint j = g.succ := by
  obtain ⟨r, mem, level, left, right⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
  have seg := DiagramSeparator.gap_segment order injective mem level left right
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay j).symm.trans ray)
  obtain ⟨s, smem, sy, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  have sr := RayDiagram.drawWord_run_eq_of_height injective smem mem (sy.trans (atHeight.trans level.symm))
  have point : x (markerPoint j) ∈ r.points :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (sr ▸ mark)))
  have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r mem
  obtain ⟨p, endpoint, px⟩ := endpoint_of_bounds lo hi (r.no_point_inside_segment ordered seg point)
  have noStation := markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray)
  have pNotStation : ¬ IsStation word p := fun station =>
    noStation (stations station px ▸ station)
  have eq : vertexPoint x height p = vertexPoint x height (markerPoint j) := by
    have hp := congrArg Prod.snd (horizontal_endpoint (x := x) (height := height) endpoint pNotStation)
    change ((vertexPoint x height p).2 : ℤ) = (height (gapRun word g) : ℤ) at hp
    apply Prod.ext px
    change (vertexPoint x height p).2 = (vertexPoint x height j.castSucc.succ).2
    rw [vertexPoint_succ]
    exact (Int.ofNat_inj.mp hp).trans atHeight.symm
  exact vertexPoint_injective order.gaps injective stations eq ▸ endpoint

private theorem contact_gap_endpoint (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {g : Gap word} {top bottom : Fin word.length} (contact : Contact x height top bottom)
    (left : x (gapLeft word g) ≤ x (markerPoint top))
    (right : x (markerPoint top) ≤ x (gapRight word g))
    (above : height (gapRun word bottom.castSucc) ≤ height (gapRun word g))
    (below : height (gapRun word g) ≤ height (gapRun word top.castSucc)) :
    ∃ j ∈ [top, bottom], height (gapRun word j.castSucc) = height (gapRun word g) ∧
      (markerPoint j = g.castSucc ∨ markerPoint j = g.succ) := by
  rcases lt_or_eq_of_le below with strictBelow | upper
  · rcases lt_or_eq_of_le above with strictAbove | lower
    · obtain ⟨r, mem, level, lo, hi⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
      have clear := contact_clear order matched contact mem (level ▸ strictBelow) (level ▸ strictAbove)
      have cover := cover_of_gap_bounds order lo hi left right
      simp [cover] at clear
    · have eq := contact.1.2.2.2
      exact ⟨bottom, by simp, lower,
        ray_gap_endpoint order injective stations contact.1.2.1 lower (eq ▸ left) (eq ▸ right)⟩
  · exact ⟨top, by simp, upper.symm, ray_gap_endpoint order injective stations contact.1.1 upper.symm left right⟩

private theorem turn_station {j : Fin word.length} (turn : (word.get j).switchWalls = false) :
    IsStation word (markerPoint j) := by
  have index : (markerPoint j).val - 1 = j.val := by simp [markerPoint]
  rw [IsStation, index, List.getElem?_eq_getElem j.isLt]
  change word[j.val].switchWalls = false at turn
  cases h : word[j.val] <;> simp [h, Junction.switchWalls] at turn ⊢

private theorem turn_gap_endpoint (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : RayDiagram.ConnectorsClear (RayDiagram.drawWord x height))
    {g : Gap word} {j : Fin word.length} (turn : (word.get j).switchWalls = false)
    (left : x (gapLeft word g) ≤ x (markerPoint j))
    (right : x (markerPoint j) ≤ x (gapRight word g))
    (above : min (height (gapRun word j.castSucc)) (height (gapRun word j.succ)) ≤ height (gapRun word g))
    (below : height (gapRun word g) ≤ max (height (gapRun word j.castSucc)) (height (gapRun word j.succ))) :
    g = j.castSucc ∨ g = j.succ := by
  have isTurn : (toRay word[j.val]).isSome = false := (switchWalls_eq_isRay j).symm.trans turn
  obtain ⟨pair, mem, atX⟩ := RayDiagram.drawWord_turn_pair x height j isTurn
  obtain ⟨k, _, atK, aHeight, bHeight⟩ := RayDiagram.drawn_connector_turn order stations mem
  have same := markerPoint_injective (stations (turn_station turn) (atX.symm.trans atK))
  subst k
  obtain ⟨r, rmem, level, lo, hi⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
  have covered := cover_of_gap_bounds order lo hi left right
  have aOrB : r.height = pair.1.height ∨ r.height = pair.2.height := by
    by_contra! different
    have lower : min pair.1.height pair.2.height < r.height := by rw [aHeight, bHeight, level] at *; omega
    have upper : r.height < max pair.1.height pair.2.height := by rw [aHeight, bHeight, level] at *; omega
    have no := clear pair mem r rmem lower upper
    rw [atX, covered] at no
    contradiction
  have point : x (markerPoint j) ∈ r.points := by
    obtain ⟨aMem, bMem⟩ := List.of_mem_zip mem
    rcases aOrB with a | b
    · rw [RayDiagram.drawWord_run_eq_of_height injective rmem aMem a, ← atX]
      simp [RayDiagram.Run.points]
    · have meet := ((RayDiagram.drawWord_localGeometry_of_order order).2.2 pair mem).1
      rw [RayDiagram.drawWord_run_eq_of_height injective rmem (List.mem_of_mem_tail bMem) b,
        ← atX, meet]
      simp [RayDiagram.Run.points]
  have seg := DiagramSeparator.gap_segment order injective rmem level lo hi
  have ordered := (RayDiagram.drawWord_localGeometry_of_order order).2.1 r rmem
  obtain ⟨p, endp, eq⟩ := endpoint_of_bounds left right (r.no_point_inside_segment ordered seg point)
  have same := stations (turn_station turn) eq.symm
  rcases endp with rfl | rfl
  · exact Or.inr (Fin.ext (congrArg (fun a : WordPoint word => a.val) same.symm))
  · exact Or.inl (Fin.ext (Nat.succ.inj (congrArg (fun a : WordPoint word => a.val) same.symm)))

private theorem vertex_injective (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) :
    Function.Injective (vertex x height) := by
  intro a b eq
  apply vertexPoint_injective order.gaps injective stations
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst eq)) (Int.ofNat_inj.mp (congrArg Prod.snd eq))

/-- The listed integer positions agree with the indexed word vertices. -/
theorem position_eq (p : WordPoint word) :
    drawingPosition (graph x height) (drawing x height) p.val = vertex x height p := by
  have index := List.Nodup.idxOf_getElem (List.nodup_range (n := word.length + 2)) p.val
    (by simpa only [List.length_range] using p.isLt)
  simp only [List.getElem_range] at index
  change (List.ofFn (vertex x height)).getD ((List.range (word.length + 2)).idxOf p.val) _ = _
  rw [index, List.getD_ofFn]

private theorem route_endpoints (e : Fin (graph x height).edges.length) :
    (route x height e).head? = some (vertexAt x height (graph x height).edges[e.val].1) ∧
    (route x height e).getLast? = some (vertexAt x height (graph x height).edges[e.val].2) := by
  by_cases h : e.val < word.length + 1
  · let g : Gap word := ⟨e.val, h⟩
    have read := path_endpoints (x := x) (height := height) (decide_eq_true h)
    change (graph x height).edges[e.val] = (g.castSucc.val, g.succ.val) at read
    rw [route_path h, read, vertexAt_val, vertexAt_val]
    change (pathRoute x height g).head? = some (vertex x height g.castSucc) ∧
      (pathRoute x height g).getLast? = some (vertex x height g.succ)
    unfold pathRoute
    split <;> simp_all
  · simp [route, h]

private def OnGap (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Gap word) (p : ℝ × ℝ) : Prop :=
  p.2 = (height (gapRun word g) : ℝ) ∧
    (x (gapLeft word g) : ℝ) ≤ p.1 ∧ p.1 ≤ (x (gapRight word g) : ℝ)

private def OnVertical (a y z : Nat) (p : ℝ × ℝ) : Prop :=
  p.1 = (a : ℝ) ∧ (min y z : ℕ) ≤ p.2 ∧ p.2 ≤ (max y z : ℕ)

private inductive OnPiece (e : Fin (graph x height).edges.length) (p : ℝ × ℝ) : Prop where
  | horizontal {g : Gap word} (index : e.val = g.val) (on : OnGap x height g p)
  | turn {j : Fin word.length} (index : e.val = j.succ.val) (turn : (word.get j).switchWalls = false)
      (on : OnVertical (x (markerPoint j)) (height (gapRun word j.castSucc))
        (height (gapRun word j.succ)) p)
  | contact {top bottom : Fin word.length} (late : ¬ e.val < word.length + 1)
      (read : (graph x height).edges[e.val] = ((markerPoint top).val, (markerPoint bottom).val))
      (contact : Contact x height top bottom)
      (on : OnVertical (x (markerPoint top)) (height (gapRun word top.castSucc))
        (height (gapRun word bottom.castSucc)) p)

private theorem onGap_of_segment (order : RayDiagram.WordDrawingOrder x height)
    {g : Gap word} {p : ℝ × ℝ} (on : p ∈ Orthogonal.segment (bend x height g) (vertex x height g.succ)) :
    OnGap x height g p := by
  rw [vertex_succ] at on
  simp only [bend, Orthogonal.segment, realPoint, Int.cast_natCast, mem_horizontal] at on
  obtain ⟨y, xx⟩ := on
  have lr := order.gaps g
  have bounds : (x (gapLeft word g) : ℝ) ≤ (x (gapRight word g) : ℝ) := by exact_mod_cast lr.le
  refine ⟨y, ?_⟩
  cases dir : goingRight word g.val
  · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at bounds ⊢
    rw [Set.uIcc_comm, Set.uIcc_of_le bounds] at xx
    exact xx
  · simp only [gapLeft, gapRight, dir, ↓reduceIte] at bounds ⊢
    rw [Set.uIcc_of_le bounds] at xx
    exact xx

private theorem onVertical_of_segment {a y z : Nat} {p : ℝ × ℝ}
    (on : p ∈ Orthogonal.segment (↑a, ↑y) (↑a, ↑z)) : OnVertical a y z p := by
  simpa [OnVertical, Orthogonal.segment, realPoint, mem_vertical, Set.uIcc, Nat.cast_min, Nat.cast_max] using on

private theorem turn_of_bend_ne {g : Gap word} (different : vertex x height g.castSucc ≠ bend x height g) :
    ∃ j : Fin word.length, g = j.succ ∧ (word.get j).switchWalls = false := by
  have nonzero : g.val ≠ 0 := by
    intro eq
    have zero : g = 0 := Fin.ext eq
    apply different
    simp [vertex, vertexPoint, bend, zero]
  let j : Fin word.length := ⟨g.val - 1, by have := g.isLt; omega⟩
  have same : g = j.succ := Fin.ext (by change g.val = g.val - 1 + 1; omega)
  refine ⟨j, same, Bool.eq_false_iff.mpr ?_⟩
  intro ray
  apply different
  exact start_height_of_ray (same ▸ markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray))

private theorem onPiece_of_support (order : RayDiagram.WordDrawingOrder x height)
    {e : Fin (graph x height).edges.length} {p : ℝ × ℝ} (on : p ∈ support (route x height e)) :
    OnPiece e p := by
  by_cases h : e.val < word.length + 1
  · let g : Gap word := ⟨e.val, h⟩
    change p ∈ support (route x height e) at on
    rw [show route x height e = pathRoute x height g from route_path h] at on
    unfold pathRoute at on
    split at on
    · exact .horizontal (g := g) rfl (onGap_of_segment order (mem_support_pair.mp on))
    · rename_i different
      rw [support_cons_cons, support_pair] at on
      rcases on with vertical | horizontal
      · obtain ⟨j, same, turn⟩ := turn_of_bend_ne different
        rw [same] at vertical
        have vertical' : p ∈ segment
            (↑(x (markerPoint j)), ↑(height (gapRun word j.castSucc)))
            (↑(x (markerPoint j)), ↑(height (gapRun word j.succ))) := by
          change p ∈ Orthogonal.segment (vertex x height j.castSucc.succ) (bend x height j.succ) at vertical
          rw [vertex_succ] at vertical
          exact vertical
        exact .turn (j := j) (congrArg Fin.val same) turn (onVertical_of_segment vertical')
      · exact .horizontal (g := g) rfl (onGap_of_segment order horizontal)
  · obtain ⟨top, bottom, contact, read⟩ := contact_endpoints (decide_eq_false h)
    rw [route_contact h read, mem_support_pair] at on
    change p ∈ Orthogonal.segment (vertex x height top.castSucc.succ) (vertex x height bottom.castSucc.succ) at on
    rw [vertex_succ, vertex_succ] at on
    have sameX : x bottom.castSucc.succ = x top.castSucc.succ := contact.1.2.2.2.symm
    rw [sameX] at on
    exact .contact h read contact (onVertical_of_segment on)

private def IsEnd (g : Gap word) (q : WordPoint word) : Prop :=
  q = g.castSucc ∨ q = g.succ

private theorem horizontal_overlap_ordered (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {g k : Gap word} (earlier : g.val < k.val) {p : ℝ × ℝ}
    (onG : OnGap x height g p) (onK : OnGap x height k p) :
    ∃ q, IsEnd g q ∧ IsEnd k q ∧ p = realPoint (vertex x height q) := by
  have y : height (gapRun word g) = height (gapRun word k) := by
    exact_mod_cast onG.1.symm.trans onK.1
  have same := injective y
  have weak := Horizontal.weak_order_on_run_of_gaps order.gaps (first := g) (last := k)
    (congrArg Fin.val same) (s := g.succ) (u := k.castSucc)
    (Nat.le_succ _) (Nat.le_succ _) (Nat.succ_le_of_lt earlier)
  have direction : goingRight word g.val = goingRight word k.val :=
    congrArg (fun r : RunIndex word => r.val % 2 == 0) same
  obtain ⟨atG, atK⟩ : p.1 = (x g.succ : ℝ) ∧ p.1 = (x k.castSucc : ℝ) := by
    rcases onG with ⟨_, leftG, rightG⟩
    rcases onK with ⟨_, leftK, rightK⟩
    cases dir : goingRight word k.val
    · rw [direction, dir] at weak
      simp only [Bool.false_eq_true, ↓reduceIte] at weak
      have cross : (x k.castSucc : ℝ) ≤ (x g.succ : ℝ) := by exact_mod_cast weak
      simp only [gapLeft, gapRight, direction, dir, Bool.false_eq_true, ↓reduceIte] at leftG rightK
      exact ⟨le_antisymm (rightK.trans cross) leftG, le_antisymm rightK (cross.trans leftG)⟩
    · rw [direction, dir] at weak
      simp only [↓reduceIte] at weak
      have cross : (x g.succ : ℝ) ≤ (x k.castSucc : ℝ) := by exact_mod_cast weak
      simp only [gapLeft, gapRight, direction, dir, ↓reduceIte] at rightG leftK
      exact ⟨le_antisymm rightG (cross.trans leftK), le_antisymm (rightG.trans cross) leftK⟩
  have eqX : x g.succ = x k.castSucc := by exact_mod_cast atG.symm.trans atK
  have endEq : g.succ = k.castSucc := by
    by_cases station : IsStation word k.castSucc
    · exact (stations station eqX.symm).symm
    · apply vertex_injective order injective stations
      rw [vertex_succ, start_height_of_ray station]
      simp [bend, eqX, y]
  refine ⟨g.succ, Or.inr rfl, Or.inl endEq, ?_⟩
  rw [vertex_succ]
  simpa [realPoint] using Prod.ext atG onG.1

private theorem horizontal_overlap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {g k : Gap word} (different : g.val ≠ k.val) {p : ℝ × ℝ}
    (onG : OnGap x height g p) (onK : OnGap x height k p) :
    ∃ q, IsEnd g q ∧ IsEnd k q ∧ p = realPoint (vertex x height q) := by
  rcases lt_or_gt_of_ne different with before | after
  · exact horizontal_overlap_ordered order injective stations before onG onK
  · obtain ⟨q, hk, hg, hp⟩ := horizontal_overlap_ordered order injective stations after onK onG
    exact ⟨q, hg, hk, hp⟩

private theorem vertical_gap_bounds {g : Gap word} {a b c : Nat} {p : ℝ × ℝ}
    (gap : OnGap x height g p) (vertical : OnVertical a b c p) :
    x (gapLeft word g) ≤ a ∧ a ≤ x (gapRight word g) ∧
      min b c ≤ height (gapRun word g) ∧ height (gapRun word g) ≤ max b c := by
  rcases gap with ⟨y, lo, hi⟩
  rcases vertical with ⟨xx, lower, upper⟩
  rw [xx] at lo hi
  rw [y] at lower upper
  exact_mod_cast And.intro lo (And.intro hi (And.intro lower upper))

private theorem horizontal_turn_overlap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : RayDiagram.ConnectorsClear (RayDiagram.drawWord x height))
    {g : Gap word} {j : Fin word.length} (different : g ≠ j.succ)
    (turn : (word.get j).switchWalls = false) {p : ℝ × ℝ}
    (gap : OnGap x height g p)
    (vertical : OnVertical (x (markerPoint j)) (height (gapRun word j.castSucc)) (height (gapRun word j.succ)) p) :
    g = j.castSucc ∧ p = realPoint (vertex x height (markerPoint j)) := by
  obtain ⟨lo, hi, above, below⟩ := vertical_gap_bounds gap vertical
  have same := (turn_gap_endpoint order injective stations clear turn lo hi above below).resolve_right different
  subst g
  refine ⟨rfl, ?_⟩
  change p = realPoint (vertex x height j.castSucc.succ)
  rw [vertex_succ]
  simpa [realPoint] using Prod.ext vertical.1 gap.1

private theorem horizontal_contact_overlap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {g : Gap word} {top bottom : Fin word.length} (contact : Contact x height top bottom)
    {p : ℝ × ℝ} (gap : OnGap x height g p)
    (vertical : OnVertical (x (markerPoint top)) (height (gapRun word top.castSucc))
      (height (gapRun word bottom.castSucc)) p) :
    ∃ j ∈ [top, bottom], IsEnd g (markerPoint j) ∧ p = realPoint (vertex x height (markerPoint j)) := by
  obtain ⟨lo, hi, above, below⟩ := vertical_gap_bounds gap vertical
  rw [min_eq_right contact.1.2.2.1.le] at above
  rw [max_eq_left contact.1.2.2.1.le] at below
  obtain ⟨j, hj, y, hg⟩ := contact_gap_endpoint order injective stations matched contact lo hi above below
  have xx : x (markerPoint top) = x (markerPoint j) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · rfl
    · exact contact.1.2.2.2
  refine ⟨j, hj, hg, ?_⟩
  rw [show markerPoint j = j.castSucc.succ from rfl, vertex_succ]
  simp only [realPoint, Int.cast_natCast]
  exact Prod.ext (vertical.1.trans (congrArg (fun a : Nat => (a : ℝ)) xx))
    (gap.1.trans (congrArg (fun a : Nat => (a : ℝ)) y.symm))

private theorem not_on_gap_endpoint {g : Gap word} {q : WordPoint word} (endpt : IsEnd g q)
    {a : Nat} (lo : x (gapLeft word g) < a) (hi : a < x (gapRight word g)) : a ≠ x q := by
  intro same
  rw [same] at lo hi
  rcases endpt with rfl | rfl <;>
    cases dir : goingRight word g.val <;> simp [gapLeft, gapRight, dir] at lo hi

private theorem contact_outside_gap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {g : Gap word} {top bottom : Fin word.length} (contact : Contact x height top bottom)
    (lo : x (gapLeft word g) < x (markerPoint top)) (hi : x (markerPoint top) < x (gapRight word g))
    (above : height (gapRun word bottom.castSucc) ≤ height (gapRun word g))
    (below : height (gapRun word g) ≤ height (gapRun word top.castSucc)) : False := by
  obtain ⟨j, member, _, endpt⟩ :=
    contact_gap_endpoint order injective stations matched contact lo.le hi.le above below
  rcases (by simpa using member : j = top ∨ j = bottom) with rfl | rfl
  · exact not_on_gap_endpoint endpt lo hi rfl
  · exact not_on_gap_endpoint endpt lo hi contact.1.2.2.2

private theorem ceiling_le_of_just_below {a b : Nat} {z : ℝ}
    (above : (a : ℝ) - 1 < z) (bound : z ≤ b) : a ≤ b := by
  by_contra! lt
  have cast : (b : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt lt)
  linarith

/-- The open strip of unit height immediately below the interior of a
gap contains no point of the ray-contact graph. -/
theorem route_avoids_strip_below_gap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {e : Fin (graph x height).edges.length} {g : Gap word} {p : ℝ × ℝ}
    (left : (x (gapLeft word g) : ℝ) < p.1) (right : p.1 < (x (gapRight word g) : ℝ))
    (above : (height (gapRun word g) : ℝ) - 1 < p.2) (below : p.2 < height (gapRun word g)) :
    p ∉ support (route x height e) := by
  intro present
  cases onPiece_of_support order present with
  | horizontal _ on =>
    have le := ceiling_le_of_just_below above on.1.le
    exact not_lt_of_ge (by exact_mod_cast le) (on.1 ▸ below)
  | @turn j _ turn on =>
    have lo : x (gapLeft word g) < x (markerPoint j) := by rw [on.1] at left; exact_mod_cast left
    have hi : x (markerPoint j) < x (gapRight word g) := by rw [on.1] at right; exact_mod_cast right
    have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp geometry.1
    have lower : min (height (gapRun word j.castSucc)) (height (gapRun word j.succ)) ≤ height (gapRun word g) :=
      by exact_mod_cast on.2.1.trans below.le
    have upper := ceiling_le_of_just_below above on.2.2
    have endpt := turn_gap_endpoint order injective stations clear turn lo.le hi.le lower upper
    have eq : IsEnd g (markerPoint j) := by
      rcases endpt with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact not_on_gap_endpoint eq lo hi rfl
  | @contact top bottom _ _ contact on =>
    unfold OnVertical at on
    rw [show min (height (gapRun word top.castSucc)) (height (gapRun word bottom.castSucc)) =
      height (gapRun word bottom.castSucc) from min_eq_right contact.1.2.2.1.le,
      show max (height (gapRun word top.castSucc)) (height (gapRun word bottom.castSucc)) =
        height (gapRun word top.castSucc) from max_eq_left contact.1.2.2.1.le] at on
    have lo : x (gapLeft word g) < x (markerPoint top) := by rw [on.1] at left; exact_mod_cast left
    have hi : x (markerPoint top) < x (gapRight word g) := by rw [on.1] at right; exact_mod_cast right
    exact contact_outside_gap order injective stations geometry.2 contact lo hi
      (by exact_mod_cast on.2.1.trans below.le) (ceiling_le_of_just_below above on.2.2)

/-- The open upward line of a visible ray is clear of the ray-contact
graph until it reaches the interior of its ceiling gap. -/
theorem route_avoids_visible_column (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (geometry : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {e : Fin (graph x height).edges.length} {g : Gap word} {j : Fin word.length} {p : ℝ × ℝ}
    (ray : (word.get j).switchWalls = true) (inside : InGap x (markerPoint j) g)
    (clear : ¬ ∃ k : Gap word, height (gapRun word j.castSucc) < height (gapRun word k) ∧
      height (gapRun word k) < height (gapRun word g) ∧
      x (runLeftPoint k).val ≤ x (markerPoint j) ∧ x (markerPoint j) ≤ x (runRightPoint k).val)
    (column : p.1 = x (markerPoint j)) (above : (height (gapRun word j.castSucc) : ℝ) < p.2)
    (below : p.2 < height (gapRun word g)) :
    p ∉ support (route x height e) := by
  intro present
  cases onPiece_of_support order present with
  | @horizontal k _ on =>
    rw [on.1] at above below
    have span := Horizontal.gap_in_run_span_of_gaps order.gaps k
    have left : x (gapLeft word k) ≤ x (markerPoint j) := by
      exact_mod_cast (on.2.1.trans_eq column)
    have right : x (markerPoint j) ≤ x (gapRight word k) := by
      exact_mod_cast (column.symm.trans_le on.2.2)
    exact clear ⟨k, by exact_mod_cast above, by exact_mod_cast below, span.1.trans left, right.trans span.2⟩
  | @turn k _ turn on =>
    have eq : x (markerPoint k) = x (markerPoint j) := by exact_mod_cast (on.1.symm.trans column)
    have same := markerPoint_injective (stations (turn_station turn) eq)
    rw [same, ray] at turn
    cases turn
  | @contact top bottom _ _ contact on =>
    unfold OnVertical at on
    rw [min_eq_right contact.1.2.2.1.le, max_eq_left contact.1.2.2.1.le] at on
    have eq : x (markerPoint top) = x (markerPoint j) := by exact_mod_cast (on.1.symm.trans column)
    by_cases high : height (gapRun word g) ≤ height (gapRun word top.castSucc)
    · exact contact_outside_gap order injective stations geometry.2 contact
        (eq.symm ▸ inside.1) (eq.symm ▸ inside.2) (by exact_mod_cast on.2.1.trans below.le) high
    · have lower : height (gapRun word j.castSucc) < height (gapRun word top.castSucc) := by
        exact_mod_cast above.trans_le on.2.2
      have span := Horizontal.gap_in_run_span_of_gaps order.gaps top.castSucc
      have edges := order.gaps top.castSucc
      have topSpan : x (runLeftPoint top.castSucc).val ≤ x (markerPoint top) ∧
          x (markerPoint top) ≤ x (runRightPoint top.castSucc).val := by
        change x (runLeftPoint top.castSucc).val ≤ x top.castSucc.succ ∧
          x top.castSucc.succ ≤ x (runRightPoint top.castSucc).val
        cases dir : goingRight word top.castSucc.val <;>
          simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at span edges <;> omega
      exact clear ⟨top.castSucc, lower, Nat.lt_of_not_ge high, eq ▸ topSpan⟩

private theorem vertical_overlap_ordered (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    {a b c d : Fin word.length} (ab : Contact x height a b) (cd : Contact x height c d)
    {p : ℝ × ℝ}
    (first : OnVertical (x (markerPoint a)) (height (gapRun word a.castSucc))
      (height (gapRun word b.castSucc)) p)
    (second : OnVertical (x (markerPoint c)) (height (gapRun word c.castSucc))
      (height (gapRun word d.castSucc)) p)
    (below : height (gapRun word a.castSucc) ≤ height (gapRun word d.castSucc)) :
    a = d ∧ p = realPoint (vertex x height (markerPoint a)) := by
  have hi := first.2.2
  have lo := second.2.1
  rw [max_eq_left ab.1.2.2.1.le] at hi
  rw [min_eq_right cd.1.2.2.1.le] at lo
  have low : height (gapRun word d.castSucc) ≤ height (gapRun word a.castSucc) := by
    exact_mod_cast lo.trans hi
  have y := below.antisymm low
  have xx : x (markerPoint a) = x (markerPoint c) := by exact_mod_cast first.1.symm.trans second.1
  refine ⟨ray_eq_of_same_height_and_x order.gaps injective ab.1.1 cd.1.2.1 y (xx.trans cd.1.2.2.2), ?_⟩
  change p = realPoint (vertex x height a.castSucc.succ)
  rw [vertex_succ]
  have py : p.2 = (height (gapRun word a.castSucc) : ℝ) := hi.antisymm (y ▸ lo)
  simpa [realPoint] using Prod.ext first.1 py

private theorem vertical_overlap (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    {a b c d : Fin word.length} (ab : Contact x height a b) (cd : Contact x height c d)
    (different : (a, b) ≠ (c, d)) {p : ℝ × ℝ}
    (first : OnVertical (x (markerPoint a)) (height (gapRun word a.castSucc))
      (height (gapRun word b.castSucc)) p)
    (second : OnVertical (x (markerPoint c)) (height (gapRun word c.castSucc))
      (height (gapRun word d.castSucc)) p) :
    ∃ j ∈ [a, b], j ∈ [c, d] ∧ p = realPoint (vertex x height (markerPoint j)) := by
  have xx : x (markerPoint a) = x (markerPoint c) := by exact_mod_cast first.1.symm.trans second.1
  rcases contact_interiors_disjoint order.gaps injective ab cd xx different with below | above
  · obtain ⟨same, hp⟩ := vertical_overlap_ordered order injective ab cd first second below
    exact ⟨a, by simp, by simp [same], hp⟩
  · obtain ⟨same, hp⟩ := vertical_overlap_ordered order injective cd ab second first above
    exact ⟨c, by simp [same], by simp, hp⟩

private def Incident (e : Fin (graph x height).edges.length) (q : WordPoint word) : Prop :=
  q.val = (graph x height).edges[e.val].1 ∨ q.val = (graph x height).edges[e.val].2

private theorem path_incident {e : Fin (graph x height).edges.length}
    {g : Gap word} (index : e.val = g.val) {q : WordPoint word} (endp : IsEnd g q) :
    Incident e q := by
  have first : e.val < word.length + 1 := index ▸ g.isLt
  unfold Incident
  rw [path_endpoints (decide_eq_true first), index]
  rcases endp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem contact_incident {e : Fin (graph x height).edges.length} {top bottom j : Fin word.length}
    (read : (graph x height).edges[e.val] = ((markerPoint top).val, (markerPoint bottom).val))
    (h : j ∈ [top, bottom]) : Incident e (markerPoint j) := by
  unfold Incident
  rw [read]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def CommonEndpoint (e f : Fin (graph x height).edges.length) (p : ℝ × ℝ) : Prop :=
  ∃ q, Incident e q ∧ Incident f q ∧ p = realPoint (vertex x height q)

private theorem CommonEndpoint.symm {e f : Fin (graph x height).edges.length} {p : ℝ × ℝ}
    (h : CommonEndpoint e f p) : CommonEndpoint f e p := by
  obtain ⟨q, qe, qf, hp⟩ := h
  exact ⟨q, qf, qe, hp⟩

private theorem turn_contact_disjoint {j top bottom : Fin word.length}
    (turn : (word.get j).switchWalls = false) (contact : Contact x height top bottom)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {p : ℝ × ℝ}
    (atTurn : OnVertical (x (markerPoint j)) (height (gapRun word j.castSucc))
      (height (gapRun word j.succ)) p)
    (atContact : OnVertical (x (markerPoint top)) (height (gapRun word top.castSucc))
      (height (gapRun word bottom.castSucc)) p) : False := by
  have eq : x (markerPoint j) = x (markerPoint top) := by exact_mod_cast atTurn.1.symm.trans atContact.1
  have station := turn_station turn
  have same := stations station eq
  exact markerPoint_not_station ((switchWalls_eq_isRay top).symm.trans contact.1.1) (same ▸ station)

private theorem horizontal_turn_meet (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : RayDiagram.ConnectorsClear (RayDiagram.drawWord x height))
    {e f : Fin (graph x height).edges.length} (different : e ≠ f)
    {g : Gap word} {j : Fin word.length} (eg : e.val = g.val) (fj : f.val = j.succ.val)
    (turn : (word.get j).switchWalls = false) {p : ℝ × ℝ} (gap : OnGap x height g p)
    (vertical : OnVertical (x (markerPoint j)) (height (gapRun word j.castSucc))
      (height (gapRun word j.succ)) p) : CommonEndpoint e f p := by
  have distinct : g ≠ j.succ := fun h => different (Fin.ext (eg.trans (h ▸ fj.symm)))
  obtain ⟨eq, hp⟩ := horizontal_turn_overlap order injective stations clear distinct turn gap vertical
  exact ⟨markerPoint j, path_incident eg (Or.inr (eq ▸ rfl)), path_incident fj (Or.inl rfl), hp⟩

private theorem horizontal_contact_meet (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {e f : Fin (graph x height).edges.length} {g : Gap word} {top bottom : Fin word.length}
    (eg : e.val = g.val)
    (read : (graph x height).edges[f.val] = ((markerPoint top).val, (markerPoint bottom).val))
    (contact : Contact x height top bottom) {p : ℝ × ℝ} (gap : OnGap x height g p)
    (vertical : OnVertical (x (markerPoint top)) (height (gapRun word top.castSucc))
      (height (gapRun word bottom.castSucc)) p) : CommonEndpoint e f p := by
  obtain ⟨j, hj, endp, hp⟩ := horizontal_contact_overlap order injective stations matched contact gap vertical
  exact ⟨_, path_incident eg endp, contact_incident read hj, hp⟩

private theorem pieces_meet (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (clear : RayDiagram.ConnectorsClear (RayDiagram.drawWord x height))
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {e f : Fin (graph x height).edges.length} (different : e ≠ f)
    {p : ℝ × ℝ} (ae : OnPiece e p) (bf : OnPiece f p) : CommonEndpoint e f p := by
  cases ae with
  | horizontal eg onG =>
    cases bf with
    | horizontal fk onK =>
      have distinct : _ ≠ _ := fun h => different (Fin.ext (eg.trans (h.trans fk.symm)))
      obtain ⟨q, qg, qk, hp⟩ := horizontal_overlap order injective stations distinct onG onK
      exact ⟨q, path_incident eg qg, path_incident fk qk, hp⟩
    | turn fj turn onJ => exact horizontal_turn_meet order injective stations clear different eg fj turn onG onJ
    | contact _ read contact onJ => exact horizontal_contact_meet order injective stations matched eg read contact onG onJ
  | @turn j ej turn onJ =>
    cases bf with
    | horizontal fg onG =>
      exact (horizontal_turn_meet order injective stations clear different.symm fg ej turn onG onJ).symm
    | @turn k fk _ onK =>
      have eq : x (markerPoint j) = x (markerPoint k) := by exact_mod_cast onJ.1.symm.trans onK.1
      have same := markerPoint_injective (stations (turn_station turn) eq)
      exact (different (Fin.ext (ej.trans ((congrArg (fun i : Fin word.length => i.succ.val) same).trans fk.symm)))).elim
    | contact _ _ contact onA => exact (turn_contact_disjoint turn contact stations onJ onA).elim
  | @contact a b he re ab onA =>
    cases bf with
    | horizontal fg onG => exact (horizontal_contact_meet order injective stations matched fg re ab onG onA).symm
    | turn _ turn onJ => exact (turn_contact_disjoint turn ab stations onJ onA).elim
    | @contact c d hf rf cd onC =>
      have distinct : (a, b) ≠ (c, d) := by
        intro same
        apply different (contact_edge_injective he hf _)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact re.trans rf.symm
      obtain ⟨j, h1, h2, hp⟩ := vertical_overlap order injective ab cd distinct onA onC
      exact ⟨_, contact_incident re h1, contact_incident rf h2, hp⟩

private theorem endpoints_declared {edge : Nat × Nat} (h : edge ∈ (graph x height).edges) :
    edge.1 ∈ (graph x height).vertices ∧ edge.2 ∈ (graph x height).vertices := by
  constructor <;> apply incidence_declared <;> exact List.mem_flatMap.mpr ⟨edge, h, by simp⟩

private theorem position_eq_vertexAt {v : Nat} (mem : v ∈ (graph x height).vertices) :
    drawingPosition (graph x height) (drawing x height) v = vertexAt x height v := by
  have bound : v < word.length + 2 := List.mem_range.mp mem
  exact (position_eq (⟨v, bound⟩ : WordPoint word)).trans
    (vertexAt_val (⟨v, bound⟩ : WordPoint word)).symm

/-- The route listed at an edge occurrence is its indexed geometric route. -/
theorem drawing_route (e : Fin (graph x height).edges.length) :
    (drawing x height).routes.getD e.val [] = route x height e := by
  change (List.ofFn (route x height)).getD e.val [] = _
  rw [List.getD_ofFn]

private theorem edge_loopless {edge : Nat × Nat} (h : edge ∈ (graph x height).edges) :
    edge.1 ≠ edge.2 := by
  obtain ⟨e, read⟩ := List.mem_iff_get.mp h
  rw [← read]
  change (graph x height).edges[e.val].1 ≠ (graph x height).edges[e.val].2
  cases marked : weight x height e
  · obtain ⟨a, b, contact, atEdge⟩ := contact_endpoints marked
    rw [atEdge]
    intro eq
    have same := markerPoint_injective (Fin.ext eq)
    exact (lt_irrefl _ (same ▸ contact.1.2.2.1))
  · simp [path_endpoints marked]

private theorem exists_incident (q : WordPoint word) :
    ∃ e : Fin (graph x height).edges.length, Incident e q := by
  have lt : q.val - 1 < word.length + 1 := by have := q.isLt; omega
  obtain ⟨e, read, _⟩ := path_at (x := x) (height := height) lt
  refine ⟨e, ?_⟩
  unfold Incident
  rw [read]
  rcases Nat.eq_zero_or_pos q.val with zero | pos
  · exact Or.inl (by simp [zero])
  · exact Or.inr (by simp; omega)

private theorem incident_mem_support {e : Fin (graph x height).edges.length} {q : WordPoint word}
    (incident : Incident e q) : realPoint (vertex x height q) ∈ support (route x height e) := by
  obtain ⟨first, last⟩ := route_endpoints e
  refine Or.inl ⟨vertex x height q, ?_, rfl⟩
  rcases incident with eq | eq
  · rw [← eq, vertexAt_val] at first
    have nonempty : route x height e ≠ [] := by intro h; simp [h] at first
    rw [List.head?_eq_some_head nonempty, Option.some.injEq] at first
    exact first ▸ List.head_mem nonempty
  · rw [← eq, vertexAt_val] at last
    have nonempty : route x height e ≠ [] := by intro h; simp [h] at last
    rw [List.getLast?_eq_some_getLast nonempty, Option.some.injEq] at last
    exact last ▸ List.getLast_mem nonempty

/-- Each vertex belongs to at least one original route. -/
theorem exists_route_through_vertex (q : WordPoint word) :
    ∃ e : Fin (graph x height).edges.length, realPoint (vertex x height q) ∈ support (route x height e) := by
  obtain ⟨e, incident⟩ := exists_incident (x := x) (height := height) q
  exact ⟨e, incident_mem_support incident⟩

/-- Simplicity and ray matching give an orthogonal embedding of the ray-contact graph. -/
theorem isPlanarDrawing_of_geometry (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height)) :
    IsPlanarOrthogonalDrawing (graph x height) (drawing x height) := by
  have clear := (RayDiagram.simpleCenterline_drawWord_iff_of_order order injective stations).mp checked.1
  have meet {e f : Fin (graph x height).edges.length} (different : e ≠ f) {p : ℝ × ℝ}
      (ae : p ∈ support (route x height e)) (bf : p ∈ support (route x height f)) :
      CommonEndpoint e f p :=
    pieces_meet order injective stations clear checked.2 different
      (onPiece_of_support order ae) (onPiece_of_support order bf)
  refine
    { vertexCount := by simp [drawing, graph]
      edgeCount := List.length_ofFn
      labelsNodup := List.nodup_range
      positionsNodup := List.nodup_ofFn_ofInjective (vertex_injective order injective stations)
      endpointsDeclared := fun _ h => endpoints_declared h
      loopless := fun _ h => edge_loopless h
      endpoints := ?_
      orthogonal := ?_
      simple := ?_
      avoidsVertices := ?_
      contacts := ?_ }
  · intro i hi
    rw [drawing_route ⟨i, hi⟩]
    obtain ⟨a, b⟩ := endpoints_declared (List.getElem_mem (l := (graph x height).edges) hi)
    rw [position_eq_vertexAt a, position_eq_vertexAt b]
    exact Or.inl (route_endpoints ⟨i, hi⟩)
  · intro i hi
    rw [drawing_route ⟨i, hi⟩]
    exact (route_valid order ⟨i, hi⟩).1
  · intro i hi
    rw [drawing_route ⟨i, hi⟩]
    exact (route_valid order ⟨i, hi⟩).2
  · intro i hi v mem on
    let e : Fin (graph x height).edges.length := ⟨i, hi⟩
    let q : WordPoint word := ⟨v, List.mem_range.mp mem⟩
    change Incident e q
    rw [drawing_route e, position_eq q] at on
    obtain ⟨f, incident⟩ := exists_incident (x := x) (height := height) q
    by_cases same : e = f
    · exact same ▸ incident
    · obtain ⟨r, here, _, eq⟩ := meet same on (incident_mem_support incident)
      have sameVertex := vertex_injective order injective stations (realPoint_injective eq)
      exact sameVertex ▸ here
  · intro i hi j hj different p onI onJ
    let e : Fin (graph x height).edges.length := ⟨i, hi⟩
    let f : Fin (graph x height).edges.length := ⟨j, hj⟩
    rw [drawing_route e] at onI
    rw [drawing_route f] at onJ
    obtain ⟨q, qi, qj, hp⟩ := meet (fun h => different (congrArg Fin.val h)) onI onJ
    exact ⟨q.val, List.mem_range.mpr q.isLt, qi, qj, by rwa [position_eq q]⟩

/-- A checked word diagram embeds its ray-contact graph. -/
theorem isPlanarDrawing (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    IsPlanarOrthogonalDrawing (graph x height) (drawing x height) :=
  isPlanarDrawing_of_geometry order injective stations (RayDiagram.geometryValid_of_check checked)

/-- The clockwise rotation computed from the checked diagram passes the genus-zero verifier. -/
theorem verifyGenusZero (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height)) :
    RotationCertificate.verifyGenusZero (graph x height)
      (OrthogonalDrawing.rotationCertificate (graph x height) (drawing x height)) = true :=
  OrthogonalDrawing.verifyGenusZero_rotationCertificate (isPlanarDrawing_of_geometry order injective stations checked)

/-- The actual clockwise rotation of a checked diagram has numerical genus zero. -/
theorem numericalGenusZero (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height)) :
    ((isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation).NumericalGenusZero :=
  (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.numericalGenusZero
    incidence_declared (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.realizes_rotation

open OrthogonalDrawing

private theorem sourceRoute_eq_reverse (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (e : Fin (graph x height).edges.length) :
    sourceRoute (graph x height) (drawing x height) e.val = (route x height e).reverse := by
  obtain ⟨a, b⟩ := endpoints_declared (List.getElem_mem (l := (graph x height).edges) e.isLt)
  have aPos := position_eq_vertexAt a
  have bPos := position_eq_vertexAt b
  have different : vertexAt x height (graph x height).edges[e.val].1 ≠
      vertexAt x height (graph x height).edges[e.val].2 := by
    let u : WordPoint word := ⟨(graph x height).edges[e.val].1, List.mem_range.mp a⟩
    let v : WordPoint word := ⟨(graph x height).edges[e.val].2, List.mem_range.mp b⟩
    rw [show vertexAt x height (graph x height).edges[e.val].1 = vertex x height u from vertexAt_val u,
      show vertexAt x height (graph x height).edges[e.val].2 = vertex x height v from vertexAt_val v]
    intro eq
    exact edge_loopless (List.getElem_mem e.isLt) (congrArg Fin.val (vertex_injective order injective stations eq))
  rw [sourceRoute, drawing_route e, sourceStart, List.getD_eq_getElem _ _ e.isLt, bPos, (route_endpoints e).1]
  simp [different]

private theorem dartRank_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (e : Fin (graph x height).edges.length) (side : Bool) :
    dartRank (graph x height) (drawing x height) (Dart.index (e, side)) =
      clockwiseRank (drawingPosition (graph x height) (drawing x height) (Dart.vertex (e, side)))
        ((route x height e).getD (if side then (route x height e).length - 2 else 1) (0, 0)) := by
  simp only [dartRank, endpoint, Dart.vertex_index, exitNeighbor_index,
    sourceRoute_eq_reverse order injective stations, List.reverse_reverse]
  split <;> rfl

private theorem dart_vertex_false (e : Fin (graph x height).edges.length) :
    Dart.vertex (e, false) = (graph x height).edges[e.val].1 :=
  (congrArg Prod.fst (Dart.edge_eq_vertices e)).symm

private theorem dart_vertex_true (e : Fin (graph x height).edges.length) :
    Dart.vertex (e, true) = (graph x height).edges[e.val].2 :=
  (congrArg Prod.snd (Dart.edge_eq_vertices e)).symm

private theorem contact_rank (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {e : Fin (graph x height).edges.length} (h : weight x height e = false) (side : Bool) :
    dartRank (graph x height) (drawing x height) (Dart.index (e, side)) = if side then 3 else 1 := by
  obtain ⟨top, bottom, contact, read⟩ := contact_endpoints h
  have late : ¬ e.val < word.length + 1 := of_decide_eq_false h
  have y := contact.1.2.2.1
  have xx : x top.castSucc.succ = x bottom.castSucc.succ := contact.1.2.2.2
  rw [dartRank_eq order injective stations, route_contact late read]
  cases side
  · rw [dart_vertex_false, read, position_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
    change clockwiseRank (vertex x height top.castSucc.succ) (vertex x height bottom.castSucc.succ) = 1
    rw [vertex_succ, vertex_succ]
    simp [clockwiseRank, direction, xx, Nat.not_lt.mpr y.le]
  · rw [dart_vertex_true, read, position_eq]
    simp only [↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero]
    change clockwiseRank (vertex x height bottom.castSucc.succ) (vertex x height top.castSucc.succ) = 3
    rw [vertex_succ, vertex_succ]
    simp [clockwiseRank, direction, xx, y]

private theorem rank_east {a b : Point} (increasing : a.1 < b.1) : clockwiseRank a b = 0 := by
  simp [clockwiseRank, direction, increasing]

private theorem rank_west {a b : Point} (decreasing : b.1 < a.1) : clockwiseRank a b = 2 := by
  simp [clockwiseRank, direction, decreasing, not_lt_of_gt decreasing]

private theorem rank_path_end (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {e : Fin (graph x height).edges.length} (marked : weight x height e = true) :
    dartRank (graph x height) (drawing x height) (Dart.index (e, true)) =
      if goingRight word e.val then 2 else 0 := by
  have bound : e.val < word.length + 1 := of_decide_eq_true marked
  let g : Gap word := ⟨e.val, bound⟩
  have read : (graph x height).edges[e.val] = (g.castSucc.val, g.succ.val) := path_endpoints marked
  have neighbor :
      (pathRoute x height g).getD ((pathRoute x height g).length - 2) (0, 0) = bend x height g := by
    unfold pathRoute
    split <;> rfl
  rw [dartRank_eq order injective stations, dart_vertex_true, read, position_eq,
    show route x height e = pathRoute x height g from route_path bound]
  simp only [↓reduceIte, neighbor]
  change clockwiseRank (vertex x height g.succ) (bend x height g) = if goingRight word g.val then 2 else 0
  have gap := order.gaps g
  cases dir : goingRight word g.val
  · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at gap ⊢
    apply rank_east
    simpa [vertex, vertexPoint, bend] using gap
  · simp only [gapLeft, gapRight, dir, ↓reduceIte] at gap ⊢
    apply rank_west
    simpa [vertex, vertexPoint, bend] using gap

private theorem rank_path_start_ray (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {e : Fin (graph x height).edges.length} {g : Gap word} (index : e.val = g.val)
    (ray : ¬ IsStation word g.castSucc) :
    dartRank (graph x height) (drawing x height) (Dart.index (e, false)) =
      if goingRight word g.val then 0 else 2 := by
  have bound : e.val < word.length + 1 := index ▸ g.isLt
  have read : (graph x height).edges[e.val] = (g.castSucc.val, g.succ.val) := by
    simpa [index] using path_endpoints (x := x) (height := height) (decide_eq_true bound)
  have path : route x height e = pathRoute x height g := by
    rw [route_path bound, show (⟨e.val, bound⟩ : Gap word) = g from Fin.ext index]
  rw [dartRank_eq order injective stations, dart_vertex_false, read, position_eq, path,
    pathRoute, ite_eq_left (start_height_of_ray ray)]
  simp only [Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
  have gap := order.gaps g
  cases dir : goingRight word g.val
  · simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ↓reduceIte] at gap ⊢
    apply rank_west
    simpa [vertex, vertexPoint, bend] using gap
  · simp only [gapLeft, gapRight, dir, ↓reduceIte] at gap ⊢
    apply rank_east
    simpa [vertex, vertexPoint, bend] using gap

private theorem exists_path_rank_at_ray (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    {rank : Nat} (horizontal : rank = 0 ∨ rank = 2) :
    ∃ a : Dart (graph x height), a.vertex = (markerPoint j).val ∧ weight x height a.1 = true ∧
      dartRank (graph x height) (drawing x height) a.index = rank := by
  obtain ⟨incoming, before, inPath⟩ := path_at (x := x) (height := height) j.castSucc.isLt
  obtain ⟨outgoing, after, outPath⟩ := path_at (x := x) (height := height) j.succ.isLt
  have arrives : Dart.vertex (incoming, true) = (markerPoint j).val := by rw [dart_vertex_true, before]; rfl
  have leaves : Dart.vertex (outgoing, false) = (markerPoint j).val := by rw [dart_vertex_false, after]; rfl
  have inIndex : incoming.val = j.castSucc.val :=
    congrArg Prod.fst ((path_endpoints inPath).symm.trans before)
  have outIndex : outgoing.val = j.succ.val :=
    congrArg Prod.fst ((path_endpoints outPath).symm.trans after)
  have forward : goingRight word j.castSucc.val = goingRight word j.succ.val :=
    congrArg (fun r : RunIndex word => r.val % 2 == 0) (ray_same_run j ray)
  have rIn := rank_path_end order injective stations inPath
  rw [inIndex, forward] at rIn
  have rOut := rank_path_start_ray order injective stations outIndex
    (markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray))
  cases dir : goingRight word j.succ.val <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at rIn rOut
  · rcases horizontal with rfl | rfl
    · exact ⟨(incoming, true), arrives, inPath, rIn⟩
    · exact ⟨(outgoing, false), leaves, outPath, rOut⟩
  · rcases horizontal with rfl | rfl
    · exact ⟨(outgoing, false), leaves, outPath, rOut⟩
    · exact ⟨(incoming, true), arrives, inPath, rIn⟩

private theorem rotate_eq_of_first_rank
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {a b : Dart (graph x height)} (same : b.vertex = a.vertex)
    {step : Nat} (bound : step < 4)
    (rank : dartRank (graph x height) (drawing x height) b.index =
      (dartRank (graph x height) (drawing x height) a.index + step + 1) % 4)
    (clear : ∀ k < step, ∀ c : Dart (graph x height), c.vertex = a.vertex →
      dartRank (graph x height) (drawing x height) c.index ≠
        (dartRank (graph x height) (drawing x height) a.index + k + 1) % 4) :
    hd.isEmbedding_polygonalDrawing.rotation.rotate a = b := by
  let G := graph x height
  let d := drawing x height
  apply (Dart.indexEquiv G).injective
  apply Fin.ext
  change (hd.isEmbedding_polygonalDrawing.rotation.rotate a).index = b.index
  rw [← clockwiseSuccessor_eq_rotate hd]
  have endpointEq (c : Dart G) : endpoint G c.index = c.vertex := Dart.vertex_index c
  apply clockwiseSuccessor_eq_of_firstRay G d (j := b.index) (Dart.indexEquiv G b).isLt bound
    (by simpa only [endpointEq] using same) rank
  · intro k hk i hi hv
    let c := (Dart.indexEquiv G).symm ⟨i, hi⟩
    have index : c.index = i := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨i, hi⟩)
    rw [← index, endpointEq, endpointEq] at hv
    rw [← index]
    exact clear k hk c hv
  · intro i hi hv hr
    let c := (Dart.indexEquiv G).symm ⟨i, hi⟩
    have index : c.index = i := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨i, hi⟩)
    rw [← index, endpointEq, endpointEq] at hv
    have cv : c.vertex = b.vertex := hv.trans same.symm
    rw [← index] at hr
    have eq := hd.isEmbedding_polygonalDrawing.realizes_rotation.directions_injective c b cv
      (by rw [hd.direction_polygonalDrawing, hd.direction_polygonalDrawing, hr])
    exact index.symm.trans (congrArg Dart.index eq)

private theorem ray_at_contact_end {e : Fin (graph x height).edges.length} (h : weight x height e = false)
    (side : Bool) :
    ∃ j : Fin word.length, (word.get j).switchWalls = true ∧
      (Dart.vertex (e, side)) = (markerPoint j).val := by
  obtain ⟨top, bottom, contact, read⟩ := contact_endpoints h
  cases side
  · exact ⟨top, contact.1.1, (dart_vertex_false e).trans (congrArg Prod.fst read)⟩
  · exact ⟨bottom, contact.1.2.1, (dart_vertex_true e).trans (congrArg Prod.snd read)⟩

/-- In the geometric face walk, every vertical ray contact is followed by a path edge. -/
theorem faceNext_path_of_contact (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    (d : Dart (graph x height)) (contact : weight x height d.1 = false) :
    let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
    weight x height (r.faceNext d).1 = true := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let r := hd.isEmbedding_polygonalDrawing.rotation
  change weight x height (r.rotate.symm d.reverse).1 = true
  have reversed : weight x height d.reverse.1 = false := contact
  obtain ⟨j, ray, atJ⟩ := ray_at_contact_end reversed d.reverse.2
  have cr := contact_rank order injective stations reversed d.reverse.2
  let rank : Nat := if d.reverse.2 then 2 else 0
  have horizontal : rank = 0 ∨ rank = 2 := by unfold rank; split <;> simp
  obtain ⟨a, av, aPath, ar⟩ := exists_path_rank_at_ray order injective stations ray horizontal
  have same : d.reverse.vertex = a.vertex := atJ.trans av.symm
  have ranks : dartRank (graph x height) (drawing x height) d.reverse.index =
      (dartRank (graph x height) (drawing x height) a.index + 1) % 4 := by
    rw [cr, ar]
    unfold rank
    split <;> decide
  have turn : r.rotate a = d.reverse :=
    rotate_eq_of_first_rank hd same (step := 0) (by decide) (by simpa only [Nat.add_zero] using ranks)
      (fun k hk => (Nat.not_lt_zero k hk).elim)
  simpa only [← turn, Equiv.symm_apply_apply] using aPath

private theorem route_length_ge_two (e : Fin (graph x height).edges.length) :
    2 ≤ (route x height e).length := by
  unfold route
  split
  · unfold pathRoute
    split <;> simp
  · simp

private theorem polygonal_route_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    (e : Fin (graph x height).edges.length) :
    hd.polygonalDrawing.route e = toPolygonalRoute (route x height e) (route_length_ge_two e) := by
  simp only [IsPlanarOrthogonalDrawing.polygonalDrawing]
  congr 1
  rw [sourceRoute_eq_reverse order injective stations, List.reverse_reverse]

private theorem support_onPiece (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {z : ℂ} (mem : z ∈ hd.polygonalDrawing.support) :
    ∃ e, OnPiece (x := x) (height := height) e (z.re, z.im) := by
  rcases mem with hVertex | hRoutes
  · obtain ⟨v, hv, rfl⟩ := hVertex
    let q : WordPoint word := ⟨v, List.mem_range.mp hv⟩
    obtain ⟨e, inc⟩ := exists_incident (x := x) (height := height) q
    refine ⟨e, onPiece_of_support order ?_⟩
    change Complex.equivRealProdCLM (complexPoint (drawingPosition (graph x height) (drawing x height) q.val))
      ∈ support (route x height e)
    rw [position_eq, equivRealProd_complexPoint]
    exact incident_mem_support inc
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hRoutes
    rw [polygonal_route_eq order injective stations hd] at he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    exact ⟨e, onPiece_of_support order (eval_toPolygonalRoute_mem_support _ _ i ht)⟩

/-- No part of the polygonal ray-contact drawing lies below the horizontal axis. -/
theorem support_im_nonneg (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {z : ℂ} (mem : z ∈ hd.polygonalDrawing.support) : 0 ≤ z.im := by
  obtain ⟨e, piece⟩ := support_onPiece order injective stations hd mem
  cases piece with
  | horizontal _ on =>
    have y := on.1
    dsimp only at y
    rw [y]
    exact Nat.cast_nonneg _
  | turn _ _ on => exact (Nat.cast_nonneg _).trans on.2.1
  | contact _ _ _ on => exact (Nat.cast_nonneg _).trans on.2.1

/-- At any noninteger abscissa the drawing only meets horizontal runs. -/
theorem run_of_support_off_grid (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {z : ℂ} (mem : z ∈ hd.polygonalDrawing.support) (offGrid : ∀ n : Nat, z.re ≠ n) :
    ∃ r ∈ RayDiagram.drawWord x height,
      z.im = (r.height : ℝ) ∧ (r.left : ℝ) ≤ z.re ∧ z.re ≤ (r.right : ℝ) := by
  obtain ⟨e, piece⟩ := support_onPiece order injective stations hd mem
  cases piece with
  | @horizontal g _ on =>
    obtain ⟨r, hr, h, lo, hi⟩ := RayDiagram.drawWord_run_of_gap_of_order order.gaps injective g
    obtain ⟨a, b⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps g
    rw [← lo] at a
    rw [← hi] at b
    exact ⟨r, hr, by rw [h]; exact on.1, (Nat.cast_le.mpr a).trans on.2.1, on.2.2.trans (Nat.cast_le.mpr b)⟩
  | turn _ _ on => exact (offGrid _ on.1).elim
  | contact _ _ _ on => exact (offGrid _ on.1).elim

private theorem pathRoute_tail_points (g : Gap word) (h : 2 ≤ (pathRoute x height g).length) :
    let p := toPolygonalRoute (pathRoute x height g) h
    ∃ i : Fin p.segments,
      p.point i.castSucc = complexPoint (bend x height g) ∧
      p.point i.succ = complexPoint (vertex x height g.succ) := by
  revert h
  unfold pathRoute
  split
  · intro
    exact ⟨0, rfl, rfl⟩
  · intro
    exact ⟨1, rfl, rfl⟩

/-- The final segment of a gap's route goes from its bend to its successor,
at the height of the gap's run. -/
theorem polygonal_path_segment (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {e : Fin (graph x height).edges.length} {g : Fin (word.length + 1)} (index : e.val = g.val) :
    let D := hd.polygonalDrawing
    ∃ i : Fin (D.route e).segments,
      D.segmentStart ⟨e, i⟩ = ⟨x g.castSucc, height (gapRun word g)⟩ ∧
      D.segmentFinish ⟨e, i⟩ = ⟨x g.succ, height (gapRun word g)⟩ := by
  have bound : e.val < word.length + 1 := index ▸ g.isLt
  have eq : route x height e = pathRoute x height g := by
    rw [route_path bound, show (⟨e.val, bound⟩ : Gap word) = g from Fin.ext index]
  have hs : 2 ≤ (pathRoute x height g).length := eq ▸ route_length_ge_two e
  have routeEq : hd.polygonalDrawing.route e = toPolygonalRoute (pathRoute x height g) hs := by
    rw [polygonal_route_eq order injective stations hd]
    congr 1
  change ∃ i : Fin (hd.polygonalDrawing.route e).segments,
    (hd.polygonalDrawing.route e).point i.castSucc = _ ∧
    (hd.polygonalDrawing.route e).point i.succ = _
  rw [routeEq]
  obtain ⟨i, a, b⟩ := pathRoute_tail_points g hs
  rw [vertex_succ] at b
  exact ⟨i, a, b⟩

/-- The listed dart along a gap, with the selected endpoint tag. -/
def gapDart (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) (side : Bool) : Dart (graph x height) :=
  (⟨g.val, by
    obtain ⟨e, edge, marked⟩ := path_at (x := x) (height := height) g.isLt
    have index : g.val = e.val := congrArg Prod.fst (edge.symm.trans (path_endpoints marked))
    exact index.symm ▸ e.isLt⟩, side)

/-- The face to the right of this dart is below the gap. -/
def ceilingDart (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Dart (graph x height) :=
  gapDart x height g (!goingRight word g.val)

/-- The face to the right of this dart is above the gap. -/
def floorDart (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (g : Fin (word.length + 1)) : Dart (graph x height) :=
  gapDart x height g (goingRight word g.val)

/-- A dart of a gap always selects a weighted path edge. -/
theorem gapDart_weight (g : Gap word) (b : Bool) :
    weight x height (gapDart x height g b).1 = true :=
  decide_eq_true g.isLt

private theorem gapDart_vertex (g : Gap word) (b : Bool) :
    (gapDart x height g b).vertex = if b then g.succ.val else g.castSucc.val := by
  have h := path_endpoints (gapDart_weight (x := x) (height := height) g b)
  cases b
  · exact (dart_vertex_false _).trans (congrArg Prod.fst h)
  · exact (dart_vertex_true _).trans (congrArg Prod.snd h)

private theorem no_north_dart_of_no_contact (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (noContact : ∀ t, ¬ Contact x height t j)
    (d : Dart (graph x height)) (atRay : d.vertex = (markerPoint j).val) :
    dartRank (graph x height) (drawing x height) d.index ≠ 3 := by
  obtain ⟨e, b⟩ := d
  cases weighted : weight x height e
  · have rank := contact_rank order injective stations weighted b
    cases b
    · rw [rank]
      decide
    · obtain ⟨top, bottom, contact, read⟩ := contact_endpoints weighted
      rw [dart_vertex_true, read] at atRay
      have same := markerPoint_injective (Fin.ext atRay)
      exact (noContact top (same ▸ contact)).elim
  · cases b
    · have read := path_endpoints weighted
      rw [dart_vertex_false, read] at atRay
      have rank := rank_path_start_ray order injective stations (g := j.succ) atRay
        (markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray))
      rw [rank]
      split <;> decide
    · rw [rank_path_end order injective stations weighted]
      split <;> decide

/-- The westward path dart arriving at a ray marker, with the face above it. -/
def floorIncoming (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (j : Fin word.length) : Dart (graph x height) :=
  if goingRight word j.succ.val then floorDart x height j.succ else floorDart x height j.castSucc

/-- The westward path dart leaving a ray marker, with the face above it. -/
def floorOutgoing (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (j : Fin word.length) : Dart (graph x height) :=
  if goingRight word j.succ.val then floorDart x height j.castSucc else floorDart x height j.succ

/-- With no upward contact there is a straight westward face step at the ray. -/
theorem faceNext_floor_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (noContact : ∀ t, ¬ Contact x height t j) :
    let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
    r.faceNext (floorIncoming x height j) = floorOutgoing x height j := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let incoming := floorIncoming x height j
  let outgoing := floorOutgoing x height j
  let G := graph x height
  let d := drawing x height
  have prev := rank_path_end order injective stations (gapDart_weight (x := x) (height := height) j.castSucc true)
  have next := rank_path_start_ray order injective stations (e := (gapDart x height j.succ false).1) rfl
    (markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray))
  change dartRank G d (gapDart x height j.castSucc true).index =
    (if goingRight word j.castSucc.val then 2 else 0) at prev
  change dartRank G d (gapDart x height j.succ false).index =
    (if goingRight word j.succ.val then 0 else 2) at next
  have dirEq : goingRight word j.castSucc.val = goingRight word j.succ.val :=
    congrArg (fun r : RunIndex word => r.val % 2 == 0) (ray_same_run j ray)
  have p : incoming.reverse.vertex = (markerPoint j).val ∧ dartRank G d incoming.reverse.index = 0 := by
    cases dir : goingRight word j.succ.val
    · simp only [incoming, floorIncoming, floorDart, dirEq, dir, Bool.false_eq_true, ↓reduceIte]
      change (gapDart x height j.castSucc true).vertex = _ ∧
        dartRank G d (gapDart x height j.castSucc true).index = 0
      exact ⟨gapDart_vertex _ true, by simpa only [dirEq, dir, Bool.false_eq_true, ↓reduceIte] using prev⟩
    · simp only [incoming, floorIncoming, floorDart, dir, ↓reduceIte]
      change (gapDart x height j.succ false).vertex = _ ∧
        dartRank G d (gapDart x height j.succ false).index = 0
      exact ⟨gapDart_vertex _ false, by simpa only [dir, ↓reduceIte] using next⟩
  have q : outgoing.vertex = (markerPoint j).val ∧ dartRank G d outgoing.index = 2 := by
    cases dir : goingRight word j.succ.val
    · simp only [outgoing, floorOutgoing, floorDart, dir, Bool.false_eq_true, ↓reduceIte]
      exact ⟨gapDart_vertex _ false, by simpa only [dir, Bool.false_eq_true, ↓reduceIte] using next⟩
    · simp only [outgoing, floorOutgoing, floorDart, dirEq, dir, ↓reduceIte]
      exact ⟨gapDart_vertex _ true, by simpa only [dirEq, dir, ↓reduceIte] using prev⟩
  have step : hd.isEmbedding_polygonalDrawing.rotation.rotate outgoing = incoming.reverse := by
    apply rotate_eq_of_first_rank hd (p.1.trans q.1.symm) (step := 1) (by decide)
    · change dartRank G d incoming.reverse.index = (dartRank G d outgoing.index + 1 + 1) % 4
      rw [p.2, q.2]
    · intro k hk c hc
      have zero : k = 0 := by omega
      rw [zero, q.2]
      exact no_north_dart_of_no_contact order injective stations ray noContact c (hc.trans q.1)
  change hd.isEmbedding_polygonalDrawing.rotation.rotate.symm incoming.reverse = outgoing
  rw [← step, Equiv.symm_apply_apply]

private theorem faceEast_floorDart (r : RotationSystem (graph x height)) (g : Gap word) :
    faceEast r (floorDart x height g) = false := by
  unfold faceEast floorDart
  rw [ite_eq_left (gapDart_weight g (goingRight word g.val))]
  change (goingRight word g.val ^^ goingRight word g.val) = false
  simp

/-- A ray without an upward contact contributes a straight event on its upper face. -/
theorem straightEvent_floorIncoming (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (noContact : ∀ t, ¬ Contact x height t j) :
    let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
    straightEvent r (floorIncoming x height j) = true := by
  let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
  change straightEvent r (floorIncoming x height j) = true
  have faceNext := faceNext_floor_eq order injective stations checked ray noContact
  change r.faceNext _ = _ at faceNext
  unfold straightEvent
  rw [faceNext]
  have weighted (g : Gap word) : weight x height (floorDart x height g).1 = true :=
    gapDart_weight g _
  cases dir : goingRight word j.succ.val <;>
    simp only [floorIncoming, floorOutgoing, dir, Bool.false_eq_true, ↓reduceIte,
      weighted, faceEast_floorDart, Bool.and_self, beq_self_eq_true]

/-- The straight event above a ray lies on the face of its following word gap. -/
theorem floorIncoming_face_eq (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (noContact : ∀ t, ¬ Contact x height t j) :
    let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
    (Quotient.mk _ (floorIncoming x height j) : r.Face) = Quotient.mk _ (floorDart x height j.succ) := by
  let r := (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation
  change (Quotient.mk _ (floorIncoming x height j) : r.Face) = _
  cases dir : goingRight word j.succ.val
  · have next : r.faceNext (floorIncoming x height j) = floorOutgoing x height j :=
      faceNext_floor_eq order injective stations checked ray noContact
    rw [← r.face_eq_next (floorIncoming x height j), next]
    simp only [floorOutgoing, dir, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [floorIncoming, dir, ↓reduceIte]
    rfl

private theorem rotate_faceNext (r : RotationSystem (graph x height)) (d : Dart (graph x height)) :
    r.rotate (r.faceNext d) = d.reverse :=
  r.rotate.apply_symm_apply d.reverse

private theorem faceNext_vertex (r : RotationSystem (graph x height)) (d : Dart (graph x height)) :
    (r.faceNext d).vertex = d.reverse.vertex :=
  (r.vertex_rotate _).symm.trans (congrArg Dart.vertex (rotate_faceNext r d))

private theorem faceEast_path (r : RotationSystem (graph x height)) {d : Dart (graph x height)}
    (path : weight x height d.1 = true) :
    faceEast r d = (goingRight word d.1.val ^^ d.2) := by
  unfold faceEast
  rw [ite_eq_left path]
  rfl

private theorem faceEast_reverse_path (r : RotationSystem (graph x height)) {d : Dart (graph x height)}
    (path : weight x height d.1 = true) :
    faceEast r d.reverse = !(faceEast r d) := by
  rw [faceEast_path r path, faceEast_path r (d := d.reverse) path]
  rcases d with ⟨e, side⟩
  change (goingRight word e.val ^^ !side) = !(goingRight word e.val ^^ side)
  cases side <;> cases goingRight word e.val <;> rfl

private theorem rank_path_at_marker (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (r : RotationSystem (graph x height)) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {d : Dart (graph x height)}
    (path : weight x height d.1 = true) (atRay : d.vertex = (markerPoint j).val) :
    dartRank (graph x height) (drawing x height) d.index = if faceEast r d then 0 else 2 := by
  rw [faceEast_path r path]
  rcases d with ⟨e, side⟩
  cases side
  · rw [dart_vertex_false, path_endpoints path] at atRay
    have index : e.val = j.succ.val := atRay
    rw [rank_path_start_ray order injective stations index
      (markerPoint_not_station ((switchWalls_eq_isRay j).symm.trans ray))]
    change (if goingRight word j.succ.val then 0 else 2) =
      if (goingRight word e.val ^^ false) then 0 else 2
    rw [index]
    cases goingRight word j.succ.val <;> rfl
  · rw [rank_path_end order injective stations path]
    cases goingRight word e.val <;> rfl

private theorem straightEvent_next_path (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {d : Dart (graph x height)}
    (straight : straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation d = true) :
    weight x height
      ((isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation.faceNext d).1 = true := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let r := hd.isEmbedding_polygonalDrawing.rotation
  let c := r.faceNext d
  let n := r.faceNext c
  let rank := dartRank (graph x height) (drawing x height)
  change straightEvent r d = true at straight
  obtain ⟨path, sameEast⟩ := Bool.and_eq_true_iff.mp straight
  change weight x height c.1 = true
  cases h : weight x height c.1
  · exfalso
    have revPath : weight x height d.reverse.1 = true := path
    have nextPath : weight x height n.1 = true := faceNext_path_of_contact order injective stations checked c h
    have cEast : faceEast r c = faceEast r n := by
      rw [faceEast_path r nextPath]
      unfold faceEast
      rw [ite_eq_right (Bool.eq_false_iff.mp h)]
      rfl
    have east : faceEast r d = faceEast r n := (beq_iff_eq.mp sameEast).trans cEast
    obtain ⟨j, ray, cj⟩ := ray_at_contact_end h c.2
    obtain ⟨k, kray, ck⟩ := ray_at_contact_end h c.reverse.2
    have here : d.reverse.vertex = (markerPoint j).val := (faceNext_vertex r d).symm.trans cj
    have across : n.vertex = (markerPoint k).val := (faceNext_vertex r c).trans ck
    let target : Nat := if c.2 then 0 else 2
    obtain ⟨a, av, _, ar⟩ := exists_path_rank_at_ray order injective stations ray
      (rank := target) (by unfold target; split <;> simp)
    obtain ⟨b, bv, _, br⟩ := exists_path_rank_at_ray order injective stations kray
      (rank := target) (by unfold target; split <;> simp)
    change rank a.index = target at ar
    change rank b.index = target at br
    have cr : rank c.index = if c.2 then 3 else 1 := contact_rank order injective stations h c.2
    have clr : rank c.reverse.index = if (!c.2) then 3 else 1 := contact_rank order injective stations h c.reverse.2
    have stepA : r.rotate c = a := by
      apply rotate_eq_of_first_rank hd (av.trans cj.symm) (step := 0) (by decide)
      · change rank a.index = (rank c.index + 0 + 1) % 4
        rw [ar, cr]
        cases tag : c.2 <;> simp [target, tag]
      · intro i hi
        omega
    have stepB : r.rotate b = c.reverse := by
      apply rotate_eq_of_first_rank hd (ck.trans bv.symm) (step := 0) (by decide)
      · change rank c.reverse.index = (rank b.index + 0 + 1) % 4
        rw [br, clr]
        cases tag : c.2 <;> simp [target, tag]
      · intro i hi
        omega
    have ea : d.reverse = a := (rotate_faceNext r d).symm.trans stepA
    have eb : n = b := r.rotate.injective ((rotate_faceNext r c).trans stepB.symm)
    have rd : rank d.reverse.index = if faceEast r d.reverse then 0 else 2 :=
      rank_path_at_marker order injective stations r ray revPath here
    have rn : rank n.index = if faceEast r n then 0 else 2 :=
      rank_path_at_marker order injective stations r kray nextPath across
    have rdRank : rank d.reverse.index = target := ea.symm ▸ ar
    have rnRank : rank n.index = target := eb.symm ▸ br
    have opposites := faceEast_reverse_path r path
    rw [rdRank, opposites, east] at rd
    rw [rnRank] at rn
    cases tag : faceEast r n <;> simp only [tag, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at rd rn <;> omega
  · rfl

private theorem path_vertex {d : Dart (graph x height)} (path : weight x height d.1 = true) :
    d.vertex = d.1.val + d.2.toNat := by
  rcases d with ⟨e, a⟩
  cases a
  · rw [dart_vertex_false, path_endpoints path]; rfl
  · rw [dart_vertex_true, path_endpoints path]; rfl

private theorem ray_of_same_heading (j : Fin word.length)
    (same : goingRight word j.castSucc.val = goingRight word j.succ.val) :
    (word.get j).switchWalls = true := by
  by_contra! no
  have noRay : (toRay word[j.val]).isSome = false :=
    (switchWalls_eq_isRay j).symm.trans (Bool.eq_false_iff.mpr no)
  have step := runNumber_step (word := word) j.isLt
  simp only [noRay, Bool.false_eq_true, ↓reduceIte] at step
  change (runNumber word j.val % 2 == 0) = (runNumber word (j.val + 1) % 2 == 0) at same
  rw [step] at same
  by_cases even : runNumber word j.val % 2 = 0
  · have odd : (runNumber word j.val + 1) % 2 ≠ 0 := by omega
    simp [even, odd] at same
  · have odd : (runNumber word j.val + 1) % 2 = 0 := by omega
    simp [even, odd] at same

private theorem path_pair_at_ray (r : RotationSystem (graph x height))
    {d n : Dart (graph x height)} (path : weight x height d.1 = true)
    (pathN : weight x height n.1 = true) (meet : n.vertex = d.reverse.vertex)
    (heading : faceEast r d = faceEast r n) :
    ∃ j : Fin word.length, (word.get j).switchWalls = true ∧ d.reverse.vertex = (markerPoint j).val ∧
      ((d = gapDart x height j.castSucc false ∧ n = gapDart x height j.succ false) ∨
        (d = gapDart x height j.succ true ∧ n = gapDart x height j.castSucc true)) := by
  have pv := path_vertex (d := d.reverse) path
  rw [path_vertex pathN, pv] at meet
  rw [faceEast_path r path, faceEast_path r pathN] at heading
  have hb : d.1.val < word.length + 1 := of_decide_eq_true path
  have hn : n.1.val < word.length + 1 := of_decide_eq_true pathN
  rcases d with ⟨p, a⟩
  rcases n with ⟨q, b⟩
  change p.val < word.length + 1 at hb
  change q.val < word.length + 1 at hn
  change q.val + b.toNat = p.val + (!a).toNat at meet
  change (goingRight word p.val ^^ a) = (goingRight word q.val ^^ b) at heading
  have gapEq {e : Fin (graph x height).edges.length} {g : Gap word} {b : Bool}
      (index : e.val = g.val) : ((e, b) : Dart (graph x height)) = gapDart x height g b :=
    Prod.ext (Fin.ext index) rfl
  cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
    Bool.toNat_true, Nat.add_zero] at meet
  · let j : Fin word.length := ⟨p.val, by omega⟩
    have pair : (p, false) = gapDart x height j.castSucc false := gapEq rfl
    have next : (q, false) = gapDart x height j.succ false := gapEq meet
    rw [Bool.xor_false, Bool.xor_false, meet] at heading
    refine ⟨j, ray_of_same_heading j heading, ?_, Or.inl ⟨pair, next⟩⟩
    simpa [Dart.reverse, j, markerPoint] using pv
  · have index : q.val = p.val := by omega
    rw [index] at heading
    cases dir : goingRight word p.val <;> simp [dir] at heading
  · rw [meet] at heading
    cases dir : goingRight word p.val <;> simp [dir] at heading
  · let j : Fin word.length := ⟨q.val, by omega⟩
    have pair : (p, true) = gapDart x height j.succ true := gapEq meet.symm
    have next : (q, true) = gapDart x height j.castSucc true := gapEq rfl
    have same : goingRight word q.val = goingRight word (q.val + 1) := by
      rw [meet]
      simpa using (congrArg (fun z : Bool => !z) heading).symm
    refine ⟨j, ray_of_same_heading j same, ?_, Or.inr ⟨pair, next⟩⟩
    simpa [Dart.reverse, j, markerPoint, ← meet] using pv

private theorem contact_not_on_straight_side (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {d : Dart (graph x height)} {j : Fin word.length} (ray : (word.get j).switchWalls = true)
    (here : d.reverse.vertex = (markerPoint j).val)
    (path : weight x height d.1 = true)
    (pathN : weight x height (hd.isEmbedding_polygonalDrawing.rotation.faceNext d).1 = true)
    (straight : faceEast hd.isEmbedding_polygonalDrawing.rotation d =
      faceEast hd.isEmbedding_polygonalDrawing.rotation (hd.isEmbedding_polygonalDrawing.rotation.faceNext d))
    {c : Dart (graph x height)} (contact : weight x height c.1 = false)
    (atJ : c.vertex = (markerPoint j).val)
    (dir : c.2 = !(faceEast hd.isEmbedding_polygonalDrawing.rotation d)) : False := by
  let r := hd.isEmbedding_polygonalDrawing.rotation
  let n := r.faceNext d
  have nVertex := (faceNext_vertex r d).trans here
  have rankN := rank_path_at_marker order injective stations r ray pathN nVertex
  change faceEast r d = faceEast r n at straight
  rw [← straight] at rankN
  have rankC : dartRank (graph x height) (drawing x height) c.index = if (!faceEast r d) then 3 else 1 :=
    (contact_rank order injective stations contact c.2).trans
      (congrArg (fun b : Bool => if b then 3 else 1) dir)
  have next : r.rotate n = c := by
    apply rotate_eq_of_first_rank hd (atJ.trans nVertex.symm) (step := 0) (by decide)
    · change dartRank (graph x height) (drawing x height) c.index =
        (dartRank (graph x height) (drawing x height) n.index + 0 + 1) % 4
      rw [rankN, rankC]
      cases faceEast r d <;> decide
    · intro k hk
      omega
  have same := next.symm.trans (rotate_faceNext r d)
  have tag : weight x height c.1 = weight x height d.1 := congrArg (fun e => weight x height e.1) same
  rw [contact, path] at tag
  contradiction

private theorem incoming_ray_form (r : RotationSystem (graph x height)) {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) {d : Dart (graph x height)}
    (shape : d = gapDart x height j.castSucc false ∨ d = gapDart x height j.succ true) :
    if faceEast r d then
      d = ceilingDart x height (leftTunnelColumn word j)
    else d = floorIncoming x height j := by
  have dirEq : goingRight word j.val = goingRight word j.succ.val :=
    congrArg (fun i : RunIndex word => i.val % 2 == 0) (ray_same_run j ray)
  rcases shape with rfl | rfl
  · rw [faceEast_path r (gapDart_weight j.castSucc false)]
    change (if (goingRight word j.val ^^ false) then _ else _)
    cases dir : goingRight word j.succ.val <;>
      simp only [floorIncoming, floorDart, ceilingDart, leftTunnelColumn, dirEq, dir,
        Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.not_true]
  · rw [faceEast_path r (gapDart_weight j.succ true)]
    change (if (goingRight word j.succ.val ^^ true) then _ else _)
    cases dir : goingRight word j.succ.val <;>
      simp only [floorIncoming, floorDart, ceilingDart, leftTunnelColumn, dirEq, dir,
        Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_false, Bool.not_true]

/-- A straight event passes through a ray marker on a side without a ray
contact. Its dart is the incoming floor dart above the marker or the
incoming ceiling dart below the marker. -/
theorem straightEvent_at_ray (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (checked : RayDiagram.GeometryValid (RayDiagram.drawWord x height))
    {d : Dart (graph x height)}
    (straight : straightEvent (isPlanarDrawing_of_geometry order injective stations checked).isEmbedding_polygonalDrawing.rotation d = true) :
    ∃ j : Fin word.length, (word.get j).switchWalls = true ∧
      ((d = floorIncoming x height j ∧ ∀ top, ¬ Contact x height top j) ∨
        (d = ceilingDart x height (leftTunnelColumn word j) ∧ ∀ bottom, ¬ Contact x height j bottom)) := by
  let hd := isPlanarDrawing_of_geometry order injective stations checked
  let r := hd.isEmbedding_polygonalDrawing.rotation
  have pathN := straightEvent_next_path order injective stations checked straight
  change straightEvent r d = true at straight
  obtain ⟨path, east⟩ := Bool.and_eq_true_iff.mp straight
  have heading := beq_iff_eq.mp east
  obtain ⟨j, ray, here, shapes⟩ := path_pair_at_ray r path pathN (faceNext_vertex r d) heading
  have form := incoming_ray_form r ray (shapes.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
  have absent {c : Dart (graph x height)} (unweighted : weight x height c.1 = false)
      (endpoint : c.vertex = (markerPoint j).val) (dir : c.2 = !(faceEast r d)) : False :=
    contact_not_on_straight_side order injective stations hd ray here path pathN heading unweighted endpoint dir
  refine ⟨j, ray, ?_⟩
  cases direction : faceEast r d
  · refine Or.inl ⟨?_, ?_⟩
    · simpa only [direction, Bool.false_eq_true, ↓reduceIte] using form
    · intro top contact
      obtain ⟨e, edge, unweighted⟩ := contact_at contact
      have endpoint : (Dart.vertex (e, true)) = (markerPoint j).val :=
        (dart_vertex_true e).trans (congrArg Prod.snd edge)
      exact absent (c := (e, true)) unweighted endpoint (by change true = !faceEast r d; rw [direction]; rfl)
  · refine Or.inr ⟨?_, ?_⟩
    · simpa only [direction, ↓reduceIte] using form
    · intro bottom contact
      obtain ⟨e, edge, unweighted⟩ := contact_at contact
      have endpoint : (Dart.vertex (e, false)) = (markerPoint j).val :=
        (dart_vertex_false e).trans (congrArg Prod.fst edge)
      exact absent (c := (e, false)) unweighted endpoint (by change false = !faceEast r d; rw [direction]; rfl)

/-- A ray's incoming floor dart lies on its geometrically right gap. -/
theorem floorIncoming_eq_right_gap {j : Fin word.length}
    (ray : (word.get j).switchWalls = true) :
    floorIncoming x height j = floorDart x height (rightTunnelColumn word j) := by
  have heading : goingRight word j.val = goingRight word j.succ.val :=
    congrArg (fun i : RunIndex word => i.val % 2 == 0) (ray_same_run j ray)
  unfold floorIncoming rightTunnelColumn
  rw [heading]
  split <;> rfl

/-- No part of the polygonal ray-contact drawing lies left of the vertical axis. -/
theorem support_re_nonneg (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t)
    (hd : IsPlanarOrthogonalDrawing (graph x height) (drawing x height))
    {z : ℂ} (mem : z ∈ hd.polygonalDrawing.support) : 0 ≤ z.re := by
  obtain ⟨e, piece⟩ := support_onPiece order injective stations hd mem
  change 0 ≤ (z.re, z.im).1
  cases piece with
  | horizontal _ on => exact (Nat.cast_nonneg _).trans on.2.1
  | turn _ _ on => rw [on.1]; exact Nat.cast_nonneg _
  | contact _ _ _ on => rw [on.1]; exact Nat.cast_nonneg _

/-- A ray is recovered from the terminal vertex of its incoming floor dart. -/
theorem floorIncoming_end {j : Fin word.length} (ray : (word.get j).switchWalls = true) :
    (floorIncoming x height j).reverse.vertex = (markerPoint j).val := by
  rw [floorIncoming_eq_right_gap ray, ← (adjacent_ray_gaps j ray).2]
  generalize rightTunnelColumn word j = g
  unfold floorDart
  cases travel : goingRight word g.val
  · rw [show (gapDart x height g false).reverse = gapDart x height g true from rfl,
      gapDart_vertex, gapLeft, travel]
    rfl
  · rw [show (gapDart x height g true).reverse = gapDart x height g false from rfl,
      gapDart_vertex, gapLeft, travel]
    rfl

/-- A run height and a horizontal gap interval identify the original gap. -/
theorem gap_eq_of_height_endpoints (order : RayDiagram.WordDrawingOrder x height)
    (injective : Function.Injective height) {g h : Gap word}
    (sameHeight : height (gapRun word g) = height (gapRun word h))
    (left : x (gapLeft word g) = x (gapLeft word h))
    (right : x (gapRight word g) = x (gapRight word h)) : g = h := by
  have separated {a b : Gap word} (before : a.val < b.val)
      (same : gapRun word a = gapRun word b)
      (lo : x (gapLeft word a) = x (gapLeft word b))
      (hi : x (gapRight word a) = x (gapRight word b)) : False := by
    have weak := Horizontal.weak_order_on_run_of_gaps order.gaps (first := a) (last := b)
      (congrArg Fin.val same) (s := a.succ) (u := b.castSucc)
      (Nat.le_succ _) (Nat.le_succ _) (Nat.succ_le_of_lt before)
    have dirEq : goingRight word a.val = goingRight word b.val :=
      congrArg (fun r : RunIndex word => r.val % 2 == 0) same
    have strict := order.gaps a
    cases dir : goingRight word b.val
    · simp only [dirEq, dir, Bool.false_eq_true, ↓reduceIte] at weak
      simp only [gapLeft, gapRight, dirEq, dir, Bool.false_eq_true, ↓reduceIte] at lo hi strict
      omega
    · simp only [dirEq, dir, ↓reduceIte] at weak
      simp only [gapLeft, gapRight, dirEq, dir, ↓reduceIte] at lo hi strict
      omega
  rcases lt_trichotomy g.val h.val with before | eq | after
  · exact (separated before (injective sameHeight) left right).elim
  · exact Fin.ext eq
  · exact (separated after (injective sameHeight.symm) left.symm right.symm).elim

end MapFolding.RayGeometry
