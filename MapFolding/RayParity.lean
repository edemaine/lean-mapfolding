import MapFolding.StackRayCoordinates
import MapFolding.DiagramTunnels
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Lifting

/-! The parity of a word is the edge difference on its centerline path.
A contact of two aligned rays requires zero difference between their
vertices. It suffices to consider consecutive rays in each alignment. -/

namespace MapFolding.RayParity

open GluingCandidate Cslib.Complexity Graph
open scoped BigOperators

variable {word : List Junction}

/-- The upper and lower letters are rays at the same abscissa. -/
def Aligned (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (top bottom : Fin word.length) : Prop :=
  (word.get top).switchWalls = true ∧ (word.get bottom).switchWalls = true ∧
    height (gapRun word bottom.castSucc) < height (gapRun word top.castSucc) ∧
    x (markerPoint top) = x (markerPoint bottom)

instance (x : WordPoint word → Nat) (height : RunIndex word → Nat) (top bottom : Fin word.length) :
    Decidable (Aligned x height top bottom) := by
  unfold Aligned
  infer_instance

/-- A vertical ray contact between consecutive aligned rays. -/
def Contact (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (top bottom : Fin word.length) : Prop :=
  Aligned x height top bottom ∧
    ¬ ∃ middle : Fin word.length, Aligned x height top middle ∧ Aligned x height middle bottom

instance (x : WordPoint word → Nat) (height : RunIndex word → Nat) (top bottom : Fin word.length) :
    Decidable (Contact x height top bottom) := by
  unfold Contact
  infer_instance

variable {x : WordPoint word → Nat} {height : RunIndex word → Nat}

/-- Equality of folded sides propagates up a stack of aligned rays as
soon as it holds for each consecutive contact. -/
theorem aligned_iff_contact :
    AlignedRaysSameSide x height ↔
      ∀ {top bottom : Fin word.length}, Contact x height top bottom → top.val % 2 = bottom.val % 2 := by
  constructor
  · intro same top bottom contact
    exact same top bottom contact.1.1 contact.1.2.1 contact.1.2.2.1 contact.1.2.2.2
  · intro same top bottom topRay bottomRay below atX
    have aligned : Aligned x height top bottom := ⟨topRay, bottomRay, below, atX⟩
    clear topRay bottomRay below atX
    have propagate (distance : Nat) : ∀ p q : Fin word.length,
        height (gapRun word p.castSucc) - height (gapRun word q.castSucc) = distance →
        Aligned x height p q → p.val % 2 = q.val % 2 := by
      induction distance using Nat.strong_induction_on with
      | ind distance ih =>
        intro p q measure align
        by_cases next : ∃ k, Aligned x height p k ∧ Aligned x height k q
        · obtain ⟨k, upper, lower⟩ := next
          have up := upper.2.2.1
          have down := lower.2.2.1
          exact (ih _ (by omega) p k rfl upper).trans (ih _ (by omega) k q rfl lower)
        · exact same ⟨align, next⟩
    exact propagate _ top bottom rfl aligned

/-- In a matching drawing, the vertical contact between consecutive rays
does not pass through any intermediate run. -/
theorem contact_clear (order : RayDiagram.WordDrawingOrder x height)
    (matched : RayDiagram.matchingRays (RayDiagram.drawWord x height) = true)
    {top bottom : Fin word.length} (contact : Contact x height top bottom)
    {r : RayDiagram.Run} (mem : r ∈ RayDiagram.drawWord x height)
    (below : r.height < height (gapRun word top.castSucc))
    (above : height (gapRun word bottom.castSucc) < r.height) :
    r.covers (x (markerPoint top)) = false := by
  apply Bool.eq_false_iff.mpr
  intro covered
  obtain ⟨color, read⟩ := Option.isSome_iff_exists.mp ((switchWalls_eq_isRay top).symm.trans contact.1.1)
  obtain ⟨t, topMem, topHeight, mark⟩ := RayDiagram.drawWord_mark_of_order order read
  have atTop : r.height < t.height := by rwa [topHeight]
  have matchedMark := RayDiagram.match_of_matchingRays matched topMem mem mark atTop covered
  obtain ⟨k, c, atK, middle, same⟩ := RayDiagram.drawWord_mark_origin_of_order order mem matchedMark
  have kRay : (word.get k).switchWalls = true := by
    rw [switchWalls_eq_isRay, show toRay (word.get k) = some c from atK]
    rfl
  have position : x (markerPoint top) = x (markerPoint k) := congrArg Prod.fst same
  exact contact.2 ⟨k, ⟨contact.1.1, kRay, middle ▸ below, position⟩,
    ⟨kRay, contact.1.2.1, middle ▸ above, position.symm.trans contact.1.2.2.2⟩⟩

/-- A run has at most one ray at a given abscissa. -/
theorem ray_eq_of_same_height_and_x (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {i j : Fin word.length}
    (rayI : (word.get i).switchWalls = true) (rayJ : (word.get j).switchWalls = true)
    (atHeight : height (gapRun word i.castSucc) = height (gapRun word j.castSucc))
    (atX : x (markerPoint i) = x (markerPoint j)) : i = j := by
  have impossible {p q : Fin word.length} (lt : p < q) (pRay : (word.get p).switchWalls = true)
      (sameRun : gapRun word p.castSucc = gapRun word q.castSucc)
      (sameX : x (markerPoint p) = x (markerPoint q)) : False := by
    have order := Horizontal.run_coordinate_order_of_gaps ordered (first := p.succ) (last := q.castSucc)
      (Nat.succ_le_of_lt lt) (congrArg Fin.val ((ray_same_run p pRay).symm.trans sameRun))
    change (if goingRight word p.succ.val then x (markerPoint p) < x (markerPoint q)
      else x (markerPoint q) < x (markerPoint p)) at order
    rw [sameX] at order
    split at order <;> exact lt_irrefl _ order
  rcases lt_trichotomy i j with before | eq | after
  · exact (impossible before rayI (injective atHeight) atX).elim
  · exact eq
  · exact (impossible after rayJ (injective atHeight.symm) atX.symm).elim

/-- Each ray has at most one contact immediately below it. -/
theorem contact_unique_lower (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {top b c : Fin word.length}
    (toB : Contact x height top b) (toC : Contact x height top c) : b = c := by
  have sameX := toB.1.2.2.2.symm.trans toC.1.2.2.2
  rcases lt_trichotomy (height (gapRun word b.castSucc)) (height (gapRun word c.castSucc)) with lower | eq | higher
  · exact (toB.2 ⟨c, toC.1, toC.1.2.1, toB.1.2.1, lower, sameX.symm⟩).elim
  · exact ray_eq_of_same_height_and_x ordered injective toB.1.2.1 toC.1.2.1 eq sameX
  · exact (toC.2 ⟨b, toB.1, toB.1.2.1, toC.1.2.1, higher, sameX⟩).elim

/-- Each ray has at most one contact immediately above it. -/
theorem contact_unique_upper (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {bottom b c : Fin word.length}
    (fromB : Contact x height b bottom) (fromC : Contact x height c bottom) : b = c := by
  have sameX := fromB.1.2.2.2.trans fromC.1.2.2.2.symm
  rcases lt_trichotomy (height (gapRun word b.castSucc)) (height (gapRun word c.castSucc)) with lower | eq | higher
  · exact (fromC.2 ⟨b, ⟨fromC.1.1, fromB.1.1, lower, sameX.symm⟩, fromB.1⟩).elim
  · exact ray_eq_of_same_height_and_x ordered injective fromB.1.1 fromC.1.1 eq sameX
  · exact (fromB.2 ⟨c, ⟨fromB.1.1, fromC.1.1, higher, sameX⟩, fromC.1⟩).elim

/-- Distinct contacts at the same abscissa have disjoint interiors. -/
theorem contact_interiors_disjoint (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height) {top bottom top' bottom' : Fin word.length}
    (first : Contact x height top bottom) (second : Contact x height top' bottom')
    (atX : x (markerPoint top) = x (markerPoint top')) (different : (top, bottom) ≠ (top', bottom')) :
    height (gapRun word top.castSucc) ≤ height (gapRun word bottom'.castSucc) ∨
      height (gapRun word top'.castSucc) ≤ height (gapRun word bottom.castSucc) := by
  have sameX : x (markerPoint bottom) = x (markerPoint bottom') :=
    first.1.2.2.2.symm.trans (atX.trans second.1.2.2.2)
  rcases lt_trichotomy (height (gapRun word bottom.castSucc))
    (height (gapRun word bottom'.castSucc)) with before | equal | after
  · left
    by_contra! inside
    exact first.2 ⟨bottom', ⟨first.1.1, second.1.2.1, inside, atX.trans second.1.2.2.2⟩,
      ⟨second.1.2.1, first.1.2.1, before, sameX.symm⟩⟩
  · have sameBottom := ray_eq_of_same_height_and_x ordered injective first.1.2.1 second.1.2.1 equal sameX
    subst bottom'
    have sameTop := contact_unique_upper ordered injective first second
    exact (different (Prod.ext sameTop rfl)).elim
  · right
    by_contra! inside
    exact second.2 ⟨bottom, ⟨second.1.1, first.1.2.1, inside, atX.symm.trans first.1.2.2.2⟩,
      ⟨first.1.2.1, second.1.2.1, after, sameX⟩⟩

/-- A word vertex is placed at the end of its incoming horizontal gap.
At the first endpoint it uses the height of the first gap. -/
def vertexPoint (x : WordPoint word → Nat) (height : RunIndex word → Nat) (p : WordPoint word) : Nat × Nat :=
  (x p, height (gapRun word ⟨p.val - 1, by have := p.isLt; omega⟩))

@[simp] theorem vertexPoint_succ (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (i : Fin (word.length + 1)) :
    vertexPoint x height i.succ = (x i.succ, height (gapRun word i)) := by
  have same : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (word.length + 1)) = i :=
    Fin.ext (Nat.add_sub_cancel _ _)
  simp only [vertexPoint, same]

/-- Every word point away from the stations is the marker of a ray junction. -/
theorem exists_ray_of_not_station {p : WordPoint word} (notStation : ¬ IsStation word p) :
    ∃ i : Fin word.length, markerPoint i = p ∧ (word.get i).switchWalls = true := by
  have nonzero : p ≠ 0 := fun e => notStation (Or.inl e)
  have beforeEnd : p.val ≠ word.length + 1 := fun e => notStation (Or.inr (Or.inl e))
  have positive : 0 < p.val := Nat.pos_of_ne_zero (fun h => nonzero (Fin.ext h))
  let i : Fin word.length := ⟨p.val - 1, by have := p.isLt; omega⟩
  have atP : markerPoint i = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  refine ⟨i, atP, ?_⟩
  cases h : word.get i
  · rfl
  · rfl
  · have read : word[p.val - 1]? = some .east := by
      rw [List.getElem?_eq_getElem (show p.val - 1 < word.length from i.isLt)]
      exact congrArg some h
    exact (notStation (Or.inr (Or.inr (Or.inl read)))).elim
  · have read : word[p.val - 1]? = some .west := by
      rw [List.getElem?_eq_getElem (show p.val - 1 < word.length from i.isLt)]
      exact congrArg some h
    exact (notStation (Or.inr (Or.inr (Or.inr read)))).elim

/-- In a checked indexed drawing, a station shares its abscissa only
with itself. The centerline check separates station coordinates and
forbids ray marks at stations. -/
theorem _root_.MapFolding.RayDiagram.drawWord_stations_separate_of_check
    {x : WordPoint word → Nat} {height : RunIndex word → Nat}
    (order : RayDiagram.WordDrawingOrder x height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) :
    ∀ {s t}, IsStation word s → x s = x t → s = t := by
  let runs := RayDiagram.drawWord x height
  have center := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [RayDiagram.simpleCenterline, Bool.and_eq_true, decide_eq_true_eq] at center
  intro s t ss same
  have sm := RayDiagram.mem_stationIndices_iff.mpr ss
  by_cases ts : IsStation word t
  · have distinct : (RayDiagram.stationAbscissas runs).Nodup := center.1.1.2
    rw [RayDiagram.drawWord_stations] at distinct
    exact List.inj_on_of_nodup_map distinct sm (RayDiagram.mem_stationIndices_iff.mpr ts) same
  · obtain ⟨j, rfl, ray⟩ := exists_ray_of_not_station ts
    have read : (toRay word[j.val]).isSome = true := (switchWalls_eq_isRay j).symm.trans ray
    obtain ⟨m, mark⟩ := Option.isSome_iff_exists.mp read
    obtain ⟨r, rm, _, mm⟩ := RayDiagram.drawWord_mark_of_order order mark
    have clear := List.all_eq_true.mp (List.all_eq_true.mp center.2 r rm) _ mm
    have present : x (markerPoint j) ∈ RayDiagram.stationAbscissas runs := by
      rw [RayDiagram.drawWord_stations]
      exact same ▸ List.mem_map_of_mem sm
    simp only [Bool.not_eq_true'] at clear
    exact Bool.noConfusion ((List.contains_iff_mem.mpr present).symm.trans clear)

/-- A checked diagram has indexed coordinates, with the same run
geometry and the distinctness assumptions used by component assembly. -/
theorem _root_.MapFolding.RayDiagram.exists_indexed_drawing_of_check
    {runs : List RayDiagram.Run} (checked : RayDiagram.check runs = true) :
    let w := RayDiagram.word runs
    ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
      RayDiagram.WordDrawingOrder x height ∧ Function.Injective height ∧
      (∀ {s t}, IsStation w s → x s = x t → s = t) ∧ RayDiagram.drawWord x height = runs := by
  obtain ⟨x, h, order, eq⟩ := RayDiagram.exists_drawWord_of_check checked
  have valid : RayDiagram.check (RayDiagram.drawWord x h) = true := eq.symm ▸ checked
  exact ⟨x, h, order, RayDiagram.drawWord_height_injective_of_check valid,
    RayDiagram.drawWord_stations_separate_of_check order valid, eq⟩

/-- Declared vertices occupy distinct points when station abscissas are
separate and each run has its own height. -/
theorem vertexPoint_injective (ordered : ∀ g, x (gapLeft word g) < x (gapRight word g))
    (injective : Function.Injective height)
    (stations : ∀ {s t}, IsStation word s → x s = x t → s = t) :
    Function.Injective (vertexPoint x height) := by
  intro p q same
  have xx : x p = x q := congrArg Prod.fst same
  by_cases pStation : IsStation word p
  · exact stations pStation xx
  by_cases qStation : IsStation word q
  · exact (stations qStation xx.symm).symm
  obtain ⟨i, rfl, iRay⟩ := exists_ray_of_not_station pStation
  obtain ⟨j, rfl, jRay⟩ := exists_ray_of_not_station qStation
  have yy := congrArg Prod.snd same
  change (vertexPoint x height i.castSucc.succ).2 = (vertexPoint x height j.castSucc.succ).2 at yy
  rw [vertexPoint_succ, vertexPoint_succ] at yy
  exact congrArg markerPoint (ray_eq_of_same_height_and_x ordered injective iRay jRay yy xx)

private def pathEdges (word : List Junction) : List (Nat × Nat) :=
  (List.finRange (word.length + 1)).map fun g => (g.val, g.val + 1)

private def contactPairs (x : WordPoint word → Nat) (height : RunIndex word → Nat) :
    List (Fin word.length × Fin word.length) :=
  ((List.finRange word.length).flatMap fun top => (List.finRange word.length).map (top, ·)).filter
    fun (top, bottom) => decide (Contact x height top bottom)

private theorem mem_contactPairs {top bottom : Fin word.length} :
    (top, bottom) ∈ contactPairs x height ↔ Contact x height top bottom := by
  simp [contactPairs, List.mem_flatMap]

private def contactEdges (x : WordPoint word → Nat) (height : RunIndex word → Nat) : List (Nat × Nat) :=
  (contactPairs x height).map fun (top, bottom) => ((markerPoint top).val, (markerPoint bottom).val)

/-- The centerline path with one chord per consecutive ray contact.
Vertical turns are contracted at their corresponding word vertices. -/
def graph (x : WordPoint word → Nat) (height : RunIndex word → Nat) : Graph :=
  ⟨List.range (word.length + 2), pathEdges word ++ contactEdges x height⟩

theorem incidence_declared : ∀ v ∈ (graph x height).incidenceVertices, v ∈ (graph x height).vertices := by
  intro v incidence
  obtain ⟨e, listed, endpoint⟩ := List.mem_flatMap.mp incidence
  change e ∈ pathEdges word ++ contactEdges x height at listed
  change v ∈ List.range (word.length + 2)
  rw [List.mem_range]
  have bounds : e.1 < word.length + 2 ∧ e.2 < word.length + 2 := by
    rcases List.mem_append.mp listed with path | chord
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp path
      have := i.isLt
      omega
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp chord
      exact ⟨(markerPoint i).isLt, (markerPoint j).isLt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
  exact endpoint.elim (fun eq => eq.symm ▸ bounds.1) (fun eq => eq.symm ▸ bounds.2)

/-- Consecutive word vertices have opposite parity. A ray contact should
preserve parity. -/
def weight (x : WordPoint word → Nat) (height : RunIndex word → Nat)
    (e : Fin (graph x height).edges.length) : Bool :=
  decide (e.val < word.length + 1)

private theorem edgeGradient_of_pair (G : Graph) (spin : Nat → Bool)
    {e : Fin G.edges.length} {u v : Nat} (read : G.edges[e.val] = (u, v)) :
    G.edgeGradient spin e = (spin u ^^ spin v) := by
  obtain ⟨l, r⟩ := Prod.mk.inj ((Dart.edge_eq_vertices e).symm.trans read)
  exact congrArg₂ Bool.xor (congrArg spin l) (congrArg spin r)

/-- A path edge joins two consecutive vertices of the centerline. -/
theorem path_endpoints {e : Fin (graph x height).edges.length} (marked : weight x height e = true) :
    (graph x height).edges[e.val] = (e.val, e.val + 1) := by
  have first : e.val < word.length + 1 := of_decide_eq_true marked
  have size : (pathEdges word).length = word.length + 1 := by simp [pathEdges]
  change (pathEdges word ++ contactEdges x height)[e.val] = _
  rw [List.getElem_append_left (size.symm ▸ first)]
  simp [pathEdges]

/-- A chord edge joins exactly the word vertices at one vertical ray contact. -/
theorem contact_endpoints {e : Fin (graph x height).edges.length} (marked : weight x height e = false) :
    ∃ top bottom : Fin word.length, Contact x height top bottom ∧
      (graph x height).edges[e.val] = ((markerPoint top).val, (markerPoint bottom).val) := by
  have first : word.length + 1 ≤ e.val := Nat.le_of_not_gt (of_decide_eq_false marked)
  have size : (pathEdges word).length = word.length + 1 := by simp [pathEdges]
  have total := e.isLt
  simp only [graph, List.length_append] at total
  let i : Fin (contactEdges x height).length := ⟨e.val - (pathEdges word).length, by omega⟩
  have correspond : (graph x height).edges[e.val] = (contactEdges x height).get i := by
    change (pathEdges word ++ contactEdges x height)[e.val] = _
    rw [List.getElem_append_right (by omega : (pathEdges word).length ≤ e.val)]
    rfl
  obtain ⟨⟨top, bottom⟩, belongs, read⟩ := List.mem_map.mp (List.get_mem (contactEdges x height) i)
  exact ⟨top, bottom, mem_contactPairs.mp belongs, correspond.trans read.symm⟩

/-- Each vertical contact occurs only once in the edge list. -/
theorem contact_edge_injective {e f : Fin (graph x height).edges.length}
    (he : ¬ e.val < word.length + 1) (hf : ¬ f.val < word.length + 1)
    (same : (graph x height).edges[e.val] = (graph x height).edges[f.val]) : e = f := by
  have size : (pathEdges word).length = word.length + 1 := by simp [pathEdges]
  have nodup : (contactEdges x height).Nodup := by
    apply List.Nodup.map
    · rintro ⟨a, b⟩ ⟨c, d⟩ eq
      exact Prod.ext
        (markerPoint_injective (Fin.ext (congrArg Prod.fst eq)))
        (markerPoint_injective (Fin.ext (congrArg Prod.snd eq)))
    · apply List.Nodup.filter
      exact (List.nodup_finRange _).product (List.nodup_finRange _)
  change (pathEdges word ++ contactEdges x height)[e.val] =
    (pathEdges word ++ contactEdges x height)[f.val] at same
  rw [List.getElem_append_right (by omega : (pathEdges word).length ≤ e.val),
    List.getElem_append_right (by omega : (pathEdges word).length ≤ f.val)] at same
  have indices := (nodup.getElem_inj_iff.mp same)
  exact Fin.ext (by omega)

/-- Every gap of the word has a path edge. -/
theorem path_at {i : Nat} (hi : i < word.length + 1) :
    ∃ e : Fin (graph x height).edges.length, (graph x height).edges[e.val] = (i, i + 1) ∧
      weight x height e = true := by
  have size : (pathEdges word).length = word.length + 1 := by simp [pathEdges]
  have bound : i < (pathEdges word ++ contactEdges x height).length := by
    simp only [List.length_append, size]
    omega
  let e : Fin (graph x height).edges.length := ⟨i, bound⟩
  exact ⟨e, path_endpoints (decide_eq_true hi), decide_eq_true hi⟩

/-- Every consecutive ray contact has a chord edge. -/
theorem contact_at {top bottom : Fin word.length} (contact : Contact x height top bottom) :
    ∃ e : Fin (graph x height).edges.length,
      (graph x height).edges[e.val] = ((markerPoint top).val, (markerPoint bottom).val) ∧
        weight x height e = false := by
  have mem : ((markerPoint top).val, (markerPoint bottom).val) ∈ contactEdges x height :=
    List.mem_map_of_mem ((mem_contactPairs (x := x) (height := height)).mpr contact)
  obtain ⟨i, read⟩ := List.mem_iff_get.mp mem
  have size : (pathEdges word).length = word.length + 1 := by simp [pathEdges]
  let e : Fin (graph x height).edges.length := ⟨(pathEdges word).length + i.val, by
    simp only [graph, List.length_append, Nat.add_lt_add_iff_left]
    exact i.isLt⟩
  refine ⟨e, ?_, ?_⟩
  · change (pathEdges word ++ contactEdges x height)[(pathEdges word).length + i.val] = _
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa only [Nat.add_sub_cancel_left, List.get_eq_getElem] using read
  · exact decide_eq_false (by change ¬ (pathEdges word).length + i.val < word.length + 1; omega)

private def odd (v : Nat) : Bool := decide (v % 2 = 1)

private theorem odd_succ (v : Nat) : odd (v + 1) = !odd v := by
  by_cases h : v % 2 = 1
  · simp [odd, h, show (v + 1) % 2 ≠ 1 by omega]
  · simp [odd, h, show (v + 1) % 2 = 1 by omega]

private theorem odd_eq_iff {u v : Nat} : odd u = odd v ↔ u % 2 = v % 2 := by
  unfold odd
  rw [decide_eq_decide]
  constructor
  · intro h
    by_cases e : u % 2 = 1
    · exact e.trans (h.mp e).symm
    · have ne : v % 2 ≠ 1 := fun eq => e (h.mpr eq)
      omega
  · intro h
    rw [h]

/-- The edge labels are endpoint differences exactly when ray contacts
preserve the parity of word indices. -/
theorem exists_vertexSpins_iff_aligned :
    (∃ spin : Nat → Bool, (graph x height).edgeGradient spin = weight x height) ↔
      AlignedRaysSameSide x height := by
  rw [aligned_iff_contact]
  constructor
  · rintro ⟨spin, labels⟩ top bottom contact
    have value (v : Nat) (bound : v < word.length + 2) : spin v = (spin 0 ^^ odd v) := by
      induction v with
      | zero => simp [odd]
      | succ v ih =>
        obtain ⟨e, read, horizontal⟩ := path_at (x := x) (height := height) (i := v) (by omega)
        have step := (edgeGradient_of_pair _ spin read).symm.trans ((congrFun labels e).trans horizontal)
        rw [odd_succ]
        rw [ih (by omega)] at step
        cases h : spin 0 <;> cases hv : odd v <;> cases h' : spin (v + 1) <;> simp_all
    obtain ⟨e, read, neutral⟩ := contact_at contact
    have step := (edgeGradient_of_pair _ spin read).symm.trans ((congrFun labels e).trans neutral)
    have equal : spin (markerPoint top).val = spin (markerPoint bottom).val := by
      cases ht : spin (markerPoint top).val <;> cases hb : spin (markerPoint bottom).val <;>
        simp [ht, hb] at step ⊢
    rw [value _ (markerPoint top).isLt, value _ (markerPoint bottom).isLt] at equal
    have oddEqual : odd (markerPoint top).val = odd (markerPoint bottom).val := by
      cases spin 0 <;> simpa using equal
    change odd (top.val + 1) = odd (bottom.val + 1) at oddEqual
    rw [odd_succ, odd_succ] at oddEqual
    exact odd_eq_iff.mp (by simpa only [Bool.not_not] using congrArg Bool.not oddEqual)
  · intro same
    refine ⟨odd, funext fun i => ?_⟩
    cases marked : weight x height i
    · obtain ⟨top, bottom, contact, read⟩ := contact_endpoints marked
      have eq := odd_eq_iff.mpr (same contact)
      have sameSpin : odd (markerPoint top).val = odd (markerPoint bottom).val := by
        change odd (top.val + 1) = odd (bottom.val + 1)
        rw [odd_succ, odd_succ, eq]
      rw [edgeGradient_of_pair _ _ read, sameSpin, Bool.xor_self]
    · rw [edgeGradient_of_pair _ _ (path_endpoints marked), odd_succ, Bool.xor_not_self]

/-- In a genus-zero embedding of the ray-contact graph, face parity
characterizes equality of folded sides for aligned rays. -/
theorem faceEven_iff_aligned (rotation : RotationSystem (graph x height))
    (planar : rotation.NumericalGenusZero) :
    rotation.FaceEven (weight x height) ↔ AlignedRaysSameSide x height :=
  (rotation.faceEven_iff_exists_vertexSpins incidence_declared planar _).trans exists_vertexSpins_iff_aligned

private theorem faceEven_of_nonexterior {G : Graph} (r : RotationSystem G) (w : Fin G.edges.length → Bool)
    (exterior : r.Face) (even : ∀ f : r.Face, f ≠ exterior → r.faceParity w f = false) :
    r.FaceEven w := by
  classical
  let _ := Fintype.ofFinite r.Face
  have total : (∑ f : r.Face, r.faceParity w f) = 0 := by
    calc
      (∑ f : r.Face, r.faceParity w f) = ∑ d : Dart G, w d.1 := by
        simp only [RotationSystem.faceParity, Cslib.parityOn_eq_sum]
        exact Finset.sum_fiberwise Finset.univ (fun d : Dart G => (Quotient.mk _ d : r.Face))
          (fun d => w d.1)
      _ = 0 := by
        simp only [Dart, Fintype.sum_prod_type, Fintype.sum_bool, BooleanRing.add_self, Finset.sum_const_zero]
  have outer : r.faceParity w exterior = false := by
    rw [Finset.sum_eq_single exterior (fun f _ ne => even f ne) (fun h => (h (Finset.mem_univ _)).elim)] at total
    exact total
  intro f
  by_cases eq : f = exterior
  · exact eq.symm ▸ outer
  · exact even f eq

variable (rotation : RotationSystem (graph x height))

private def horizontalEast (d : Dart (graph x height)) : Bool :=
  goingRight word d.1.val ^^ d.2

/-- Read the horizontal direction of a face dart. At a contact dart use the
direction of the next horizontal step. -/
def faceEast (d : Dart (graph x height)) : Bool :=
  if weight x height d.1 then horizontalEast d else horizontalEast (rotation.faceNext d)

/-- A face passes straight through a marker when two successive horizontal
steps have the same direction. The next step may be separated by a contact
dart, whose direction is read from the following horizontal step. -/
def straightEvent (d : Dart (graph x height)) : Bool :=
  weight x height d.1 && (faceEast rotation d == faceEast rotation (rotation.faceNext d))

private theorem weight_eq_turn_add_straight
    (nextHorizontal : ∀ d, weight x height d.1 = false → weight x height (rotation.faceNext d).1 = true)
    (d : Dart (graph x height)) :
    weight x height d.1 = (faceEast rotation d + faceEast rotation (rotation.faceNext d)) +
      straightEvent rotation d := by
  cases tag : weight x height d.1
  · simp [straightEvent, faceEast, tag, nextHorizontal d tag, BooleanRing.add_self]
  · cases a : faceEast rotation d <;> cases b : faceEast rotation (rotation.faceNext d) <;>
      simp [straightEvent, tag, a, b] <;> decide

open Classical in
/-- Number of straight horizontal events on a face, counted with dart
multiplicity. -/
noncomputable def straightCount (f : rotation.Face) : Nat :=
  ((Finset.univ.filter fun d : Dart (graph x height) => (Quotient.mk _ d : rotation.Face) = f).filter
    fun d => straightEvent rotation d = true).card

/-- At a face, the change of horizontal direction telescopes. Its edge
parity is therefore the parity of its straight horizontal events. -/
theorem faceParity_eq_straightCount
    (nextHorizontal : ∀ d, weight x height d.1 = false → weight x height (rotation.faceNext d).1 = true)
    (f : rotation.Face) :
    rotation.faceParity (weight x height) f = decide (straightCount rotation f % 2 = 1) := by
  classical
  let darts := Finset.univ.filter fun d : Dart (graph x height) => (Quotient.mk _ d : rotation.Face) = f
  have telescope : (∑ d ∈ darts, faceEast rotation (rotation.faceNext d)) = ∑ d ∈ darts, faceEast rotation d := by
    have eq := Equiv.sum_comp rotation.faceNext fun d : Dart (graph x height) =>
      if (Quotient.mk _ d : rotation.Face) = f then faceEast rotation d else (0 : Bool)
    simp only [rotation.face_eq_next] at eq
    simpa only [darts, Finset.sum_filter] using eq
  have sum : (∑ d ∈ darts, weight x height d.1) = ∑ d ∈ darts, straightEvent rotation d := by
    simp only [weight_eq_turn_add_straight rotation nextHorizontal, Finset.sum_add_distrib]
    rw [telescope, BooleanRing.add_self, zero_add]
  change Cslib.parityOn darts (fun d => weight x height d.1) =
    Cslib.parityOn darts (straightEvent rotation)
  simpa only [Cslib.parityOn_eq_sum] using sum

/-- Face bookkeeping reduces the parity proof to covered upper segments.
The accounting hypothesis assigns the straight events of each nonexterior
face to visible marker occurrences of its ceiling segments. -/
theorem aligned_of_visible_face_accounting
    (planar : rotation.NumericalGenusZero)
    (valid : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (nextHorizontal : ∀ d, weight x height d.1 = false → weight x height (rotation.faceNext d).1 = true)
    (exterior : rotation.Face) (ceiling : rotation.Face → List (RayDiagram.Segment (RayDiagram.drawWord x height)))
    (covered : ∀ f, f ≠ exterior → ∀ s ∈ ceiling f,
      RayDiagram.constrained (RayDiagram.drawWord x height) s.run s.left s.right = true)
    (accounted : ∀ f, f ≠ exterior →
      straightCount rotation f = ((ceiling f).map fun s =>
        (RayDiagram.visibleMarks (RayDiagram.drawWord x height) s.run s.left s.right).length).sum) :
    AlignedRaysSameSide x height := by
  apply (faceEven_iff_aligned rotation planar).mp
  apply faceEven_of_nonexterior rotation (weight x height) exterior
  intro f bounded
  let count (s : RayDiagram.Segment (RayDiagram.drawWord x height)) :=
    (RayDiagram.visibleMarks (RayDiagram.drawWord x height) s.run s.left s.right).length
  have evenSum (ls : List (RayDiagram.Segment (RayDiagram.drawWord x height)))
      (inside : ∀ s ∈ ls, s ∈ ceiling f) : Even (ls.map count).sum := by
    induction ls with
    | nil => exact ⟨0, rfl⟩
    | cons s rest ih =>
      have even : Even (count s) := RayDiagram.even_visibleMarks_of_check valid s.runMem s.segmentMem
        (covered f bounded s (inside s List.mem_cons_self))
      exact even.add (ih fun t ht => inside t (List.mem_cons_of_mem _ ht))
  have ⟨half, sum⟩ := evenSum (ceiling f) (fun _ h => h)
  rw [faceParity_eq_straightCount rotation nextHorizontal, accounted f bounded]
  exact decide_eq_false (by change ¬ (List.map count (ceiling f)).sum % 2 = 1; omega)

private abbrev nwenWord : List Junction := [.north, .west, .east, .north]

private def nwenX (p : WordPoint nwenWord) : Nat := ([1, 2, 4, 0, 2, 3] : List Nat).get p

private def nwenHeight (r : RunIndex nwenWord) : Nat := ([1, 2, 0] : List Nat).get r

/-- Centerline simplicity and matching rays alone do not give folded-side
parity. In this drawing of NWEN the middle run has an unbalanced covered
segment and the aligned rays occupy opposite sides. -/
theorem nwen_unbalanced_mismatched_parity :
    let runs := RayDiagram.drawWord nwenX nwenHeight
    RayDiagram.simpleCenterline runs = true ∧
      RayDiagram.matchingRays runs = true ∧
      RayDiagram.balancedSegments runs = false ∧ ¬ AlignedRaysSameSide nwenX nwenHeight := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro sameSide
  exact (by decide : ¬ (0 : Nat) % 2 = 3 % 2)
    (sameSide (0 : Fin 4) (3 : Fin 4) (by decide) (by decide) (by decide) (by decide))

end MapFolding.RayParity
