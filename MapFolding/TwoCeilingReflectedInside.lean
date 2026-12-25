import MapFolding.TwoCeilingInsideOrders
import MapFolding.CoveredCeilingSlices

/-! Normalize a leftward interior excursion by reflecting its coordinates. -/

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate DiagramSeparator

private def mirror (bound : Nat) : Run → Run := Run.reindex (bound - ·) id

private theorem mirror_points (bound : Nat) (r : Run) :
    (mirror bound r).points = r.points.map (bound - ·) := by
  simp only [Run.points, mirror, Run.reindex, List.map_cons, List.map_append, List.map_map,
    List.map_nil, Function.comp_def]
  rfl

private theorem mirror_left (bound : Nat) (r : Run) : (mirror bound r).left = bound - r.right := by
  change min (bound - r.start) (bound - r.finish) = bound - max r.start r.finish
  omega

private theorem mirror_right (bound : Nat) (r : Run) : (mirror bound r).right = bound - r.left := by
  change max (bound - r.start) (bound - r.finish) = bound - min r.start r.finish
  omega

private theorem mirror_within (bound : Nat) (runs : List Run) :
    ∀ r ∈ runs.map (mirror bound), ∀ p ∈ r.points, p ≤ bound := by
  intro r mem p pm
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
  rw [mirror_points] at pm
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp pm
  exact Nat.sub_le _ _

private theorem mirror_twice {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ p ∈ r.points, p ≤ bound) :
    (runs.map (mirror bound)).map (mirror bound) = runs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id runs]
  apply List.map_congr_left
  intro r mem
  have start := within r mem r.start (by simp [Run.points])
  have finish := within r mem r.finish (by simp [Run.points])
  have marks : (r.marks.map (fun m => (bound - (bound - m.1), m.2))) = r.marks := by
    conv_rhs => rw [← List.map_id r.marks]
    apply List.map_congr_left
    intro m mm
    have limit := within r mem m.1 (by simp [Run.points, List.mem_map.mpr ⟨m, mm, rfl⟩])
    exact Prod.ext (Nat.sub_sub_self limit) rfl
  obtain ⟨a, b, h, ms⟩ := r
  simp only [Function.comp_apply, mirror, Run.reindex, List.map_map, Function.comp_def, id_eq]
  change Run.mk (bound - (bound - a)) (bound - (bound - b)) h
    (ms.map (fun m => (bound - (bound - m.1), m.2))) = Run.mk a b h ms
  rw [Nat.sub_sub_self start, Nat.sub_sub_self finish, marks]

private theorem within_slice {runs : List Run} {lo hi bound : Nat}
    (boundHi : hi ≤ bound) (ordered : (slice runs lo hi).all Run.wellOrdered = true) :
    ∀ r ∈ slice runs lo hi, ∀ p ∈ r.points, p ≤ bound := by
  intro r rm p pm
  have upper := (r.point_between_edges (List.all_eq_true.mp ordered r rm) pm).2
  obtain ⟨s, _, positive, rfl⟩ := mem_slice.mp rm
  rw [(Run.clipped_bounds positive).2.1] at upper
  exact (upper.trans (min_le_left _ _)).trans boundHi

private theorem slice_right_of_mirror {runs : List Run} {bound line : Nat}
    (lineBound : line ≤ bound) (within : ∀ r ∈ runs, ∀ p ∈ r.points, p ≤ bound)
    (ordered : (runs.map (mirror bound)).all Run.wellOrdered = true) :
    slice (runs.map (mirror bound)) (bound - line) bound = (slice runs 0 line).map (mirror bound) := by
  let reflected := runs.map (mirror bound)
  let right := slice reflected (bound - line) bound
  have compared := slice_reflect_horizontal (runs := reflected) (cut := bound - line)
    (mirror_within bound runs) (Nat.sub_le _ _)
  change slice (reflected.map (mirror bound)) 0 (bound - (bound - line)) =
    right.map (mirror bound) at compared
  rw [show reflected.map (mirror bound) = runs from mirror_twice within, Nat.sub_sub_self lineBound] at compared
  have rightOrdered : right.all Run.wellOrdered = true := by
    apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨s, sm, pos, rfl⟩ := mem_slice.mp mem
    exact Run.clipped_ordered (List.all_eq_true.mp ordered s sm) pos
  have roundTrip := mirror_twice (within_slice le_rfl rightOrdered)
  have same := congrArg (fun rs => rs.map (mirror bound)) compared
  exact roundTrip.symm.trans same.symm

private theorem mirror_clipped_left {r : Run} {bound line : Nat} (lineBound : line ≤ bound)
    (within : ∀ p ∈ r.points, p ≤ bound) (ordered : (mirror bound r).wellOrdered = true)
    (crossing : r.left < line ∧ line < r.right) :
    mirror bound (r.clipped 0 line) = (mirror bound r).clipped (bound - line) bound := by
  have slices := slice_right_of_mirror (runs := [r]) lineBound
    (by simpa using within) (by simpa using ordered)
  have keep : max 0 r.left < min line r.right := by omega
  have other : max (bound - line) (mirror bound r).left < min bound (mirror bound r).right := by
    rw [mirror_left, mirror_right]
    omega
  simp only [slice, List.map_cons, List.map_nil, List.filter_cons, decide_eq_true keep,
    decide_eq_true other, ↓reduceIte, List.filter_nil, List.cons.injEq, and_true] at slices
  exact slices.symm

private theorem mirror_stations (bound : Nat) (runs : List Run) :
    stationAbscissas (runs.map (mirror bound)) = (stationAbscissas runs).map (bound - ·) := by
  cases runs with
  | nil => rfl
  | cons r rest =>
    simp only [stationAbscissas, List.map_cons, List.head?_cons, Option.map_some,
      Option.toList_some, List.singleton_append, List.map_map]
    rfl

private theorem stations_within {runs : List Run} {bound : Nat}
    (within : ∀ r ∈ runs, ∀ p ∈ r.points, p ≤ bound) :
    ∀ p ∈ stationAbscissas runs, p ≤ bound := by
  cases runs with
  | nil => simp [stationAbscissas]
  | cons r rest =>
    intro p mem
    simp only [stationAbscissas, List.head?_cons, Option.map_some, Option.toList_some,
      List.singleton_append] at mem
    rcases List.mem_cons.mp mem with rfl | finish
    · exact within r List.mem_cons_self _ (by simp [Run.points])
    · obtain ⟨t, tm, rfl⟩ := List.mem_map.mp finish
      exact within t tm _ (by simp [Run.points])

/-- Reflecting the left slice puts the lower entering run on the
left of the capped return used to obtain the exposed order. -/
private theorem orders_of_mirrored_left_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) 0 line))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goLeft : a.forward = false) (rise : a.height < b.height)
    (caps : ReturnCaps)
    (orders : let core := word (slice (pre ++ a :: (middle ++ b :: post)) 0 line)
      CompatibleDrawingOrders (caps.word core))
    (first : Bool) :
    let inside := (slice (pre ++ a :: (middle ++ b :: post)) 0 line).map (mirror bound)
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      caps.Exposes out ∧ RespectsTraversalNesting out nonempty := by
  let full := pre ++ a :: (middle ++ b :: post)
  let reflected := full.map (mirror bound)
  let cut := bound - line
  have original := RunConditions.of_check checked
  have aMem : a ∈ full := List.mem_append_right _ List.mem_cons_self
  have bMem : b ∈ full := by simp [full]
  have lineBound : line ≤ bound := aCross.2.le.trans (bounded a aMem)
  have within (r : Run) (rm : r ∈ full) (p : Nat) (pm : p ∈ r.points) : p ≤ bound :=
    (r.point_between_edges (List.all_eq_true.mp original.ordered r rm) pm).2.trans (bounded r rm)
  obtain ⟨path, valid⟩ := reflect_horizontal_conditions within (RunConnections.of_check checked) original
  have outBounds (r : Run) (rm : r ∈ reflected) : r.right ≤ bound :=
    mirror_within bound full r rm r.right r.edge_points.2
  let left := slice full 0 line
  have sliced : slice reflected cut bound = left.map (mirror bound) :=
    slice_right_of_mirror lineBound within valid.ordered
  have leftShape : left = a.clipped 0 line :: (middle ++ [b.clipped 0 line]) := by
    simpa only [goLeft, Bool.false_eq_true, ↓reduceIte] using
      slice_inside_excursion checked bounded aCross bCross apart
  have originalSides := runs_on_sides_of_two_crossings checked aCross bCross apart
  have midBound (r : Run) (rm : r ∈ middle.map (mirror bound)) : cut < r.left := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp rm
    have side : s.right < line := by simpa [goLeft] using originalSides.2.2 s sm
    rw [mirror_left]
    omega
  have aReflected : mirror bound a ∈ reflected := List.mem_map_of_mem aMem
  have bReflected : mirror bound b ∈ reflected := List.mem_map_of_mem bMem
  have clips : slice reflected cut bound =
      (mirror bound a).clipped cut bound ::
        (middle.map (mirror bound) ++ [(mirror bound b).clipped cut bound]) := by
    rw [sliced, leftShape, List.map_cons, List.map_append, List.map_singleton]
    rw [mirror_clipped_left lineBound (within a aMem) (List.all_eq_true.mp valid.ordered _ aReflected) aCross,
      mirror_clipped_left lineBound (within b bMem) (List.all_eq_true.mp valid.ordered _ bReflected) bCross]
  have reflectCross (r : Run) (rm : r ∈ full) (crossing : r.left < line ∧ line < r.right) :
      (mirror bound r).left < cut ∧ cut < (mirror bound r).right := by
    rw [mirror_left, mirror_right]
    have right := bounded r rm
    unfold cut
    omega
  have reflectDirection (r : Run) (rm : r ∈ full) : (mirror bound r).forward = !r.forward := by
    have start := within r rm r.start (by simp [Run.points])
    have finish := within r rm r.finish (by simp [Run.points])
    have ne := r.start_ne_finish (List.all_eq_true.mp original.ordered r rm)
    unfold mirror
    cases dir : r.forward
    · have le : r.finish ≤ r.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      exact decide_eq_true (show bound - r.start < bound - r.finish by omega)
    · have lt : r.start < r.finish := of_decide_eq_true dir
      exact decide_eq_false (show ¬ bound - r.start < bound - r.finish by omega)
  have goRight : (mirror bound a).forward = true := by rw [reflectDirection a aMem, goLeft]; rfl
  have back : (mirror bound b).forward = false := by
    rw [reflectDirection b bMem]
    cases dir : b.forward
    · exact (originalSides.1 (goLeft.trans dir.symm)).elim
    · rfl
  have clear : cut ∉ stationAbscissas reflected := by
    intro mem
    rw [mirror_stations] at mem
    obtain ⟨p, pm, read⟩ := List.mem_map.mp mem
    have pBound := stations_within within p pm
    exact fresh ((show p = line by unfold cut at read; omega) ▸ pm)
  have capOrders : CompatibleDrawingOrders
      (caps.word (word (slice reflected cut bound))) := by
    rw [sliced, show word (left.map (mirror bound)) = word left from word_reflect_horizontal left bound]
    exact orders
  have insideValid : RunConditions (slice reflected cut bound) := by
    rw [sliced]
    exact sliceValid.reflect_horizontal (within_slice lineBound sliceValid.ordered)
  have reflectFull : reflected = pre.map (mirror bound) ++ mirror bound a ::
      (middle.map (mirror bound) ++ mirror bound b :: post.map (mirror bound)) := by
    simp [reflected, full]
  have result := orders_of_right_excursion_of_connections (reflectFull ▸ path)
    (reflectFull ▸ valid.ordered) (reflectFull ▸ outBounds) (reflectCross a aMem aCross)
    (reflectCross b bMem bCross) (reflectFull ▸ clips) midBound (reflectFull ▸ insideValid)
    (reflectFull ▸ clear) goRight back rise caps (reflectFull ▸ capOrders) first
  rw [← reflectFull, sliced] at result
  exact result

private theorem transfer_order {u v : List Junction} {first : Bool} (read : u = v)
    (layout : TunnelWallOrder first u.get) {caps : ReturnCaps}
    (exposed : caps.Exposes layout) :
    ∃ out : TunnelWallOrder first v.get, caps.Exposes out ∧
      ∀ tag (p : Gap v), (out.wallRank (tag, p)).val =
        (layout.wallRank (tag, p.cast (congrArg (fun w : List Junction => w.length + 1) read.symm))).val := by
  cases read
  exact ⟨layout, exposed, fun _ _ => rfl⟩

private theorem orders_of_mirror {inside : List Run} {bound : Nat} {first : Bool} {caps : ReturnCaps}
    (valid : RunConditions inside) (within : ∀ r ∈ inside, ∀ p ∈ r.points, p ≤ bound)
    (orders : let reflected := inside.map (mirror bound)
      ∃ (nonempty : reflected ≠ []) (out : TunnelWallOrder first (word reflected).get),
        caps.Exposes out ∧ RespectsTraversalNesting out nonempty) :
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      caps.Exposes out ∧ RespectsTraversalNesting out nonempty := by
  let reflected := inside.map (mirror bound)
  obtain ⟨refNonempty, layout, exposed, nested⟩ := orders
  have nonempty : inside ≠ [] := fun eq => refNonempty (by simp [eq])
  have read : word reflected = word inside := word_reflect_horizontal inside bound
  let index (p : Gap (word inside)) := p.cast (congrArg (fun w : List Junction => w.length + 1) read.symm)
  obtain ⟨out, exposed, ranks⟩ := transfer_order read layout exposed
  have refValid : RunConditions reflected := valid.reflect_horizontal within
  let origSeg := Segment.ofTraversal nonempty
  let refSeg := Segment.ofTraversal refNonempty
  have datum (p : Gap (word inside)) :
      (refSeg (index p)).height = (origSeg p).height ∧
      (refSeg (index p)).traversalEndpoints.1 = bound - (origSeg p).traversalEndpoints.1 ∧
      (refSeg (index p)).traversalEndpoints.2 = bound - (origSeg p).traversalEndpoints.2 := by
    have compare := congrArg (fun ds : List (Nat × Nat × Nat) => ds[p.val]?)
      (columnData_reflect_horizontal inside bound)
    change (columnData reflected)[p.val]? = _ at compare
    unfold columnData at compare
    simp only [Segment.height, Segment.all_traversalData] at compare
    rw [List.getElem?_map, Segment.traversalData_atColumn nonempty p] at compare
    have sameIndex : (index p).val = p.val := rfl
    rw [← sameIndex, Segment.traversalData_atColumn refNonempty (index p)] at compare
    have entries := Prod.mk.inj (Option.some.inj compare)
    exact ⟨entries.1, congrArg Prod.fst entries.2, congrArg Prod.snd entries.2⟩
  have edges (p : Gap (word inside)) :
      (refSeg (index p)).left = bound - (origSeg p).right ∧
      (refSeg (index p)).right = bound - (origSeg p).left := by
    obtain ⟨refLeft, refRight⟩ := Segment.traversalEndpoints_extrema_of_ordered refValid.ordered (refSeg (index p))
    obtain ⟨oldLeft, oldRight⟩ := Segment.traversalEndpoints_extrema_of_ordered valid.ordered (origSeg p)
    rw [← refLeft, ← refRight, (datum p).2.1, (datum p).2.2, ← oldLeft, ← oldRight]
    constructor <;> omega
  have rightBound (p : Gap (word inside)) : (origSeg p).right ≤ bound := by
    let s := origSeg p
    exact within s.run s.runMem s.right (s.run.segment_endpoints_mem s.segmentMem).2
  refine ⟨nonempty, out, exposed, ?_⟩
  dsimp only [RespectsTraversalNesting]
  intro p q lt overlap
  have level : (refSeg (index p)).height < (refSeg (index q)).height := by
    rw [(datum p).1, (datum q).1]
    exact lt
  have meet : (refSeg (index p)).Overlaps (refSeg (index q)) := by
    change (refSeg (index p)).left < (refSeg (index q)).right ∧
      (refSeg (index q)).left < (refSeg (index p)).right
    rw [(edges p).1, (edges p).2, (edges q).1, (edges q).2]
    have left := overlap.1
    have right := overlap.2
    change (origSeg p).left < (origSeg q).right at left
    change (origSeg q).left < (origSeg p).right at right
    have pBound := rightBound p
    have qBound := rightBound q
    omega
  have fits := nested (index p) (index q) level meet
  simpa only [wallInterval, ranks, index] using fits

/-- The capped interior of a leftward rising excursion supplies a
wall order exposing both ports of the original clipped drawing. -/
theorem orders_of_left_excursion_of_conditions
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) 0 line))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goLeft : a.forward = false) (rise : a.height < b.height)
    (caps : ReturnCaps)
    (orders : let core := word (slice (pre ++ a :: (middle ++ b :: post)) 0 line)
      CompatibleDrawingOrders (caps.word core))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) 0 line
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      caps.Exposes out ∧ RespectsTraversalNesting out nonempty := by
  have lineBound : line ≤ bound := aCross.2.le.trans (bounded a (List.mem_append_right _ List.mem_cons_self))
  exact orders_of_mirror sliceValid (within_slice lineBound sliceValid.ordered)
    (orders_of_mirrored_left_excursion checked bounded aCross bCross apart sliceValid fresh goLeft rise caps orders first)

/-- The capped interior of a leftward rising excursion supplies a
wall order exposing both ports of the original clipped drawing. -/
theorem exposed_orders_of_left_excursion_of_conditions
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (sliceValid : RunConditions (slice (pre ++ a :: (middle ++ b :: post)) 0 line))
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goLeft : a.forward = false) (rise : a.height < b.height)
    (orders : CompatibleDrawingOrders
      (Junction.east :: word (slice (pre ++ a :: (middle ++ b :: post)) 0 line) ++ [Junction.west]))
    (first : Bool) :
    let inside := slice (pre ++ a :: (middle ++ b :: post)) 0 line
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  obtain ⟨ne, out, exposed, nested⟩ := orders_of_left_excursion_of_conditions checked bounded aCross bCross
    apart sliceValid fresh goLeft rise .both orders first
  exact ⟨ne, out, exposed.1 (by decide), exposed.2 rfl, nested⟩

/-- A compatible order of the normalized interior, with optional caps,
preserves the overlap nesting of the clipped excursion. -/
theorem orders_of_two_high_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (rise : a.height < b.height)
    (roofBalanced : ∀ l r, b.left ≤ l → r ≤ b.right →
        visibleBalance (pre ++ a :: (middle ++ b :: post)) b l r = 0)
    (caps : ReturnCaps)
    (orderInside : CompatibleDrawingOrders (caps.word (word (slice (pre ++ a :: (middle ++ b :: post))
      (if a.forward then line else 0) (if a.forward then bound else line)))))
    (first : Bool) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    let inside := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      caps.Exposes out ∧ RespectsTraversalNesting out nonempty := by
  let full := pre ++ a :: (middle ++ b :: post)
  let lo := if a.forward then line else 0
  let hi := if a.forward then bound else line
  have others (s : Run) (sm : s ∈ full) (neB : s ≠ b) (neA : s ≠ a) :
      s.right < line ∨ line < s.left := by
    apply apart s
    simp only [full, List.mem_append, List.mem_cons] at sm
    simp only [List.mem_append]
    aesop
  have valid : RunConditions (slice full lo hi) := by
    cases dir : a.forward
    · change RunConditions (slice full (if a.forward then line else 0) (if a.forward then bound else line))
      rw [dir]
      exact (RunConditions.of_check checked).slice_at_two_high_runs bounded rise others roofBalanced true
    · change RunConditions (slice full (if a.forward then line else 0) (if a.forward then bound else line))
      rw [dir]
      exact (RunConditions.of_check checked).slice_at_two_high_runs bounded rise others roofBalanced false
  dsimp only
  cases dir : a.forward
  · have bare : CompatibleDrawingOrders
        (caps.word (word (slice full 0 line))) := by
      simpa only [lo, hi, dir, Bool.false_eq_true, ite_false] using orderInside
    exact orders_of_left_excursion_of_conditions checked bounded aCross bCross apart
      (by simpa only [lo, hi, dir, Bool.false_eq_true, ite_false] using valid) fresh dir rise caps bare first
  · have bare : CompatibleDrawingOrders
        (caps.word (word (slice full line bound))) := by
      simpa only [lo, hi, dir, ite_true] using orderInside
    exact orders_of_right_excursion_of_conditions checked bounded aCross bCross apart
      (by simpa only [lo, hi, dir, ite_true] using valid) fresh dir rise caps bare first

/-- A rising excursion is ordered by its shorter interior word.
Exterior runs and markers pay for any caps used for port exposure. -/
theorem orders_of_shorter_two_high_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (rise : a.height < b.height)
    (roofBalanced : ∀ l r, b.left ≤ l → r ≤ b.right →
        visibleBalance (pre ++ a :: (middle ++ b :: post)) b l r = 0)
    (caps : ReturnCaps)
    (exterior : caps.cost < (pre ++ post).length + 4 * ((pre ++ post).map (fun r => r.marks.length)).sum)
    (smaller : ∀ u : List Junction,
      drawingSize u < drawingSize (word (pre ++ a :: (middle ++ b :: post))) → CompatibleDrawingOrders u)
    (first : Bool) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    let inside := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      caps.Exposes out ∧ RespectsTraversalNesting out nonempty :=
  orders_of_two_high_excursion checked bounded aCross bCross apart fresh rise roofBalanced caps
    (smaller _ (drawingSize_return_inside_lt (slice_inside_excursion checked bounded aCross bCross apart)
      caps exterior)) first

/-- A rising excursion in either direction exposes both ports
when its capped interior is smaller than the original drawing. -/
theorem exposed_orders_of_shorter_two_high_excursion
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ s ∈ pre ++ middle ++ post, s.right < line ∨ line < s.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (rise : a.height < b.height)
    (roofBalanced : ∀ l r, b.left ≤ l → r ≤ b.right →
        visibleBalance (pre ++ a :: (middle ++ b :: post)) b l r = 0)
    (exterior : 2 < (pre ++ post).length + 4 * ((pre ++ post).map (fun r => r.marks.length)).sum)
    (smaller : ∀ u : List Junction,
      drawingSize u < drawingSize (word (pre ++ a :: (middle ++ b :: post))) → CompatibleDrawingOrders u)
    (first : Bool) :
    let lo := if a.forward then line else 0
    let hi := if a.forward then bound else line
    let inside := slice (pre ++ a :: (middle ++ b :: post)) lo hi
    ∃ (nonempty : inside ≠ []) (out : TunnelWallOrder first (word inside).get),
      out.InitialPageExposed ∧ out.TerminalPageExposed ∧ RespectsTraversalNesting out nonempty := by
  obtain ⟨ne, out, exposed, nested⟩ := orders_of_shorter_two_high_excursion checked bounded aCross bCross
    apart fresh rise roofBalanced .both exterior smaller first
  exact ⟨ne, out, exposed.1 (by decide), exposed.2 rfl, nested⟩

end MapFolding.RayDiagram
