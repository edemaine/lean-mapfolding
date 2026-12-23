import MapFolding.BoundaryCapOrders
import MapFolding.ThreeRayInduction

/-! Assemble exposed wall orders across arbitrary ray separators. -/

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram RayFaceAccounting StackAssembly

set_option maxHeartbeats 850000 in
/-- Recover an exposed order on the left of a ray separator. A
further mark on a crossing run can pay four extra units. -/
theorem exists_left_side_order_of_ray_separator_with_extra_saving {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (extra : Bool)
    (far : extra = true → ∃ r ∈ drawWord x h, (r.left < line ∧ line < r.right) ∧
      ∃ m ∈ r.marks, line < m.1)
    (smaller : ∀ u : List Junction,
      drawingSize u + 3 * (raysAt x line).card + (if extra then 4 else 0) ≤ drawingSize w →
      CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first false) := by
  classical
  let top := Finset.univ.sup h
  let room := top + 1 + top + 1
  let f (p : Nat) := p + room
  let ys := f ∘ x
  let cut := f line
  let runs := drawWord ys h
  have sizeCoordinate : CoordinateOrder (drawWord x h) f id :=
    ⟨fun {a b} _ _ => by change a+room < b+room ↔ a < b; omega, fun {_ _} _ _ => Iff.rfl⟩
  have sameDrawing : runs = (drawWord x h).map (Run.reindex f id) := drawWord_reindex x h f id
  have valid : check runs = true := sameDrawing ▸ (sizeCoordinate.check_reindex.trans checked)
  have ysOrd : WordDrawingOrder ys h := ⟨fun g => Nat.add_lt_add_right (order.gaps g) _, order.east, order.west⟩
  have ysStations : ∀ {s t}, IsStation w s → ys s = ys t → s = t :=
    fun station equal => stations station (Nat.add_right_cancel equal)
  have split : DiagramSeparator ys cut := ⟨ysOrd.gaps, fun g =>
    (separator.separated g).imp (Nat.add_le_add_right · room) (Nat.add_le_add_right · room)⟩
  have sameBlock (g : Gap w) : rightBlock ys cut g = rightBlock x line g := by simp [rightBlock,ys,cut,f]
  have sameRays : raysAt ys cut = raysAt x line := by
    ext j
    simp [mem_raysAt, ys, cut, f]
  have fresh := separator_avoids_stations_at_ray (h := h) (fun {_ _} => ysStations) (sameRays.symm ▸ rays)
  have noStation (p : WordPoint w) (st : IsStation w p) : ys p ≠ cut := by
    intro eq
    apply fresh
    rw [drawWord_stations]
    exact List.mem_map.mpr ⟨p,mem_stationIndices_iff.mpr st,eq⟩
  have noLeft (r : Run) (rm : r ∈ runs) : r.left ≠ cut := by
    obtain ⟨g, _, left, _⟩ := drawWord_run_span_of_gaps ysOrd.gaps rm
    exact left.symm ▸ noStation _ (runLeftPoint g).property
  have noRight (r : Run) (rm : r ∈ runs) : r.right ≠ cut := by
    obtain ⟨g, _, _, right⟩ := drawWord_run_span_of_gaps ysOrd.gaps rm
    exact right.symm ▸ noStation _ (runRightPoint g).property
  have bounded (r : Run) (rm : r ∈ runs) : r.height ≤ top := by
    obtain ⟨g, level, _, _⟩ := drawWord_run_span_of_gaps ysOrd.gaps rm
    exact level.trans_le (Finset.le_sup (Finset.mem_univ _))
  have margin (r : Run) (rm : r ∈ slice runs 0 cut) : top+1+top < r.left := by
    obtain ⟨s,sm,pos,rfl⟩ := mem_slice.mp rm
    rw [(Run.clipped_bounds pos).1, Nat.zero_max]
    rw [sameDrawing] at sm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp sm
    change top+1+top < min (t.start + room) (t.finish + room)
    dsimp [room]
    omega
  have sep := split.isSeparator ysOrd injective
  have nports : ((slice runs 0 cut).filter fun r => r.right = cut).length = (raysAt x line).card := by
    rw [leftSlice_port_count noRight]
    exact (split.crossing_count_eq_rays ysOrd injective valid).trans (congrArg Finset.card sameRays)
  have there : ∃ r ∈ slice runs 0 cut, r.right = cut := by
    have positive : 0 < ((slice runs 0 cut).filter fun r => r.right = cut).length := nports.symm ▸ Finset.card_pos.mpr rays
    obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp positive)
    obtain ⟨mem, hit⟩ := List.mem_filter.mp mem
    exact ⟨r,mem,of_decide_eq_true hit⟩
  let raw := capLeftSlice runs cut top
  obtain ⟨path, conditions⟩ := capLeftSlice_conditions valid sep fresh noLeft bounded margin there
  let bound := (abscissas raw).toFinset.sup id
  have within (r : Run) (rm : r ∈ raw) (p : Nat) (mem : p ∈ r.points) : p ≤ bound :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,rm,mem⟩))
  have nonempty : raw ≠ [] := by
    intro empty
    obtain ⟨r, rm, _⟩ := there
    let pairs := (leftSlicePortEdges runs cut).map (fun (a,b) => (boundaryCapHeight top a,boundaryCapHeight top b))
    let far (r : Run) := min (boundaryCapHeight top r) (portMate pairs (boundaryCapHeight top r))
    have moved : r.moveRightBoundary cut (boundaryPortX cut top r) ∈
        (slice runs 0 cut).map (fun t => t.moveRightBoundary cut (boundaryPortX cut top t)) :=
      List.mem_map.mpr ⟨r,rm,rfl⟩
    have perm := insertBoundaryCaps_perm cut top far (slice runs 0 cut)
    change List.Perm _ raw at perm
    have present := perm.mem_iff.mp (List.mem_append_left _ moved)
    simp [empty] at present
  have norm := check_orientRight within path conditions nonempty
  obtain ⟨xs, hs, ord, inj, capStations, drawn⟩ := exists_indexed_drawing_of_check norm
  have save : drawingSize (word raw) + 3 * (raysAt x line).card + (if extra then 4 else 0) ≤ drawingSize w := by
    rw [← nports, ← word_drawWord_of_order ysOrd]
    cases extra
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact (capLeftSlice_size (top := top) valid sep noRight there).2
    · simp only [ite_true]
      obtain ⟨r, rm, cross, m, mm, after⟩ := far rfl
      have moved : r.reindex f id ∈ runs := by
        rw [sameDrawing]
        exact List.mem_map_of_mem rm
      have lo : (r.reindex f id).left = r.left + room := by
        change min (r.start + room) (r.finish + room) = min r.start r.finish + room
        omega
      have hi : (r.reindex f id).right = r.right + room := by
        change max (r.start + room) (r.finish + room) = max r.start r.finish + room
        omega
      have inside : (r.reindex f id).left < cut ∧ cut < (r.reindex f id).right := by
        rw [lo, hi]
        exact ⟨Nat.add_lt_add_right cross.1 room, Nat.add_lt_add_right cross.2 room⟩
      have mark : (f m.1, m.2) ∈ (r.reindex f id).marks := by
        change (f m.1, m.2) ∈ r.marks.map _
        exact List.mem_map.mpr ⟨m, mm, rfl⟩
      exact capLeftSlice_size_of_far_mark (top := top) valid sep noRight moved inside mark
        (Nat.add_lt_add_right after room)
  have allowed : CompatibleDrawingOrders (word (orientRight raw bound)) := by
    apply smaller
    rw [word_orientRight]
    exact save
  obtain ⟨c⟩ := capLeftSlice_exists_correspondence ysOrd injective (fun {_ _} => ysStations) valid split
    fresh noLeft bounded margin there ord drawn within
  obtain ⟨layout, nesting⟩ := allowed xs hs ord inj (fun {_ _} => capStations) (drawn.symm ▸ norm) (c.cappedFirst first)
  obtain ⟨out⟩ := c.exists_sideWallOrder first layout nesting
  refine ⟨out.transfer id (fun p pm => mem_sideColumns.mpr (sameBlock p ▸ mem_sideColumns.mp pm))
    (fun _ _ _ _ eq => eq) ?_ ?_ ?_⟩
  · intro g k _ _ cross lower
    exact ⟨⟨Nat.add_lt_add_right cross.1 _,Nat.add_lt_add_right cross.2 _⟩, lower⟩
  · intro j _
    exact ⟨j,rfl,rfl,rfl,rfl,rfl⟩
  · intro j crosses p _ incident
    exact ⟨j, by simpa only [joinsBlocks,sameBlock] using crosses,incident,rfl⟩


set_option maxHeartbeats 650000 in
/-- Recover an exposed order on the left of any separator carrying
rays. Each crossing pays at least one unit of the induction size. -/
theorem exists_left_side_order_of_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u + 3 * (raysAt x line).card ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first false) := by
  exact exists_left_side_order_of_ray_separator_with_extra_saving separator rays order injective
    (fun {_ _} => stations) checked false (fun impossible => Bool.noConfusion impossible)
    (fun u budget => smaller u (by simpa using budget)) first

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram StackAssembly TunnelInsertion

set_option maxHeartbeats 650000 in
/-- A traversal ending to the right can be reversed and reflected so
that its right side is the left slice of a checked drawing. -/
theorem exists_right_side_order_of_final_heading_with_extra_saving {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (forward : ((drawWord x h).getLast?.map Run.forward).getD false = true)
    (extra : Bool)
    (far : extra = true → ∃ r ∈ drawWord x h, (r.left < line ∧ line < r.right) ∧
      ∃ m ∈ r.marks, m.1 < line)
    (smaller : ∀ u : List Junction,
      drawingSize u + 3 * (raysAt x line).card + (if extra then 4 else 0) ≤ drawingSize w →
      CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first true) := by
  classical
  let runs := drawWord x h
  have nonempty : runs ≠ [] := by intro eq; rw [show drawWord x h = [] from eq] at checked; contradiction
  let last := runs.getLast nonempty
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have lastForward : last.forward = true := by
    have reads := List.getLast?_eq_some_getLast nonempty
    change (runs.getLast?.map Run.forward).getD false = true at forward
    rw [reads] at forward
    exact forward
  let bound := max line (max (Finset.univ.sup x) ((abscissas runs).toFinset.sup id))
  let cut := bound - line
  let rev := reverseRuns runs bound true
  let v := word rev
  have lineBound : line ≤ bound := le_max_left _ _
  have pointBound (p : WordPoint w) : x p ≤ bound :=
    (Finset.le_sup (Finset.mem_univ p)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have within (r : Run) (mem : r ∈ runs) (p : Nat) (pt : p ∈ r.points) : p ≤ bound :=
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,mem,pt⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have valid := RunConditions.of_check checked
  have revCheck : check rev = true := by
    have check := check_reverseRuns_of_last (final.symm ▸ within) (final.symm ▸ RunConnections.of_check checked)
      (final.symm ▸ valid)
    rw [lastForward,final] at check
    exact check
  have read : v = reverseWord w := (word_reverseRuns_of_conditions bound true valid).trans
    (congrArg reverseWord (word_drawWord_of_order order))
  obtain ⟨xs, hs, ord, inj, stations, drawn⟩ := exists_indexed_drawing_of_check revCheck
  obtain ⟨map,index,height,extents,count⟩ := indexed_reverseRuns_geometry order ord drawn read pointBound
  have bounds (p : Gap w) : xs (gapLeft v (map p)) = bound-x (gapRight w p) ∧
      xs (gapRight v (map p)) = bound-x (gapLeft w p) := extents p
  have sep : DiagramSeparator xs cut := by
    refine ⟨ord.gaps, fun p => ?_⟩
    obtain ⟨q,rfl⟩ := map.surjective p
    obtain ⟨lo,hi⟩ := bounds q
    rw [lo,hi]
    have old := separator.separated q
    have left := pointBound (gapLeft w q)
    have right := pointBound (gapRight w q)
    dsimp [cut]
    omega
  have count : (raysAt xs cut).card = (raysAt x line).card := count line lineBound
  have ray : (raysAt xs cut).Nonempty := Finset.card_pos.mp (count.symm ▸ Finset.card_pos.mpr rays)
  have size : drawingSize v = drawingSize w := by simp [read,drawingSize,reverseWord,List.countP_map,Function.comp_def]
  have reflectedFar (enable : extra = true) :
      ∃ r ∈ drawWord xs hs, (r.left < cut ∧ cut < r.right) ∧ ∃ m ∈ r.marks, cut < m.1 := by
    obtain ⟨r, rm, crossing, m, mm, before⟩ := far enable
    let s := reverseRun bound true r
    have present : s ∈ drawWord xs hs := by
      rw [drawn]
      change s ∈ runs.reverse.map (reverseRun bound true)
      exact List.mem_map_of_mem (List.mem_reverse.mpr rm)
    have ordered := List.all_eq_true.mp valid.ordered r rm
    have ends := (reverseRun_bounds_and_direction r bound true
      (within r rm _ (by simp [Run.points])) (within r rm _ (by simp [Run.points])) ordered).1
    change (s.left, s.right) = (bound - r.right, bound - r.left) at ends
    have sCross : s.left < cut ∧ cut < s.right := by
      have rRight := within r rm _ r.edge_points.2
      have rLeft := within r rm _ r.edge_points.1
      rw [show s.left = bound - r.right from congrArg Prod.fst ends,
        show s.right = bound - r.left from congrArg Prod.snd ends]
      dsimp [cut]
      omega
    have markBound := within r rm m.1 (by simp [Run.points, List.mem_map.mpr ⟨m, mm, rfl⟩])
    refine ⟨s, present, sCross, (bound - m.1, m.2), ?_, by dsimp [cut]; omega⟩
    change (bound - m.1, m.2) ∈ (r.marks.map _).reverse
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨m, mm, rfl⟩)
  have fits (u : List Junction)
      (less : drawingSize u + 3 * (raysAt xs cut).card + (if extra then 4 else 0) ≤ drawingSize v) :
      CompatibleDrawingOrders u := smaller u (by rwa [count,size] at less)
  obtain ⟨out⟩ := exists_left_side_order_of_ray_separator_with_extra_saving sep ray ord inj
    (fun {_ _} => stations) (drawn.symm ▸ revCheck) extra reflectedFar fits
    (tunnelPhase first w.get (Fin.last w.length))
  have side (p : Gap w) : rightBlock x line p = true ↔ rightBlock xs cut (map p) = false := by
    have old := separator.separated p
    have span := order.gaps p
    have left := pointBound (gapLeft w p)
    have right := pointBound (gapRight w p)
    simp only [rightBlock,decide_eq_true_eq,decide_eq_false_iff_not]
    change (line ≤ x (gapLeft w p)) ↔ ¬ (cut ≤ xs (gapLeft v (map p)))
    rw [(bounds p).1]
    dsimp [cut]
    omega
  have overlaps (p q : Gap w) (cross : GapOverlap x p q) : GapOverlap xs (map p) (map q) := by
    have leftP := pointBound (gapLeft w p)
    have rightP := pointBound (gapRight w p)
    have leftQ := pointBound (gapLeft w q)
    have rightQ := pointBound (gapRight w q)
    change xs (gapLeft v (map p)) < xs (gapRight v (map q)) ∧
      xs (gapLeft v (map q)) < xs (gapRight v (map p))
    rw [(bounds p).1,(bounds p).2,(bounds q).1,(bounds q).2]
    unfold GapOverlap at cross
    omega
  exact SideWallOrder.exists_of_reversed_word read map index side overlaps height out

set_option maxHeartbeats 650000 in
/-- A traversal ending to the right can be reversed and reflected so
that its right side is the left slice of a checked drawing. -/
theorem exists_right_side_order_of_final_heading {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h) (checked : check (drawWord x h) = true)
    (forward : ((drawWord x h).getLast?.map Run.forward).getD false = true)
    (smaller : ∀ u : List Junction, drawingSize u + 3 * (raysAt x line).card ≤ drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first true) := by
  exact exists_right_side_order_of_final_heading_with_extra_saving separator rays order checked forward false
    (fun impossible => Bool.noConfusion impossible) (fun u budget => smaller u (by simpa using budget)) first

end MapFolding.DiagramSeparator

namespace MapFolding.DiagramSeparator

open ComponentAssembly GluingCandidate RayDiagram StackAssembly TunnelInsertion

/-- The right side also admits an exposed order. If the original
last run points left, one short terminal turn normalizes the reversal. -/
theorem exists_right_side_order_of_ray_separator_with_extra_saving {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (extra : Bool)
    (far : extra = true → ∃ r ∈ drawWord x h, (r.left < line ∧ line < r.right) ∧
      ∃ m ∈ r.marks, m.1 < line)
    (smaller : ∀ u : List Junction,
      drawingSize u + 3 * (raysAt x line).card + (if extra then 4 else 0) ≤ drawingSize w + 1 →
      CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first true) := by
  classical
  by_cases forward : ((drawWord x h).getLast?.map Run.forward).getD false = true
  · exact exists_right_side_order_of_final_heading_with_extra_saving separator rays order checked forward extra far (fun u le => smaller u (by omega)) first
  let runs := drawWord x h
  have nonempty : runs ≠ [] := by intro eq; rw [show drawWord x h = [] from eq] at checked; contradiction
  let last := runs.getLast nonempty
  have final : runs.dropLast ++ [last] = runs := List.dropLast_append_getLast nonempty
  have lastDir : last.forward = false := by
    change ¬(runs.getLast?.map Run.forward).getD false = true at forward
    rw [List.getLast?_eq_some_getLast nonempty] at forward
    exact Bool.eq_false_iff.mpr forward
  let cap := shortWestRun last
  let padded := runs.map spaceForTurn ++ [cap]
  let v := word padded
  have validRead : check padded = true ∧ v = w ++ [.west] := by
    have original : check (runs.dropLast ++ [last]) = true := final.symm ▸ checked
    have extra := check_append_short_west original
    have eq : runs.dropLast ++ [last] = drawWord x h := final
    simpa [eq,padded,v,cap,spaceForTurn,shortWestRun,word_drawWord_of_order order] using extra
  obtain ⟨valid,read⟩ := validRead
  obtain ⟨xs,hs,ord,inj,fresh,drawn⟩ := exists_indexed_drawing_of_check valid
  obtain ⟨interval,start,letters,levels,bounds,capBounds,count⟩ := indexed_shortWest_geometry order ord last drawn read
  have capApart : cap.right < 3*line ∨ 3*line < cap.left := by
    apply shortWestRun_apart
    intro eq
    have noStation := separator_avoids_stations_at_ray (h := h) (fun {_ _} => stations) rays
    apply noStation
    change line ∈ stationAbscissas runs
    rw [← final]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨last,by simp,eq⟩)
  have sep : DiagramSeparator xs (3*line) := by
    refine ⟨ord.gaps, fun q => ?_⟩
    by_cases old : q.val ≤ w.length
    · let g : Gap w := ⟨q.val,by omega⟩
      have eq : q = interval.gap g := Fin.ext (by change q.val = interval.start + q.val; simp [start])
      rw [eq,(bounds g).1,(bounds g).2]
      exact (separator.separated g).imp (fun le => by omega) (fun le => by omega)
    · have length : v.length = (w ++ [Junction.west]).length := congrArg List.length read
      simp only [List.length_append,List.length_singleton] at length
      have eq : q = Fin.last v.length := Fin.ext (by change q.val = v.length; have qBound : q.val < v.length+1 := q.isLt; omega)
      rw [eq,capBounds.1,capBounds.2]
      exact capApart.imp Nat.le_of_lt Nat.le_of_lt
  have heads : ((drawWord xs hs).getLast?.map Run.forward).getD false = true := by
    rw [drawn]
    simp [padded,cap,shortWestRun_forward,lastDir]
  have size : drawingSize v = drawingSize w + 1 := by simp [read,drawingSize,Junction.switchWalls,Nat.add_right_comm]
  have ray : (raysAt xs (3*line)).Nonempty := Finset.card_pos.mp ((count line).symm ▸ Finset.card_pos.mpr rays)
  have paddedFar (enable : extra = true) :
      ∃ r ∈ drawWord xs hs, (r.left < 3 * line ∧ 3 * line < r.right) ∧
        ∃ m ∈ r.marks, m.1 < 3 * line := by
    obtain ⟨r, rm, crossing, m, mm, before⟩ := far enable
    have present : spaceForTurn r ∈ drawWord xs hs := by
      rw [drawn]
      exact List.mem_append_left _ (List.mem_map_of_mem rm)
    have lo : (spaceForTurn r).left = 3 * r.left := by
      change min (3 * r.start) (3 * r.finish) = 3 * min r.start r.finish
      omega
    have hi : (spaceForTurn r).right = 3 * r.right := by
      change max (3 * r.start) (3 * r.finish) = 3 * max r.start r.finish
      omega
    have inside : (spaceForTurn r).left < 3 * line ∧ 3 * line < (spaceForTurn r).right := by
      rw [lo, hi]
      omega
    refine ⟨spaceForTurn r, present, inside, (3 * m.1, m.2), ?_, by omega⟩
    change (3 * m.1, m.2) ∈ r.marks.map _
    exact List.mem_map.mpr ⟨m, mm, rfl⟩
  obtain ⟨out⟩ := exists_right_side_order_of_final_heading_with_extra_saving sep ray ord
    (drawn.symm ▸ valid) heads extra paddedFar
    (fun u le => smaller u (by rw [count line,size] at le; omega)) first
  exact ⟨out.of_scaled_prefix interval start letters levels bounds⟩

/-- The right side also admits an exposed order. If the original
last run points left, one short terminal turn normalizes the reversal. -/
theorem exists_right_side_order_of_ray_separator_with_budget {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u + 3 * (raysAt x line).card ≤ drawingSize w + 1 → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first true) := by
  exact exists_right_side_order_of_ray_separator_with_extra_saving separator rays order (fun {_ _} => stations)
    checked false (fun impossible => Bool.noConfusion impossible) (fun u budget => smaller u (by simpa using budget)) first

/-- The right side also admits an exposed order. If the original
last run points left, one short terminal turn normalizes the reversal. -/
theorem exists_right_side_order_of_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (many : 2 ≤ (raysAt x line).card)
    (order : WordDrawingOrder x h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    Nonempty (SideWallOrder x line h first true) := by
  apply exists_right_side_order_of_ray_separator_with_budget separator
    (Finset.card_pos.mp (by omega)) order (fun {_ _} => stations) checked _ first
  intro u le
  exact smaller u (by omega)

/-- At a ray separator the two exposed orders give a layer order
in which every column on the left lies below every column on the
right. The budget includes the optional turn for the reverse cut. -/
theorem exists_separated_layout_of_ray_separator_with_budget {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (rays : (raysAt x line).Nonempty)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
    (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u + 3 * (raysAt x line).card ≤ drawingSize w + 1 →
      CompatibleDrawingOrders u) :
    ∃ (first : Bool) (layout : TunnelWallOrder first w.get), RespectsTunnelNesting layout x h ∧
      ∀ p q, rightBlock x line p = false → rightBlock x line q = true →
        BelowTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank q) := by
  have matched := (geometryValid_of_check checked).2
  have sameSide := RayFaceAccounting.alignedRaysSameSide order injective (fun {_ _} => stations) checked
  obtain ⟨chosen, direction⟩ := separator.exists_joining_direction order injective matched sameSide
  obtain ⟨left⟩ := exists_left_side_order_of_ray_separator separator rays order injective
    (fun {_ _} => stations) checked (fun u le => smaller u (le.trans (Nat.le_succ _))) chosen
  obtain ⟨right⟩ := exists_right_side_order_of_ray_separator_with_budget separator rays order
    (fun {_ _} => stations) checked smaller chosen
  obtain ⟨layout, nested, ordered⟩ := separator.exists_joined_layout_of_side_wall_orders injective
    (fun side => by cases side; exact left; exact right) direction
  exact ⟨chosen, layout, nested, ordered⟩

/-- Both sides of any separator carrying at least two rays can be
assembled with cap words that are smaller in the drawing-size induction. -/
theorem exists_layout_of_ray_separator {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {line : Nat}
    (separator : DiagramSeparator x line) (many : 2 ≤ (raysAt x line).card)
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (stations : ∀ {s t}, IsStation w s → x s = x t → s = t) (checked : check (drawWord x h) = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  have rays : (raysAt x line).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨chosen, layout, nesting, _⟩ := exists_separated_layout_of_ray_separator_with_budget separator rays
    order injective (fun {_ _} => stations) checked (fun u le => smaller u (by omega))
  by_cases same : first = chosen
  · exact same.symm ▸ ⟨layout,nesting⟩
  · have flip : first = !chosen := by cases first <;> cases chosen <;> simp_all
    exact flip.symm ▸ ⟨layout.flip, fun g k low overlap => (layout.inside_flip_iff g k).mpr (nesting g k low overlap)⟩

end MapFolding.DiagramSeparator

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment RayFaceAccounting StackAssembly DiagramSeparator

/-- Once arbitrary ray separators are handled, the remaining
component construction only concerns drawings without such a cut. -/
def UnseparatedComponentOrders (w : List Junction) : Prop :=
      ∀ (first : Bool) (x : WordPoint w → Nat) (h : RunIndex w → Nat),
      ∀ (order : WordDrawingOrder x h) (injective : Function.Injective h),
      (∀ {s t}, IsStation w s → x s = x t → s = t) →
      ∀ (checked : check (drawWord x h) = true),
      (∀ p : Gap w, 0 < p.val → p.val < w.length → ¬ Nonempty (CeilingCut x p)) →
      (∀ line, DiagramSeparator x line → raysAt x line = ∅) →
      ∀ (blocks : Blocks first x),
      (∀ a b : Gap w, blocks.index a = blocks.index b ↔
        topComponent checked (gapSegment order injective a) =
          topComponent checked (gapSegment order injective b)) →
      ∀ i, 4 < (blocks.columns i).card → blocks.HasTwoDisjointPairs i →
        ¬ blocks.InternalTurns i →
        (∀ g ∈ blocks.columns i,
          (∀ p ∈ blocks.columns i, p ≠ g → h (gapRun w p) < h (gapRun w g)) →
          0 < g.val → g.val < w.length → GapCovered x h g) →
        blocks.HasLocalOrderWithOppositeInterfaces h i

theorem compatibleDrawingOrders_of_refined_unseparated_components
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingInductionSize u < drawingInductionSize w → CompatibleDrawingOrders u) →
      UnseparatedComponentOrders w) :
    ∀ w, CompatibleDrawingOrders w := by
  classical
  apply compatibleDrawingOrders_of_refined_remaining_three_ray_cut_free_induction
  intro w smaller x h order injective stations checked noCut _ _ first
  by_cases many : 1 < w.length
  · by_cases split : ∃ line, DiagramSeparator x line ∧ (raysAt x line).Nonempty
    · obtain ⟨line,sep,⟨j,mem⟩⟩ := split
      obtain ⟨ray,atLine⟩ := mem_raysAt.mp mem
      have located : DiagramSeparator x (x (markerPoint j)) := atLine.symm ▸ sep
      have count := located.two_le_rays_of_no_interior_cut (fun {_ _} => stations) ray many noCut
      rw [atLine] at count
      exact exists_layout_of_ray_separator sep count order injective (fun {_ _} => stations) checked
        (fun u lt => smaller u (drawingInductionSize_lt_of_drawingSize_lt lt)) first
    · have noRays (line : Nat) (sep : DiagramSeparator x line) : raysAt x line = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun nonempty => split ⟨line,sep,nonempty⟩)
      exact exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations) checked noCut
        (remaining w smaller first x h order injective (fun {_ _} => stations) checked noCut noRays)
  · apply exists_layout_of_large_uncut_component_orders first order injective (fun {_ _} => stations) checked noCut
    intro blocks _ i large _ _ _
    have card := Finset.card_le_univ (blocks.columns i)
    rw [Fintype.card_fin] at card
    omega

theorem compatibleDrawingOrders_of_unseparated_components
    (remaining : ∀ (w : List Junction),
      (∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u) →
      UnseparatedComponentOrders w) :
    ∀ w, CompatibleDrawingOrders w :=
  compatibleDrawingOrders_of_refined_unseparated_components
    (fun w prior => remaining w (fun u lt => prior u (drawingInductionSize_lt_of_drawingSize_lt lt)))

end MapFolding.ComponentAssembly
