import MapFolding.FinalCeilingOrdersTerminalMove

namespace MapFolding.ComponentAssembly

open GluingCandidate RayDiagram RayDiagram.Segment StackAssembly TunnelInsertion
  DiagramSeparator RayFaceAccounting RayMatching

private theorem gap_endpoint_extrema {w : List Junction} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (p : Gap w) :
    min (x p.castSucc) (x p.succ) = x (gapLeft w p) ∧ max (x p.castSucc) (x p.succ) = x (gapRight w p) := by
  have width := order.gaps p
  cases dir : goingRight w p.val <;>
    simp only [gapLeft, gapRight, dir, Bool.false_eq_true, ite_false, ite_true] at width ⊢
  · exact ⟨min_eq_right width.le, max_eq_left width.le⟩
  · exact ⟨min_eq_left width.le, max_eq_right width.le⟩

theorem unmarked_gap_run_endpoints {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat} {g : Gap w}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (unmarked : (gapSegment order injective g).run.marks = []) :
    let roof := gapSegment order injective g
    (roof.left = roof.run.left ∧ roof.right = roof.run.right) ∧
      roof.traversalEndpoints = (roof.run.start, roof.run.finish) ∧
      roof.traversalEndpoints = (x g.castSucc, x g.succ) := by
  let roof := gapSegment order injective g
  have roofUnmarked : roof.run.marks = [] := unmarked
  have roofBounds : roof.left = roof.run.left ∧ roof.right = roof.run.right := by
    have segments : roof.run.segments = [(roof.run.left, roof.run.right)] := by
      cases dir : roof.run.forward
      · have le : roof.run.finish ≤ roof.run.start := Nat.le_of_not_gt (of_decide_eq_false dir)
        simp [Run.segments, dir, Run.points, roofUnmarked, Run.left, Run.right,
          min_eq_right le, max_eq_left le]
      · have le : roof.run.start ≤ roof.run.finish := (of_decide_eq_true dir : roof.run.start < roof.run.finish).le
        simp [Run.segments, dir, Run.points, roofUnmarked, Run.left, Run.right,
          min_eq_left le, max_eq_right le]
    exact Prod.mk.inj (List.mem_singleton.mp (segments ▸ roof.segmentMem))
  have roofEnds := gapSegment_traversalEndpoints order injective checked g
  have traversal : roof.traversalEndpoints = (roof.run.start, roof.run.finish) := by
    cases dir : roof.run.forward
    · have le : roof.run.finish ≤ roof.run.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      simp [traversalEndpoints, dir, roofBounds.1, roofBounds.2, Run.left, Run.right,
        min_eq_right le, max_eq_left le]
    · have le : roof.run.start ≤ roof.run.finish := (of_decide_eq_true dir : roof.run.start < roof.run.finish).le
      simp [traversalEndpoints, dir, roofBounds.1, roofBounds.2, Run.left, Run.right,
        min_eq_left le, max_eq_right le]
  exact ⟨roofBounds, traversal, roofEnds⟩

/-- The run of an unmarked final gap is the last run in traversal order. -/
theorem final_run_of_unmarked_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = []) :
    ∃ (past : List Run) (last : Run), drawWord x h = past ++ [last] ∧
      (gapSegment order injective (Fin.last w.length)).run = last := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  let runs := drawWord x h
  have nonempty : runs ≠ [] := fun nil => by rw [show drawWord x h = [] from nil] at checked; contradiction
  let last := runs.getLast nonempty
  let past := runs.dropLast
  have drawn : drawWord x h = past ++ [last] := (List.dropLast_append_getLast nonempty).symm
  have lastFinish : last.finish = x g.succ := by
    have data := congrArg (fun s : List Nat => s.getLast?) (drawWord_stations x h)
    have ends : g.succ = Fin.last (w.length + 1) := Fin.ext rfl
    simp only [drawn, stationAbscissas, List.map_append, List.map_cons, List.map_nil, stationIndices,
      ← List.cons_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at data
    simpa only [ends] using data
  obtain ⟨_, traversal, roofEnds⟩ := unmarked_gap_run_endpoints order injective checked unmarked
  have atLast : roof.run = last := by
    have finishEq : roof.run.finish = last.finish := by
      exact (congrArg Prod.snd (traversal.symm.trans roofEnds)).trans lastFinish.symm
    have distinct := (RunConnections.of_check checked).stations.sublist
      (List.sublist_append_right _ _)
    exact List.inj_on_of_nodup_map distinct roof.runMem (List.getLast_mem nonempty) finishEq
  exact ⟨past, last, drawn, atLast⟩

/-- Identify the unmarked maximum at the final traversal index with the last run. -/
theorem FinalCeilingOrdersInternal.final_run_of_unmarked_highest_gap {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = []) :
    ∃ (past : List Run) (last : Run), drawWord x h = past ++ [last] ∧
      (gapSegment order injective (Fin.last w.length)).run = last ∧
      ∀ s ∈ past, s.height < last.height := by
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast⟩ := final_run_of_unmarked_gap order injective checked unmarked
  have lastHighest (s : Run) (sm : s ∈ past) : s.height < last.height := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    obtain ⟨p, atHeight, _, _⟩ := drawWord_run_span_of_gaps order.gaps mem
    have distinct := (RunConditions.of_check checked).heights
    have different : s ≠ last := by
      intro eq
      rw [drawn, List.map_append, List.nodup_append] at distinct
      exact distinct.2.2 s.height (List.mem_map_of_mem sm) last.height (by simp) (congrArg Run.height eq)
    have ne : p ≠ g := by
      rintro rfl
      exact different (drawWord_run_eq_of_height injective mem (atLast ▸ roof.runMem)
        (atHeight.trans ((gapSegment_height order injective g).symm.trans (congrArg Run.height atLast))))
    rw [atHeight, ← atLast, gapSegment_height]
    exact highest p ne
  exact ⟨past, last, drawn, atLast, lastHighest⟩

/-- The final run has room for its free endpoint on either side of the drawing. -/
private theorem exists_layout_of_final_gap_with_visible_ray_of_positive_coordinates {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (positive : ∀ p, 0 < x p)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  classical
  let g := Fin.last w.length
  let roof := gapSegment order injective g
  obtain ⟨past, last, drawn, atLast, lastHighest⟩ :=
    FinalCeilingOrdersInternal.final_run_of_unmarked_highest_gap order injective checked highest unmarked
  obtain ⟨roofBounds, traversal, roofEnds⟩ :=
    unmarked_gap_run_endpoints order injective checked unmarked
  let rays := Finset.univ.filter (fun j => VisibleToGap x h j g)
  have present : rays.Nonempty := by
    obtain ⟨j, sees⟩ := visible
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sees⟩⟩
  have margin (s : Run) (sm : s ∈ past) : 0 < s.left := by
    have mem : s ∈ drawWord x h := drawn.symm ▸ List.mem_append_left _ sm
    obtain ⟨p, _, left, _⟩ := drawWord_run_span_of_gaps order.gaps mem
    exact left ▸ positive _
  obtain ⟨j, member, extremal⟩ : ∃ j ∈ rays, ∀ k ∈ rays, if last.forward then
      x (markerPoint j) ≤ x (markerPoint k) else x (markerPoint k) ≤ x (markerPoint j) := by
    cases dir : last.forward
    · simpa only [dir, Bool.false_eq_true, ↓reduceIte] using
        Finset.exists_max_image rays (fun j => x (markerPoint j)) present
    · simpa only [dir, ↓reduceIte] using
        Finset.exists_min_image rays (fun j => x (markerPoint j)) present
  let line := x (markerPoint j)
  have sees : VisibleToGap x h j g := (Finset.mem_filter.mp member).2
  obtain ⟨finish, color, outward, _, valid, separate, reads⟩ :=
    CoveredCeilingChain.exists_separator_at_first_visible_ray_of_final_gap checked sees
      drawn atLast lastHighest (atLast ▸ unmarked) (fun _ => margin)
      (fun k sees => extremal k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sees⟩))
  let label := if color = .north then Junction.north else Junction.south
  let v := w ++ [label]
  let updated : Run := {last with finish, marks := [(line, color)]}
  let augmented := past ++ [updated]
  have valid' : check augmented = true := valid
  obtain ⟨xs, hs, ord, inj, stations, drawing⟩ := exists_indexed_drawing_of_check valid'
  have readWord : word augmented = v := reads
  generalize word augmented = u at xs hs ord inj stations drawing readWord
  subst u
  let interval : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  have letters : interval.letters v.get = w.get := by
    funext j
    simpa only [v, JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction, interval,
      List.get_eq_getElem, Nat.zero_add] using (List.getElem_append_left (as := w) (bs := [label]) j.isLt)
  have data := FinalCeilingOrdersInternal.indexed_final_mark_geometry (label := label) order ord drawn (atLast ▸ unmarked) drawing
  have sep : DiagramSeparator xs line := by
    refine ⟨ord.gaps, fun p => ?_⟩
    let s := gapSegment ord inj p
    have member : s.run ∈ augmented :=
      (congrArg (fun runs => s.run ∈ runs) drawing).mp s.runMem
    have outside := separate s.run member s.left s.right s.segmentMem
    have lo : s.left = xs (gapLeft v p) := rfl
    have hi : s.right = xs (gapRight v p) := rfl
    rw [lo, hi] at outside
    change ¬ (xs (gapLeft v p) < line ∧ line < xs (gapRight v p)) at outside
    omega
  let extra : Fin v.length := ⟨w.length, by simp [v]⟩
  let retained := interval.junction j
  have retainedRay : (v.get retained).switchWalls = true := by
    change ((interval.letters v.get) j).switchWalls = true
    rw [letters]
    exact sees.1
  have atLine : xs (markerPoint retained) = line := by
    have eq : (interval.gap j.succ).castSucc = markerPoint retained := by rw [interval.gap_succ]; rfl
    rw [← eq]
    exact (data.1 j.succ).2.1
  have extraRay : (v.get extra).switchWalls = true := by
    have eq : v.get extra = label := by simp [v, extra, List.get_eq_getElem, List.getElem_append_right]
    rw [eq]
    dsimp [label]
    split <;> rfl
  have extraLine : xs (markerPoint extra) = line := by
    rw [show markerPoint extra = (Fin.last v.length).castSucc from Fin.ext (by simp [markerPoint, extra, v])]
    exact data.2.1
  have rays : 2 ≤ (raysAt xs line).card := by
    have one := mem_raysAt.mpr ⟨retainedRay, atLine⟩
    have two := mem_raysAt.mpr ⟨extraRay, extraLine⟩
    have distinct : retained ≠ extra := by
      intro eq
      have index := congrArg Fin.val eq
      exact j.isLt.ne (by simpa [retained, extra, interval, JunctionInterval.junction] using index)
    calc
      2 = ({retained, extra} : Finset (Fin v.length)).card := by simp [distinct]
      _ ≤ (raysAt xs line).card := Finset.card_le_card (by
        intro i member
        rcases Finset.mem_insert.mp member with rfl | rest
        · exact one
        · obtain rfl := Finset.mem_singleton.mp rest
          exact two)
  have originalBounds (p : Gap w) (other : p ≠ g) :
      xs (gapLeft v (interval.gap p)) = x (gapLeft w p) ∧
      xs (gapRight v (interval.gap p)) = x (gapRight w p) := by
    obtain ⟨oldLeft, oldRight⟩ := gap_endpoint_extrema order p
    obtain ⟨newLeft, newRight⟩ := gap_endpoint_extrema ord (interval.gap p)
    obtain ⟨_, left, right⟩ := data.1 p
    rw [ite_eq_right other] at right
    rw [← oldLeft, ← oldRight, ← newLeft, ← newRight, left, right]
    exact ⟨rfl, rfl⟩
  let backward := !last.forward
  have terminalBounds : if backward then
      xs (gapLeft v (interval.gap g)) = line ∧ xs (gapRight v (interval.gap g)) = x (gapRight w g)
      else xs (gapLeft v (interval.gap g)) = x (gapLeft w g) ∧ xs (gapRight v (interval.gap g)) = line := by
    obtain ⟨newLeft, newRight⟩ := gap_endpoint_extrema ord (interval.gap g)
    have oldStarts : x g.castSucc = last.start :=
      (congrArg Prod.fst (traversal.symm.trans roofEnds)).symm.trans (congrArg Run.start atLast)
    obtain ⟨_, a, b⟩ := data.1 g
    rw [ite_eq_left rfl] at b
    rw [← newLeft, ← newRight, a, b]
    have lo := sees.2.1.1
    change x (gapLeft w g) < line at lo
    have hi := sees.2.1.2
    change line < x (gapRight w g) at hi
    cases dir : last.forward
    · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have oldRight : x (gapRight w g) = last.start := roofBounds.2.trans (by
        rw [atLast, Run.right, max_eq_left le])
      rw [oldRight, ← oldStarts] at hi ⊢
      simp [backward, dir, min_eq_right hi.le, max_eq_left hi.le]
    · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
      have oldLeft : x (gapLeft w g) = last.start := roofBounds.1.trans (by
        rw [atLast, Run.left, min_eq_left le])
      rw [oldLeft, ← oldStarts] at lo ⊢
      simp [backward, dir, min_eq_left lo.le, max_eq_right lo.le]
  have ghostBound : if backward then xs (gapRight v (Fin.last v.length)) = line
      else xs (gapLeft v (Fin.last v.length)) = line := by
    have ⟨left, right⟩ := gap_endpoint_extrema ord (Fin.last v.length)
    have lo := sees.2.1.1
    change x (gapLeft w g) < line at lo
    have hi := sees.2.1.2
    change line < x (gapRight w g) at hi
    cases dir : last.forward
    · have le : last.finish ≤ last.start := Nat.le_of_not_gt (of_decide_eq_false dir)
      have oldLeft : x (gapLeft w g) = last.finish := roofBounds.1.trans (by
        rw [atLast, Run.left, min_eq_right le])
      rw [oldLeft] at lo
      simp only [dir, Bool.false_eq_true, ↓reduceIte] at outward
      simp only [backward, dir, Bool.not_false, ↓reduceIte]
      rw [← right, data.2.1, data.2.2, max_eq_left (outward.trans_lt lo).le]
    · have le : last.start ≤ last.finish := (of_decide_eq_true dir : last.start < last.finish).le
      have oldRight : x (gapRight w g) = last.finish := roofBounds.2.trans (by
        rw [atLast, Run.right, max_eq_right le])
      rw [oldRight] at hi
      simp only [dir, ↓reduceIte] at outward
      simp only [backward, dir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← left, data.2.1, data.2.2, min_eq_left (hi.trans_le outward).le]
  exact FinalCeilingOrdersInternal.exists_layout_of_augmented_final_separator first sep ord inj (fun {_ _} => stations)
    (drawing.symm ▸ valid') interval rfl letters (fun p => (data.1 p).1) originalBounds
    highest backward terminalBounds ghostBound (by dsimp [label]; split <;> rfl) rays smaller

/-- A final maximum with a visible ray has a compatible wall order by
induction on the drawing size, in either traversal direction. -/
theorem exists_layout_of_final_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  let f (p : Nat) := p + 1
  let xs := f ∘ x
  have shifted := drawWord_reindex x h f id
  have coord : CoordinateOrder (drawWord x h) f id :=
    ⟨fun _ _ => Nat.add_lt_add_iff_right, fun _ _ => Iff.rfl⟩
  have ord : WordDrawingOrder xs h := ⟨fun p => Nat.add_lt_add_right (order.gaps p) 1, order.east, order.west⟩
  have valid : check (drawWord xs h) = true := shifted ▸ (coord.check_reindex.trans checked)
  have sees : ∃ j, VisibleToGap xs h j (Fin.last w.length) := by
    simpa [VisibleToGap, InGap, xs, f] using visible
  have noMarks : (gapSegment ord injective (Fin.last w.length)).run.marks = [] := by
    let old := gapSegment order injective (Fin.last w.length)
    let new := gapSegment ord injective (Fin.last w.length)
    have mem : old.run.reindex f id ∈ drawWord xs h :=
      shifted.symm ▸ List.mem_map_of_mem old.runMem
    have eq : new.run = old.run.reindex f id := drawWord_run_eq_of_height injective new.runMem mem (by
      change new.run.height = old.run.height
      rw [gapSegment_height, gapSegment_height])
    change new.run.marks = []
    rw [eq]
    simp [Run.reindex, show old.run.marks = [] from unmarked]
  obtain ⟨layout, nested⟩ := exists_layout_of_final_gap_with_visible_ray_of_positive_coordinates
    ord injective valid sees highest noMarks (by intro p; simp [xs, f]) smaller first
  exact ⟨layout, fun p q low overlap => nested p q low (by simpa [GapOverlap, xs, f] using overlap)⟩

/-- The rightward specialization of the final-gap construction. -/
theorem exists_layout_of_forward_final_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j (Fin.last w.length))
    (highest : ∀ p : Gap w, p ≠ Fin.last w.length → h (gapRun w p) < h (gapRun w (Fin.last w.length)))
    (unmarked : (gapSegment order injective (Fin.last w.length)).run.marks = [])
    (_forward : (gapSegment order injective (Fin.last w.length)).run.forward = true)
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h :=
  exists_layout_of_final_gap_with_visible_ray order injective checked visible highest unmarked smaller first

/-- A run blocks a ray precisely when one of its closed gaps does. -/
private theorem blocks_iff_gap_blocks {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    {p lo hi : Nat} :
    (∃ k : Gap w, lo < h (gapRun w k) ∧ h (gapRun w k) < hi ∧
      x (runLeftPoint k).val ≤ p ∧ p ≤ x (runRightPoint k).val) ↔
    (∃ k : Gap w, lo < h (gapRun w k) ∧ h (gapRun w k) < hi ∧
      x (gapLeft w k) ≤ p ∧ p ≤ x (gapRight w k)) := by
  constructor
  · rintro ⟨k, lower, higher, left, right⟩
    obtain ⟨r, mem, atHeight, atLeft, atRight⟩ :=
      drawWord_run_of_gap_of_order order.gaps injective k
    rw [← atLeft] at left
    rw [← atRight] at right
    have sOrdered := (drawWord_localGeometry_of_order order).2.1 r mem
    have wide : r.left < r.right := by
      have ne := r.start_ne_finish sOrdered
      unfold Run.left Run.right
      omega
    have existsSegment : ∃ a b, (a,b) ∈ r.segments ∧ a ≤ p ∧ p ≤ b := by
      rcases right.lt_or_eq with short | atEnd
      · obtain ⟨a, b, segment, lb, ub⟩ := r.segment_covering_unit left short
        exact ⟨a, b, segment, lb, ub.le⟩
      · obtain ⟨a, b, segment, lb, ub⟩ := r.segment_covering_unit
          (x := r.right - 1) (by omega) (by omega)
        exact ⟨a, b, segment, by omega, by omega⟩
    obtain ⟨a, b, segment, lb, ub⟩ := existsSegment
    obtain ⟨j, same, aEq, bEq⟩ := gap_of_segment order injective mem segment
    have height := same.symm.trans atHeight
    exact ⟨j, height.symm ▸ lower, height.symm ▸ higher, aEq ▸ lb, bEq ▸ ub⟩
  · rintro ⟨k, lower, higher, left, right⟩
    obtain ⟨lb, ub⟩ := Horizontal.gap_in_run_span_of_gaps order.gaps k
    exact ⟨k, lower, higher, lb.trans left, right.trans ub⟩

/-- In a connected drawing, the unique highest index belongs to an unmarked run. -/
theorem FinalCeilingOrdersInternal.unmarked_of_connected_highest {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true) {g : Gap w}
    (highest : ∀ p : Gap w, p ≠ g → h (gapRun w p) < h (gapRun w g))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective g)) :
    (gapSegment order injective g).run.marks = [] := by
  let r := gapSegment order injective g
  have allUnder (p : Segment (drawWord x h)) : p.Within r := by
    obtain ⟨k, rfl⟩ := (gapSegment_bijective order injective).surjective p
    exact within k
  have single : Subsingleton (TopComponent (drawWord x h)) :=
    ⟨fun a b => Subtype.ext ((a.property _ (allUnder a.val)).trans (b.property _ (allUnder b.val)).symm)⟩
  obtain ⟨t, marks, _, strict⟩ := exists_highest_gap checked single
  have same : r = t := by
    by_contra ne
    have low := strict r ne
    obtain ⟨k, rfl⟩ := (gapSegment_bijective order injective).surjective t
    have high := highest k (fun eq => ne (by rw [eq]))
    change (gapSegment order injective g).height < (gapSegment order injective k).height at low
    rw [Segment.height, Segment.height, gapSegment_height, gapSegment_height] at low
    exact low.not_gt high
  change r.run.marks = []
  rw [same]
  exact marks

/-- The initial maximum is handled by the final-gap proof after
reversing the traversal. -/
theorem exists_layout_of_initial_gap_with_visible_ray {w : List Junction}
    {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    (order : WordDrawingOrder x h) (injective : Function.Injective h)
    (checked : check (drawWord x h) = true)
    (visible : ∃ j, VisibleToGap x h j 0)
    (highest : ∀ p : Gap w, p ≠ 0 → h (gapRun w p) < h (gapRun w 0))
    (within : ∀ p : Gap w, (gapSegment order injective p).Within (gapSegment order injective 0))
    (smaller : ∀ u : List Junction, drawingSize u < drawingSize w → CompatibleDrawingOrders u)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first w.get, RespectsTunnelNesting layout x h := by
  obtain ⟨head, tail, drawn⟩ := List.exists_cons_of_ne_nil (l := drawWord x h)
    (fun empty => by rw [empty] at checked; contradiction)
  obtain ⟨pre, last, bound, mirror, xs, hs, ord, inj, e, points, valid, _, read, _,
    idx, pointData, geometry⟩ := exists_indexed_reversal_geometry order injective checked drawn
  let v := word (pre ++ [last])
  have length : v.length = w.length := (congrArg List.length read).trans (reverseWord_length w)
  let g := Fin.last v.length
  have root : e 0 = g := Fin.ext (by rw [idx]; simp [g, length])
  have level (p : Gap w) : hs (gapRun v (e p)) = h (gapRun w p) := by
    simpa only [Segment.height, gapSegment_height] using (geometry p).1
  have topHeight (p : Gap v) (ne : p ≠ g) : hs (gapRun v p) < hs (gapRun v g) := by
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root, level, level]
    exact highest q (fun equal => ne (equal ▸ root))
  have preserves := (reversed_gap_span_parity (0 : Gap w) e points bound mirror pointData geometry).2.2.2.2
  have unmarked := FinalCeilingOrdersInternal.unmarked_of_connected_highest ord inj valid topHeight (by
    intro p
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [← root]
    exact (preserves q 0).2.mpr (within q))
  obtain ⟨j, ray, inside, lower, clear⟩ := visible
  let r := reverseIndex length j
  have marker : markerPoint r = points (markerPoint j) := by
    apply Fin.ext
    simp only [r, reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply,
      Fin.val_cast, Fin.val_rev, markerPoint, Fin.val_castSucc, Fin.val_succ, (pointData _).1]
    have := j.isLt
    omega
  have coord := (pointData (markerPoint j)).2
  rw [← marker] at coord
  have markerBound : x (markerPoint j) ≤ bound := inside.2.le.trans (geometry 0).2.2.1
  have starts : r.castSucc = e j.succ := Fin.ext (by
    simp only [r, reverseIndex, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast,
      Fin.val_castSucc, Fin.val_rev, idx, Fin.val_succ])
  have newRay : (v.get r).switchWalls = true := by
    have rv : w.length - 1 - r.val = j.val := by
      rw [reverseIndex_val]
      have := j.isLt
      omega
    have letter : v[r.val] = w[j.val].reverseTurn := by
      rw [List.getElem_of_eq (show v = reverseWord w from read)]
      simp only [reverseWord, List.getElem_map, List.getElem_reverse]
      congr 1
      exact congrArg w.get (Fin.ext (by simpa only [List.length_reverse] using rv))
    exact (congrArg Junction.switchWalls letter).trans (Junction.switchWalls_reverseTurn _ |>.trans ray)
  have rayLevel : hs (gapRun v r.castSucc) = h (gapRun w j.castSucc) := by
    rw [starts, level, ray_same_run j ray]
  have newVisible : VisibleToGap xs hs r g := by
    refine ⟨newRay, ?_, ?_, ?_⟩
    · exact root ▸ (inGap_iff_of_reversal_geometry order injective ord inj e bound mirror geometry
        coord markerBound 0).mpr inside
    · rwa [rayLevel, ← root, level]
    · intro block
      rw [rayLevel, ← root, level] at block
      obtain ⟨p, h₁, h₂, a, b⟩ := (blocks_iff_gap_blocks ord inj).mp block
      obtain ⟨q, rfl⟩ := e.surjective p
      have edges := (geometry q).2.2.2
      have lb := (geometry q).2.1
      have ub := (geometry q).2.2.1
      change x (gapLeft w q) ≤ bound at lb
      change x (gapRight w q) ≤ bound at ub
      change (xs (gapLeft v (e q)), xs (gapRight v (e q))) =
        (if mirror then (bound - x (gapRight w q), bound - x (gapLeft w q))
          else (x (gapLeft w q), x (gapRight w q))) at edges
      change xs (gapLeft v (e q)) ≤ xs (markerPoint r) at a
      change xs (markerPoint r) ≤ xs (gapRight v (e q)) at b
      rw [level] at h₁ h₂
      apply clear
      refine (blocks_iff_gap_blocks order injective).mpr ⟨q, h₁, h₂, ?_, ?_⟩ <;>
        cases mirror <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at edges coord <;> omega
  have size : drawingSize v = drawingSize w := by
    rw [show v = reverseWord w from read]
    simp [drawingSize, reverseWord, List.countP_map, Function.comp_def]
  obtain ⟨layout, nesting⟩ := exists_layout_of_final_gap_with_visible_ray ord inj valid ⟨r, newVisible⟩
    topHeight unmarked (fun u lt => smaller u (lt.trans_eq size)) first
  exact exists_layout_of_reversed_nesting read e idx level
    (fun a b ov => (preserves a b).1.mpr ov) layout nesting first

/-- Select the tunnel before or after a ray in traversal order. -/
def rayEnd {n : Nat} (j : Fin n) (after : Bool) : Fin (n + 1) :=
  if after then j.succ else j.castSucc

/-- Whether the selected tunnel of a ray is below the other tunnel. -/
def rayEndBelow {n : Nat} (first : Bool) (tags : Fin n → Junction) (j : Fin n) (after : Bool) : Bool :=
  (tunnelPhase first tags j.castSucc ^^ (tags j == .south)) == after

private theorem tunnelPhase_xor_first {n : Nat} (a b : Bool) (tags : Fin n → Junction) (i : Fin (n + 1)) :
    tunnelPhase (a ^^ b) tags i = (a ^^ tunnelPhase b tags i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [tunnelPhase_succ, tunnelPhase_succ, ih, Bool.xor_assoc]

/-- Two rays place the selected tunnel of the first on the opposite side of
the second ray from the port. If that tunnel is the far one, both tunnels
of the first ray are separated from the port. -/
def RaySideExposure {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (port : Gap w) (k : Fin w.length) : Prop :=
  ∃ (j : Fin w.length) (far host : Bool),
    (w.get k).switchWalls = true ∧ (w.get j).switchWalls = true ∧
    (∀ first, rayEndBelow first w.get k far = !rayEndBelow first w.get j host) ∧
    (∃ (q : Gap w) (endSide : Bool), Rising x h (rayEnd j endSide) q) ∧
    (rayEnd k far = rayEnd j host ∨ Rising x h (rayEnd k far) (rayEnd j host)) ∧
    (port = rayEnd j (!host) ∨ Rising x h port (rayEnd j (!host)))

private theorem ray_end_comparison {n : Nat} {first : Bool} {tags : Fin n → Junction}
    {j : Fin n} (ray : (tags j).switchWalls = true)
    (interval : Fin (n + 1) → Nat × Nat) (endSide : Bool)
    (step : TunnelStep (tags j) (tunnelPhase first tags j.castSucc) (interval j.castSucc) (interval j.succ)) :
    if rayEndBelow first tags j endSide then
      BelowTunnel (interval (rayEnd j endSide)) (interval (rayEnd j (!endSide)))
    else BelowTunnel (interval (rayEnd j (!endSide))) (interval (rayEnd j endSide)) := by
  cases kind : tags j <;> cases phase : tunnelPhase first tags j.castSucc <;> cases endSide <;>
    simp_all [Junction.switchWalls, rayEndBelow, rayEnd, TunnelStep]

/-- Regions on opposite sides of the second ray keep both endpoints
of each first-ray link away from the port. -/
theorem ray_side_exposes_link {n : Nat} {first : Bool} {tags : Fin n → Junction}
    {k j : Fin n} {far host : Bool} {port : Fin (n + 1)} (coord : Wall n → Nat)
    (portOrdered : coord (false,port) < coord (true,port))
    (kOrdered : ∀ i, coord (false,rayEnd k i) < coord (true,rayEnd k i))
    (rayK : (tags k).switchWalls = true) (rayJ : (tags j).switchWalls = true)
    (kStep : TunnelStep (tags k) (tunnelPhase first tags k.castSucc)
      (coordinateInterval coord k.castSucc) (coordinateInterval coord k.succ))
    (jStep : TunnelStep (tags j) (tunnelPhase first tags j.castSucc)
      (coordinateInterval coord j.castSucc) (coordinateInterval coord j.succ))
    (opposite : rayEndBelow first tags k far = !rayEndBelow first tags j host)
    (insideK : rayEnd k far = rayEnd j host ∨
      InsideTunnel (coordinateInterval coord (rayEnd k far)) (coordinateInterval coord (rayEnd j host)))
    (insideP : port = rayEnd j (!host) ∨
      InsideTunnel (coordinateInterval coord port) (coordinateInterval coord (rayEnd j (!host))))
    (a b : Bool) :
    let e := link tags k b
    ¬ TunnelWallOrder.BetweenWalls (coord e.1) (coord e.2) (coord (a,port)) := by
  have kCmp := ray_end_comparison rayK (coordinateInterval coord) far kStep
  have jCmp := ray_end_comparison rayJ (coordinateInterval coord) host jStep
  have encloses (x y : Fin (n + 1)) (inside : x = y ∨
      InsideTunnel (coordinateInterval coord x) (coordinateInterval coord y)) :
      coord (false,y) ≤ coord (false,x) ∧ coord (true,x) ≤ coord (true,y) := by
    rcases inside with rfl | part
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨part.1.le, part.2.le⟩
  have kIn := encloses _ _ insideK
  have pIn := encloses _ _ insideP
  have farWide := kOrdered far
  have nearWide := kOrdered (!far)
  cases direction : rayEndBelow first tags j host <;> rw [direction] at opposite jCmp <;>
    rw [opposite] at kCmp <;> cases far <;> cases a <;> cases b <;>
    simp only [link, rayK, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, rayEnd, coordinateInterval, BelowTunnel, TunnelWallOrder.BetweenWalls] at kCmp jCmp kIn pIn farWide nearWide ⊢ <;> omega

theorem reverse_ray_end_below {m n : Nat} (length : m = n)
    (old : Fin n → Junction) (rev : Fin m → Junction)
    (label : ∀ i, rev (reverseIndex length i) = (old i).reverseTurn)
    (first : Bool) (j : Fin n) (ray : (old j).switchWalls = true) (side : Bool) :
    rayEndBelow first rev (reverseIndex length j) (!side) =
      rayEndBelow (first ^^ tunnelPhase false old (Fin.last n)) old j side := by
  subst m
  have index (i : Fin n) : reverseIndex rfl i = i.rev := rfl
  simp only [index] at label ⊢
  have revEq : rev = fun i => (old i.rev).reverseTurn := funext fun i => by simpa using label i.rev
  let oldFirst := first ^^ tunnelPhase false old (Fin.last n)
  have endPhase : tunnelPhase oldFirst old (Fin.last n) = first := by
    have eq := tunnelPhase_xor_first oldFirst false old (Fin.last n)
    rw [Bool.xor_false] at eq
    rw [eq]
    dsimp only [oldFirst]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have phase : tunnelPhase first rev j.rev.castSucc = tunnelPhase oldFirst old j.succ := by
    rw [← endPhase, revEq, phase_reverse, Fin.rev_castSucc, Fin.rev_rev]
  rw [rayEndBelow, rayEndBelow, phase, tunnelPhase_succ, label, ray]
  cases kind : old j <;> cases val : tunnelPhase oldFirst old j.castSucc <;> cases side <;>
    simp_all [Junction.switchWalls, Junction.reverseTurn]

/-- Geometric conditions ensuring neither wall of a gap lies between
the endpoints of either junction link in a compatible layout. -/
def GapExposesLink {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (p : Gap w) (k : Fin w.length) : Prop :=
  InGap x (markerPoint k) p ∨
  (Rising x h k.castSucc p ∧ Rising x h k.succ p) ∨
  (Rising x h p k.castSucc ∧ Rising x h p k.succ) ∨ RaySideExposure x h p k

/-- The slot outside the anchor can agree with the port by avoiding a
link, staying in its turn band, sharing its ray tunnel, or wrapping its turn. -/
def GapLinkRegionAgreement {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (port anchor : Gap w) (k : Fin w.length) : Prop :=
  ((anchor ≠ k.castSucc ∧ anchor ≠ k.succ) ∧
    ((GapExposesLink x h port k ∧ GapExposesLink x h anchor k) ∨
      ((w.get k).switchWalls = true ∧ (Rising x h anchor k.castSucc ∨ Rising x h anchor k.succ)) ∨
      (Rising x h k.castSucc port ∧ Rising x h anchor k.succ) ∨
      (Rising x h k.succ port ∧ Rising x h anchor k.castSucc))) ∨
  (anchor = k.castSucc ∧ Rising x h k.succ anchor ∧ Rising x h port k.succ) ∨
  (anchor = k.succ ∧ Rising x h k.castSucc anchor ∧ Rising x h port k.castSucc)

/-- The two tunnels incident to a retained ray are disjoint. -/
theorem ray_columns_disjoint_in_partial_order {w : List Junction} {first : Bool} {cols : Finset (Gap w)}
    (old : PartialWallOrder first w.get cols) {k : Fin w.length}
    (kept : RetainedCut cols k) (ray : (w.get k).switchWalls = true) :
    BelowTunnel (coordinateInterval old.coord k.castSucc) (coordinateInterval old.coord k.succ) ∨
      BelowTunnel (coordinateInterval old.coord k.succ) (coordinateInterval old.coord k.castSucc) := by
  have step := old.step k kept
  cases kind : w.get k <;> cases phase : tunnelPhase first w.get k.castSucc <;>
    simp only [kind, Junction.switchWalls, Bool.false_eq_true] at ray <;>
    simp only [kind, phase, TunnelStep, Bool.false_eq_true, ite_false, ite_true] at step <;>
    first | exact Or.inl step | exact Or.inr step

open TunnelWallOrder in
/-- Placing a wall just outside the anchor has the same link interval
membership as the corresponding port wall when their regions agree. -/
theorem GapLinkRegionAgreement.compare_around_anchor
    {w : List Junction} {first : Bool} {x : WordPoint w → Nat} {h : RunIndex w → Nat}
    {cols : Finset (Gap w)} (old : PartialWallOrder first w.get cols)
    (nest : ∀ {i j : Gap w}, Rising x h i j → j ∈ cols →
      InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j))
    {q p : Gap w} (qm : q ∈ cols) (pm : p ∈ cols)
    (rises : Rising x h p q)
    {k : Fin w.length} (kept : RetainedCut cols k)
    (exposed : ∀ {i : Gap w}, i ∈ cols → GapExposesLink x h i k → ∀ a b : Bool,
      let e := link w.get k b
      ¬ BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, i)))
    (agreement : GapLinkRegionAgreement x h p q k) (a b : Bool) :
    let e := link w.get k b
    BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
      BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
  let e := link w.get k b
  let inside (i j : Gap w) := InsideTunnel (coordinateInterval old.coord i) (coordinateInterval old.coord j)
  have pq : inside p q := nest rises qm
  have pWide := old.ordered p pm
  have qWide := old.ordered q qm
  have leftWide := old.ordered _ kept.1
  have rightWide := old.ordered _ kept.2
  have band (swapped : Bool) (l r : Gap w)
      (ll : k.castSucc = if swapped then r else l) (rr : k.succ = if swapped then l else r)
      (lo : inside l p) (hi : inside q r) (wide : old.coord (false, l) < old.coord (true, l)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases swapped <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at lo hi pq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases swapped <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at lo hi pq sep <;> omega
  have atEnd (isLeft : Bool) (i : Gap w)
      (ll : k.castSucc = if isLeft then q else i) (rr : k.succ = if isLeft then i else q)
      (pi : inside p i) (iq : inside i q) (wide : old.coord (false, i) < old.coord (true, i)) :
      BetweenOuterSlot (old.coord e.1) (old.coord e.2) (old.coord (a, q)) a ↔
        BetweenWalls (old.coord e.1) (old.coord e.2) (old.coord (a, p)) := by
    cases ray : (w.get k).switchWalls
    · cases isLeft <;> cases a <;> cases b <;>
        simp only [e, link, ray, Bool.xor_false, BetweenOuterSlot, BetweenWalls,
          Bool.false_eq_true, ite_false, ite_true] at ll rr ⊢ <;> rw [ll, rr] <;>
        simp only [inside, InsideTunnel, coordinateInterval] at pi iq <;> omega
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rw [ll, rr] at apart
      cases isLeft <;> rcases apart with sep | sep <;>
        simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval, Bool.false_eq_true,
          ite_false, ite_true] at iq sep <;> omega
  rcases agreement with ⟨⟨neL, neR⟩, relation⟩ | ⟨atL, own, around⟩ | ⟨atR, own, around⟩
  · rcases relation with ⟨pFree, qFree⟩ | ⟨ray, host⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · have pOutside := exposed pm pFree a b
      have qOutside := exposed qm qFree a b
      have left : old.coord e.1 ≠ old.coord (a, q) := fun eq =>
        neL.symm (congrArg Prod.snd (old.distinct kept.1 qm eq))
      have right : old.coord e.2 ≠ old.coord (a, q) := fun eq =>
        neR.symm (congrArg Prod.snd (old.distinct kept.2 qm eq))
      exact (betweenOuterSlot_iff_of_ne a left right).trans (iff_of_false qOutside pOutside)
    · have apart := ray_columns_disjoint_in_partial_order old kept ray
      rcases host with left | right
      · have within := nest left kept.1
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
      · have within := nest right kept.2
        rcases apart with sep | sep <;> cases a <;> cases b <;>
          simp only [link, ray, Bool.true_xor, Bool.false_xor, Bool.not_true, BetweenOuterSlot,
            BetweenWalls, Bool.false_eq_true, ite_false, ite_true] <;>
          simp only [inside, BelowTunnel, InsideTunnel, coordinateInterval] at sep within pq <;> omega
    · exact band false _ _ rfl rfl (nest lo pm) (nest hi kept.2) leftWide
    · exact band true _ _ rfl rfl (nest lo pm) (nest hi kept.1) rightWide
  · exact atEnd true _ atL.symm rfl (nest around kept.2) (nest own qm) rightWide
  · exact atEnd false _ rfl atR.symm (nest around kept.1) (nest own qm) leftWide

/-- An earlier tunnel can supply both slots for an endpoint ceiling.
It contains the attaching port and all the ceiling's required lower
tunnels, and its walls agree with the port on the turn's page. -/
def EndpointCeilingAnchor {w : List Junction}
    (x : WordPoint w → Nat) (h : RunIndex w → Nat) (turn : Fin w.length) (roof port : Gap w) : Prop :=
  ∃ q : Gap w, q ≠ roof ∧ Rising x h port q ∧
    (∀ p, p ≠ roof → GapOverlap x p roof → p = q ∨ Rising x h p q) ∧
    ∀ k : Fin w.length, k ≠ turn → k.val % 2 = turn.val % 2 →
      GapLinkRegionAgreement x h port q k

/-- A ray separates two tunnels lying in its opposite incident tunnels. -/
def SeparatedByRay {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (p q : Gap w) : Prop :=
  ∃ j : Fin w.length, (w.get j).switchWalls = true ∧
    (((p = j.castSucc ∨ Rising x h p j.castSucc) ∧ (q = j.succ ∨ Rising x h q j.succ)) ∨
      ((p = j.succ ∨ Rising x h p j.succ) ∧ (q = j.castSucc ∨ Rising x h q j.castSucc)))

/-- Geometric certificates that one retained tunnel cannot be placed
inside another in an order respecting the drawing. -/
inductive GapCannotNest {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (removed : Fin w.length) : Gap w → Gap w → Prop where
  | separated {p q} : SeparatedByRay x h q p → GapCannotNest x h removed p q
  | reversedContainment {p q} : Rising x h q p → GapCannotNest x h removed p q
  | ofInside {a p q} : Rising x h a p → GapCannotNest x h removed a q → GapCannotNest x h removed p q
  | turn {p q} (j k : Fin w.length) (outer : Gap w) :
      j ≠ removed → k ≠ removed → j.val % 2 = k.val % 2 →
      (w.get j).switchWalls = false → (w.get k).switchWalls = true →
      ((j.castSucc = outer ∧ j.succ = p) ∨ (j.castSucc = p ∧ j.succ = outer)) →
      (q = k.castSucc ∨ q = k.succ) → Rising x h k.castSucc outer → Rising x h k.succ outer →
      GapCannotNest x h removed p q
  | oppositeTurns {p q} (forward : Bool) (k t j r e : Fin w.length) :
      k ≠ removed → t ≠ removed → j ≠ removed → r ≠ removed → e ≠ removed →
      ConsecutiveFour forward k t j r →
      (w.get k).switchWalls = true →
      (w.get k = w.get r ∨ ∃ next : Fin w.length, next ≠ removed ∧ ConsecutiveJunctions forward r next ∧
        w.get r = w.get next ∧ (w.get r).switchWalls = true) →
      (w.get t).switchWalls = false → (w.get j).switchWalls = false →
      e ≠ r → r.val % 2 = e.val % 2 →
      ((e.castSucc = p ∧ e.succ = traversalBefore forward k) ∨
        (e.castSucc = traversalBefore forward k ∧ e.succ = p)) →
      Rising x h k.castSucc (traversalAfter forward t) →
      Rising x h k.succ (traversalAfter forward t) →
      Rising x h r.castSucc (traversalAfter forward t) →
      Rising x h r.succ (traversalAfter forward t) →
      q = traversalBefore forward r → GapCannotNest x h removed p q

/-- A retained turn on the attachment page can protect the port.
Its outer tunnel covers the retained drawing. Every other junction
on that page has an incident gap that cannot nest inside the inner tunnel. -/
def EndpointTurnExposure {w : List Junction} (x : WordPoint w → Nat) (h : RunIndex w → Nat)
    (turn : Fin w.length) (roof port : Gap w) : Prop :=
  ∃ (j : Fin w.length) (outer inner : Gap w),
    j ≠ turn ∧ j.val % 2 = turn.val % 2 ∧ (w.get j).switchWalls = false ∧
    ((j.castSucc = outer ∧ j.succ = inner) ∨ (j.castSucc = inner ∧ j.succ = outer)) ∧
    Rising x h inner outer ∧ Rising x h port inner ∧
    (∀ p : Gap w, p ≠ roof → p ≠ outer → Rising x h p outer) ∧
    ∀ k : Fin w.length, k ≠ turn → k ≠ j → k.val % 2 = turn.val % 2 →
      GapCannotNest x h turn k.castSucc inner ∨ GapCannotNest x h turn k.succ inner

end MapFolding.ComponentAssembly
