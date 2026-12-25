import MapFolding.ExteriorCapExposure

/-! Reassemble a rightward excursion with the exterior orders from enclosing caps. -/

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayMatching StackAssembly

set_option maxHeartbeats 900000 in
/-- Join the capped inside and exterior orders of a rightward rising
excursion in the original drawing. -/
theorem exists_separated_layout_of_right_excursion_of_capped_orders
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (positive : ∀ r ∈ pre ++ a :: (middle ++ b :: post), 0 < r.left)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (insideOrders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]))
    (exteriorOrders : ∀ short,
      short.length ≤ (word (pre ++ a :: (middle ++ b :: post))).length →
      (middle ≠ [] → short.length < (word (pre ++ a :: (middle ++ b :: post))).length) →
      short.countP Junction.switchWalls + 2 ≤ (word (pre ++ a :: (middle ++ b :: post))).countP Junction.switchWalls →
      CompatibleDrawingOrders short)
    (first : Bool)
    (direction : ∀ j, joinsBlocks (DiagramSeparator.rightBlock x line) j →
      RayStationStack.leftBelow first (word (pre ++ a :: (middle ++ b :: post))) j = true) :
    ∃ layout : TunnelWallOrder first (word (pre ++ a :: (middle ++ b :: post))).get,
      RespectsTunnelNesting layout x height ∧
      ∀ g k, DiagramSeparator.rightBlock x line g = false → DiagramSeparator.rightBlock x line k = true →
        BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) := by
  let full := pre ++ a :: (middle ++ b :: post)
  let w := word full
  let inside := slice full line bound
  let v := word inside
  let level := (full.map Run.height).toFinset.sup id + 1
  let high : Run := ⟨line + 1, 0, level + 1, []⟩
  let cap : Run := ⟨0, line, level, []⟩
  let moved : Run := {a.clipped 0 line with finish := line + 1}
  let capped := pre ++ moved :: high :: cap :: b.clipped 0 line :: post
  let capWord := word capped
  have low (r : Run) (mem : r ∈ full) : r.height < level :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem)))
  obtain ⟨valid, noLonger, strict, fewerRays, before, after, enter, leave, early, back, p, _, _, read, capRead,
    oldColumns, capColumns, offset, pBefore, oldBounds⟩ :=
    checked_capped_right_exterior_of_ray_count checked bounded positive low aCross bCross apart separate fresh goRight rise
  have capValid : check capped = true := valid
  obtain ⟨xs, hs, ordCap, injCap, stationsCap, drawCap⟩ := exists_indexed_drawing_of_check capValid
  have validCap : check (drawWord xs hs) = true := drawCap.symm ▸ capValid
  obtain ⟨layout, respects⟩ := exteriorOrders capWord noLonger strict fewerRays xs hs ordCap injCap (fun {_ _} => stationsCap) validCap first
  let middleData := DiagramSeparator.columnData inside
  have shape : inside = a.clipped line bound :: (middle ++ [b.clipped line bound]) :=
    slice_inside_right_excursion checked bounded aCross bCross apart goRight
  have size : middleData.length = v.length + 1 := by
    have nonempty : inside ≠ [] := by rw [shape]; exact List.cons_ne_nil _ _
    exact (List.length_map _).trans (Segment.all_length nonempty)
  have highInside : ∀ c ∈ middleData, line ≤ c.2.1 ∧ line ≤ c.2.2 := by
    intro c mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, rMem, pos, clips⟩ := mem_slice.mp s.runMem
    have ord := Run.clipped_ordered (List.all_eq_true.mp (ordered_of_check checked) r rMem) pos
    obtain ⟨l, u⟩ := s.run.segment_endpoints_mem s.segmentMem
    have orderRun : s.run.wellOrdered = true := clips ▸ ord
    have leftBounds := (s.run.point_between_edges orderRun l).1
    have rightBounds := (s.run.point_between_edges orderRun u).1
    have minimum := (Run.clipped_bounds pos).1
    rw [← clips, minimum] at leftBounds rightBounds
    have left := (Nat.le_max_left _ _).trans leftBounds
    have right := (Nat.le_max_left _ _).trans rightBounds
    cases dir : s.run.forward
    · simpa [Segment.traversalEndpoints, dir] using And.intro right left
    · simpa [Segment.traversalEndpoints, dir] using And.intro left right
  have lower (g : Gap w) : height (gapRun w g) < level := by
    obtain ⟨r, rMem, levelEq, _, _⟩ := drawWord_run_of_gap_of_order order.gaps injective g
    have orig : r ∈ pre ++ a :: (middle ++ b :: post) := drawn ▸ rMem
    exact levelEq ▸ low r orig
  have compatibleFull : check (drawWord x height) = true := drawn.symm ▸ checked
  have fullData : DiagramSeparator.columnData (drawWord x height) = (early ++ [(a.height,p,line)]) ++ middleData ++ back := by
    rw [drawn]; exact oldColumns
  have shortData : DiagramSeparator.columnData (drawWord xs hs) =
      (early ++ [(a.height,p,line+1)]) ++ [(level+1,line+1,0), (level,0,line)] ++ back := by
    rw [drawCap]; exact capColumns
  have transfer {longWord shortWord : List Junction}
      (longRead : longWord = before ++ enter :: (v ++ leave :: after))
      (shortRead : shortWord = before ++ .west :: .east :: .east :: after)
      (xl : WordPoint longWord → Nat) (hl : RunIndex longWord → Nat)
      (xt : WordPoint shortWord → Nat) (ht : RunIndex shortWord → Nat)
      (ordL : WordDrawingOrder xl hl) (ordT : WordDrawingOrder xt ht)
      (validL : check (drawWord xl hl) = true)
      (longColumns : DiagramSeparator.columnData (drawWord xl hl) = (early ++ [(a.height,p,line)]) ++ middleData ++ back)
      (shortColumns : DiagramSeparator.columnData (drawWord xt ht) =
        (early ++ [(a.height,p,line+1)]) ++ [(level+1,line+1,0), (level,0,line)] ++ back)
      (heights : ∀ g : Gap longWord, hl (gapRun longWord g) < level)
      (stack : TunnelWallOrder first shortWord.get) (nesting : RespectsTunnelNesting stack xt ht) :
      Nonempty (DiagramSeparator.SideWallOrder xl line hl first false) := by
    subst longWord
    subst shortWord
    exact DiagramSeparator.exists_exterior_order_of_enclosing_caps (before := before) (inside := v) (after := after)
      (enter := enter) (leave := leave) (x := xl) (xs := xt)
      ordL ordT validL longColumns shortColumns offset size pBefore oldBounds highInside heights stack nesting
  obtain ⟨outside⟩ := transfer read capRead x height xs hs order ordCap compatibleFull fullData shortData lower layout respects
  obtain ⟨insideOrder⟩ := exists_right_excursion_side_wall_order_of_capped order injective drawn checked separator two bounded
    aCross bCross apart separate fresh goRight rise insideOrders first
  exact separator.exists_joined_layout_of_side_wall_orders injective (fun side => by
    cases side
    · exact outside
    · exact insideOrder) direction

/-- The rightward rising case of ordinary length induction when both
capped words are strictly shorter. -/
theorem exists_separated_layout_of_right_excursion_of_smaller_orders
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (positive : ∀ r ∈ pre ++ a :: (middle ++ b :: post), 0 < r.left)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (nontrivial : middle ≠ []) (exterior : pre ≠ [] ∨ post ≠ [])
    (smaller : ∀ short, short.length < (word (pre ++ a :: (middle ++ b :: post))).length →
      CompatibleDrawingOrders short)
    (first : Bool)
    (direction : ∀ j, joinsBlocks (DiagramSeparator.rightBlock x line) j →
      RayStationStack.leftBelow first (word (pre ++ a :: (middle ++ b :: post))) j = true) :
    ∃ layout : TunnelWallOrder first (word (pre ++ a :: (middle ++ b :: post))).get,
      RespectsTunnelNesting layout x height ∧
      ∀ g k, DiagramSeparator.rightBlock x line g = false → DiagramSeparator.rightBlock x line k = true →
        BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) :=
  exists_separated_layout_of_right_excursion_of_capped_orders order injective drawn checked separator two bounded
    positive aCross bCross apart separate fresh goRight rise
    (smaller _ (capped_word_of_slice_inside_right_excursion_shorter checked bounded
      aCross bCross apart separate goRight exterior))
    (fun short _ strict _ => smaller short (strict nontrivial)) first direction

/-- The capped words have fewer rays even when one of them has the
same length as the original word. -/
theorem exists_separated_layout_of_right_excursion_of_fewer_rays
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (positive : ∀ r ∈ pre ++ a :: (middle ++ b :: post), 0 < r.left)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (separate : IsSeparator (pre ++ a :: (middle ++ b :: post)) line)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (smaller : ∀ short,
      short.length ≤ (word (pre ++ a :: (middle ++ b :: post))).length →
      short.countP Junction.switchWalls + 2 ≤ (word (pre ++ a :: (middle ++ b :: post))).countP Junction.switchWalls →
      CompatibleDrawingOrders short)
    (first : Bool)
    (direction : ∀ j, joinsBlocks (DiagramSeparator.rightBlock x line) j →
      RayStationStack.leftBelow first (word (pre ++ a :: (middle ++ b :: post))) j = true) :
    ∃ layout : TunnelWallOrder first (word (pre ++ a :: (middle ++ b :: post))).get,
      RespectsTunnelNesting layout x height ∧
      ∀ g k, DiagramSeparator.rightBlock x line g = false → DiagramSeparator.rightBlock x line k = true →
        BelowTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) := by
  have cappedInside := word_of_slice_inside_right_excursion checked bounded aCross bCross apart separate goRight
  obtain ⟨before, after, enter, leave, enterRay, leaveRay, read, _, _⟩ := cappedInside
  have innerOrders : CompatibleDrawingOrders
      (.east :: word (slice (pre ++ a :: (middle ++ b :: post)) line bound) ++ [.west]) := by
    apply smaller
    · conv_rhs => rw [read]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · conv_rhs => rw [read]
      simp only [List.countP_append, List.countP_cons, List.countP_nil, enterRay, leaveRay, ↓reduceIte]
      simp only [Junction.switchWalls, Bool.false_eq_true, ↓reduceIte]
      omega
  exact exists_separated_layout_of_right_excursion_of_capped_orders order injective drawn checked separator two bounded
    positive aCross bCross apart separate fresh goRight rise innerOrders
    (fun short le _ fewer => smaller short le fewer) first direction

end MapFolding.RayDiagram

namespace MapFolding.RayDiagram

open ComponentAssembly GluingCandidate RayFaceAccounting

/-- The rightward rising excursion case of length induction needs
neither a prescribed seam phase nor a margin on the left. -/
theorem exists_layout_of_right_excursion_of_fewer_rays
    {pre middle post : List Run} {a b : Run} {line bound : Nat}
    {x : WordPoint (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    {height : RunIndex (word (pre ++ a :: (middle ++ b :: post))) → Nat}
    (order : WordDrawingOrder x height) (injective : Function.Injective height)
    (drawn : drawWord x height = pre ++ a :: (middle ++ b :: post))
    (checked : check (pre ++ a :: (middle ++ b :: post)) = true)
    (separator : DiagramSeparator x line) (two : (raysAt x line).card = 2)
    (bounded : ∀ r ∈ pre ++ a :: (middle ++ b :: post), r.right ≤ bound)
    (aCross : a.left < line ∧ line < a.right) (bCross : b.left < line ∧ line < b.right)
    (apart : ∀ r ∈ pre ++ middle ++ post, r.right < line ∨ line < r.left)
    (fresh : line ∉ stationAbscissas (pre ++ a :: (middle ++ b :: post)))
    (goRight : a.forward = true) (rise : a.height < b.height)
    (smaller : ∀ short,
      short.length ≤ (word (pre ++ a :: (middle ++ b :: post))).length →
      short.countP Junction.switchWalls + 2 ≤ (word (pre ++ a :: (middle ++ b :: post))).countP Junction.switchWalls →
      CompatibleDrawingOrders short)
    (first : Bool) :
    ∃ layout : TunnelWallOrder first (word (pre ++ a :: (middle ++ b :: post))).get,
      RespectsTunnelNesting layout x height := by
  let full := pre ++ a :: (middle ++ b :: post)
  let w := word full
  let f (t : Nat) := t + 1
  let shift := Run.reindex f id
  let shiftedX := f ∘ x
  let shiftedLine := f line
  have shiftOrder : CoordinateOrder full f id := ⟨by intro a b _ _; dsimp [f]; omega, fun _ _ => Iff.rfl⟩
  have checkedShift : check (full.map shift) = true := shiftOrder.check_reindex.trans checked
  have words : word (full.map shift) = w := shiftOrder.word_reindex
  have drawnShift : drawWord shiftedX height = full.map shift := by
    change drawWord (f ∘ x) (id ∘ height) = _
    rw [drawWord_reindex, drawn]
  have orderShift : WordDrawingOrder shiftedX height :=
    ⟨fun g => Nat.add_lt_add_right (order.gaps g) _, order.east, order.west⟩
  have rightShift (r : Run) : (shift r).right = f r.right := by
    change max (r.start + 1) (r.finish + 1) = max r.start r.finish + 1
    omega
  have leftShift (r : Run) : (shift r).left = f r.left := by
    change min (r.start + 1) (r.finish + 1) = min r.start r.finish + 1
    omega
  have boundShift (r : Run) (mem : r ∈ full.map shift) : r.right ≤ f bound := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rw [rightShift]
    exact Nat.add_le_add_right (bounded s sm) _
  have positive (r : Run) (mem : r ∈ full.map shift) : 0 < r.left := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    rw [leftShift]
    exact Nat.succ_pos _
  have aside (r : Run) (mem : r ∈ (pre ++ middle ++ post).map shift) :
      r.right < shiftedLine ∨ shiftedLine < r.left := by
    obtain ⟨s, sm, rfl⟩ := List.mem_map.mp mem
    rw [rightShift, leftShift]
    exact (apart s sm).imp (fun h => Nat.add_lt_add_right h _) (fun h => Nat.add_lt_add_right h _)
  have crosses (r : Run) (side : r.left < line ∧ line < r.right) :
      (shift r).left < shiftedLine ∧ shiftedLine < (shift r).right := by
    rw [leftShift, rightShift]
    exact ⟨Nat.add_lt_add_right side.1 _, Nat.add_lt_add_right side.2 _⟩
  have eqStations : stationAbscissas (full.map shift) = (stationAbscissas full).map f := by
    unfold full
    cases pre <;> simp [stationAbscissas, shift, Run.reindex, List.map_append, List.map_map, Function.comp_def]
  have shiftFresh : shiftedLine ∉ stationAbscissas (full.map shift) := by
    intro mem
    rw [eqStations] at mem
    obtain ⟨p, pm, eq⟩ := List.mem_map.mp mem
    have same : p = line := Nat.add_right_cancel eq
    exact fresh (same ▸ pm)
  have sepShift : DiagramSeparator shiftedX shiftedLine := ⟨orderShift.gaps, fun g =>
    (separator.separated g).imp (fun h => Nat.add_le_add_right h _) (fun h => Nat.add_le_add_right h _)⟩
  have rays : raysAt shiftedX shiftedLine = raysAt x line := by
    ext j
    simp only [mem_raysAt, shiftedX, shiftedLine, Function.comp_apply, f, Nat.add_right_cancel_iff]
  have validDraw : check (drawWord shiftedX height) = true := drawnShift.symm ▸ checkedShift
  have stationShift : ∀ {s t}, IsStation w s → shiftedX s = shiftedX t → s = t :=
    drawWord_stations_separate_of_check orderShift validDraw
  have matched := (geometryValid_of_check validDraw).2
  have sameSide := alignedRaysSameSide orderShift injective (fun {_ _} => stationShift) validDraw
  obtain ⟨chosen, direction⟩ := sepShift.exists_joining_direction orderShift injective matched sameSide
  have separated := sepShift.isSeparator orderShift injective
  have shiftDirection : (shift a).forward = true := decide_eq_true (Nat.add_lt_add_right (of_decide_eq_true goRight) 1)
  let left := pre.map shift
  let bridge := middle.map shift
  let right := post.map shift
  have parts : full.map shift = left ++ shift a :: (bridge ++ shift b :: right) := by
    simp only [full, left, bridge, right, List.map_append, List.map_cons]
  have normalized {v : List Junction} (read : v = word (left ++ shift a :: (bridge ++ shift b :: right)))
      (xx : WordPoint v → Nat) (hh : RunIndex v → Nat)
      (ord : WordDrawingOrder xx hh) (inj : Function.Injective hh)
      (draw : drawWord xx hh = left ++ shift a :: (bridge ++ shift b :: right))
      (sep : DiagramSeparator xx shiftedLine) (hasTwo : (raysAt xx shiftedLine).card = 2)
      (rawSep : IsSeparator (left ++ shift a :: (bridge ++ shift b :: right)) shiftedLine)
      (smallerOrders : ∀ short, short.length ≤ v.length →
        short.countP Junction.switchWalls + 2 ≤ v.countP Junction.switchWalls → CompatibleDrawingOrders short)
      (joinDirection : ∀ j, StackAssembly.joinsBlocks (DiagramSeparator.rightBlock xx shiftedLine) j →
        RayStationStack.leftBelow chosen v j = true) :
      ∃ layout : TunnelWallOrder chosen v.get, RespectsTunnelNesting layout xx hh := by
    subst v
    have disjoint (r : Run) (mem : r ∈ left ++ bridge ++ right) :
        r.right < shiftedLine ∨ shiftedLine < r.left :=
      aside r (by simpa only [List.map_append, left, bridge, right] using mem)
    have ⟨out, nesting, _⟩ := exists_separated_layout_of_right_excursion_of_fewer_rays ord inj draw
      (parts ▸ checkedShift) sep hasTwo (parts ▸ boundShift) (parts ▸ positive) (crosses a aCross) (crosses b bCross)
      disjoint rawSep (parts ▸ shiftFresh) shiftDirection rise smallerOrders chosen joinDirection
    exact ⟨out, nesting⟩
  have read : w = word (left ++ shift a :: (bridge ++ shift b :: right)) := words.symm.trans (congrArg word parts)
  obtain ⟨layout, nesting⟩ := normalized read shiftedX height orderShift injective (drawnShift.trans parts)
    sepShift (rays ▸ two) (drawnShift.trans parts ▸ separated) smaller direction
  have original (g k : Gap w) (lower : height (gapRun w g) < height (gapRun w k)) (overlap : GapOverlap x g k) :
      InsideTunnel (wallInterval layout.wallRank g) (wallInterval layout.wallRank k) :=
    nesting g k lower ⟨Nat.add_lt_add_right overlap.1 _, Nat.add_lt_add_right overlap.2 _⟩
  by_cases eq : first = chosen
  · exact eq.symm ▸ ⟨layout, original⟩
  · have flipPhase : first = !chosen := by cases first <;> cases chosen <;> simp_all
    exact flipPhase.symm ▸ ⟨layout.flip, fun g k low overlap => (layout.inside_flip_iff g k).mpr (original g k low overlap)⟩

end MapFolding.RayDiagram
