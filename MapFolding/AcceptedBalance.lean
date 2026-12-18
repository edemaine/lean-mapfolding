import MapFolding.GapWindow
import MapFolding.DiagramCompleteness
import MapFolding.BoundaryPerimeter

/-! The checked transitions of the accepted gap pieces give the
coverage and visible balance on prefixes of the drawn runs. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open RayDiagram SlabSweep RayMatching

variable {w : List Junction} {exterior : WordPoint w}
variable {t : HiddenTree.Tree (Prepared.all w exterior).length 3}
variable {valid : HiddenTree.ValidTree (searchOracles w exterior caps) t}

theorem HorizontalLayout.clearCut (layout : HorizontalLayout valid)
    {height : RunIndex w → Nat} (below : ∀ a b, Vertical.Below t a b → height a < height b)
    {s : WordPoint w} (station : IsStation w s) : ClearCut (drawWord layout.x height) (layout.x s) := by
  intro r mem m marked same
  obtain ⟨j, ray, read, _, rfl⟩ := drawWord_mark_origin layout.order below mem marked
  have eq := layout.separates_stations station same.symm
  exact markerPoint_not_station (by simp [read]) (eq ▸ station)

/-- The indexed wall slice is exactly the sorted list of drawn
markers in its geometric window. -/
theorem FacingLink.windowMarks_eq (layout : HorizontalLayout valid)
    {height : RunIndex w → Nat} (below : ∀ a b, Vertical.Below t a b → height a < height b)
    (injective : Function.Injective height) (link : FacingLink t) (above : Bool)
    {s u : {s // IsStation w s}} (atLeft : link.left.station? = some s) (atRight : link.right.station? = some u)
    {g h : Fin (w.length + 1)} (leftGap : link.left.mouth.wallGap above = some g)
    (rightGap : link.right.mouth.wallGap above = some h) {rays : List Ray} (read : runSlice w g h = some rays)
    {r : Run} (mem : r ∈ drawWord layout.x height) (rHeight : r.height = height (gapRun w g)) :
    windowMarks r (layout.x s.val) (layout.x u.val) =
      indexedMarks w (sliceIndices w g h) (fun j => layout.x (markerPoint j)) := by
  have sortedWindow := sorted_windowMarks ((drawWord_localGeometry layout.order below).2.1 r mem)
    (layout.x s.val) (layout.x u.val)
  have sortedSlice := indexedMarks_ordered (Horizontal.ordered_slice_placement layout.order read)
  have sameMem (m : Mark) : m ∈ windowMarks r (layout.x s.val) (layout.x u.val) ↔
      m ∈ indexedMarks w (sliceIndices w g h) (fun j => layout.x (markerPoint j)) := by
    constructor
    · intro hit
      obtain ⟨marked, after, before⟩ := mem_windowMarks.mp hit
      obtain ⟨j, ray, found, hRun, rfl⟩ := drawWord_mark_origin layout.order below mem marked
      have sameRun := injective (hRun.symm.trans rHeight)
      have within := link.mem_wall_slice valid layout.order above leftGap rightGap atLeft atRight
        (by simp [found]) sameRun after before
      exact List.mem_filterMap.mpr ⟨j, within, by simp [found]⟩
    · intro hit
      obtain ⟨j, inside, atX, found⟩ := mem_indexedMarks hit
      obtain ⟨r', mem', hRun, mark⟩ := drawWord_mark layout.order below found
      have runEq : gapRun w j.castSucc = gapRun w g :=
        Fin.ext (runNumber_sliceIndex (runSlice_span read) inside)
      have eq := drawWord_run_eq_of_height injective mem' mem (hRun.trans (congrArg height runEq) |>.trans rHeight.symm)
      have markerEq : m = (layout.x (markerPoint j), m.2) := Prod.ext atX.symm rfl
      rw [eq, ← markerEq] at mark
      obtain ⟨s', u', atLeft', atRight', after, before⟩ :=
        link.marker_between_stations valid layout.order above leftGap rightGap read inside
      cases Option.some.inj (atLeft'.symm.trans atLeft)
      cases Option.some.inj (atRight'.symm.trans atRight)
      exact mem_windowMarks.mpr ⟨mark, atX ▸ after, atX ▸ before⟩
  have unique₁ := sortedWindow.imp (fun h eq => h.ne (congrArg Prod.fst eq))
  have unique₂ := sortedSlice.imp (fun h eq => h.ne (congrArg Prod.fst eq))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ left right => (lt_asymm left right).elim)
    sortedWindow sortedSlice ((List.perm_ext_iff_of_nodup unique₁ unique₂).mpr sameMem)

namespace GapWindow

variable {layout : HorizontalLayout valid} {sweep : HeightSweep valid layout.x}
variable {p q : GapInterval (SlabWall w)} {a : RunIndex w}

theorem left_state_at_endpoint (window : GapWindow sweep p a) (atEnd : layout.x window.start.val = window.top.left) :
    window.link.left.state = none := by
  rcases window.link.left.upper_state layout.order window.leftStation window.readTopLeft with miss | inside
  · exact miss.1
  · exact (inside.choose_spec.2.2.1.ne (atEnd.trans window.topBoundLeft).symm).elim

theorem right_state_at_endpoint (window : GapWindow sweep p a) (atEnd : layout.x window.finish.val = window.top.right) :
    window.link.right.state = none := by
  rcases window.link.right.upper_state layout.order window.rightStation window.readTopRight with miss | inside
  · exact miss.1
  · exact (inside.choose_spec.2.2.2.ne (atEnd.trans window.topBoundRight)).elim

private theorem state_of_interior {slot : Slot t}
    {s : {s // IsStation w s}} (point : slot.station? = some s) {g : Fin (w.length + 1)}
    (wall : slot.mouth.upper = some g)
    (lo : layout.x (runLeftPoint g).val < layout.x s.val)
    (hi : layout.x s.val < layout.x (runRightPoint g).val) :
    ∃ v : {v // t.Contains v}, ((Prepared.all w exterior).get v.val).candidate.station = s.val ∧
      slot.state = some ⟨((Prepared.all w exterior).get v.val).state.covered,
        ((Prepared.all w exterior).get v.val).state.gluing.difference⟩ := by
  rcases slot.upper_state layout.order point wall with endpoint | ⟨v, atV, stored, _⟩
  · have eq := endpoint.2
    cases d : slot.mouth.rightward
    · simp only [d, Bool.false_eq_true, ite_false] at eq
      exact (hi.ne (congrArg layout.x eq)).elim
    · simp only [d, ite_true] at eq
      exact (lo.ne (congrArg layout.x eq).symm).elim
  · exact ⟨v, atV, stored⟩

/-- Consecutive gap pieces below the same run use the identical stored
state at their shared cut. -/
theorem states_agree (before : GapWindow sweep p a) (after : GapWindow sweep q a)
    (shared : p.right = q.left) :
    before.link.right.state = after.link.left.state ∧ before.link.right.state.isSome = true := by
  have samePosition : stationPosition sweep.stations before.finish.val =
      stationPosition sweep.stations after.start.val := before.ends.symm.trans (shared.trans after.began)
  rw [stationPosition_of_station, stationPosition_of_station] at samePosition
  have sameStation : before.finish = after.start :=
    sweep.stations.symm.injective (Fin.ext (Nat.succ.inj samePosition))
  have sameX : layout.x before.finish.val = layout.x after.start.val := congrArg (fun s => layout.x s.val) sameStation
  have sameTop := drawWord_run_eq_of_height sweep.injective before.topMem after.topMem
    (before.topHeight.trans after.topHeight.symm)
  have lBound : before.top.left < layout.x before.finish.val :=
    (before.top_bounds layout.order).1.trans_lt before.positive
  have rBound : layout.x after.start.val < after.top.right :=
    after.positive.trans_le (after.top_bounds layout.order).2
  have sameRun : gapRun w before.topRight = gapRun w after.topLeft := before.topRunRight.trans after.topRunLeft.symm
  obtain ⟨sameLeft, sameRight⟩ := run_endpoints_eq sameRun
  obtain ⟨v, vAt, vState⟩ := state_of_interior (layout := layout) before.rightStation before.readTopRight
    (by simpa only [sameLeft, ← after.topBoundLeft, ← sameTop] using lBound)
    (by simpa only [sameX, ← before.topBoundRight, sameTop] using rBound)
  obtain ⟨u, uAt, uState⟩ := state_of_interior (layout := layout) after.leftStation after.readTopLeft
    (by simpa only [← after.topBoundLeft, ← sameTop, ← sameX] using lBound)
    (by simpa only [← sameRight, ← before.topBoundRight, sameTop] using rBound)
  have same := (accepted_distinct_stations caps valid).label_injective
    (vAt.trans ((congrArg Subtype.val sameStation).trans uAt.symm))
  cases same
  exact ⟨vState.trans uState.symm, by simp [vState]⟩

/-- A checked gap transfers the measured prefix state from its left
station to its right station and validates its completed marker gaps. -/
theorem soundTransition (window : GapWindow sweep p a)
    (incoming : window.link.left.state.getD GapState.initial =
      window.top.prefixState (drawWord layout.x sweep.height) (layout.x window.start.val)) :
    (match window.link.right.state with
      | none => (window.top.prefixState (drawWord layout.x sweep.height) (layout.x window.finish.val)).valid = true
      | some state => window.top.prefixState (drawWord layout.x sweep.height) (layout.x window.finish.val) = state) ∧
    ∀ l u, (l, u) ∈ window.top.segments → layout.x window.start.val < u → u < layout.x window.finish.val →
      (window.top.gapState (drawWord layout.x sweep.height) l u).valid = true := by
  let runs := drawWord layout.x sweep.height
  have ordered := (drawWord_localGeometry layout.order sweep.below).2.1
  have clear := layout.clearCut sweep.below window.start.property
  cases bottomWall : p.walls.1 with
  | top =>
    exact ((window.link.left.mouth.slabGap_orientation).1
      ((congrArg Prod.fst window.leftWalls).symm.trans bottomWall)).elim
  | bottom =>
    have lowerLeft := Mouth.slabGap_exposed ((congrArg Prod.fst window.leftWalls).symm.trans bottomWall)
    have lowerRight := Mouth.slabGap_exposed ((congrArg Prod.fst window.rightWalls).symm.trans bottomWall)
    obtain ⟨top, bot, read⟩ := window.link.read valid
    have topSlice := (readStrip_fields read).2.2.1
    have botSlice := (readStrip_fields read).2.2.2
    rw [window.readTopLeft, window.readTopRight] at topSlice
    rw [lowerLeft, lowerRight] at botSlice
    cases wall : runSlice w window.topLeft window.topRight with
    | none => simp [boundarySlice, wall] at topSlice
    | some rays =>
      simp [boundarySlice, wall] at topSlice
      simp [boundarySlice] at botSlice
      subst top
      subst bot
      have topMarks := window.link.windowMarks_eq layout sweep.below sweep.injective false window.leftStation
        window.rightStation window.readTopLeft window.readTopRight wall window.topMem
        (window.topHeight.trans (congrArg sweep.height window.topRunLeft.symm))
      have topWord : (windowMarks window.top (layout.x window.start.val) (layout.x window.finish.val)).map Prod.snd =
          rays := by rw [topMarks]; exact indexedMarks_word (runSlice_indexed wall) _
      have exposed := window.exposed layout.order bottomWall
      have transition := exposed.prefixTransition_of_geometry ordered window.positive clear
      have checked := window.link.checked valid
      simp only [checkFacingWithCoverage, read, incoming] at checked
      rw [← topWord, transition] at checked
      refine ⟨?_, fun _ _ segment lo hi => exposed.completedSegment (ordered _ window.topMem) segment lo hi⟩
      cases h : window.link.right.state with
      | none => simpa only [h] using checked
      | some state => simpa only [h, decide_eq_true_eq] using checked
  | run b =>
    have walls : p.walls = (.run b, .run a) := Prod.ext bottomWall window.upper
    obtain ⟨lo, hi, lowL, highL, loRun, hiRun⟩ := Mouth.slabGap_finite (window.leftWalls.symm.trans walls)
    obtain ⟨lo', hi', lowR, highR, _, _⟩ := Mouth.slabGap_finite (window.rightWalls.symm.trans walls)
    let finite : FiniteLink t := ⟨window.link, by simp [lowL, highL]⟩
    let data := finite.indexedMatch valid
    have tl : data.tl = hi := Option.some.inj (data.topLeft.symm.trans highL)
    have bl : data.bl = lo := Option.some.inj (data.bottomLeft.symm.trans lowL)
    have topRun : gapRun w data.tl = a := tl ▸ hiRun
    have bottomRun : gapRun w data.bl = b := bl ▸ loRun
    obtain ⟨bottom, height, facing⟩ := window.facing layout.order bottomWall
    have topMarks := window.link.windowMarks_eq layout sweep.below sweep.injective false window.leftStation
      window.rightStation data.topLeft data.topRight data.readTop window.topMem
      (window.topHeight.trans (congrArg sweep.height topRun.symm))
    have bottomMarks := window.link.windowMarks_eq layout sweep.below sweep.injective true window.leftStation
      window.rightStation data.bottomLeft data.bottomRight data.readBottom facing.bottom_mem
      (height.trans (congrArg sweep.height bottomRun.symm))
    have checked := layout.positioned finite
    dsimp only at checked
    change PositionedTransition (window.link.left.state.getD GapState.initial) data.matching.exitState
      (indexedMarks w (sliceIndices w data.tl data.tr) (fun j => layout.x (markerPoint j)))
      (indexedMarks w (sliceIndices w data.bl data.br) (fun j => layout.x (markerPoint j))) at checked
    rw [incoming, ← topMarks, ← bottomMarks] at checked
    obtain ⟨exit, balanced⟩ := facing.soundTransition (drawWord_heights_nodup sweep.injective) ordered
      window.positive.le clear checked
    refine ⟨?_, balanced⟩
    rw [← exit]
    exact data.matching.finished

private theorem position_injective {last : Nat} (stations : Fin last ≃ {s // IsStation w s})
    {s u : {s // IsStation w s}} (same : stationPosition stations s.val = stationPosition stations u.val) : s = u := by
  rw [stationPosition_of_station, stationPosition_of_station] at same
  exact stations.symm.injective (Fin.ext (Nat.succ.inj same))

/-- A piece below a run only occupies slabs in that run's extent. -/
theorem extent (window : GapWindow sweep p a) :
    sweep.left a ≤ p.left ∧ p.right ≤ sweep.right a + 1 := by
  have endBound : p.right ≤ sweep.last := by
    rw [window.ends, stationPosition_of_station]
    exact (sweep.stations.symm window.finish).isLt
  have occupied := (sweep.extents.fits_and_occurs sweep.initial (fun j => (sweep.fits j).toIntervalEnds)).2
  have leftMem := GapInterval.walls_mem_atSlab window.member le_rfl p.positive
  have rightMem := GapInterval.walls_mem_atSlab window.member (i := p.right - 1)
    (by have := p.positive; omega) (by have := p.positive; omega)
  have leftLive := (occupied p.left (p.positive.le.trans endBound) a).mp ⟨_, leftMem, Or.inr window.upper⟩
  have rightLive := (occupied (p.right - 1) (Nat.sub_le _ _ |>.trans endBound) a).mp ⟨_, rightMem, Or.inr window.upper⟩
  exact ⟨leftLive.1, by omega⟩

/-- The first gap piece below a run begins at the run's left endpoint. -/
theorem starts_at_run_left (window : GapWindow sweep p a) (first : p.left = sweep.left a) :
    layout.x window.start.val = window.top.left := by
  have ext := sweep.extents.endpoint_positions (stations := sweep.stations)
    (fun _ => rfl) sweep.decoded window.topLeft
  rw [window.topRunLeft, ← stationPosition_of_station] at ext
  have position := window.began.symm.trans (first.trans ext.1)
  exact (congrArg (fun s => layout.x s.val) (position_injective _ position)).trans window.topBoundLeft.symm

/-- The last gap piece below a run ends at the run's right endpoint. -/
theorem ends_at_run_right (window : GapWindow sweep p a) (last : p.right = sweep.right a + 1) :
    layout.x window.finish.val = window.top.right := by
  have ext := (sweep.extents.endpoint_positions (stations := sweep.stations)
    (fun _ => rfl) sweep.decoded window.topRight).2
  rw [window.topRunRight] at ext
  have position : stationPosition sweep.stations window.finish.val =
      stationPosition sweep.stations (runRightPoint window.topRight).val := by
    rw [← window.ends, last, ext, stationPosition_of_station]
  exact (congrArg (fun s => layout.x s.val) (position_injective _ position)).trans window.topBoundRight.symm

private theorem exists_previous (window : GapWindow sweep p a) (notFirst : sweep.left a < p.left) :
    ∃ q, ∃ _previous : GapWindow sweep q a, q.right = p.left ∧ q.left < p.left := by
  have bound : p.left ≤ sweep.last := by
    rw [window.began, stationPosition_of_station]
    exact (sweep.stations.symm window.start).isLt
  have active : sweep.left a ≤ p.left - 1 ∧ p.left - 1 ≤ sweep.right a := by
    have pExtent := window.extent
    have width := p.positive
    omega
  obtain ⟨q, mem, began, ends, wall⟩ :=
    sweep.piece_below (Nat.sub_le _ _ |>.trans bound) a active
  have eq : q.right = p.left := by
    have before : q.left < p.left := by omega
    by_contra ne
    have alive : p.left < q.right := by omega
    have same := sweep.piece_unique_below bound window.member mem
      ⟨le_rfl, p.positive⟩ ⟨before.le, alive⟩ (window.upper.trans wall.symm)
    exact before.ne (congrArg GapInterval.left same.symm)
  obtain ⟨previous⟩ := exists_window layout.order mem wall
  exact ⟨q, previous, eq, by have := q.positive; omega⟩

/-- At every cut, the incoming state agrees with the measured prefix.
The induction follows the gap pieces in increasing station order. -/
theorem incoming_correct (window : GapWindow sweep p a) :
    window.link.left.state.getD GapState.initial =
      window.top.prefixState (drawWord layout.x sweep.height) (layout.x window.start.val) := by
  suffices induct : ∀ n (piece : GapInterval (SlabWall w)) (win : GapWindow sweep piece a),
      piece.left = n → win.link.left.state.getD GapState.initial =
        win.top.prefixState (drawWord layout.x sweep.height) (layout.x win.start.val) by
    exact induct p.left p window rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro piece win eq
    rcases Nat.eq_or_lt_of_le win.extent.1 with first | later
    · have starts := win.starts_at_run_left first.symm
      rw [win.left_state_at_endpoint starts, starts, Run.prefixState_initial]
      rfl
    · obtain ⟨q, prev, shared, smaller⟩ := win.exists_previous later
      have correct := ih q.left (smaller.trans_eq eq) q prev rfl
      have checked := (prev.soundTransition correct).1
      obtain ⟨same, present⟩ := prev.states_agree win shared
      have topEq := drawWord_run_eq_of_height sweep.injective prev.topMem win.topMem
        (prev.topHeight.trans win.topHeight.symm)
      have pointEq : prev.finish = win.start := position_injective _
        (prev.ends.symm.trans (shared.trans win.began))
      rw [topEq, pointEq, same] at checked
      rw [same] at present
      cases read : win.link.left.state with
      | none => simp [read] at present
      | some state =>
        rw [read] at checked
        exact checked.symm

end GapWindow

/-- The checked transitions of the gap pieces validate every
constrained segment in the reconstructed drawing. -/
theorem HeightSweep.balancedSegments {layout : HorizontalLayout valid} (sweep : HeightSweep valid layout.x) :
    RayDiagram.balancedSegments (drawWord layout.x sweep.height) = true := by
  let runs := drawWord layout.x sweep.height
  have ordered := (drawWord_localGeometry layout.order sweep.below).2.1
  apply List.all_eq_true.mpr
  intro r rMem
  apply List.all_eq_true.mpr
  rintro ⟨l, u⟩ segment
  change (r.gapState runs l u).valid = true
  obtain ⟨g, rHeight, start, finish⟩ := drawWord_run_span layout.order rMem
  let a := gapRun w g
  have shape := r.segment_shape (ordered r rMem) segment
  by_cases last : u = r.right
  · let i := sweep.right a
    have bound : i ≤ sweep.last := (sweep.extents.extent a).2.2.le
    obtain ⟨p, mem, began, ends, wall⟩ :=
      sweep.piece_below bound a ⟨(sweep.extents.extent a).2.1, le_rfl⟩
    obtain ⟨window⟩ := GapWindow.exists_window layout.order mem wall
    have lastPiece : p.right = sweep.right a + 1 := by
      have := window.extent.2
      change sweep.right a < p.right at ends
      omega
    have atEnd := window.ends_at_run_right lastPiece
    obtain ⟨checked, _⟩ := window.soundTransition window.incoming_correct
    rw [window.right_state_at_endpoint atEnd] at checked
    have sameTop := drawWord_run_eq_of_height sweep.injective window.topMem rMem
      (window.topHeight.trans rHeight.symm)
    rw [atEnd, sameTop] at checked
    subst u
    exact (r.prefixState_at_final_segment (ordered r rMem) segment) ▸ checked
  · obtain ⟨m, marked, mEq⟩ := shape.2.2.1.resolve_left last
    have interior := r.mark_inside (ordered r rMem) marked
    rw [mEq] at interior
    have after : layout.x (runLeftPoint g).val ≤ u := start ▸ interior.1.le
    have before : u < layout.x (runRightPoint g).val := finish ▸ interior.2
    obtain ⟨i, slab⟩ := exists_slab_at (stations := sweep.stations) sweep.sorted
      ⟨_, (runRightPoint g).property, before⟩
    have live := (slab.run_active (cuts := fun j => ((Prepared.all w exterior).get (sweep.stationAt j).val).state.gluing)
      (fun _ => rfl) sweep.decoded sweep.extents g).mpr ⟨after, before⟩
    obtain ⟨p, mem, began, ends, wall⟩ := sweep.piece_below i.isLt.le a live
    obtain ⟨window⟩ := GapWindow.exists_window layout.order mem wall
    have sameTop := drawWord_run_eq_of_height sweep.injective window.topMem rMem
      (window.topHeight.trans rHeight.symm)
    have lo := (slab window.start).mp (window.began ▸ began)
    have hi := (slab.after window.finish).mp (window.ends ▸ ends)
    have clear := layout.clearCut sweep.below window.start.property r rMem m marked
    have strict := lt_of_le_of_ne lo (fun eq => clear (mEq.trans eq.symm))
    obtain ⟨_, completed⟩ := window.soundTransition window.incoming_correct
    rw [sameTop] at completed
    exact completed l u segment strict hi

/-- An accepted tree with a horizontal layout supplies checked run heights
and the indexed order of its ray diagram. -/
theorem HorizontalLayout.exists_checked_coordinates (layout : HorizontalLayout valid) :
    ∃ height : RunIndex w → Nat, WordDrawingOrder layout.x height ∧ Function.Injective height ∧
      check (drawWord layout.x height) = true := by
  obtain ⟨sweep⟩ := exists_heightSweep valid layout.order
    (fun _ hs _ _ eq => layout.separates_stations hs eq)
  let cuts i := ((Prepared.all w exterior).get (sweep.stationAt i).val).state.gluing
  have clear := connectors_clear_of_sweep layout.order sweep.below (fun hs eq => layout.separates_stations hs eq)
    (stations := sweep.stations) sweep.sorted (cuts := cuts) (fun _ => rfl)
    sweep.decoded sweep.fits sweep.extents sweep.adjacent
  have simple := (simpleCenterline_drawWord_iff layout.order sweep.below sweep.injective
    (fun hs eq => layout.separates_stations hs eq)).mpr clear
  have first := layout.matchesVisibleRays_of_sweep sweep.below sweep.injective sweep.bounded
    (stations := sweep.stations) sweep.sorted (cuts := cuts) (fun _ => rfl)
    sweep.decoded sweep.recorded sweep.initial sweep.fits sweep.extents sweep.adjacent
  have matched := (matchingRays_iff_visible _ (drawWord_localGeometry layout.order sweep.below).2.1).mpr first
  exact ⟨sweep.height, WordDrawingOrder.ofTree layout.order sweep.below, sweep.injective,
    by simp [RayDiagram.check, simple, matched, sweep.balancedSegments]⟩

/-- Under a compatible horizontal layout, the accepted tree reconstructs
a checked ray diagram for its word. -/
theorem HorizontalLayout.exists_checked_diagram (layout : HorizontalLayout valid) :
    ∃ runs : List Run, RayDiagram.word runs = w ∧ check runs = true := by
  obtain ⟨height, order, _, checked⟩ := layout.exists_checked_coordinates
  exact ⟨drawWord layout.x height, word_drawWord_of_order order, checked⟩

/-- Acyclic horizontal inequalities on the ray classes suffice for
the soundness direction of the checked-tree reduction. -/
theorem exists_checked_diagram_of_rayClass_acyclic
    (acyclic : Relation.Acyclic (RayClassBefore valid)) :
    ∃ runs : List Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true := by
  obtain ⟨layout⟩ := exists_horizontalLayout acyclic
  exact layout.exists_checked_diagram

/-- The solver decides ray-diagram existence if the horizontal
constraints are acyclic for every accepted tree of the word. -/
theorem solveWord_iff_diagram_of_rayClass_acyclic
    (acyclic : ∀ (opening : WordPoint w) (tree : HiddenTree.Tree (Prepared.all w opening).length 3)
      (accepted : HiddenTree.ValidTree (searchOracles w opening caps) tree),
      Relation.Acyclic (RayClassBefore accepted)) :
    solveWord w = true ↔ ∃ runs : List Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true := by
  constructor
  · intro solved
    obtain ⟨opening, root, child, accepted, _⟩ := AcceptedBoundary.trace_of_solveWord solved
    exact exists_checked_diagram_of_rayClass_acyclic (acyclic opening (.node root child) accepted)
  · rintro ⟨runs, rfl, checked⟩
    exact solveWord_of_diagram checked

/-- Acyclic eastward boundary travel for the accepted certificates
suffices for the word solver to decide ray-diagram existence. -/
theorem solveWord_iff_diagram_of_boundary_acyclic
    (acyclic : ∀ (opening : WordPoint w) (root : Fin (Prepared.all w opening).length)
      (child : Fin 3 → Option (HiddenTree.Tree (Prepared.all w opening).length 3))
      (accepted : HiddenTree.ValidTree (searchOracles w opening caps) (.node root child))
      (trace : AcceptedBoundary.Trace caps root child) (origin : Nat)
      (opened : stationOnBoundary w opening = some origin),
      Relation.Acyclic (BoundaryLess accepted trace opened)) :
    solveWord w = true ↔ ∃ runs : List Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true := by
  constructor
  · intro solved
    obtain ⟨opening, root, child, accepted, ⟨trace⟩⟩ := AcceptedBoundary.trace_of_solveWord solved
    have contacts := ((Prepared.all w opening).get root).contacts_eq
    obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp
      (openStation_isStation (ExteriorCandidate.openContacts_station_eq contacts)).1
    exact exists_checked_diagram_of_rayClass_acyclic
      (rayClassBefore_acyclic_of_boundary accepted trace opened
        (acyclic opening root child accepted trace origin opened))
  · rintro ⟨runs, rfl, checked⟩
    exact solveWord_of_diagram checked

/-- It suffices to prove acyclicity for the directed perimeter edges
after the neutral edges and both chord collections are contracted. -/
theorem solveWord_iff_diagram_of_perimeter_acyclic
    (acyclic : ∀ (opening : WordPoint w) (root : Fin (Prepared.all w opening).length)
      (child : Fin 3 → Option (HiddenTree.Tree (Prepared.all w opening).length 3))
      (accepted : HiddenTree.ValidTree (searchOracles w opening caps) (.node root child))
      (trace : AcceptedBoundary.Trace caps root child) (origin : Nat)
      (opened : stationOnBoundary w opening = some origin),
      Relation.Acyclic (PerimeterLess (trace := trace) accepted opened)) :
    solveWord w = true ↔ ∃ runs : List Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  solveWord_iff_diagram_of_boundary_acyclic fun opening root child accepted trace origin opened =>
    boundaryLess_acyclic_of_perimeter accepted opened (acyclic opening root child accepted trace origin opened)

end MapFolding.GluingCandidate.AcceptedGap
