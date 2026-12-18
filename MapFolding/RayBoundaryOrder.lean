import MapFolding.AcceptedRayMatching

/-! Ray matches give chords of the opened boundary. Chords in distinct
checked gaps cannot alternate around that boundary. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}

/-- Boundary coordinate of a letter on a physical face of its run. -/
def rayFaceCoordinate (word : List Junction) (origin : Nat) (above : Bool) (j : Fin word.length) : Nat :=
  rotated (4 * (word.length + 1)) origin
    (letterCode word j (if above then goingRight word j.val else !goingRight word j.val))

/-- The opened boundary distinguishes both occurrences of every letter. -/
theorem rayFaceCoordinate_injective {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    Function.Injective (fun p : Bool × Fin word.length => rayFaceCoordinate word origin p.1 p.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ eq
  let face (above : Bool) (k : Fin word.length) := if above then goingRight word k.val else !goingRight word k.val
  have bound (k : Fin word.length) (side : Bool) : letterCode word k side < 4 * (word.length + 1) := by
    have atIndex := k.isLt
    cases side <;> simp [letterCode, onFace]
    omega
  have raw : letterCode word i (face a i) = letterCode word j (face b j) :=
    rotated_injective (stationOnBoundary_bounds opened).1 (bound i _) (bound j _) eq
  have iBound := i.isLt
  have jBound := j.isLt
  have index : i = j := by
    apply Fin.ext
    cases fa : face a i <;> cases fb : face b j <;> simp [fa, fb, letterCode, onFace] at raw <;> omega
  subst j
  have sameFace : face a i = face b i := by
    cases fa : face a i <;> cases fb : face b i <;> simp [fa, fb, letterCode, onFace] at raw ⊢ <;> omega
  have sameSide : a = b := by
    cases a <;> cases b <;> cases dir : goingRight word i.val <;> simp [face, dir] at sameFace ⊢
  exact Prod.ext sameSide rfl

private theorem rayFace_beforeEnd {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) (j : Fin word.length) :
    rayFaceCoordinate word origin above j < endCoordinate word :=
  letterCoordinate_before_end opened j _

theorem rayFaceCoordinate_le_centerlineEnd {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) (j : Fin word.length) : rayFaceCoordinate word origin above j ≤ centerlineEnd word := by
  have bound (face : Bool) : letterCode word j face < centerlineEnd word := by
    have idx := j.isLt
    cases face <;> simp [letterCode, onFace, centerlineEnd]
    omega
  exact (rotated_bounds (stationOnBoundary_bounds opened).1 (bound _)).2

private theorem WallSegment.same_index {trace : Trace caps root child}
    {a b : FacingLink (.node root child)} {above below : Bool} {x y : Nat}
    (first : WallSegment trace a.left a.right above x) (second : WallSegment trace b.left b.right below y)
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (same : first.index = second.index) : a = b := by
  have visit := first.departure.symm.trans (same ▸ second.departure)
  have samePort : first.port = second.port := Prod.ext (Subtype.ext (congrArg Prod.fst visit))
    (congrArg (fun v : Visit word exterior => v.2) visit)
  exact FacingLink.eq_of_common_slot valid a b (.port first.port) first.atSlot (samePort.symm ▸ second.atSlot)

private theorem WallSegment.not_in_other_gap {trace : Trace caps root child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    {a b : FacingLink (.node root child)} {above below : Bool} {x y : Nat}
    (first : WallSegment trace a.left a.right above x) (second : WallSegment trace b.left b.right below y)
    (different : a ≠ b) (bound : x < endCoordinate word) : ¬ trace.Covers second.index x := by
  intro covers
  obtain ⟨i, _, unique⟩ := trace.unique_covering_segment valid bound
  exact different (first.same_index second valid ((unique first.index first.covers).trans
    (unique second.index covers).symm))

private theorem WallSegment.same_departure {trace : Trace caps root child}
    {a b c d : Slot (.node root child)} {above below : Bool} {x y : Nat}
    (first : WallSegment trace a b above x) (second : WallSegment trace c d below y)
    (eq : (trace.segment first.index).1 = (trace.segment second.index).1) : first.index = second.index := by
  have distinct : trace.beforeLast.Nodup := trace.distinct.of_append_left
  apply Fin.ext
  apply distinct.getElem_inj.mp
  simpa only [Trace.segment, Trace.visits, List.getElem_append_left first.index.isLt,
    List.getElem_append_left second.index.isLt] using eq

private theorem WallSegment.same_port {trace : Trace caps root child}
    {a b c d : Slot (.node root child)} {above below : Bool} {x y : Nat}
    (first : WallSegment trace a b above x) (second : WallSegment trace c d below y)
    (same : first.port = second.port) : first.index = second.index :=
  first.same_departure second (first.departure.trans (same ▸ second.departure.symm))

private theorem Trace.cover_order {trace : Trace caps root child} {i j : Fin trace.beforeLast.length}
    {x y : Nat} (h : i < j) (left : trace.Covers i x) (right : trace.Covers j y) : x < y := by
  have leftBound : i.val + 1 < trace.visits.length := by
    have bound := i.isLt
    simp only [Trace.visits, List.length_append, List.length_singleton]
    omega
  have rightBound : j.val < trace.visits.length := by
    have bound := j.isLt
    simp only [Trace.visits, List.length_append, List.length_singleton]
    omega
  have endpoints : coordinate word exterior (trace.segment i).2 ≤ coordinate word exterior (trace.segment j).1 := by
    change coordinate word exterior trace.visits[i.val + 1] ≤ coordinate word exterior trace.visits[j.val]
    rcases Nat.lt_or_eq_of_le h with lt | eq
    · exact List.pairwise_iff_getElem.mp trace.ordered _ _ leftBound rightBound lt
    · have same : (⟨i.val + 1, leftBound⟩ : Fin trace.visits.length) = ⟨j.val, rightBound⟩ := Fin.ext eq
      exact (congrArg (fun k => coordinate word exterior (trace.visits.get k)) same).le
  exact left.2.trans_le (endpoints.trans right.1)

private theorem port_stop_coordinate (p : TreePort (.node root child)) :
    coordinate word exterior (p.1.val, nextPort p.2) = p.cut.cut.stop p.2 := by
  rcases BoundaryCut.cases_port p.2 with eq | eq | eq <;> rw [eq] <;> rfl

private theorem WallSegment.port_foot {trace : Trace caps root child}
    {a b : Slot (.node root child)} {above : Bool} {x : Nat}
    (wall : WallSegment trace a b above x) (p : TreePort (.node root child))
    (atPort : a = .port p ∨ b = .port p) :
    let left := coordinate word exterior (trace.segment wall.index).1
    let right := coordinate word exterior (trace.segment wall.index).2
    p.cut.cut.OnCut left ∨ p.cut.cut.OnCut right := by
  have startOn : p.cut.cut.OnCut (coordinate word exterior (p.1.val, p.2)) :=
    BoundaryCut.JoinedByWalls.start_onCut p.cut.cut p.2
  have stopOn : p.cut.cut.OnCut (coordinate word exterior (p.1.val, nextPort p.2)) := by
    rw [port_stop_coordinate p]
    exact BoundaryCut.JoinedByWalls.stop_onCut p.cut.cut p.2
  dsimp only
  rcases atPort with atLeft | atRight
  · have eq := wall.left p atLeft
    cases above
    · exact Or.inr (by rw [show (trace.segment wall.index).2 = _ from eq]; exact stopOn)
    · exact Or.inl (by rw [show (trace.segment wall.index).1 = _ from eq]; exact startOn)
  · have eq := wall.right p atRight
    cases above
    · exact Or.inl (by rw [show (trace.segment wall.index).1 = _ from eq]; exact startOn)
    · exact Or.inr (by rw [show (trace.segment wall.index).2 = _ from eq]; exact stopOn)

private theorem strictly_inside_iff_at_foot {x y z lo hi f : Nat}
    (covers : lo ≤ z ∧ z < hi) (notX : ¬ (lo ≤ x ∧ x < hi)) (notY : ¬ (lo ≤ y ∧ y < hi))
    (foot : f = lo ∨ f = hi) (awayX : f ≠ x) (awayY : f ≠ y) :
    (x < z ∧ z < y) ↔ (x < f ∧ f < y) := by
  omega

private theorem WallSegment.inside_of_port {trace : Trace caps root child}
    {a b : Slot (.node root child)} {above : Bool} {z x y : Nat} {p : TreePort (.node root child)}
    (wall : WallSegment trace a b above z) (atPort : a = .port p ∨ b = .port p)
    (xy : x ≤ y)
    (notX : ¬ trace.Covers wall.index x) (notY : ¬ trace.Covers wall.index y)
    (side : (∀ f, p.cut.cut.OnCut f → x < f ∧ f < y) ∨
      (∀ f, p.cut.cut.OnCut f → f < x ∨ y < f)) :
    (x < z ∧ z < y) ↔ x < p.cut.contacts.station ∧ p.cut.contacts.station < y := by
  let lo := coordinate word exterior (trace.segment wall.index).1
  let hi := coordinate word exterior (trace.segment wall.index).2
  have onStation : p.cut.cut.OnCut p.cut.contacts.station :=
    (OpenCut.endpoints p.cut.cut_eq).mpr (Or.inl rfl)
  have witness : ∃ f, p.cut.cut.OnCut f ∧ (f = lo ∨ f = hi) := by
    rcases wall.port_foot p atPort with start | stop
    · exact ⟨lo, start, Or.inl rfl⟩
    · exact ⟨hi, stop, Or.inr rfl⟩
  obtain ⟨f, onFoot, onEnd⟩ := witness
  rcases side with inside | outside
  · have h := inside f onFoot
    have iff := strictly_inside_iff_at_foot wall.covers notX notY onEnd h.1.ne.symm h.2.ne
    exact iff.trans (iff_of_true h (inside _ onStation))
  · have h := outside f onFoot
    have iff := strictly_inside_iff_at_foot wall.covers notX notY onEnd (by omega) (by omega)
    have station := outside _ onStation
    exact iff.trans (iff_of_false (by omega) (by omega))

private theorem Linked.strip_of_two_ports {a b : TreePort (.node root child)}
    (linked : Linked (.port a) (.port b)) (direction : a.openedMouth.rightward = true)
    (lower : a.openedMouth.lower.isSome = true) : a.Strip b := by
  cases linked with
  | strip strip => exact strip
  | opening slit _ => simp [slit.no_lower] at lower
  | openingBack _ tip => simp [tip.fields.1] at direction

private theorem TreePort.Finite.wall_side {p : TreePort (.node root child)} {turn : Turn word}
    (cap : p.Finite turn) {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    ∃ tip : Nat, ∀ (above : Bool) {g h : Fin (word.length + 1)},
      p.openedMouth.wallGap above = some g → turn.innerMouth.wallGap above = some h →
      runNumber word g.val = runNumber word h.val →
      ∀ {j : Fin word.length}, j ∈ sliceIndices word g h →
      let x := rayFaceCoordinate word origin above j
      if above = p.openedMouth.rightward then x < tip else tip < x := by
  obtain ⟨tip, separates⟩ := finite_cap_separates_wall_letters p.cut p.2
    p.openedMouth_read cap.closes_at_inner cap.2.1 opened
  refine ⟨tip, ?_⟩
  intro above g h source target same j mem
  obtain ⟨lo, hi⟩ := (mem_sliceIndices g h j).mp mem
  have dir := congrArg (fun n : Nat => n % 2 == 0) (runNumber_sliceIndex_of_same_run same mem)
  change goingRight word j.val = goingRight word g.val at dir
  exact separates above source target j _ lo hi (by rw [dir])

private theorem IndexedMatch.walls_separated
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {link : FacingLink (.node root child)} (data : IndexedMatch link)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    ∃ topFirst : Bool, ∀ {i j : Fin word.length},
      i ∈ data.wallIndices false → j ∈ data.wallIndices true →
      let x := rayFaceCoordinate word origin false i
      let y := rayFaceCoordinate word origin true j
      if topFirst then x < y else y < x := by
  rcases link with ⟨⟨a, b⟩, linked, direction⟩
  cases linked with
  | @strip a b checked =>
    classical
    by_cases populated : ∃ i j, i ∈ data.wallIndices false ∧ j ∈ data.wallIndices true
    · obtain ⟨i₀, j₀, hi, hj⟩ := populated
      obtain ⟨top₀⟩ := data.wall_segment valid trace opened false hi
      obtain ⟨bottom₀⟩ := data.wall_segment valid trace opened true hj
      have topDepart : (trace.segment top₀.index).1 = (b.1.val, b.2) := top₀.right b rfl
      have bottomDepart : (trace.segment bottom₀.index).1 = (a.1.val, a.2) := bottom₀.left a rfl
      have distinct : top₀.index ≠ bottom₀.index := by
        intro eq
        have same : b.1.val = a.1.val := congrArg Prod.fst (topDepart.symm.trans (eq ▸ bottomDepart))
        have out := checked.2.out
        change (separation (Prepared.all word exterior).get).portOf a.1.val b.1.val = some a.2 at out
        rw [same, (separation (Prepared.all word exterior).get).noSelf] at out
        contradiction
      refine ⟨decide (top₀.index < bottom₀.index), ?_⟩
      intro i j hm hn
      obtain ⟨top⟩ := data.wall_segment valid trace opened false hm
      obtain ⟨bottom⟩ := data.wall_segment valid trace opened true hn
      have topPos := top.same_departure top₀ ((show (trace.segment top.index).1 = _ from top.right b rfl).trans
        topDepart.symm)
      have bottomPos := bottom.same_departure bottom₀
        ((show (trace.segment bottom.index).1 = _ from bottom.left a rfl).trans bottomDepart.symm)
      rcases lt_or_gt_of_ne distinct with forward | backward
      · simp only [forward, decide_true, ↓reduceIte]
        exact Trace.cover_order (topPos.symm ▸ bottomPos.symm ▸ forward) top.covers bottom.covers
      · simp only [not_lt_of_gt backward, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Trace.cover_order (topPos.symm ▸ bottomPos.symm ▸ backward) bottom.covers top.covers
    · exact ⟨true, fun hi hj => (populated ⟨_, _, hi, hj⟩).elim⟩
  | @cap p turn checked =>
    obtain ⟨tip, side⟩ := checked.wall_side opened
    refine ⟨!p.openedMouth.rightward, ?_⟩
    intro i j hi hj
    have top := side false data.topLeft data.topRight (runSlice_span data.readTop).1 hi
    have bottom := side true data.bottomLeft data.bottomRight (runSlice_span data.readBottom).1 hj
    cases dir : p.openedMouth.rightward
    · exact (show rayFaceCoordinate word origin false i < tip from by simpa [dir] using top).trans
        (show tip < rayFaceCoordinate word origin true j from by simpa [dir] using bottom)
    · exact (show rayFaceCoordinate word origin true j < tip from by simpa [dir] using bottom).trans
        (show tip < rayFaceCoordinate word origin false i from by simpa [dir] using top)
  | @capBack p turn checked =>
    obtain ⟨tip, side⟩ := checked.wall_side opened
    refine ⟨!p.openedMouth.rightward, ?_⟩
    intro i j hi hj
    change i ∈ sliceIndices word data.tl data.tr at hi
    change j ∈ sliceIndices word data.bl data.br at hj
    have top := side false data.topRight data.topLeft (runSlice_span data.readTop).1.symm
      (sliceIndices_comm word data.tl data.tr ▸ hi)
    have bottom := side true data.bottomRight data.bottomLeft (runSlice_span data.readBottom).1.symm
      (sliceIndices_comm word data.bl data.br ▸ hj)
    cases dir : p.openedMouth.rightward
    · exact (show rayFaceCoordinate word origin false i < tip from by simpa [dir] using top).trans
        (show tip < rayFaceCoordinate word origin true j from by simpa [dir] using bottom)
    · exact (show rayFaceCoordinate word origin true j < tip from by simpa [dir] using bottom).trans
        (show tip < rayFaceCoordinate word origin false i from by simpa [dir] using top)
  | opening lower _ =>
    have bottom := data.bottomLeft
    change _ = some _ at bottom
    simp [Slot.mouth, lower.no_lower] at bottom
  | openingBack _ tip =>
    change (Slot.port _).mouth.rightward = true at direction
    simp [Slot.mouth, tip.fields.1] at direction
  | start _ => have bad := data.topLeft; simp [Slot.mouth] at bad
  | startBack _ => have bad := data.topRight; simp [Slot.mouth] at bad
  | finish _ => have bad := data.topRight; simp [Slot.mouth] at bad
  | finishBack _ => have bad := data.topLeft; simp [Slot.mouth] at bad

private theorem WallSegment.chord_side {trace : Trace caps root child}
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    {link : FacingLink (.node root child)} {x y : Nat}
    (top : WallSegment trace link.left link.right false x)
    (bottom : WallSegment trace link.left link.right true y)
    (finite : link.left.mouth.lower.isSome = true)
    (offX : ∀ v : Prepared word exterior, ¬ v.cut.OnCut x)
    (offY : ∀ v : Prepared word exterior, ¬ v.cut.OnCut y)
    (p : TreePort (.node root child)) :
    (∀ f, p.cut.cut.OnCut f → min x y < f ∧ f < max x y) ∨
    (∀ f, p.cut.cut.OnCut f → f < min x y ∨ max x y < f) := by
  by_cases same : top.index = bottom.index
  · right
    intro f onFoot
    have differentX : f ≠ x := fun eq => offX p.cut (eq ▸ onFoot)
    have differentY : f ≠ y := fun eq => offY p.cut (eq ▸ onFoot)
    have depart : (trace.segment top.index).1 ∈ trace.beforeLast := by
      simpa only [Trace.segment, Trace.visits, List.getElem_append_left top.index.isLt] using
        (List.getElem_mem (l := trace.beforeLast) top.index.isLt)
    have regular : (trace.segment top.index).1 ≠ (root, 2) := fun eq =>
      List.disjoint_left.mp trace.distinct.disjoint depart (List.mem_singleton.mpr eq)
    have empty := (step_interval caps valid (trace.segment_step top.index) regular).2.2 p.1.property onFoot
    have coversY : trace.Covers top.index y := same.symm ▸ bottom.covers
    have lo := le_min top.covers.1 coversY.1
    have hi := max_lt top.covers.2 coversY.2
    omega
  by_cases separate : x = y
  · right
    intro f onFoot
    have notX : f ≠ x := fun eq => offX p.cut (eq ▸ onFoot)
    omega
  have ports : ∃ v u, link.left = Slot.port v ∧ link.right = Slot.port u := by
    rcases top.atSlot with tl | tr <;> rcases bottom.atSlot with bl | br
    · exact (same (top.same_port bottom (Slot.port.inj (tl.symm.trans bl)))).elim
    · exact ⟨_, _, tl, br⟩
    · exact ⟨_, _, bl, tr⟩
    · exact (same (top.same_port bottom (Slot.port.inj (tr.symm.trans br)))).elim
  obtain ⟨v, u, vl, ur⟩ := ports
  have joined : Linked (.port v) (.port u) := by
    have h := link.property.1
    change Linked link.left link.right at h
    rwa [vl, ur] at h
  have dir : v.openedMouth.rightward = true := by
    have h := link.property.2
    change link.left.mouth.rightward = true at h
    rwa [vl] at h
  have atLower := finite
  rw [vl] at atLower
  have strip := joined.strip_of_two_ports dir atLower
  have topDepart : (trace.segment top.index).1 = (u.1.val, u.2) := top.right u ur
  have topArrival : (trace.segment top.index).2 = (v.1.val, nextPort v.2) := top.left v vl
  have bottomDepart : (trace.segment bottom.index).1 = (v.1.val, v.2) := bottom.left v vl
  have bottomArrival : (trace.segment bottom.index).2 = (u.1.val, nextPort u.2) := bottom.right u ur
  have topBounds := top.covers
  have bottomBounds := bottom.covers
  rw [Trace.Covers, topDepart, topArrival, port_stop_coordinate v] at topBounds
  rw [Trace.Covers, bottomDepart, bottomArrival, port_stop_coordinate u] at bottomBounds
  have topStart : u.cut.cut.start u.2 < x := lt_of_le_of_ne topBounds.1 fun eq =>
    offX u.cut (eq ▸ BoundaryCut.JoinedByWalls.start_onCut u.cut.cut u.2)
  have bottomStart : v.cut.cut.start v.2 < y := lt_of_le_of_ne bottomBounds.1 fun eq =>
    offY v.cut (eq ▸ BoundaryCut.JoinedByWalls.start_onCut v.cut.cut v.2)
  rcases lt_or_gt_of_ne separate with xy | yx
  · rw [min_eq_left xy.le, max_eq_right xy.le]
    exact accepted_connection_chord_separates_cuts caps valid u.1.property v.1.property p.1.property
      strip.2.symm (p := u.2) (q := v.2) xy topStart topBounds.2 bottomStart bottomBounds.2
  · rw [min_eq_right yx.le, max_eq_left yx.le]
    exact accepted_connection_chord_separates_cuts caps valid v.1.property u.1.property p.1.property
      strip.2 (p := v.2) (q := u.2) yx bottomStart bottomBounds.2 topStart topBounds.2

/-- Both sides of any checked ray chord contain whole cuts. This also
applies to chords inside a cap. -/
theorem IndexedMatch.chord_separates_cuts
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {link : FacingLink (.node root child)} (data : IndexedMatch link)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {i j : Fin word.length} (matchIJ : data.matching.Matches i j) (p : TreePort (.node root child)) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true j
    (∀ f, p.cut.cut.OnCut f → min x y < f ∧ f < max x y) ∨
    (∀ f, p.cut.cut.OnCut f → f < min x y ∨ max x y < f) := by
  obtain ⟨top⟩ := data.wall_segment valid trace opened false (List.of_mem_zip matchIJ).1
  obtain ⟨bottom⟩ := data.wall_segment valid trace opened true
    (data.matching.fromBottom.subset (List.of_mem_zip matchIJ).2)
  obtain ⟨_, topRay, bottomRay⟩ := data.rays matchIJ
  exact top.chord_side valid bottom (by simp [data.bottomLeft])
    (fun v => ray_coordinate_off_cut v opened (j := i) (by simp [topRay]) _)
    (fun v => ray_coordinate_off_cut v opened (j := j) (by simp [bottomRay]) _) p

/-- Between the two boundary faces of a selected ray pair, either both
faces of a pair in a different gap occur or neither does. -/
theorem IndexedMatch.distinct_gaps_nonalternating
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child)
    {a b : FacingLink (.node root child)} (first : IndexedMatch a) (second : IndexedMatch b)
    (different : a ≠ b) {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {i j k l : Fin word.length} (ij : first.matching.Matches i j) (kl : second.matching.Matches k l) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true j
    let z := rayFaceCoordinate word origin false k
    let w := rayFaceCoordinate word origin true l
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  obtain ⟨aTop⟩ := first.wall_segment valid trace opened false (List.of_mem_zip ij).1
  obtain ⟨aBottom⟩ := first.wall_segment valid trace opened true
    (first.matching.fromBottom.subset (List.of_mem_zip ij).2)
  obtain ⟨bTop⟩ := second.wall_segment valid trace opened false (List.of_mem_zip kl).1
  obtain ⟨bBottom⟩ := second.wall_segment valid trace opened true
    (second.matching.fromBottom.subset (List.of_mem_zip kl).2)
  intro x y z w
  have side := first.chord_separates_cuts valid trace opened ij bTop.port
  change (∀ f, bTop.port.cut.cut.OnCut f → min x y < f ∧ f < max x y) ∨
    (∀ f, bTop.port.cut.cut.OnCut f → f < min x y ∨ max x y < f) at side
  have xTop := aTop.not_in_other_gap valid bTop different (rayFace_beforeEnd opened false i)
  have yTop := aBottom.not_in_other_gap valid bTop different (rayFace_beforeEnd opened true j)
  have xBottom := aTop.not_in_other_gap valid bBottom different (rayFace_beforeEnd opened false i)
  have yBottom := aBottom.not_in_other_gap valid bBottom different (rayFace_beforeEnd opened true j)
  rcases le_total x y with order | order
  · rw [min_eq_left order, max_eq_right order] at side ⊢
    exact (bTop.inside_of_port bTop.atSlot order xTop yTop side).trans
      (bBottom.inside_of_port bTop.atSlot order xBottom yBottom side).symm
  · rw [min_eq_right order, max_eq_left order] at side ⊢
    exact (bTop.inside_of_port bTop.atSlot order yTop xTop side).trans
      (bBottom.inside_of_port bTop.atSlot order yBottom xBottom side).symm

/-- The selected ray chords within a single gap are nested in the
opened boundary order. -/
theorem IndexedMatch.same_gap_nonalternating
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) {link : FacingLink (.node root child)} (data : IndexedMatch link)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {i j k l : Fin word.length} (ij : data.matching.Matches i j) (kl : data.matching.Matches k l) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true j
    let z := rayFaceCoordinate word origin false k
    let w := rayFaceCoordinate word origin true l
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  intro x y z w
  obtain ⟨topFirst, order⟩ := data.walls_separated valid trace opened
  obtain ⟨hi, hj⟩ := List.of_mem_zip ij
  obtain ⟨hk, hl⟩ := List.of_mem_zip kl
  have first := order hi (data.matching.fromBottom.subset hj)
  have second := order hk (data.matching.fromBottom.subset hl)
  change (if topFirst then x < y else y < x) at first
  change (if topFirst then z < w else w < z) at second
  rcases lt_trichotomy (sliceOrdinal word data.tl data.tr i) (sliceOrdinal word data.tl data.tr k) with
    forward | same | backward
  · have reversed : z < x ∧ y < w := data.paired_boundary_order opened ij kl forward
    cases topFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at first second <;> omega
  · have sameIndex := (sliceOrdinal_involutive word data.tl data.tr).injective same
    subst k
    have sameBelow := data.matching.unique_lower ij kl
    subst l
    change (min x y < x ∧ x < max x y) ↔ (min x y < y ∧ y < max x y)
    omega
  · have reversed : x < z ∧ w < y := data.paired_boundary_order opened kl ij backward
    cases topFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at first second <;> omega

/-- All chosen ray chords of an accepted tree are nonalternating. -/
theorem FiniteLink.pairs_nonalternating
    (valid : ValidTree (searchOracles word exterior caps) (.node root child))
    (trace : Trace caps root child) (a b : FiniteLink (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {i j k l : Fin word.length}
    (ij : (a.indexedMatch valid).matching.Matches i j) (kl : (b.indexedMatch valid).matching.Matches k l) :
    let x := rayFaceCoordinate word origin false i
    let y := rayFaceCoordinate word origin true j
    let z := rayFaceCoordinate word origin false k
    let w := rayFaceCoordinate word origin true l
    (min x y < z ∧ z < max x y) ↔ (min x y < w ∧ w < max x y) := by
  by_cases same : a.val = b.val
  · have eq : a = b := Subtype.ext same
    subst b
    exact (a.indexedMatch valid).same_gap_nonalternating valid trace opened ij kl
  · exact (a.indexedMatch valid).distinct_gaps_nonalternating valid trace (b.indexedMatch valid) same opened ij kl

end MapFolding.GluingCandidate.AcceptedGap
