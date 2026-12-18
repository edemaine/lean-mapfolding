import MapFolding.BoundaryCaps
import MapFolding.AcceptedBalance
import MapFolding.SearchCost

/-! The two finite walls of an inactive trace segment. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

/-- The opened boundary coordinate of an inner turn face. -/
def turnCoordinate (word : List Junction) (origin : Nat) (j : Fin word.length) : Nat :=
  rotated (centerlineEnd word) origin (letterCode word j (innerTurnFace word j))

include opened in
private theorem turnCoordinate_bounds (j : Fin word.length) :
    (1 ≤ turnCoordinate word origin j ∧ turnCoordinate word origin j ≤ centerlineEnd word) ∧
      turnCoordinate word origin j % 2 = 1 := by
  have index := j.isLt
  have raw (face : Bool) : letterCode word j face < centerlineEnd word ∧ letterCode word j face % 2 = 0 := by
    cases face <;> simp [letterCode, onFace, centerlineEnd] <;> omega
  have ⟨bound, even⟩ := raw (innerTurnFace word j)
  have ⟨originBound, originEven⟩ := stationOnBoundary_bounds opened
  refine ⟨rotated_bounds originBound bound, ?_⟩
  unfold turnCoordinate rotated centerlineEnd at *
  split <;> omega

private theorem wall_direction_at_turn {s : Visit word exterior} {z : Nat}
    (sMem : s ∈ trace.visits) (footBounds : 1 ≤ coordinate word exterior s ∧
      coordinate word exterior s ≤ centerlineEnd word)
    (turnBounds : 1 ≤ z ∧ z ≤ centerlineEnd word) (above : Bool)
    (faces : ∀ (g : Fin (word.length + 1)) (face : Bool),
      (coordinate word exterior s ≤ openedGapCode word origin g face ∧ openedGapCode word origin g face ≤ z) ∨
      (z ≤ openedGapCode word origin g face ∧ openedGapCode word origin g face ≤ coordinate word exterior s) →
      face = above)
    (i : Fin (trace.boundarySize - 1))
    (onWall : (compressedFoot trace s ≤ i.val ∧ i.val < trace.refineCode z) ∨
      (trace.refineCode z ≤ i.val ∧ i.val < compressedFoot trace s)) :
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  rcases onWall with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have low := (compressedFoot_bounds sMem).1.trans lo
    have high := hi.trans_le (trace.refineCode_strictMono.monotone (Nat.le_succ _))
    exact centerline_wall_direction valid opened above (fun g face a b => faces g face (Or.inl ⟨a, b⟩))
      i ((trace.refineCode_strictMono.monotone footBounds.1).trans low)
      (hi.trans_le (trace.refineCode_strictMono.monotone (Nat.le_succ_of_le turnBounds.2)))
      low high (fun _ => hi)
  · have high := hi.trans (compressedFoot_bounds sMem).2
    apply centerline_wall_direction valid opened above (fun g face a b => faces g face (Or.inr ⟨a, b⟩))
      i ((trace.refineCode_strictMono.monotone turnBounds.1).trans lo)
      (high.trans_le (trace.refineCode_strictMono.monotone (Nat.succ_le_succ footBounds.2))) lo high
    intro odd
    have station := odd_centerline_foot_is_station opened s footBounds.2 odd
    change i.val < compressBoundaryCode trace (trace.refinedFoot s) at hi
    rwa [compressBoundaryCode_stationFoot opened station sMem] at hi

/-- The direction along either finite wall of a checked cap persists up
to the inner face of its terminal turn. -/
theorem finite_cap_wall_direction {v : TreePort (.node root child)} {cap : Mouth word.length}
    (closed : finiteCap word v.openedMouth = some cap)
    (checked : checkFiniteCap word v.cut.state (v.cut.port v.2) = true)
    {turn : Fin word.length} (turnKind : word[turn.val] = .east ∨ word[turn.val] = .west)
    (above : Bool) {g h : Fin (word.length + 1)}
    (source : v.openedMouth.wallGap above = some g) (target : cap.wallGap above = some h)
    (rawTarget : rawWallPosition h cap.rightward true above = letterCode word turn (innerTurnFace word turn))
    (i : Fin (trace.boundarySize - 1)) :
    let s := wallVisit v.1.val v.2 v.openedMouth.rightward above
    let tip := trace.refineCode (turnCoordinate word origin turn)
    (compressedFoot trace s ≤ i.val ∧ i.val < tip) ∨ (tip ≤ i.val ∧ i.val < compressedFoot trace s) →
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  intro s tip onWall
  have read := v.openedMouth_read
  have orient := accepted_cut_orientation caps valid v.1.val v.1.property
  have sMem : s ∈ trace.visits := (trace.covers _).mpr v.1.property
  have foot := wallVisit_coordinate read orient above
  change coordinate word exterior s = v.cut.contacts.wallFoot (v.cut.port v.2) above at foot
  have footInfo := wallVisit_finite_code opened read orient above source
  have tipInfo := turnCoordinate_bounds opened turn
  apply wall_direction_at_turn valid opened sMem footInfo.1 tipInfo.1 above ?_ i onWall
  intro gap face inside
  let code := openedGapCode word origin gap face
  let z := turnCoordinate word origin turn
  change (coordinate word exterior s ≤ code ∧ code ≤ z) ∨
    (z ≤ code ∧ code ≤ coordinate word exterior s) at inside
  have even : code % 2 = 0 := openedGapCode_even opened gap face
  have tipNe : code ≠ z := fun eq => by rw [eq, tipInfo.2] at even; contradiction
  by_cases atFoot : code = coordinate word exterior s
  · exact openedGapCode_same_face opened (atFoot.trans (footInfo.2 (atFoot ▸ even)))
  · have within : code ∈ Set.uIoo (coordinate word exterior s) z := by
      rcases inside with ⟨left, right⟩ | ⟨left, right⟩
      · exact Set.Ioo_subset_uIoo ⟨lt_of_le_of_ne left (Ne.symm atFoot), lt_of_le_of_ne right tipNe⟩
      · rw [Set.uIoo_comm]
        exact Set.Ioo_subset_uIoo ⟨lt_of_le_of_ne left tipNe.symm, lt_of_le_of_ne right atFoot⟩
    rw [foot] at within
    exact (finite_cap_wall_half v.cut v.2 read closed checked opened above source target turnKind rawTarget).2.2.2
      gap face within

/-- A checked finite cap has two opposed wall intervals, separated by
the refined code of its terminal turn. -/
theorem finite_cap_directions {v : TreePort (.node root child)} {cap : Mouth word.length}
    (closed : finiteCap word v.openedMouth = some cap)
    (checked : checkFiniteCap word v.cut.state (v.cut.port v.2) = true)
    {g : Fin (word.length + 1)} (atTop : v.openedMouth.upper = some g) :
    ∃ turn : Turn word, (runEnd word g v.openedMouth.rightward).station.val = turn.val.val + 1 ∧
      let a := compressedFoot trace (v.1.val, v.2)
      let b := trace.refineCode (turnCoordinate word origin turn.val)
      let d := compressedFoot trace (v.1.val, nextPort v.2)
      let pages := compressedBoundaryArrangement (trace := trace) valid opened
      a < b ∧ b < d ∧
        (∀ i : Fin (trace.boundarySize - 1), a ≤ i.val → i.val < b →
          PerimeterEastDart valid opened (pages.regularDart i (!v.openedMouth.rightward))) ∧
        (∀ i : Fin (trace.boundarySize - 1), b ≤ i.val → i.val < d →
          PerimeterEastDart valid opened (pages.regularDart i v.openedMouth.rightward)) := by
  have read := v.openedMouth_read
  have orient := accepted_cut_orientation caps valid v.1.val v.1.property
  obtain ⟨turn, kind, station, _, wall⟩ := finiteCap_inner_wallCode closed atTop
  obtain ⟨other, otherStation, before, after, _⟩ :=
    finite_cap_covers_terminal_turn v.cut v.2 orient read closed atTop checked opened
  have sameTurn : other = turn := Fin.ext (Nat.succ.inj (otherStation.symm.trans station))
  subst other
  refine ⟨⟨turn, kind⟩, station, ?_, ?_, ?_, ?_⟩
  · let s : Visit word exterior := (v.1.val, v.2)
    have mem : s ∈ trace.visits := (trace.covers _).mpr v.1.property
    exact (compressBoundaryCode_le trace _).trans_lt (trace.refinedFoot_lt_refineCode mem before)
  · let s : Visit word exterior := (v.1.val, nextPort v.2)
    have mem : s ∈ trace.visits := (trace.covers _).mpr v.1.property
    have afterFoot : turnCoordinate word origin turn < coordinate word exterior s :=
      after.trans_eq (cap_arrival_coordinate v.1.val v.2).symm
    exact (trace.refineCode_strictMono afterFoot).trans_le (compressedFoot_bounds mem).1
  · intro i lo hi
    let side := v.openedMouth.rightward
    obtain ⟨endGap, atEnd, raw⟩ := wall side
    obtain ⟨_, lower, top, bottom, _⟩ := finiteCap_target closed
    obtain ⟨startGap, atStart⟩ : ∃ x, v.openedMouth.wallGap side = some x := by
      cases dir : v.openedMouth.rightward
      · exact ⟨_, by simpa [side, dir, Mouth.wallGap] using top⟩
      · exact ⟨lower, by simpa [side, dir, Mouth.wallGap] using bottom⟩
    apply finite_cap_wall_direction valid opened closed checked kind side atStart atEnd raw i
    exact Or.inl ⟨by simpa [wallVisit, side] using lo, hi⟩
  · intro i lo hi
    let side := !v.openedMouth.rightward
    obtain ⟨endGap, atEnd, raw⟩ := wall side
    obtain ⟨_, lower, top, bottom, _⟩ := finiteCap_target closed
    obtain ⟨startGap, atStart⟩ : ∃ x, v.openedMouth.wallGap side = some x := by
      cases dir : v.openedMouth.rightward
      · exact ⟨lower, by simpa [side, dir, Mouth.wallGap] using bottom⟩
      · exact ⟨_, by simpa [side, dir, Mouth.wallGap] using top⟩
    have distinct : side ≠ v.openedMouth.rightward := by
      cases dir : v.openedMouth.rightward <;> simp [side, dir]
    simpa only [side, Bool.not_not] using
      (finite_cap_wall_direction (trace := trace) valid opened closed checked kind side atStart atEnd raw i
        (Or.inr ⟨lo, by simpa only [wallVisit, ite_eq_right distinct] using hi⟩))

include opened in
theorem finite_cap_ray_side {v : TreePort (.node root child)} {cap : Mouth word.length}
    (closed : finiteCap word v.openedMouth = some cap)
    (checked : checkFiniteCap word v.cut.state (v.cut.port v.2) = true)
    {top : Fin (word.length + 1)} (atTop : v.openedMouth.upper = some top)
    {turn : Fin word.length}
    (atTurn : (runEnd word top v.openedMouth.rightward).station.val = turn.val + 1)
    (above : Bool) {g h : Fin (word.length + 1)}
    (source : v.openedMouth.wallGap above = some g) (target : cap.wallGap above = some h)
    (sameRun : runNumber word g.val = runNumber word h.val)
    {j : Fin word.length} (mem : j ∈ sliceIndices word g h) :
    let x := rayFaceCoordinate word origin above j
    let b := turnCoordinate word origin turn
    if above = v.openedMouth.rightward then x < b else b < x := by
  intro x b
  obtain ⟨other, kind, otherAtTurn, _, wall⟩ := finiteCap_inner_wallCode closed atTop
  have sameTurn : other = turn := Fin.ext (Nat.succ.inj (otherAtTurn.symm.trans atTurn))
  subst other
  obtain ⟨endpoint, atEndpoint, raw⟩ := wall above
  have sameEndpoint : endpoint = h := Option.some.inj (atEndpoint.symm.trans target)
  subst endpoint
  obtain ⟨order, _, inside, _⟩ :=
    finite_cap_wall_half v.cut v.2 v.openedMouth_read closed checked opened above source target kind raw
  obtain ⟨lo, hi⟩ := (mem_sliceIndices g h j).mp mem
  have dir := congrArg (fun n : Nat => n % 2 == 0) (runNumber_sliceIndex_of_same_run sameRun mem)
  change goingRight word j.val = goingRight word g.val at dir
  have place : x ∈ Set.uIoo (v.cut.contacts.wallFoot (v.cut.port v.2) above) b :=
    (inside j _).mpr ⟨lo, hi, by rw [dir]⟩
  change (if above = v.openedMouth.rightward then v.cut.contacts.wallFoot (v.cut.port v.2) above ≤ b
    else b ≤ v.cut.contacts.wallFoot (v.cut.port v.2) above) at order
  by_cases side : above = v.openedMouth.rightward
  · rw [ite_eq_left side] at order ⊢
    rw [Set.uIoo_of_le order] at place
    exact place.2
  · rw [ite_eq_right side] at order ⊢
    rw [Set.uIoo_comm, Set.uIoo_of_le order] at place
    exact place.1

include opened in
private theorem finite_cap_link_ray_side {v : TreePort (.node root child)} {turn : Turn word}
    (cap : v.Finite turn)
    {top : Fin (word.length + 1)} (atTop : v.openedMouth.upper = some top)
    (atTurn : (runEnd word top v.openedMouth.rightward).station.val = turn.val.val + 1)
    {link : FacingLink (.node root child)} (data : IndexedMatch link)
    (ends : (link.left = .port v ∧ link.right = .inner turn) ∨ (link.left = .inner turn ∧ link.right = .port v))
    (above : Bool) {j : Fin word.length} (mem : j ∈ data.wallIndices above) :
    let x := rayFaceCoordinate word origin above j
    let b := turnCoordinate word origin turn.val
    if above = v.openedMouth.rightward then x < b else b < x := by
  have topLeft := data.topLeft
  have topRight := data.topRight
  have bottomLeft := data.bottomLeft
  have bottomRight := data.bottomRight
  have topRun := (runSlice_span data.readTop).1
  have bottomRun := (runSlice_span data.readBottom).1
  rcases ends with ⟨left, right⟩ | ⟨left, right⟩ <;>
    rw [left] at topLeft bottomLeft <;> rw [right] at topRight bottomRight
  · cases above
    · exact finite_cap_ray_side opened cap.closes_at_inner cap.2.1 atTop atTurn false topLeft topRight topRun mem
    · exact finite_cap_ray_side opened cap.closes_at_inner cap.2.1 atTop atTurn true bottomLeft bottomRight bottomRun mem
  · cases above
    · exact finite_cap_ray_side opened cap.closes_at_inner cap.2.1 atTop atTurn false topRight topLeft topRun.symm
        (sliceIndices_comm word data.tl data.tr ▸ mem)
    · exact finite_cap_ray_side opened cap.closes_at_inner cap.2.1 atTop atTurn true bottomRight bottomLeft bottomRun.symm
        (sliceIndices_comm word data.bl data.br ▸ mem)

include opened in
private theorem inside_finite_cap_ray_crosses {v : TreePort (.node root child)} {turn : Turn word}
    (cap : v.Finite turn)
    {top : Fin (word.length + 1)} (atTop : v.openedMouth.upper = some top)
    (atTurn : (runEnd word top v.openedMouth.rightward).station.val = turn.val.val + 1)
    {k : Fin trace.beforeLast.length} (departure : (trace.segment k).1 = (v.1.val, v.2))
    {x y : Fin trace.boundarySize} (ray : InsideRayChord (origin := origin) valid x y) :
    let a := compressedFoot trace (trace.segment k).1
    let b := trace.refineCode (turnCoordinate word origin turn.val)
    let d := compressedFoot trace (trace.segment k).2
    ((a < x.val ∧ x.val < d) ∨ (a < y.val ∧ y.val < d)) →
    (a < x.val ∧ x.val < b) ∧ (b < y.val ∧ y.val < d) := by
  intro a b d hit
  obtain ⟨link, p, q, pair, atX, atY⟩ := ray
  let data := link.indexedMatch valid
  obtain ⟨z, interior, endpoint⟩ :
      ∃ z : Nat, (a < z ∧ z < d) ∧
        (trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z ∨
          trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z) :=
    hit.elim (fun h => ⟨x.val, h, Or.inl atX⟩) (fun h => ⟨y.val, h, Or.inr atY⟩)
  obtain ⟨above, place⟩ := ray_endpoint_side endpoint
  have upper : p ∈ data.wallIndices false := (List.of_mem_zip pair).1
  have lower : q ∈ data.wallIndices true := data.matching.fromBottom.subset (List.of_mem_zip pair).2
  have member : (if above then q else p) ∈ data.wallIndices above := by cases above <;> assumption
  have facing : ∃ other : FacingLink (.node root child),
      (other.left = .port v ∧ other.right = .inner turn) ∨ (other.left = .inner turn ∧ other.right = .port v) := by
    cases direction : v.openedMouth.rightward
    · have opposite := (finiteCap_inner_wallCode cap.closes_at_inner atTop)
      obtain ⟨_, _, _, dir, _⟩ := opposite
      have innerDirection : turn.innerMouth.rightward = true := by rw [dir, direction]; rfl
      exact ⟨⟨(.inner turn, .port v), .capBack cap, innerDirection⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(.port v, .inner turn), .cap cap, direction⟩, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨other, ends⟩ := facing
  have shares : other.left = .port v ∨ other.right = .port v :=
    ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have same := data.eq_of_ray_in_compressed_segment valid opened other above member departure shares
    (place ▸ interior.1) (place ▸ interior.2)
  have ends' : (link.val.left = .port v ∧ link.val.right = .inner turn) ∨
      (link.val.left = .inner turn ∧ link.val.right = .port v) := same.symm ▸ ends
  have within (side : Bool) {j : Fin word.length} (onWall : j ∈ data.wallIndices side) :
      a < trace.refineCode (rayFaceCoordinate word origin side j) ∧
        trace.refineCode (rayFaceCoordinate word origin side j) < d := by
    obtain ⟨wall, lo, hi⟩ := data.compressed_wall_segment (trace := trace) valid opened side onWall
    have port : wall.port = v := by
      rcases ends' with ⟨left, right⟩ | ⟨left, right⟩
      · rcases wall.atSlot with atLeft | atRight
        · exact Slot.port.inj (atLeft.symm.trans left)
        · cases atRight.symm.trans right
      · rcases wall.atSlot with atLeft | atRight
        · cases atLeft.symm.trans left
        · exact Slot.port.inj (atRight.symm.trans right)
    have first : (trace.segment wall.index).1 = (trace.segment k).1 :=
      wall.departure.trans ((congrArg (fun w : TreePort (.node root child) => (w.1.val, w.2)) port).trans departure.symm)
    have index : wall.index = k := by
      apply Fin.ext
      have ordinal := congrArg trace.footOrdinal first
      rwa [show trace.footOrdinal (trace.segment wall.index).1 = wall.index.val from trace.distinct.idxOf_getElem _ _,
        show trace.footOrdinal (trace.segment k).1 = k.val from trace.distinct.idxOf_getElem _ _] at ordinal
    rw [index] at lo hi
    exact ⟨lo, hi⟩
  have topInside := within false upper
  have bottomInside := within true lower
  have topSide := finite_cap_link_ray_side opened cap atTop atTurn data ends' false upper
  have bottomSide := finite_cap_link_ray_side opened cap atTop atTurn data ends' true lower
  cases dir : v.openedMouth.rightward
  · have before : rayFaceCoordinate word origin false p < turnCoordinate word origin turn.val := by
      simpa [dir] using topSide
    have after : turnCoordinate word origin turn.val < rayFaceCoordinate word origin true q := by
      simpa [dir] using bottomSide
    have order := (before.trans after).le
    rw [min_eq_left order] at atX
    rw [max_eq_right order] at atY
    exact ⟨⟨atX ▸ topInside.1, atX ▸ trace.refineCode_strictMono before⟩,
      ⟨atY ▸ trace.refineCode_strictMono after, atY ▸ bottomInside.2⟩⟩
  · have before : rayFaceCoordinate word origin true q < turnCoordinate word origin turn.val := by
      simpa [dir] using bottomSide
    have after : turnCoordinate word origin turn.val < rayFaceCoordinate word origin false p := by
      simpa [dir] using topSide
    have order := (before.trans after).le
    rw [min_eq_right order] at atX
    rw [max_eq_left order] at atY
    exact ⟨⟨atX ▸ bottomInside.1, atX ▸ trace.refineCode_strictMono before⟩,
      ⟨atY ▸ trace.refineCode_strictMono after, atY ▸ topInside.2⟩⟩

/-- In a cap, the cut chord closes the outside of the two walls. If every
ray in the cap joins their interiors, the two walls have paired slots. -/
theorem inside_cap_paired_slots {k : Fin trace.beforeLast.length} (tip : Fin trace.boundarySize)
    (sameCut : (trace.segment k).1.1 = (trace.segment k).2.1) :
    let a := compressedFootIndex valid (trace.segment k).1 (List.getElem_mem _)
    let d := compressedFootIndex valid (trace.segment k).2 (List.getElem_mem _)
    let page := (compressedBoundaryArrangement (trace := trace) valid opened).inside
    let same (i j : Nat) := ∀ {x y}, page.chord x y → (x.val ≤ i ∧ i < y.val ↔ x.val ≤ j ∧ j < y.val)
    a < tip → tip < d →
    (∀ {x y}, InsideRayChord (origin := origin) valid x y →
      ((a < x ∧ x < d) ∨ (a < y ∧ y < d)) → (a < x ∧ x < tip) ∧ (tip < y ∧ y < d)) →
    (∀ i, a.val ≤ i → i < tip.val → ∃ j, tip.val ≤ j ∧ j < d.val ∧ same i j) ∧
    (∀ j, tip.val ≤ j → j < d.val → ∃ i, a.val ≤ i ∧ i < tip.val ∧ same i j) := by
  intro a d page same lo hi rayCrosses
  have outer : page.chord a d := compressed_inside_cut_chord valid opened (List.getElem_mem _)
    (List.getElem_mem _) sameCut rfl rfl (lo.trans hi)
  have asRay {x y : Fin trace.boundarySize} (chord : page.chord x y)
      (interior : (a < x ∧ x < d) ∨ (a < y ∧ y < d)) :
      InsideRayChord (origin := origin) valid x y :=
    inside_chord_at_segment_interior valid opened chord k interior
  have noLeft : ¬ page.chord a tip := by
    intro chord
    have interior : (a < a ∧ a < d) ∨ (a < tip ∧ tip < d) := Or.inr ⟨lo, hi⟩
    exact (lt_irrefl a) (rayCrosses (asRay chord interior) interior).1.1
  have noRight : ¬ page.chord tip d := by
    intro chord
    have interior : (a < tip ∧ tip < d) ∨ (a < d ∧ d < d) := Or.inl ⟨lo, hi⟩
    exact (lt_irrefl tip) (rayCrosses (asRay chord interior) interior).1.2
  apply page.exists_paired_wall_slots lo le_rfl hi outer (Or.inl rfl) ?_ ?_ ?_
    ⟨noLeft, noLeft⟩ ⟨noRight, noRight⟩
  · intro x y chord hit
    have interior : (a < x ∧ x < d) ∨ (a < y ∧ y < d) := by
      rcases hit with ⟨left, right⟩ | ⟨left, right⟩ | ⟨left, right⟩ | ⟨left, right⟩
      · exact Or.inl ⟨left, right.trans hi⟩
      · exact Or.inr ⟨left, right.trans hi⟩
      · exact Or.inl ⟨lo.trans left, right⟩
      · exact Or.inr ⟨lo.trans left, right⟩
    exact rayCrosses (asRay chord interior) interior
  · intro x y z first second left right _ _ _ _
    have interior : a < x ∧ x < d := ⟨left, right.trans hi⟩
    exact (InsideRayChord.endpoints_eq valid opened (asRay first (Or.inl interior))
      (asRay second (Or.inl interior)) (Or.inl rfl)).2
  · intro x y z first second _ _ _ _ left right
    have interior : a < z ∧ z < d := ⟨lo.trans left, right⟩
    exact (InsideRayChord.endpoints_eq valid opened (asRay first (Or.inr interior))
      (asRay second (Or.inr interior)) (Or.inr rfl)).1

/-- Every inside slot on a finite cap has an opposed slot spanned by the
same chords. -/
theorem finite_cap_has_partner (v : TreePort (.node root child)) (inactive : v.cut.active v.2 = false)
    (checked : checkFiniteCap word v.cut.state (v.cut.port v.2) = true)
    (k : Fin trace.beforeLast.length)
    (segment : trace.segment k = ((v.1.val, v.2), (v.1.val, nextPort v.2)))
    (i : Fin (trace.boundarySize - 1)) (lo : compressedFoot trace (trace.segment k).1 ≤ i.val)
    (hi : i.val < compressedFoot trace (trace.segment k).2) :
    ∃ j, PerimeterChordPartner valid opened i j true := by
  cases closed : finiteCap word v.openedMouth with
  | none => simp [checkFiniteCap, v.openedMouth_read, closed] at checked
  | some mouth =>
    obtain ⟨g, _, top, _, _⟩ := finiteCap_target closed
    obtain ⟨turn, station, left, right, leftEast, rightEast⟩ :=
      finite_cap_directions (trace := trace) valid opened closed checked top
    have cap : v.Finite turn := ⟨inactive, checked, _, mouth, g, v.openedMouth_read, closed, top, station⟩
    let a := compressedFoot trace (trace.segment k).1
    let b := trace.refineCode (turnCoordinate word origin turn.val)
    let d := compressedFoot trace (trace.segment k).2
    have aEq : a = compressedFoot trace (v.1.val, v.2) := by dsimp only [a]; rw [segment]
    have dEq : d = compressedFoot trace (v.1.val, nextPort v.2) := by dsimp only [d]; rw [segment]
    rw [← aEq] at left leftEast
    rw [← dEq] at right rightEast
    change a < b at left
    change b < d at right
    have bound : d < trace.boundarySize :=
      (compressBoundaryCode_le trace _).trans_lt
        (trace.refinedFoot_lt_boundarySize valid (List.getElem_mem _))
    let tip : Fin trace.boundarySize := ⟨b, right.trans bound⟩
    have sameCut : (trace.segment k).1.1 = (trace.segment k).2.1 := by rw [segment]
    obtain ⟨leftPartners, rightPartners⟩ := inside_cap_paired_slots valid opened tip sameCut left right
      (fun ray hit => inside_finite_cap_ray_crosses valid opened cap top station (congrArg Prod.fst segment) ray hit)
    change a ≤ i.val at lo
    change i.val < d at hi
    by_cases side : i.val < b
    · obtain ⟨j, jLo, jHi, agree⟩ := leftPartners i.val lo side
      let partner : Fin (trace.boundarySize - 1) := ⟨j, by omega⟩
      have leftDart := leftEast i lo side
      have rightDart := rightEast partner jLo jHi
      refine ⟨partner, ?_, @agree⟩
      cases dir : v.openedMouth.rightward <;> rw [dir] at leftDart rightDart
      · exact Or.inl ⟨leftDart, rightDart⟩
      · exact Or.inr ⟨leftDart, rightDart⟩
    · obtain ⟨j, jLo, jHi, agree⟩ := rightPartners i.val (Nat.le_of_not_gt side) hi
      let partner : Fin (trace.boundarySize - 1) := ⟨j, by omega⟩
      have leftDart := leftEast partner jLo jHi
      have rightDart := rightEast i (Nat.le_of_not_gt side) hi
      refine ⟨partner, ?_, fun chord => (agree chord).symm⟩
      cases dir : v.openedMouth.rightward <;> rw [dir] at leftDart rightDart
      · exact Or.inr ⟨rightDart, leftDart⟩
      · exact Or.inl ⟨rightDart, leftDart⟩

/-- The perimeter order of every accepted gluing tree is acyclic. -/
theorem perimeter_acyclic : Relation.Acyclic (PerimeterLess (trace := trace) valid opened) :=
  perimeter_acyclic_of_finite_cap_partners valid opened (finite_cap_has_partner valid opened)

/-- The gluing search accepts exactly the words admitting a valid ray
diagram. -/
theorem solveWord_iff_diagram (w : List Junction) :
    solveWord w = true ↔ ∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  solveWord_iff_diagram_of_perimeter_acyclic fun _ _ _ accepted trace _ opened =>
    perimeter_acyclic (trace := trace) accepted opened

theorem solveWordCached_iff_diagram (w : List Junction) :
    solveWordCached w = true ↔
      ∃ runs : List RayDiagram.Run, RayDiagram.word runs = w ∧ RayDiagram.check runs = true := by
  rw [solveWordCached_eq, solveWord_iff_diagram]

/-- Acceptance is equivalent to a checked diagram with coordinates indexed
by the original word. The coordinates distinguish stations and run heights. -/
theorem solveWordCached_iff_indexed_diagram (w : List Junction) :
    solveWordCached w = true ↔
      ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
        RayDiagram.WordDrawingOrder x height ∧ Function.Injective height ∧
        (∀ {p q}, IsStation w p → x p = x q → p = q) ∧
        RayDiagram.check (RayDiagram.drawWord x height) = true := by
  rw [solveWordCached_eq]
  constructor
  · intro solved
    obtain ⟨_, root, child, accepted, ⟨trace⟩⟩ := AcceptedBoundary.trace_of_solveWord solved
    have contacts := ((Prepared.all w _).get root).contacts_eq
    obtain ⟨_, opened⟩ := stationOnBoundary_exists.mp
      (openStation_isStation (ExteriorCandidate.openContacts_station_eq contacts)).1
    have acyclic := rayClassBefore_acyclic_of_boundary accepted trace opened
      (boundaryLess_acyclic_of_perimeter accepted opened (perimeter_acyclic (trace := trace) accepted opened))
    obtain ⟨layout⟩ := exists_horizontalLayout acyclic
    obtain ⟨height, order, injective, checked⟩ := layout.exists_checked_coordinates
    exact ⟨layout.x, height, order, injective, fun hs eq => layout.separates_stations hs eq, checked⟩
  · rintro ⟨x, height, order, _, _, checked⟩
    rw [← RayDiagram.word_drawWord_of_order order]
    exact RayDiagram.solveWord_of_diagram checked

end MapFolding.GluingCandidate.AcceptedGap

namespace MapFolding.GluingCandidate

/-- Read the local junction labels of a two-row map and run the cached
gluing search if every junction is odd. -/
def solveAssignment {n : Nat} (mv : Assignment (n + 1)) : Bool :=
  (mv.junctions.map solveWordCached).getD false

theorem solveAssignment_iff_diagram {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔
      ∃ runs : List RayDiagram.Run, mv.junctions = some (RayDiagram.word runs) ∧ RayDiagram.check runs = true := by
  cases read : mv.junctions with
  | none => simp [solveAssignment, read]
  | some word =>
    simpa only [solveAssignment, read, Option.map_some, Option.getD_some, Option.some.injEq, eq_comm] using
      AcceptedGap.solveWordCached_iff_diagram word

end MapFolding.GluingCandidate
