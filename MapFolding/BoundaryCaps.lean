import MapFolding.BoundaryWallDirections
import MapFolding.BoundaryContraction

/-! Inside-page partners at the inactive ports of the boundary trace. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (HiddenTree.Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

theorem neutral_slot_at_closing_cap (ends : ExteriorEnds trace) (i : Fin (trace.boundarySize - 1))
    (lo : compressedFoot trace ends.lower ≤ i.val) (hi : i.val < compressedFoot trace ends.upper)
    (page : Bool) :
    PerimeterNeutralDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i page) := by
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  let a := perimeterDartIndex valid opened (pages.regularDart i false)
  let b := perimeterDartIndex valid opened (pages.regularDart i true)
  have atA : a.val = i.val := regular_perimeterDart_index valid opened i false
  have atB : b.val = i.val + 1 := regular_perimeterDart_index valid opened i true
  have next : a.val + 1 = b.val := by rw [atA, atB]
  change compressBoundaryCode trace (trace.refinedFoot ends.lower) ≤ i.val at lo
  change i.val < compressBoundaryCode trace (trace.refinedFoot ends.upper) at hi
  rw [(OnExteriorBoundary.contact ends.lower_contact).compress_eq opened valid] at lo
  rw [(OnExteriorBoundary.contact ends.upper_contact).compress_eq opened valid] at hi
  have neither (east : PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a) : False := by
    rcases (ends.oriented_edge_iff valid opened next).mp east with ⟨_, lower⟩ | ⟨upper, _⟩
    · rw [atB] at lower
      omega
    · rw [atA] at upper
      omega
  cases page
  · exact ⟨fun east => neither (Or.inl east.2), fun east => neither (Or.inr east.2)⟩
  · exact ⟨fun east => neither (Or.inr east.2), fun east => neither (Or.inl east.2)⟩

theorem neutral_slot_before_opening (ends : ExteriorEnds trace) (i : Fin (trace.boundarySize - 1))
    (hi : i.val < trace.refineCode 1) (page : Bool) :
    PerimeterNeutralDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i page) := by
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  let a := perimeterDartIndex valid opened (pages.regularDart i false)
  let b := perimeterDartIndex valid opened (pages.regularDart i true)
  have atA : a.val = i.val := regular_perimeterDart_index valid opened i false
  have atB : b.val = i.val + 1 := regular_perimeterDart_index valid opened i true
  have next : a.val + 1 = b.val := by rw [atA, atB]
  have neither (east : PerimeterEast trace origin a b ∨ PerimeterEast trace origin b a) : False := by
    rcases (ends.oriented_edge_iff valid opened next).mp east with ⟨start, _⟩ | ⟨upper, _⟩
    · exact hi.not_ge (atA ▸ start)
    · rw [atA] at upper
      have before : trace.refineCode 1 ≤ trace.openingSeam := trace.refineCode_strictMono.monotone (by omega)
      exact hi.not_ge (before.trans ((ends.upper_contact.beyond_seam opened).le.trans upper))
  cases page
  · exact ⟨fun east => neither (Or.inl east.2), fun east => neither (Or.inr east.2)⟩
  · exact ⟨fun east => neither (Or.inr east.2), fun east => neither (Or.inl east.2)⟩


theorem cap_arrival_coordinate (v : Fin (Prepared.all word exterior).length) (p : Fin 3) :
    coordinate word exterior (v, nextPort p) = ((Prepared.all word exterior).get v).cut.stop p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rfl

/-- The exterior caps at the opening and closing contain only neutral
perimeter slots. -/
theorem exterior_cap_slot_neutral (ends : ExteriorEnds trace) {v : Fin (Prepared.all word exterior).length} {p : Fin 3}
    (mem : (HiddenTree.Tree.node root child).Contains v)
    (inactive : (searchOracles word exterior caps).active v p = false)
    (top : ((Prepared.all word exterior).get v).candidate.gluing.topGap = none)
    (bottom : ((Prepared.all word exterior).get v).candidate.gluing.bottomGap = none)
    (kind : let a := (Prepared.all word exterior).get v
      a.port p = .opposite ∨ a.port p = .lower ∧ a.candidate.station = exterior)
    (i : Fin (trace.boundarySize - 1)) (page : Bool)
    (lo : compressedFoot trace (v, p) ≤ i.val) (hi : i.val < compressedFoot trace (v, nextPort p)) :
    PerimeterNeutralDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i page) := by
  let a := (Prepared.all word exterior).get v
  let s : Visit word exterior := (v, p)
  let t : Visit word exterior := (v, nextPort p)
  have tMem : t ∈ trace.visits := (trace.covers _).mpr mem
  by_cases atRoot : a.candidate.station = exterior
  · have orient := accepted_cut_orientation caps valid v mem
    have last : coordinate word exterior t ≤ 1 :=
      (cap_arrival_coordinate v p).trans_le (a.exterior_cap_at_opening_end p orient atRoot (kind.imp_right And.left))
    have bound : compressedFoot trace t ≤ trace.refineCode 1 := by
      rcases lt_or_eq_of_le last with early | equal
      · exact (compressBoundaryCode_le trace _).trans (trace.refinedFoot_lt_refineCode tMem early).le
      · have station := odd_centerline_foot_is_station opened t (by rw [equal]; unfold centerlineEnd; omega)
          (by rw [equal])
        change compressBoundaryCode trace (trace.refinedFoot t) ≤ trace.refineCode 1
        rw [compressBoundaryCode_stationFoot opened station tMem, equal]
    exact neutral_slot_before_opening valid opened ends i (hi.trans_le bound) page
  · have opposite : a.port p = .opposite := kind.resolve_right (fun h => atRoot h.2)
    have closingTop : ((Prepared.all word exterior).get ends.lower.1).candidate.gluing.topGap = none := by
      rw [ends.same_station]
      exact ends.upper_contact.unbounded
    have atClosing := accepted_unique_outer_extreme caps valid mem
      ((trace.covers _).mp ends.lower_contact.mem) atRoot ends.lower_contact.away top bottom
      closingTop ends.lower_contact.unbounded
    have topAfter := (ExteriorCandidate.openContacts_upper_last a.contacts_eq opened atRoot top).2.2
    have regular : s ≠ (root, 2) := by
      intro eq
      have rootIndex : v = root := congrArg Prod.fst eq
      apply atRoot
      change ((Prepared.all word exterior).get v).candidate.station = exterior
      rw [rootIndex]
      exact (accepted_root caps valid).1
    have advance := (step_interval caps valid (.cap mem inactive) regular).1
    have feet : coordinate word exterior s = a.contacts.lower ∧ coordinate word exterior t = a.contacts.upper := by
      rcases a.port_feet p with ⟨start, stop⟩ | ⟨start, stop⟩
      · simp only [opposite, OpenCut.portFeet] at start stop
        change a.cut.start p ≤ coordinate word exterior t at advance
        rw [cap_arrival_coordinate v p, start, stop] at advance
        exact (topAfter.not_ge advance).elim
      · simp only [opposite, OpenCut.portFeet] at start stop
        exact ⟨start, (cap_arrival_coordinate v p).trans stop⟩
    have atS : s = ends.lower := by
      apply Prod.ext atClosing
      have foot := ends.lower_contact.foot
      change coordinate word exterior ends.lower = ((Prepared.all word exterior).get ends.lower.1).contacts.lower at foot
      rw [← atClosing] at foot
      apply (Trace.coordinate_port_strictMono v).injective
      change coordinate word exterior s = coordinate word exterior (v, ends.lower.2)
      rw [feet.1, ← foot]
      exact congrArg (coordinate word exterior) (Prod.ext atClosing.symm rfl)
    have upperCut : v = ends.upper.1 := atClosing.trans ends.same_station
    have atT : t = ends.upper := by
      apply Prod.ext upperCut
      have foot := ends.upper_contact.foot
      change coordinate word exterior ends.upper = ((Prepared.all word exterior).get ends.upper.1).contacts.upper at foot
      rw [← upperCut] at foot
      apply (Trace.coordinate_port_strictMono v).injective
      change coordinate word exterior t = coordinate word exterior (v, ends.upper.2)
      rw [feet.2, ← foot]
      exact congrArg (coordinate word exterior) (Prod.ext upperCut.symm rfl)
    exact neutral_slot_at_closing_cap valid opened ends i (atS ▸ lo) (atT ▸ hi) page

private theorem rotated_before_slit {period left right raw : Nat} (leftBound : left < period)
    (rightLt : right < left) (rawBound : raw < period)
    (strict : rotated period left right < rotated period left raw) : right < raw ∧ raw < left := by
  unfold rotated at strict
  rw [ite_eq_left rightLt] at strict
  split at strict <;> omega

include opened in
private theorem opening_tip_gap_face {v : TreePort (.node root child)} (tip : v.OpeningTip)
    (oriented : v.cut.Oriented) {g : Fin (word.length + 1)} (face : Bool)
    (lo : v.cut.cut.start v.2 ≤ openedGapCode word origin g face) : face = false := by
  let period := centerlineEnd word
  have read := v.openedMouth_read
  obtain ⟨_, down, rays, incident, strip⟩ := opening_strip_read read tip.2
  obtain ⟨dir, _, top, atTop⟩ := opening_tip_fields read tip.2
  have span := (readStrip_wall_spans strip).1
  change WallSpan word (some down) v.openedMouth.upper at span
  rw [atTop] at span
  have start := (v.cut.oriented_mouth_bounds v.2 oriented read).1
  rw [dir] at start
  change v.cut.cut.start v.2 = v.cut.contacts.wallFoot (v.cut.port v.2) false at start
  rcases eq_or_lt_of_le lo with equal | strict
  · have first := wallVisit_finite_code opened read oriented false
      (show v.openedMouth.wallGap false = some top from atTop)
    have atStart := (wallVisit_coordinate read oriented false).trans (start.symm.trans equal)
    exact openedGapCode_same_face opened (atStart.symm.trans
      (first.2 (by rw [atStart]; exact openedGapCode_even opened g face)))
  · let left := rawWallPosition down true true false
    let right := rawWallPosition top false ((v.cut.port v.2).incidentWall false) false
    have leftMod : left % period = origin := by
      obtain ⟨position, station⟩ := incident_wall_position incident false
      change rawWallPosition down true true false % period = origin
      unfold rawWallPosition
      change wallPosition down true true = 2 * exterior.val at position
      rw [position]
      exact Option.some.inj (station.symm.trans opened)
    have code := v.cut.finite_foot_coordinate v.2 opened read false
      (show v.openedMouth.wallGap false = some top from atTop)
    rw [dir] at code
    change v.cut.contacts.wallFoot (v.cut.port v.2) false = rotated period origin (right % period) at code
    have away := (v.cut.opening_tip_bounds v.2 oriented tip.2).1
    have rightAfter := v.cut.wallFoot_above_opening v.2 false away
    have noOrigin : right % period ≠ origin := by
      intro same
      rw [code, same] at rightAfter
      simp [rotated] at rightAfter
    have rightBound : right ≤ period := rawWallPosition_bound _ _ _ _
    have leftBound : left ≤ period := rawWallPosition_bound _ _ _ _
    have order : right ≤ left := rawWallPosition_order span true ((v.cut.port v.2).incidentWall false) false
    have rightLt : right < left := lt_of_le_of_ne order (fun same => noOrigin (same.symm ▸ leftMod))
    have originBound : origin < period := (stationOnBoundary_bounds opened).1
    rw [rotated_mod_of_ne originBound rightBound noOrigin] at code
    rw [start, code] at strict
    let raw := gapOnBoundary word g face
    change rotated period origin right < rotated period origin raw at strict
    have rawBound : raw < period := (gapOnBoundary_bounds word g face).1
    have inside : raw ∈ Set.uIoo left right := by
      rw [Set.uIoo_comm]
      apply Set.Ioo_subset_uIoo
      by_cases endpoint : left = period
      · have zero : origin = 0 := by simpa [endpoint] using leftMod.symm
        rw [zero] at strict
        simp [rotated] at strict
        exact ⟨by omega, endpoint.symm ▸ rawBound⟩
      · have leftStrict : left < period := lt_of_le_of_ne leftBound endpoint
        have atOrigin : origin = left := by simpa only [Nat.mod_eq_of_lt leftStrict] using leftMod.symm
        rw [atOrigin] at strict
        exact rotated_before_slit leftStrict rightLt rawBound strict
    exact (rawWallPosition_gap_between span _ _ _ inside).2

private theorem opening_tip_directions {v : TreePort (.node root child)} (tip : v.OpeningTip) :
    let a := compressedFoot trace (v.1.val, v.2)
    let b := trace.openingSeam
    let d := compressedFoot trace (v.1.val, nextPort v.2)
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    a < b ∧ b < d ∧
      (∀ i : Fin (trace.boundarySize - 1), a ≤ i.val → i.val < b →
        PerimeterEastDart valid opened (pages.regularDart i true)) ∧
      (∀ i : Fin (trace.boundarySize - 1), b ≤ i.val → i.val < d →
        PerimeterEastDart valid opened (pages.regularDart i false)) := by
  intro a b d pages
  let s : Visit word exterior := (v.1.val, v.2)
  let t : Visit word exterior := (v.1.val, nextPort v.2)
  have sMem : s ∈ trace.visits := (trace.covers _).mpr v.1.property
  have tMem : t ∈ trace.visits := (trace.covers _).mpr v.1.property
  have orient := accepted_cut_orientation caps valid v.1.val v.1.property
  have read := v.openedMouth_read
  obtain ⟨dir, lower, g, upper⟩ := opening_tip_fields read tip.2
  obtain ⟨away, _, _, _⟩ := v.cut.opening_tip_bounds v.2 orient tip.2
  have firstWall : wallVisit v.1.val v.2 v.openedMouth.rightward false = s := by
    rw [dir]
    rfl
  have lastWall : wallVisit v.1.val v.2 v.openedMouth.rightward true = t := by
    rw [dir]
    rfl
  have first := (wallVisit_finite_code opened read orient false
    (show v.openedMouth.wallGap false = some g from upper)).1
  rw [firstWall] at first
  have last : ExteriorContact trace t true := lastWall ▸ wallVisit_exterior_contact valid away true lower
  have onLast : OnExteriorBoundary trace true (trace.refinedFoot t) := .contact last
  have left : a < b := (compressedFoot_bounds sMem).2.trans_le
    (trace.refineCode_strictMono.monotone (Nat.succ_le_succ first.2))
  have uncompressed : d = trace.refinedFoot t := onLast.compress_eq opened valid
  have right : b < d := uncompressed ▸ last.beyond_seam opened
  refine ⟨left, right, ?_, ?_⟩
  · intro i lo hi
    have firstLe := (compressedFoot_bounds sMem).1.trans lo
    apply centerline_wall_direction valid opened false ?_ i
      ((trace.refineCode_strictMono.monotone first.1).trans firstLe) hi firstLe
      (hi.trans_le (trace.refineCode_strictMono.monotone (Nat.le_succ _))) (fun _ => hi)
    intro gap face start _
    exact opening_tip_gap_face opened tip orient face start
  · intro i lo hi
    rw [uncompressed] at hi
    exact regular_perimeterDart_east_of_interval valid opened i true
      (.exterior .opening onLast lo (Nat.succ_le_of_lt hi))

include opened in
private theorem opening_tip_no_ray {v : TreePort (.node root child)} (tip : v.OpeningTip)
    {k : Fin trace.beforeLast.length} (departure : (trace.segment k).1 = (v.1.val, v.2))
    {x y : Fin trace.boundarySize} (ray : InsideRayChord (origin := origin) valid x y)
    (hit : (compressedFoot trace (trace.segment k).1 < x.val ∧ x.val < compressedFoot trace (trace.segment k).2) ∨
      (compressedFoot trace (trace.segment k).1 < y.val ∧ y.val < compressedFoot trace (trace.segment k).2)) :
    False := by
  obtain ⟨link, p, q, pair, atX, atY⟩ := ray
  obtain ⟨lower, lowerCheck, _⟩ := TreePort.existsUnique_openingLower valid
  obtain ⟨_, _, _, incident, _⟩ := opening_strip_read v.openedMouth_read tip.2
  have lowerMouth := lowerCheck.mouth_eq incident
  let facing : FacingLink (.node root child) :=
    ⟨(.port lower, .port v), .opening lowerCheck tip, by
      change lower.openedMouth.rightward = true
      rw [lowerMouth]⟩
  obtain ⟨z, interior, endpoint⟩ :
      ∃ z : Nat, (compressedFoot trace (trace.segment k).1 < z ∧ z < compressedFoot trace (trace.segment k).2) ∧
        (trace.refineCode (min (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z ∨
          trace.refineCode (max (rayFaceCoordinate word origin false p) (rayFaceCoordinate word origin true q)) = z) :=
    hit.elim (fun h => ⟨x.val, h, Or.inl atX⟩) (fun h => ⟨y.val, h, Or.inr atY⟩)
  obtain ⟨above, place⟩ := ray_endpoint_side endpoint
  let data := link.indexedMatch valid
  have member : (if above then q else p) ∈ data.wallIndices above := by
    cases above
    · exact (List.of_mem_zip pair).1
    · exact data.matching.fromBottom.subset (List.of_mem_zip pair).2
  have same := data.eq_of_ray_in_compressed_segment valid opened facing above member departure (Or.inr rfl)
    (place ▸ interior.1) (place ▸ interior.2)
  have finite := link.property.2
  change link.val.left.mouth.lower.isSome = true at finite
  rw [same] at finite
  change lower.openedMouth.lower.isSome = true at finite
  rw [lowerMouth] at finite
  contradiction

/-- The checked opening tip turns at the virtual slit. There are no
inside chord endpoints in the interior of its trace segment. -/
theorem inside_opening_tip_has_partner {v : TreePort (.node root child)} (tip : v.OpeningTip)
    {k : Fin trace.beforeLast.length}
    (segment : trace.segment k = ((v.1.val, v.2), (v.1.val, nextPort v.2)))
    (i : Fin (trace.boundarySize - 1))
    (lo : compressedFoot trace (trace.segment k).1 ≤ i.val)
    (hi : i.val < compressedFoot trace (trace.segment k).2) :
    ∃ j, PerimeterChordPartner valid opened i j true := by
  let pages := compressedBoundaryArrangement (trace := trace) valid opened
  let a := compressedFoot trace (trace.segment k).1
  let b := trace.openingSeam
  let d := compressedFoot trace (trace.segment k).2
  have aEq : a = compressedFoot trace (v.1.val, v.2) := by dsimp only [a]; rw [segment]
  have dEq : d = compressedFoot trace (v.1.val, nextPort v.2) := by dsimp only [d]; rw [segment]
  obtain ⟨left, right, leftEast, rightEast⟩ := opening_tip_directions (trace := trace) valid opened tip
  rw [← aEq] at left leftEast
  rw [← dEq] at right rightEast
  change a < b at left
  change b < d at right
  have bound : d < trace.boundarySize :=
    (compressBoundaryCode_le trace _).trans_lt
      (trace.refinedFoot_lt_boundarySize valid (List.getElem_mem _))
  let first : Fin (trace.boundarySize - 1) := ⟨a, by omega⟩
  let second : Fin (trace.boundarySize - 1) := ⟨b, by omega⟩
  have same (j : Fin (trace.boundarySize - 1)) (jLo : a ≤ j.val) (jHi : j.val < d)
      {x y : Fin trace.boundarySize} (chord : pages.inside.chord x y) :
      (x.val ≤ i.val ∧ i.val < y.val) ↔ (x.val ≤ j.val ∧ j.val < y.val) := by
    have outside (hit : (a < x.val ∧ x.val < d) ∨ (a < y.val ∧ y.val < d)) : False :=
      opening_tip_no_ray valid opened tip (congrArg Prod.fst segment)
        (inside_chord_at_segment_interior valid opened chord k hit) hit
    have xOut : ¬ (a < x.val ∧ x.val < d) := fun h => outside (Or.inl h)
    have yOut : ¬ (a < y.val ∧ y.val < d) := fun h => outside (Or.inr h)
    change a ≤ i.val at lo
    change i.val < d at hi
    omega
  change a ≤ i.val at lo
  change i.val < d at hi
  by_cases before : i.val < b
  · exact ⟨second, Or.inl ⟨leftEast i lo before, rightEast second le_rfl right⟩, @same second left.le right⟩
  · exact ⟨first, Or.inr ⟨rightEast i (Nat.le_of_not_gt before) hi, leftEast first le_rfl left⟩,
      @same first le_rfl (left.trans right)⟩

/-- The remaining inside-page partner check is on the two walls of a
finite cap. Exterior caps are neutral and the opening tip is paired. -/
theorem perimeter_acyclic_of_finite_cap_partners
    (finitePartner : ∀ (v : TreePort (.node root child)),
      v.cut.active v.2 = false →
      checkFiniteCap word v.cut.state (v.cut.port v.2) = true →
      ∀ (k : Fin trace.beforeLast.length),
        trace.segment k = ((v.1.val, v.2), (v.1.val, nextPort v.2)) →
        ∀ (i : Fin (trace.boundarySize - 1)),
          compressedFoot trace (trace.segment k).1 ≤ i.val →
          i.val < compressedFoot trace (trace.segment k).2 →
          ∃ j, PerimeterChordPartner valid opened i j true) :
    Relation.Acyclic (PerimeterLess (trace := trace) valid opened) := by
  obtain ⟨ends⟩ := exists_exteriorEnds (trace := trace) valid opened
  apply perimeter_acyclic_of_inactive_segment_partners valid opened
  intro pages k i inactive lo hi strict
  generalize dep : (trace.segment k).1 = s at inactive lo
  generalize arr : (trace.segment k).2 = t at hi
  have step := trace.segment_step k
  rw [dep, arr] at step
  cases step with
  | @cap v p mem off =>
    let a : TreePort (.node root child) := (⟨v, mem⟩, p)
    have segment : trace.segment k = ((a.1.val, a.2), (a.1.val, nextPort a.2)) := Prod.ext dep arr
    have inactiveCut : a.cut.active a.2 = false := by
      change ((Prepared.all word exterior).get v).active p = false
      exact (searchOracles_active_eq caps v p) ▸ off
    rcases a.cut.checked_cap_cases a.2 (accepted_inactive_cap caps valid mem a.2 inactiveCut) with
      finite | ⟨top, bottom, kind⟩ | opening
    · exact finitePartner a inactiveCut finite k segment i (dep.symm ▸ lo) (arr.symm ▸ hi)
    · exact (strict (exterior_cap_slot_neutral valid opened ends mem off top bottom kind i true lo hi)).elim
    · exact inside_opening_tip_has_partner valid opened (v := a) ⟨inactiveCut, opening⟩ segment i
        (dep.symm ▸ lo) (arr.symm ▸ hi)
  | descend edge connection =>
    have on := connection.active
    simp [on] at inactive
  | ascend edge connection =>
    have on := connection.otherActive
    simp [on] at inactive

end MapFolding.GluingCandidate.AcceptedGap
