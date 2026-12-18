import MapFolding.BoundaryInsidePartners
import MapFolding.BoundaryStrip

/-! The eastward directions of the compressed walls of a checked strip. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree AcceptedBoundary Boundary

variable {word : List Junction} {exterior : WordPoint word}
variable {root : Fin (Prepared.all word exterior).length}
variable {child : Fin 3 → Option (Tree (Prepared.all word exterior).length 3)}
variable {trace : Trace caps root child} {origin : Nat}
variable (valid : ValidTree (searchOracles word exterior caps) (.node root child))
variable (opened : stationOnBoundary word exterior = some origin)

include opened in
theorem openedGapCode_same_face {g h : Fin (word.length + 1)} {face other : Bool}
    (same : openedGapCode word origin g face = openedGapCode word origin h other) : face = other := by
  by_contra different
  have flip : other = !face := by cases face <;> cases other <;> simp_all
  subst other
  exact opposite_gap_codes_ne g h face (rotated_injective (stationOnBoundary_bounds opened).1
    (gapOnBoundary_bounds word g face).1 (gapOnBoundary_bounds word h (!face)).1 same)

private theorem gap_code_between_wall_ends {first last i code : Nat} (even : code % 2 = 0)
    (start : trace.refineCode first ≤ i) (finish : i < trace.refineCode (last + 1))
    (oddLast : last % 2 = 1 → i < trace.refineCode last)
    (gapStart : trace.refineCode (code - 1) ≤ i) (gapEnd : i + 1 ≤ trace.refineCode (code + 1)) :
    first ≤ code ∧ code ≤ last := by
  constructor
  · by_contra! earlier
    have le : trace.refineCode (code + 1) ≤ trace.refineCode first :=
      trace.refineCode_strictMono.monotone earlier
    omega
  · by_contra! later
    by_cases adjacent : last + 1 = code
    · have odd : last % 2 = 1 := by omega
      rw [show code - 1 = last by omega] at gapStart
      exact (oddLast odd).not_ge gapStart
    · have bound : last + 1 ≤ code - 1 := by omega
      have less := finish.trans_le (trace.refineCode_strictMono.monotone bound)
      omega

include valid opened in
private theorem centerline_slot_gap (i : Fin (trace.boundarySize - 1))
    (lo : trace.refineCode 1 ≤ i.val) (hi : i.val < trace.openingSeam) :
    ∃ (g : Fin (word.length + 1)) (face : Bool),
      trace.refineCode (openedGapCode word origin g face - 1) ≤ i.val ∧
      i.val + 1 ≤ trace.refineCode (openedGapCode word origin g face + 1) := by
  let a : Fin trace.boundarySize := ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin trace.boundarySize := ⟨i.val + 1, by have := i.isLt; omega⟩
  have step : a.val + 1 = b.val := rfl
  have directed := perimeterEast_on_centerline (trace := trace) opened step (show trace.refineCode 1 ≤ a.val from lo)
    (show b.val ≤ trace.openingSeam from Nat.succ_le_of_lt hi)
  have choose {face : Bool} (wall : PerimeterInterval trace origin face i.val (i.val + 1)) :
      ∃ g : Fin (word.length + 1),
        trace.refineCode (openedGapCode word origin g face - 1) ≤ i.val ∧
        i.val + 1 ≤ trace.refineCode (openedGapCode word origin g face + 1) := by
    cases wall with
    | gap g lo hi => exact ⟨g, lo, hi⟩
    | exterior first _ reaches _ =>
        exact (hi.not_ge ((first.bounds valid opened).1.trans reaches)).elim
  rcases directed with (⟨_, east⟩ | ⟨reverse, _⟩) | (⟨reverse, _⟩ | ⟨_, west⟩)
  · obtain ⟨g, atGap⟩ := choose east
    exact ⟨g, true, atGap⟩
  · omega
  · omega
  · obtain ⟨g, atGap⟩ := choose west
    exact ⟨g, false, atGap⟩

/-- A centerline slot follows the face of the gap codes between the
wall ends. A wall end at a word point uses the unshifted code. -/
theorem centerline_wall_direction {first last : Nat} (above : Bool)
    (faces : ∀ (g : Fin (word.length + 1)) (face : Bool),
      first ≤ openedGapCode word origin g face →
      openedGapCode word origin g face ≤ last → face = above)
    (i : Fin (trace.boundarySize - 1)) (lo : trace.refineCode 1 ≤ i.val) (hi : i.val < trace.openingSeam)
    (start : trace.refineCode first ≤ i.val) (finish : i.val < trace.refineCode (last + 1))
    (oddLast : last % 2 = 1 → i.val < trace.refineCode last) :
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  obtain ⟨g, face, gapStart, gapEnd⟩ := centerline_slot_gap valid opened i lo hi
  have between := gap_code_between_wall_ends (openedGapCode_even opened g face) start finish oddLast gapStart gapEnd
  have equal := faces g face between.1 between.2
  subst face
  exact regular_perimeterDart_east_of_interval valid opened i above (.gap g gapStart gapEnd)

/-- An entire finite wall has the same eastward direction as the gap
codes between its two cut feet. -/
theorem compressed_finite_wall_direction {s t : Visit word exterior}
    (hs : s ∈ trace.visits) (ht : t ∈ trace.visits)
    (firstCode : 1 ≤ coordinate word exterior s) (lastCode : coordinate word exterior t ≤ centerlineEnd word)
    (above : Bool)
    (faces : ∀ (g : Fin (word.length + 1)) (face : Bool),
      coordinate word exterior s ≤ openedGapCode word origin g face →
      openedGapCode word origin g face ≤ coordinate word exterior t → face = above)
    (i : Fin (trace.boundarySize - 1)) (start : compressedFoot trace s ≤ i.val)
    (finish : i.val < compressedFoot trace t) :
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  have startBound := (compressedFoot_bounds hs).1.trans start
  have endBound := finish.trans (compressedFoot_bounds ht).2
  apply centerline_wall_direction valid opened above faces i
    ((trace.refineCode_strictMono.monotone firstCode).trans startBound)
    (endBound.trans_le (trace.refineCode_strictMono.monotone (Nat.succ_le_succ lastCode)))
    startBound endBound
  intro odd
  have station := odd_centerline_foot_is_station opened t lastCode odd
  change i.val < compressBoundaryCode trace (trace.refinedFoot t) at finish
  rwa [compressBoundaryCode_stationFoot opened station ht] at finish

include opened in
theorem wallVisit_finite_code {v : Fin (Prepared.all word exterior).length} {p : Fin 3}
    {m : Mouth word.length}
    (read : let a := (Prepared.all word exterior).get v
      mouth word a.state.gluing (a.port p) = some m)
    (oriented : ((Prepared.all word exterior).get v).Oriented)
    (above : Bool) {g : Fin (word.length + 1)} (finite : m.wallGap above = some g) :
    let code := coordinate word exterior (wallVisit v p m.rightward above)
    (1 ≤ code ∧ code ≤ centerlineEnd word) ∧ (code % 2 = 0 → code = openedGapCode word origin g above) := by
  let a := (Prepared.all word exterior).get v
  have foot := wallVisit_coordinate read oriented above
  by_cases incident : (a.port p).incidentWall above = true
  · have station : StationFoot (wallVisit v p m.rightward above) :=
      foot.trans (OpenCut.wallFoot_of_incident _ _ _ incident)
    have range := openStation_bounds (ExteriorCandidate.openContacts_station_eq a.contacts_eq)
    have odd := StationFoot.code_odd opened station
    change coordinate word exterior (wallVisit v p m.rightward above) = a.contacts.station at station
    change 0 < a.contacts.station ∧ a.contacts.station ≤ centerlineEnd word at range
    rw [← station] at range
    exact ⟨range, fun even => (by omega : False).elim⟩
  · have code := a.finite_foot_coordinate p opened read above finite
    have atGap : (a.port p).incidentWall above = false := Bool.eq_false_iff.mpr incident
    rw [atGap] at code
    change a.contacts.wallFoot (a.port p) above =
      rotated (centerlineEnd word) origin (gapOnBoundary word g above % centerlineEnd word) at code
    have bound : gapOnBoundary word g above < centerlineEnd word := (gapOnBoundary_bounds word g above).1
    rw [Nat.mod_eq_of_lt bound] at code
    have same : coordinate word exterior (wallVisit v p m.rightward above) = openedGapCode word origin g above :=
      foot.trans code
    have bounds := openedGapCode_bounds opened g above
    rw [same]
    exact ⟨⟨bounds.1.le, bounds.2⟩, fun _ => rfl⟩

private theorem finite_strip_wall_east_away {v u : TreePort (.node root child)}
    (strip : PortStrip word v.cut.state u.cut.state (v.cut.port v.2) (u.cut.port u.2))
    (readV : mouth word v.cut.state.gluing (v.cut.port v.2) = some strip.left)
    (readU : mouth word u.cut.state.gluing (u.cut.port u.2) = some strip.right)
    (awayV : v.cut.candidate.station ≠ exterior) (awayU : u.cut.candidate.station ≠ exterior)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftGap : strip.left.wallGap above = some l) (rightGap : strip.right.wallGap above = some r) :
    let vFoot := wallVisit v.1.val v.2 strip.left.rightward above
    let uFoot := wallVisit u.1.val u.2 strip.right.rightward above
    let first := if above then vFoot else uFoot
    let last := if above then uFoot else vFoot
    ∀ i : Fin (trace.boundarySize - 1), compressedFoot trace first ≤ i.val →
      i.val < compressedFoot trace last →
      PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  intro vFoot uFoot first last i start finish
  have orientV := accepted_cut_orientation caps valid v.1.val v.1.property
  have orientU := accepted_cut_orientation caps valid u.1.val u.1.property
  have coordV : coordinate word exterior vFoot = v.cut.contacts.wallFoot (v.cut.port v.2) above :=
    wallVisit_coordinate readV orientV above
  have coordU : coordinate word exterior uFoot = u.cut.contacts.wallFoot (u.cut.port u.2) above :=
    wallVisit_coordinate readU orientU above
  have atV := wallVisit_finite_code opened readV orientV above leftGap
  have atU := wallVisit_finite_code opened readU orientU above rightGap
  have vMem : vFoot ∈ trace.visits := (trace.covers _).mpr v.1.property
  have uMem : uFoot ∈ trace.visits := (trace.covers _).mpr u.1.property
  have faces (g : Fin (word.length + 1)) (face : Bool)
      (lo : min (coordinate word exterior vFoot) (coordinate word exterior uFoot) ≤ openedGapCode word origin g face)
      (hi : openedGapCode word origin g face ≤ max (coordinate word exterior vFoot) (coordinate word exterior uFoot)) :
      face = above := by
    have parity := openedGapCode_even opened g face
    by_cases eqV : openedGapCode word origin g face = coordinate word exterior vFoot
    · have even : coordinate word exterior vFoot % 2 = 0 := eqV ▸ parity
      exact openedGapCode_same_face opened (eqV.trans (atV.2 even))
    by_cases eqU : openedGapCode word origin g face = coordinate word exterior uFoot
    · have even : coordinate word exterior uFoot % 2 = 0 := eqU ▸ parity
      exact openedGapCode_same_face opened (eqU.trans (atU.2 even))
    have strict : openedGapCode word origin g face ∈
        Set.uIoo (coordinate word exterior vFoot) (coordinate word exterior uFoot) := by
      change min _ _ < _ ∧ _ < max _ _
      omega
    rw [coordV, coordU] at strict
    exact ((strip.finite_foot_interval v.cut u.cut v.2 u.2 readV readU awayV awayU
      above leftGap rightGap).2.2.1 opened strict).2
  cases above
  · apply compressed_finite_wall_direction valid opened uMem vMem atU.1.1 atV.1.2 false _ i start finish
    exact fun g face lo hi => faces g face ((min_le_right _ _).trans lo) (hi.trans (le_max_left _ _))
  · apply compressed_finite_wall_direction valid opened vMem uMem atV.1.1 atU.1.2 true _ i start finish
    exact fun g face lo hi => faces g face ((min_le_left _ _).trans lo) (hi.trans (le_max_right _ _))

include valid in
theorem wallVisit_exterior_contact {v : TreePort (.node root child)}
    (away : v.cut.candidate.station ≠ exterior) (above : Bool)
    (infinite : v.openedMouth.wallGap above = none) :
    ExteriorContact trace (wallVisit v.1.val v.2 v.openedMouth.rightward above) above := by
  let a := v.cut
  let m := v.openedMouth
  have read := v.openedMouth_read
  have oriented := accepted_cut_orientation caps valid v.1.val v.1.property
  have coordinate := wallVisit_coordinate read oriented above
  have kind : (if above then a.candidate.gluing.bottomGap else a.candidate.gluing.topGap) = none ∧
      a.contacts.wallFoot (a.port v.2) above = (if above then a.contacts.lower else a.contacts.upper) := by
    obtain ⟨⟨dir, up, down⟩, incident⟩ := a.incidentGaps_some
    change mouth word a.state.gluing (a.port v.2) = some m at read
    change m.wallGap above = none at infinite
    cases port : a.port v.2 <;> cases above <;> simp [mouth, incident, port] at read <;>
      rw [← read] at infinite <;> simp [Mouth.wallGap] at infinite <;>
      simpa [port, OpenCut.wallFoot, OpenCut.portFeet, Prepared.state] using infinite
  exact ⟨(trace.covers _).mpr v.1.property, away, kind.1, coordinate.trans kind.2⟩

/-- Both exterior wall arcs retain their direction after compression. -/
theorem compressed_exterior_wall_direction {s t : Visit word exterior} {above : Bool}
    (first : OnExteriorBoundary trace above (trace.refinedFoot s))
    (last : OnExteriorBoundary trace above (trace.refinedFoot t))
    (i : Fin (trace.boundarySize - 1)) (start : compressedFoot trace s ≤ i.val)
    (finish : i.val < compressedFoot trace t) :
    PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  change compressBoundaryCode trace (trace.refinedFoot s) ≤ i.val at start
  change i.val < compressBoundaryCode trace (trace.refinedFoot t) at finish
  rw [first.compress_eq opened valid] at start
  rw [last.compress_eq opened valid] at finish
  exact regular_perimeterDart_east_of_interval valid opened i above (.exterior first last start finish)

private theorem checked_strip_wall_east_away {v u : TreePort (.node root child)}
    (strip : PortStrip word v.cut.state u.cut.state (v.cut.port v.2) (u.cut.port u.2))
    (readV : mouth word v.cut.state.gluing (v.cut.port v.2) = some strip.left)
    (readU : mouth word u.cut.state.gluing (u.cut.port u.2) = some strip.right)
    (awayV : v.cut.candidate.station ≠ exterior) (awayU : u.cut.candidate.station ≠ exterior) (above : Bool) :
    let vFoot := wallVisit v.1.val v.2 strip.left.rightward above
    let uFoot := wallVisit u.1.val u.2 strip.right.rightward above
    let first := if above then vFoot else uFoot
    let last := if above then uFoot else vFoot
    ∀ i : Fin (trace.boundarySize - 1), compressedFoot trace first ≤ i.val →
      i.val < compressedFoot trace last →
      PerimeterEastDart valid opened ((compressedBoundaryArrangement valid opened).regularDart i (!above)) := by
  intro vFoot uFoot first last i lo hi
  have span : WallSpan word (strip.left.wallGap above) (strip.right.wallGap above) := by
    cases above
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  cases left : strip.left.wallGap above with
  | none =>
      have right : strip.right.wallGap above = none := by
        cases atRight : strip.right.wallGap above <;> simp [left, atRight, WallSpan] at span ⊢
      have vRead := Option.some.inj (v.openedMouth_read.symm.trans readV)
      have uRead := Option.some.inj (u.openedMouth_read.symm.trans readU)
      have vContact := wallVisit_exterior_contact (trace := trace) valid awayV above (vRead.symm ▸ left)
      have uContact := wallVisit_exterior_contact (trace := trace) valid awayU above (uRead.symm ▸ right)
      rw [vRead] at vContact
      rw [uRead] at uContact
      cases above
      · exact compressed_exterior_wall_direction valid opened (.contact uContact) (.contact vContact) i lo hi
      · exact compressed_exterior_wall_direction valid opened (.contact vContact) (.contact uContact) i lo hi
  | some g =>
      cases right : strip.right.wallGap above with
      | none => simp [WallSpan, left, right] at span
      | some h => exact finite_strip_wall_east_away valid opened strip readV readU awayV awayU above left right i lo hi

private theorem checked_portStrip_of_rightward {v u : TreePort (.node root child)} (checked : v.Strip u)
    (rightward : v.openedMouth.rightward = true) :
    ∃ strip : PortStrip word v.cut.state u.cut.state (v.cut.port v.2) (u.cut.port u.2),
      mouth word v.cut.state.gluing (v.cut.port v.2) = some strip.left ∧
      mouth word u.cut.state.gluing (u.cut.port u.2) = some strip.right := by
  obtain ⟨strip⟩ := connection_portStrip caps checked.2
  refine ⟨strip, ?_⟩
  rcases strip.mouths with ⟨readV, readU, _⟩ | ⟨readV, _, _⟩
  · exact ⟨readV, readU⟩
  · have direction := (readStrip_fields strip.read).2.1
    have aligned := Option.some.inj (v.openedMouth_read.symm.trans readV)
    rw [← aligned, rightward] at direction
    contradiction

/-- Both walls of a checked strip between nonopening cuts carry their
prescribed eastward directions on every slot. -/
theorem checked_strip_wall_directions_away {v u : TreePort (.node root child)} (checked : v.Strip u)
    (rightward : v.openedMouth.rightward = true)
    (awayV : v.cut.candidate.station ≠ exterior) (awayU : u.cut.candidate.station ≠ exterior) :
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (v.1.val, v.2) ≤ i.val →
      i.val < compressedFoot trace (u.1.val, nextPort u.2) →
      PerimeterEastDart valid opened (pages.regularDart i false)) ∧
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (u.1.val, u.2) ≤ i.val →
      i.val < compressedFoot trace (v.1.val, nextPort v.2) →
      PerimeterEastDart valid opened (pages.regularDart i true)) := by
  obtain ⟨strip, readV, readU⟩ := checked_portStrip_of_rightward checked rightward
  obtain ⟨dirV, dirU, _, _⟩ := readStrip_fields strip.read
  exact ⟨by simpa only [wallVisit, dirV, dirU, Bool.true_eq_false, Bool.not_true, ↓reduceIte] using
      checked_strip_wall_east_away valid opened strip readV readU awayV awayU true,
    by simpa only [wallVisit, dirV, dirU, Bool.false_eq_true, Bool.not_false, ↓reduceIte] using
      checked_strip_wall_east_away valid opened strip readV readU awayV awayU false⟩

/-- Active strips between nonopening cuts have inside-page partners on
both walls, including when a wall belongs to an exterior run. -/
theorem inside_nonopening_strip_partners {v u : TreePort (.node root child)} (strip : v.Strip u)
    (rightward : v.openedMouth.rightward = true)
    (awayV : v.cut.candidate.station ≠ exterior) (awayU : u.cut.candidate.station ≠ exterior) :
    let onLower (i : Fin (trace.boundarySize - 1)) :=
      compressedFoot trace (v.1.val, v.2) ≤ i.val ∧ i.val < compressedFoot trace (u.1.val, nextPort u.2)
    let onUpper (j : Fin (trace.boundarySize - 1)) :=
      compressedFoot trace (u.1.val, u.2) ≤ j.val ∧ j.val < compressedFoot trace (v.1.val, nextPort v.2)
    (∀ i, onLower i → ∃ j, onUpper j ∧ PerimeterChordPartner valid opened i j true) ∧
    (∀ j, onUpper j → ∃ i, onLower i ∧ PerimeterChordPartner valid opened j i true) := by
  obtain ⟨lower, upper⟩ :=
    checked_strip_wall_directions_away (trace := trace) valid opened strip rightward awayV awayU
  exact inside_checked_strip_partners valid opened strip rightward
    (fun i h => lower i h.1 h.2) (fun j h => upper j h.1 h.2)

include opened in
private theorem opening_wall_gap_face {v u : TreePort (.node root child)}
    (strip : PortStrip word v.cut.state u.cut.state (v.cut.port v.2) (u.cut.port u.2))
    (readV : mouth word v.cut.state.gluing (v.cut.port v.2) = some strip.left)
    (readU : mouth word u.cut.state.gluing (u.cut.port u.2) = some strip.right)
    (atRoot : v.cut.candidate.station = exterior) (kind : v.cut.port v.2 = .upper)
    (awayU : u.cut.candidate.station ≠ exterior)
    {l r g : Fin (word.length + 1)} (leftGap : strip.left.wallGap true = some l)
    (rightGap : strip.right.wallGap true = some r) (face : Bool)
    (lo : 1 < openedGapCode word origin g face)
    (hi : openedGapCode word origin g face < u.cut.contacts.wallFoot (u.cut.port u.2) true) : face = true := by
  let period := centerlineEnd word
  let left := rawWallPosition l true ((v.cut.port v.2).incidentWall true) true
  let right := rawWallPosition r false ((u.cut.port u.2).incidentWall true) true
  obtain ⟨dirV, dirU, _, _⟩ := readStrip_fields strip.read
  have leftCode := v.cut.finite_foot_coordinate v.2 opened readV true leftGap
  have rightCode := u.cut.finite_foot_coordinate u.2 opened readU true rightGap
  rw [dirV] at leftCode
  rw [dirU] at rightCode
  change v.cut.contacts.wallFoot (v.cut.port v.2) true = rotated period origin (left % period) at leftCode
  change u.cut.contacts.wallFoot (u.cut.port u.2) true = rotated period origin (right % period) at rightCode
  have slit : v.cut.contacts.wallFoot (v.cut.port v.2) true = 1 := by
    rw [kind, ExteriorCandidate.openContacts_at_opening v.cut.contacts_eq atRoot]
    rfl
  have periodPos : 0 < period := (stationOnBoundary_bounds opened).1.bot_lt
  have originBound : origin < period := (stationOnBoundary_bounds opened).1
  have leftMod : left % period = origin := by
    apply rotated_injective originBound (Nat.mod_lt _ periodPos) originBound
    rw [← leftCode, slit]
    simp [rotated]
  have rightPos := u.cut.wallFoot_above_opening u.2 true awayU
  have rightNe : right % period ≠ origin := by
    intro eq
    rw [rightCode, eq] at rightPos
    simp [rotated] at rightPos
  have span := strip.wall_spans.2
  change strip.left.lower = some l at leftGap
  change strip.right.lower = some r at rightGap
  rw [leftGap, rightGap] at span
  have rawOrder : left ≤ right := rawWallPosition_order span _ _ true
  have high : right ≤ period := rawWallPosition_bound r false _ true
  have low : left < period := by
    by_contra! outside
    have same : left = right := by omega
    exact rightNe (same ▸ leftMod)
  have atOrigin : left = origin := by simpa only [Nat.mod_eq_of_lt low] using leftMod
  have originLt : origin < right := by
    apply lt_of_le_of_ne (atOrigin ▸ rawOrder)
    intro eq
    exact rightNe (by rw [← eq, Nat.mod_eq_of_lt originBound])
  rw [rotated_mod_of_ne originBound high rightNe] at rightCode
  let raw := gapOnBoundary word g face
  change 1 < rotated period origin raw at lo
  rw [rightCode] at hi
  change rotated period origin raw < rotated period origin right at hi
  have rawInside : raw ∈ Set.uIoo left right := by
    apply Set.Ioo_subset_uIoo
    rw [atOrigin]
    unfold rotated at lo hi
    rw [ite_eq_right (Nat.not_lt_of_ge originLt.le)] at hi
    by_cases before : raw < origin
    · simp only [ite_eq_left before] at hi
      omega
    · simp only [ite_eq_right before] at lo hi
      exact ⟨by omega, by omega⟩
  exact (rawWallPosition_gap_between span _ _ _ rawInside).2

private theorem checked_opening_strip_walls {v u : TreePort (.node root child)} (checked : v.Strip u)
    (rightward : v.openedMouth.rightward = true) (atRoot : v.cut.candidate.station = exterior) :
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (v.1.val, v.2) ≤ i.val →
      i.val < compressedFoot trace (u.1.val, nextPort u.2) →
      PerimeterEastDart valid opened (pages.regularDart i false)) ∧
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (u.1.val, u.2) ≤ i.val →
      i.val < compressedFoot trace (v.1.val, nextPort v.2) →
      PerimeterEastDart valid opened (pages.regularDart i true)) := by
  intro pages
  obtain ⟨strip, readV, readU⟩ := checked_portStrip_of_rightward checked rightward
  obtain ⟨dirV, dirU, _, _⟩ := readStrip_fields strip.read
  let candidates := (Prepared.all word exterior).get
  have kind : v.cut.port v.2 = .upper := separation_at_opening candidates atRoot checked.2.out
  have awayU : u.cut.candidate.station ≠ exterior := fun eq =>
    (separation_distinguishes candidates).other checked.2.out (eq.trans atRoot.symm)
  have loc : v.1.val = root := congrArg Subtype.val
    ((accepted_distinct_stations caps valid).label_injective (atRoot.trans (accepted_root caps valid).1.symm) :
      v.1 = ⟨root, .root⟩)
  obtain ⟨topV, l, bottomV⟩ : strip.left.wallGap false = none ∧ ∃ l, strip.left.wallGap true = some l := by
    have noTop := (ExteriorCandidate.openContacts_opening_no_finite v.cut.contacts_eq opened atRoot).1
    obtain ⟨⟨dir, up, down⟩, incident⟩ := v.cut.incidentGaps_some
    change incidentGaps word v.cut.candidate.gluing.station = some (dir, up, down) at incident
    simp [mouth, incident, kind, Prepared.state, noTop] at readV
    rw [← readV]
    exact ⟨rfl, ⟨up, rfl⟩⟩
  have topSpan := strip.wall_spans.1
  have bottomSpan := strip.wall_spans.2
  change WallSpan word (strip.left.wallGap false) (strip.right.wallGap false) at topSpan
  change WallSpan word (strip.left.wallGap true) (strip.right.wallGap true) at bottomSpan
  have topU : strip.right.wallGap false = none := by
    cases h : strip.right.wallGap false <;> simp [topV, h, WallSpan] at topSpan ⊢
  obtain ⟨r, bottomU⟩ : ∃ r, strip.right.wallGap true = some r := by
    cases h : strip.right.wallGap true <;> simp [bottomV, h, WallSpan] at bottomSpan ⊢
  have orientV := accepted_cut_orientation caps valid v.1.val v.1.property
  have orientU := accepted_cut_orientation caps valid u.1.val u.1.property
  have coordV := wallVisit_coordinate readV orientV true
  have endpoint : coordinate word exterior (v.1.val, v.2) = 1 := by
    rw [dirV] at coordV
    change coordinate word exterior (v.1.val, v.2) = _ at coordV
    rw [coordV]
    change v.cut.contacts.wallFoot (v.cut.port v.2) true = 1
    rw [kind, ExteriorCandidate.openContacts_at_opening v.cut.contacts_eq atRoot]
    rfl
  have coordU := wallVisit_coordinate readU orientU true
  rw [dirU] at coordU
  change coordinate word exterior (u.1.val, nextPort u.2) = u.cut.contacts.wallFoot (u.cut.port u.2) true at coordU
  have endInfo := wallVisit_finite_code opened readU orientU true bottomU
  rw [dirU] at endInfo
  change (1 ≤ coordinate word exterior (u.1.val, nextPort u.2) ∧
      coordinate word exterior (u.1.val, nextPort u.2) ≤ centerlineEnd word) ∧ _ at endInfo
  have atTop : wallVisit v.1.val v.2 strip.left.rightward false = (root, 2) := by
    have code := wallVisit_coordinate readV orientV false
    rw [dirV] at code
    change coordinate word exterior (v.1.val, nextPort v.2) =
      v.cut.contacts.wallFoot (v.cut.port v.2) false at code
    rw [kind, ExteriorCandidate.openContacts_at_opening v.cut.contacts_eq atRoot] at code
    change coordinate word exterior (v.1.val, nextPort v.2) = endCoordinate word at code
    rw [dirV]
    change (v.1.val, nextPort v.2) = (root, 2)
    rw [loc] at code ⊢
    exact congrArg (Prod.mk root) ((Trace.coordinate_port_strictMono root).injective
      (code.trans (root_coordinate caps valid 2).symm))
  have uTop := wallVisit_exterior_contact (trace := trace) valid awayU false
    ((Option.some.inj (u.openedMouth_read.symm.trans readU)).symm ▸ topU)
  rw [Option.some.inj (u.openedMouth_read.symm.trans readU), dirU] at uTop
  constructor
  · intro i lo hi
    apply compressed_finite_wall_direction valid opened ((trace.covers _).mpr v.1.property)
      ((trace.covers _).mpr u.1.property) (by rw [endpoint]) endInfo.1.2 true _ i lo hi
    intro g face hLo hHi
    have start : 1 < openedGapCode word origin g face := (openedGapCode_bounds opened g face).1
    by_cases equal : openedGapCode word origin g face = coordinate word exterior (u.1.val, nextPort u.2)
    · have even := openedGapCode_even opened g face
      exact openedGapCode_same_face opened (equal.trans (endInfo.2 (equal ▸ even)))
    · exact opening_wall_gap_face opened strip readV readU atRoot kind awayU bottomV bottomU face
        start (lt_of_le_of_ne (hHi.trans_eq coordU) (fun eq => equal (eq.trans coordU.symm)))
  · intro i lo hi
    have endAt : (v.1.val, nextPort v.2) = (root, (2 : Fin 3)) := by
      rw [dirV] at atTop
      exact atTop
    rw [endAt] at hi
    exact compressed_exterior_wall_direction valid opened (.contact uTop) .opening i lo hi

/-- The lower wall of a checked strip runs forward in the opened
boundary order, and its upper wall runs backward. -/
theorem checked_strip_wall_directions {v u : TreePort (.node root child)} (checked : v.Strip u)
    (rightward : v.openedMouth.rightward = true) :
    let pages := compressedBoundaryArrangement (trace := trace) valid opened
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (v.1.val, v.2) ≤ i.val →
      i.val < compressedFoot trace (u.1.val, nextPort u.2) →
      PerimeterEastDart valid opened (pages.regularDart i false)) ∧
    (∀ i : Fin (trace.boundarySize - 1), compressedFoot trace (u.1.val, u.2) ≤ i.val →
      i.val < compressedFoot trace (v.1.val, nextPort v.2) →
      PerimeterEastDart valid opened (pages.regularDart i true)) := by
  by_cases leftOpening : v.cut.candidate.station = exterior
  · exact checked_opening_strip_walls valid opened checked rightward leftOpening
  · have rightAway : u.cut.candidate.station ≠ exterior := by
      intro rightOpening
      obtain ⟨strip, _, readU⟩ := checked_portStrip_of_rightward checked rightward
      have direction := (readStrip_fields strip.read).2.1
      have kind : u.cut.port u.2 = .upper :=
        separation_at_opening (Prepared.all word exterior).get rightOpening checked.2.back
      have faces := (accepted_root caps valid).2
      change u.cut.state.gluing.station = exterior at rightOpening
      cases incident : incidentGaps word exterior with
      | none => simp [stationFacesRight, incident] at faces
      | some fields =>
          obtain ⟨side, up, down⟩ := fields
          have trueSide : side = true := by simpa [stationFacesRight, incident] using faces
          simp [mouth, rightOpening, kind, incident, trueSide] at readU
          rw [← readU] at direction
          contradiction
    exact checked_strip_wall_directions_away valid opened checked rightward leftOpening rightAway

private theorem checked_strip_opposite_mouths {v u : TreePort (.node root child)} (checked : v.Strip u) :
    u.openedMouth.rightward = !v.openedMouth.rightward := by
  obtain ⟨strip⟩ := connection_portStrip caps checked.2
  obtain ⟨dirV, dirU, _, _⟩ := readStrip_fields strip.read
  rcases strip.mouths with ⟨readV, readU, _⟩ | ⟨readV, readU, _⟩
  · rw [Option.some.inj (v.openedMouth_read.symm.trans readV),
      Option.some.inj (u.openedMouth_read.symm.trans readU), dirV, dirU]
    rfl
  · rw [Option.some.inj (v.openedMouth_read.symm.trans readV),
      Option.some.inj (u.openedMouth_read.symm.trans readU), dirV, dirU]
    rfl

/-- Every slot of an active trace wall has an oppositely directed
inside-page partner, whichever way the departure port faces. -/
theorem inside_active_wall_has_partner {v u : TreePort (.node root child)} (checked : v.Strip u)
    (i : Fin (trace.boundarySize - 1)) (lo : compressedFoot trace (v.1.val, v.2) ≤ i.val)
    (hi : i.val < compressedFoot trace (u.1.val, nextPort u.2)) :
    ∃ j, PerimeterChordPartner valid opened i j true := by
  cases face : v.openedMouth.rightward
  · have rightward : u.openedMouth.rightward = true := by rw [checked_strip_opposite_mouths checked, face]; rfl
    obtain ⟨lowerEast, upperEast⟩ := checked_strip_wall_directions (trace := trace) valid opened checked.symm rightward
    obtain ⟨_, upperPartners⟩ := inside_checked_strip_partners (trace := trace) valid opened checked.symm rightward
      (fun i h => lowerEast i h.1 h.2) (fun j h => upperEast j h.1 h.2)
    obtain ⟨j, _, partner⟩ := upperPartners i ⟨lo, hi⟩
    exact ⟨j, partner⟩
  · obtain ⟨lowerEast, upperEast⟩ := checked_strip_wall_directions (trace := trace) valid opened checked face
    obtain ⟨lowerPartners, _⟩ := inside_checked_strip_partners (trace := trace) valid opened checked face
      (fun i h => lowerEast i h.1 h.2) (fun j h => upperEast j h.1 h.2)
    obtain ⟨j, _, partner⟩ := lowerPartners i ⟨lo, hi⟩
    exact ⟨j, partner⟩

/-- The active case of the inside-page partner check on a trace
segment. Inactive transitions are caps. -/
theorem inside_active_segment_has_partner (k : Fin trace.beforeLast.length)
    (active : (searchOracles word exterior caps).active (trace.segment k).1.1 (trace.segment k).1.2 = true)
    (i : Fin (trace.boundarySize - 1)) (lo : compressedFoot trace (trace.segment k).1 ≤ i.val)
    (hi : i.val < compressedFoot trace (trace.segment k).2) :
    ∃ j, PerimeterChordPartner valid opened i j true := by
  have wall {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
      (edge : (HiddenTree.Tree.node root child).Edge v p u ∨ (HiddenTree.Tree.node root child).Edge u q v)
      (connection : Connection (searchOracles word exterior caps) v p u q)
      (bounds : compressedFoot trace (v, p) ≤ i.val ∧ i.val < compressedFoot trace (u, nextPort q)) :
      ∃ j, PerimeterChordPartner valid opened i j true := by
    have member := edge.elim (fun e => e.endpoints) (fun e => e.endpoints.symm)
    let a : TreePort (.node root child) := (⟨v, member.1⟩, p)
    let b : TreePort (.node root child) := (⟨u, member.2⟩, q)
    exact inside_active_wall_has_partner valid opened (v := a) (u := b) ⟨edge, connection⟩ i bounds.1 bounds.2
  generalize dep : (trace.segment k).1 = v at active lo
  generalize arr : (trace.segment k).2 = u at hi
  have step := trace.segment_step k
  rw [dep, arr] at step
  cases step with
  | cap _ off => simp [off] at active
  | descend edge connection => exact wall (Or.inl edge) connection ⟨lo, hi⟩
  | ascend edge connection => exact wall (Or.inr edge) connection.symm ⟨lo, hi⟩

end MapFolding.GluingCandidate.AcceptedGap
