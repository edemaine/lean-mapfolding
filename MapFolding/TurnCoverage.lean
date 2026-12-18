import MapFolding.GapCoverage

/-! A turn's inner face is a point of the doubled boundary, although it
is not a departure foot of the cut at that turn. -/

namespace MapFolding.GluingCandidate.AcceptedBoundary

open HiddenTree

variable {word : List Junction} {exterior : WordPoint word}

/-- The traversal face along the inside of an E or W turn. -/
def innerTurnFace (word : List Junction) (j : Fin word.length) : Bool :=
  if word[j.val] = .east then !goingRight word j.val else goingRight word j.val

theorem innerTurnCode_not_station {j : Fin word.length}
    (turn : word[j.val] = .east ∨ word[j.val] = .west) (s : WordPoint word) :
    stationOnBoundary word s ≠ some (letterCode word j (innerTurnFace word j)) := by
  intro on
  obtain ⟨side, eq⟩ := stationOnBoundary_onFace on
  have raw : s.val = j.val + 1 := by
    have sBound := s.isLt
    have jBound := j.isLt
    cases h : innerTurnFace word j <;> cases side <;> simp [letterCode, h, onFace] at eq <;> omega
  have start : s ≠ 0 := by
    intro eq
    have h : s.val = 0 := congrArg Fin.val eq
    omega
  have end' : s.val ≠ word.length + 1 := by have := j.isLt; omega
  have index : s.val - 1 = j.val := by omega
  rw [stationOnBoundary] at on
  simp only [start, end', ite_false, index, List.getElem?_eq_getElem j.isLt] at on
  rcases turn with east | west
  · simp only [east, innerTurnFace, letterCode, ite_true, Option.some.injEq, raw] at on
    cases right : goingRight word j.val <;> simp [right, onFace] at on <;> omega
  · simp only [west, innerTurnFace, letterCode, reduceCtorEq, ite_false, Option.some.injEq, raw] at on
    cases right : goingRight word j.val <;> simp [right, onFace] at on <;> omega

/-- The inner face of each turn lies strictly inside one accepted trace
interval, even if several feet share a contact code. -/
theorem Trace.unique_inner_turn_segment
    {capOK : Prepared word exterior → Fin 3 → Bool}
    {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
    ∃! i : Fin trace.beforeLast.length,
      coordinate word exterior (trace.segment i).1 < x ∧ x < coordinate word exterior (trace.segment i).2 :=
  trace.unique_letter_segment valid opened j (innerTurnFace word j) (innerTurnCode_not_station turn)

/-- A finite wall of a strip between nonopening stations cannot contain
either face of a turn. Its marker slice stays within a single run. -/
theorem turn_excluded_from_checked_wall (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vOther : v.candidate.station ≠ exterior) (uOther : u.candidate.station ≠ exterior)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {l r : Fin (word.length + 1)}
    (leftGap : strip.left.wallGap above = some l) (rightGap : strip.right.wallGap above = some r)
    (j : Fin word.length) (turn : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
    (face : Bool) :
    rotated (4 * (word.length + 1)) origin (letterCode word j face) ∉
      Set.uIoo (v.contacts.wallFoot (v.port p) above) (u.contacts.wallFoot (u.port q) above) := by
  have bound : letterCode word j face ≤ 4 * (word.length + 1) := by
    have hj := j.isLt
    cases face <;> simp [letterCode, onFace]; omega
  rw [(strip.finite_foot_interval v u p q vMouth uMouth vOther uOther above leftGap rightGap).2.2.2 opened bound]
  have span : WallSpan word (strip.left.wallGap above) (strip.right.wallGap above) := by
    cases above
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  rw [leftGap, rightGap] at span
  exact rawWallPosition_no_station_face span _ _ _ turn face


/-- The finite wall leaving the upper port of the opening also excludes
turns. Its first raw foot is the origin of the opened boundary. -/
theorem turn_excluded_from_opening_wall (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (vRoot : v.candidate.station = exterior) (kind : v.port p = .upper)
    (uOther : u.candidate.station ≠ exterior)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {l r : Fin (word.length + 1)}
    (leftGap : strip.left.wallGap true = some l) (rightGap : strip.right.wallGap true = some r)
    (j : Fin word.length) (turn : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
    (face : Bool) :
    rotated (4 * (word.length + 1)) origin (letterCode word j face) ∉
      Set.uIoo (v.contacts.wallFoot (v.port p) true) (u.contacts.wallFoot (u.port q) true) := by
  let period := 4 * (word.length + 1)
  let L := rawWallPosition l true ((v.port p).incidentWall true) true
  let R := rawWallPosition r false ((u.port q).incidentWall true) true
  have LBound : L ≤ period := rawWallPosition_bound _ _ _ _
  have RBound : R ≤ period := rawWallPosition_bound _ _ _ _
  have oBound : origin < period := (stationOnBoundary_bounds opened).1
  obtain ⟨dirL, dirR, _, _⟩ := readStrip_fields strip.read
  have leftCode := v.finite_foot_coordinate p opened vMouth true leftGap
  have rightCode := u.finite_foot_coordinate q opened uMouth true rightGap
  rw [dirL] at leftCode
  rw [dirR] at rightCode
  change v.contacts.wallFoot (v.port p) true = rotated period origin (L % period) at leftCode
  change u.contacts.wallFoot (u.port q) true = rotated period origin (R % period) at rightCode
  have atOrigin : v.contacts.wallFoot (v.port p) true = 1 := by
    simp [kind, ExteriorCandidate.openContacts_at_opening v.contacts_eq vRoot, OpenCut.wallFoot, OpenCut.portFeet]
  have hPos := u.wallFoot_above_opening q true uOther
  have atLeft : L % period = origin := by
    have rawEq : rotated period origin (L % period) = rotated period origin origin := by
      rw [← leftCode, atOrigin]
      simp [rotated]
    exact rotated_injective oBound (Nat.mod_lt _ (by unfold period; omega)) oBound rawEq
  have rightNe : R % period ≠ origin := by
    intro eq
    rw [rightCode, eq] at hPos
    simp [rotated] at hPos
  have span := strip.wall_spans.2
  change strip.left.lower = some l at leftGap
  change strip.right.lower = some r at rightGap
  rw [leftGap, rightGap] at span
  have rawOrder : L ≤ R := rawWallPosition_order span _ _ true
  have Lstrict : L < period := by
    by_contra! large
    have LR : L = R := by omega
    exact rightNe (LR ▸ atLeft)
  have originEq : L = origin := by rwa [Nat.mod_eq_of_lt Lstrict] at atLeft
  have next : origin < R := by
    refine lt_of_le_of_ne (originEq ▸ rawOrder) ?_
    intro eq
    exact rightNe (by rw [← eq, Nat.mod_eq_of_lt oBound])
  rw [rotated_mod_of_ne oBound RBound rightNe] at rightCode
  intro inside
  rw [atOrigin, rightCode, Set.uIoo_of_lt (by rwa [rightCode] at hPos)] at inside
  have strict : origin < letterCode word j face ∧ letterCode word j face < R := by
    change 1 < rotated period origin (letterCode word j face) ∧
      rotated period origin (letterCode word j face) < rotated period origin R at inside
    unfold rotated at inside
    rw [ite_eq_right (Nat.not_lt_of_ge next.le)] at inside
    split at inside <;> omega
  have rawInside : letterCode word j face ∈ Set.uIoo L R :=
    Set.Ioo_subset_uIoo ⟨by simpa [originEq] using strict.1, strict.2⟩
  exact rawWallPosition_no_station_face span _ _ _ turn face rawInside


open HiddenTree

private theorem turn_excluded_from_active_strip (v u : Prepared word exterior) (p q : Fin 3)
    (strip : PortStrip word v.state u.state (v.port p) (u.port q))
    (vMouth : mouth word v.state.gluing (v.port p) = some strip.left)
    (uMouth : mouth word u.state.gluing (u.port q) = some strip.right)
    (uOther : u.candidate.station ≠ exterior) (upperPort : v.candidate.station = exterior → v.port p = .upper)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) (aPos : 0 < v.contacts.wallFoot (v.port p) above)
    (bPos : 0 < u.contacts.wallFoot (u.port q) above)
    (j : Fin word.length) (turn : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
    (face : Bool) :
    rotated (4 * (word.length + 1)) origin (letterCode word j face) ∉
      Set.uIoo (v.contacts.wallFoot (v.port p) above) (u.contacts.wallFoot (u.port q) above) := by
  have span : WallSpan word (strip.left.wallGap above) (strip.right.wallGap above) := by
    cases above
    · exact strip.wall_spans.1
    · exact strip.wall_spans.2
  cases leftGap : strip.left.wallGap above <;> cases rightGap : strip.right.wallGap above
  · have a := (v.wallFoot_bands p vMouth above aPos).1
    have b := (u.wallFoot_bands q uMouth above bPos).1
    rw [leftGap] at a
    rw [rightGap] at b
    have aBound : centerlineEnd word < v.contacts.wallFoot (v.port p) above := by simpa using a
    have bBound : centerlineEnd word < u.contacts.wallFoot (u.port q) above := by simpa using b
    have rawBound : letterCode word j face < 4 * (word.length + 1) := by
      have bound := j.isLt
      cases face <;> simp [letterCode, onFace]
      omega
    have xBound := (rotated_bounds (stationOnBoundary_bounds opened).1 rawBound).2
    rw [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]
    unfold centerlineEnd at aBound bBound
    omega
  · simp [WallSpan, leftGap, rightGap] at span
  · simp [WallSpan, leftGap, rightGap] at span
  · by_cases atRoot : v.candidate.station = exterior
    · cases above with
      | true =>
        exact turn_excluded_from_opening_wall v u p q strip vMouth uMouth atRoot (upperPort atRoot)
          uOther opened leftGap rightGap j turn face
      | false =>
        have h := (ExteriorCandidate.openContacts_opening_no_finite v.contacts_eq opened atRoot).1
        have eq := upperPort atRoot
        cases incident : incidentGaps word v.state.gluing.station with
        | none => simp [mouth, incident] at vMouth
        | some data =>
          obtain ⟨dir, up, down⟩ := data
          simp only [eq, mouth, incident] at vMouth
          have upperNone : strip.left.upper = none :=
            (congrArg Mouth.upper (Option.some.inj vMouth)).symm.trans h
          change strip.left.upper = some _ at leftGap
          rw [upperNone] at leftGap
          contradiction
    · exact turn_excluded_from_checked_wall v u p q strip vMouth uMouth atRoot uOther
        opened above leftGap rightGap j turn face

private theorem turn_excluded_from_connection
    (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : Tree (Prepared.all word exterior).length 3}
    (valid : ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (vMem : t.Contains v) (uMem : t.Contains u)
    (connection : Connection (searchOracles word exterior capOK) v p u q)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
    (face : Bool) :
    let cs := (Prepared.all word exterior).get
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
    ¬ ((cs v).cut.start p < x ∧ x < (cs u).cut.stop q) := by
  let cs := (Prepared.all word exterior).get
  have out : (separation cs).portOf v u = some p := connection.out
  have back : (separation cs).portOf u v = some q := connection.back
  obtain ⟨strip⟩ := connection_portStrip capOK connection
  obtain ⟨dirL, dirR, _, _⟩ := readStrip_fields strip.read
  have vOrient := accepted_cut_orientation capOK valid v vMem
  have uOrient := accepted_cut_orientation capOK valid u uMem
  have vPos := (separating_port_positive cs out).1
  have uPos := (separating_port_positive cs back).2
  have other {a b : Fin (Prepared.all word exterior).length} {k : Fin 3} {m : Mouth word.length}
      (side : (separation cs).portOf a b = some k)
      (orientation : (cs a).Oriented)
      (read : mouth word (cs a).state.gluing ((cs a).port k) = some m)
      (leftward : m.rightward = false) : (cs a).candidate.station ≠ exterior := by
    intro root
    have port := separation_at_opening cs root side
    have dir := (cs a).mouth_direction k read
    rw [port, (cs a).oriented_opening_facesRight orientation root, leftward] at dir
    contradiction
  rcases strip.mouths with left | right
  · have first := ((cs v).oriented_mouth_bounds p vOrient left.1).1
    have stop := ((cs u).oriented_mouth_bounds q uOrient left.2.1).2
    rw [dirL] at first
    rw [dirR] at stop
    rw [first] at vPos
    rw [stop] at uPos
    have noTurn := turn_excluded_from_active_strip (cs v) (cs u) p q strip left.1 left.2.1
      (other back uOrient left.2.1 dirR) (fun root => separation_at_opening cs root out)
      opened true vPos uPos j turn face
    dsimp only
    rw [first, stop]
    exact fun h => noTurn (Set.Ioo_subset_uIoo h)
  · have first := ((cs v).oriented_mouth_bounds p vOrient right.1).1
    have stop := ((cs u).oriented_mouth_bounds q uOrient right.2.1).2
    rw [dirR] at first
    rw [dirL] at stop
    rw [first] at vPos
    rw [stop] at uPos
    have noTurn := turn_excluded_from_active_strip (cs u) (cs v) q p strip.swap right.2.1 right.1
      (other out vOrient right.1 dirR) (fun root => separation_at_opening cs root back)
      opened false uPos vPos j turn face
    dsimp only
    rw [first, stop]
    rw [Set.uIoo_comm] at noTurn
    exact fun h => noTurn (Set.Ioo_subset_uIoo h)

open HiddenTree.Boundary

private theorem coordinate_arrival (v : Fin (Prepared.all word exterior).length) (p : Fin 3) :
    coordinate word exterior (v, nextPort p) = ((Prepared.all word exterior).get v).cut.stop p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;> rfl

/-- No checked connection can account for the inner face of a turn.
The unique interval containing that face is an inactive port's cap. -/
theorem Trace.inner_turn_in_inactive_port
    {capOK : Prepared word exterior → Fin 3 → Bool}
    {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace capOK root child)
    (valid : ValidTree (searchOracles word exterior capOK) (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
    ∃ i : Fin trace.beforeLast.length, trace.Covers i x ∧
      let a := (trace.segment i).1
      let b := (trace.segment i).2
      (Tree.node root child).Contains a.1 ∧
        ((Prepared.all word exterior).get a.1).active a.2 = false ∧
        b = (a.1, nextPort a.2) := by
  obtain ⟨i, ⟨lo, hi⟩, _⟩ := trace.unique_inner_turn_segment valid opened j turn
  have turnStation : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) := by
    rcases turn with east | west
    · exact Or.inr (Or.inr (Or.inl (by simp [east])))
    · exact Or.inr (Or.inr (Or.inr (by simp [west])))
  have classify {a b : Visit word exterior}
      (move : Step (searchOracles word exterior capOK) (.node root child) a b)
      (lo' : coordinate word exterior a <
        rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j)))
      (hi' : rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j)) <
        coordinate word exterior b) :
      (Tree.node root child).Contains a.1 ∧
        ((Prepared.all word exterior).get a.1).active a.2 = false ∧
        b = (a.1, nextPort a.2) := by
    cases move with
    | cap mem off => exact ⟨mem, by simpa only [searchOracles_active_eq] using off, rfl⟩
    | descend edge connection =>
      rw [coordinate_arrival] at hi'
      exact (turn_excluded_from_connection capOK valid edge.endpoints.1 edge.endpoints.2
        connection opened j turnStation _ ⟨lo', hi'⟩).elim
    | ascend edge connection =>
      rw [coordinate_arrival] at hi'
      exact (turn_excluded_from_connection capOK valid edge.endpoints.2 edge.endpoints.1
        connection.symm opened j turnStation _ ⟨lo', hi'⟩).elim
  exact ⟨i, ⟨lo.le, hi⟩, classify (trace.segment_step i) lo hi⟩

private theorem turn_excluded_from_lower_opening (v : Prepared word exterior) (p : Fin 3)
    (orientation : v.Oriented) (checked : checkOpeningStrip word exterior v.state (v.port p) = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word))
    (face : Bool) :
    ¬ v.cut.start p < rotated (4 * (word.length + 1)) origin (letterCode word j face) := by
  let period := 4 * (word.length + 1)
  have oBound : origin < period := (stationOnBoundary_bounds opened).1
  have rawBound : letterCode word j face < period := by
    have hj := j.isLt
    cases face <;> simp [letterCode, onFace, period]
    omega
  obtain ⟨⟨dir, incTop, incBot⟩, atStation⟩ := v.incidentGaps_some
  have hasMouth : ∃ m, mouth word v.state.gluing (v.port p) = some m := by
    cases v.port p <;> simp [mouth, atStation]
  obtain ⟨tip, read⟩ := hasMouth
  obtain ⟨up, lower, ⟨rays, bottom⟩, incident, strip⟩ := opening_strip_read read checked
  have side := (readStrip_fields strip).2.1
  have span := (readStrip_wall_spans strip).1
  obtain ⟨g, top⟩ : ∃ g, tip.upper = some g := by
    cases gap : tip.upper <;> simp [WallSpan, gap] at span ⊢
  rw [top] at span
  let L := rawWallPosition lower true true false
  let R := rawWallPosition g false ((v.port p).incidentWall false) false
  have oEq : L % period = origin := by
    obtain ⟨position, station⟩ := incident_wall_position incident false
    change rawWallPosition lower true true false % period = origin
    unfold rawWallPosition
    change wallPosition lower true true = 2 * exterior.val at position
    rw [position]
    exact Option.some.inj (station.symm.trans opened)
  have code := v.finite_foot_coordinate p opened read false (show tip.wallGap false = some g from top)
  rw [side] at code
  change v.contacts.wallFoot (v.port p) false = rotated period origin (R % period) at code
  have other := (v.opening_tip_bounds p orientation checked).1
  have away := v.wallFoot_above_opening p false other
  have noOrigin : R % period ≠ origin := by
    intro he
    rw [code, he] at away
    simp [rotated] at away
  have RBound : R ≤ period := rawWallPosition_bound _ _ _ _
  have LBound : L ≤ period := rawWallPosition_bound _ _ _ _
  have rawOrder : R ≤ L := rawWallPosition_order span true ((v.port p).incidentWall false) false
  have rawStrict : R < L := lt_of_le_of_ne rawOrder (fun eq => noOrigin (eq.symm ▸ oEq))
  rw [rotated_mod_of_ne oBound RBound noOrigin] at code
  rw [(v.oriented_mouth_bounds p orientation read).1, side, code]
  intro inside
  have inRaw : R < letterCode word j face ∧ letterCode word j face < L := by
    by_cases endpoint : L = period
    · have zero : origin = 0 := by simpa [endpoint] using oEq.symm
      rw [zero] at inside
      simp [rotated] at inside
      exact ⟨by omega, endpoint.symm ▸ rawBound⟩
    · have Lstrict : L < period := lt_of_le_of_ne LBound endpoint
      have oIsLeft : origin = L := by simpa only [Nat.mod_eq_of_lt Lstrict] using oEq.symm
      rw [oIsLeft] at inside
      unfold rotated at inside
      rw [ite_eq_left rawStrict] at inside
      split at inside <;> omega
  exact rawWallPosition_no_station_face span _ _ _ turn face
    (by rw [Set.uIoo_comm]; exact Set.Ioo_subset_uIoo inRaw)


/-- Each turn's inner face is covered by a checked finite cap. Neither
of the exterior cap types can cover such a face. -/
theorem Trace.inner_turn_in_finite_cap
    {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace (fun v p => checkCap word exterior v.state (v.port p)) root child)
    (valid : ValidTree (searchOracles word exterior (fun v p => checkCap word exterior v.state (v.port p)))
      (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
    ∃ i : Fin trace.beforeLast.length, trace.Covers i x ∧
      let a := (trace.segment i).1
      let v := (Prepared.all word exterior).get a.1
      (Tree.node root child).Contains a.1 ∧ v.active a.2 = false ∧
        checkFiniteCap word v.state (v.port a.2) = true := by
  let caps := fun (v : Prepared word exterior) p => checkCap word exterior v.state (v.port p)
  obtain ⟨i, cover, mem, off, arrives⟩ := trace.inner_turn_in_inactive_port valid opened j turn
  let a := (trace.segment i).1
  let v := (Prepared.all word exterior).get a.1
  let raw := letterCode word j (innerTurnFace word j)
  let x := rotated (4 * (word.length + 1)) origin raw
  have step := arrives
  change (trace.segment i).2 = (a.1, nextPort a.2) at step
  have over : v.cut.start a.2 ≤ x ∧ x < v.cut.stop a.2 := by
    refine ⟨cover.1, ?_⟩
    have last := cover.2
    rw [step, coordinate_arrival] at last
    exact last
  have noFoot : ¬ v.cut.OnCut x := letter_coordinate_off_cut v opened j _ (innerTurnCode_not_station turn)
  have ltStart : v.cut.start a.2 < x := by
    refine lt_of_le_of_ne over.1 (fun eq => noFoot ?_)
    rw [← eq]
    exact BoundaryCut.JoinedByWalls.start_onCut _ _
  have turnStation : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) := by
    rcases turn with east | west
    · exact Or.inr (Or.inr (Or.inl (by simp [east])))
    · exact Or.inr (Or.inr (Or.inr (by simp [west])))
  have rawBound : raw < 4 * (word.length + 1) := by
    have h := j.isLt
    dsimp only [raw]
    cases face : innerTurnFace word j <;> simp [letterCode, onFace]
    omega
  have originBound := (stationOnBoundary_bounds opened).1
  have xBound : x ≤ centerlineEnd word := (rotated_bounds originBound rawBound).2
  have rawNe : raw ≠ origin := by
    intro eq
    apply innerTurnCode_not_station turn exterior
    change stationOnBoundary word exterior = some raw
    rw [eq]
    exact opened
  have xPos : 1 < x := by
    unfold x rotated
    split <;> omega
  have checked := accepted_inactive_cap caps valid mem a.2 off
  have orientation := accepted_cut_orientation caps valid a.1 mem
  refine ⟨i, cover, mem, off, ?_⟩
  rcases v.checked_cap_cases a.2 checked with finite | ⟨top, bottom, kind⟩ | opening
  · exact finite
  · by_cases root' : v.candidate.station = exterior
    · have stop := v.exterior_cap_at_opening_end a.2 orientation root' (kind.imp_right And.left)
      exact (not_lt_of_ge (stop.trans xPos.le) over.2).elim
    · have opposite := kind.resolve_right (fun h => root' h.2)
      have start := v.nonopening_exterior_cap_start a.2 root' opposite top bottom
      exact (not_lt_of_ge (over.1.trans xBound) start).elim
  · exact (turn_excluded_from_lower_opening v a.2 orientation opening opened j turnStation _ ltStart).elim


private theorem turn_reverses_direction {j : Fin word.length}
    (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    goingRight word (j.val + 1) = !goingRight word j.val := by
  have step := runNumber_step (word := word) j.isLt
  rcases turn with label | label <;> simp [label, toRay] at step
  all_goals
    change (runNumber word (j.val + 1) % 2 == 0) = !(runNumber word j.val % 2 == 0)
    rw [step]
    by_cases even : runNumber word j.val % 2 = 0
    · have odd : (runNumber word j.val + 1) % 2 ≠ 0 := by omega
      simp [even, odd]
    · have zero : (runNumber word j.val + 1) % 2 = 0 := by omega
      simp [even, zero]

/-- At the terminal turn of a finite cap, each of its incident wall
endpoints uses the raw code on the turn's inner face. -/
theorem finiteCap_inner_wallCode {m cap : Mouth word.length} {upper : Fin (word.length + 1)}
    (closed : finiteCap word m = some cap) (mUpper : m.upper = some upper) :
    ∃ j : Fin word.length, (word[j.val] = .east ∨ word[j.val] = .west) ∧
      (runEnd word upper m.rightward).station.val = j.val + 1 ∧ cap.rightward = !m.rightward ∧
      ∀ above, ∃ g, cap.wallGap above = some g ∧
        rawWallPosition g cap.rightward true above = letterCode word j (innerTurnFace word j) := by
  obtain ⟨u, lower, upperEq, _, meet, capEq, turn⟩ := finiteCap_target closed
  have eqUpper : u = upper := Option.some.inj (upperEq.symm.trans mUpper)
  subst u
  let up := runEnd word upper m.rightward
  let down := runEnd word lower m.rightward
  let q := up.station
  change q = down.station at meet
  change cap = ⟨!m.rightward, some up.gap, some down.gap, 0⟩ at capEq
  change (word[q.val - 1]? = some .east ∧ up.gap.val + 1 = q.val ∧ down.gap.val = q.val) ∨
    (word[q.val - 1]? = some .west ∧ down.gap.val + 1 = q.val ∧ up.gap.val = q.val) at turn
  have pos : 0 < q.val := by rcases turn with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  have idx : q.val - 1 < word.length := by
    by_contra! late
    have none := List.getElem?_eq_none (l := word) late
    rcases turn with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [none] at h <;> contradiction
  let j : Fin word.length := ⟨q.val - 1, idx⟩
  have qIndex : q.val = j.val + 1 := by dsimp [j]; omega
  rw [List.getElem?_eq_getElem idx] at turn
  have read : word[j.val] = .east ∨ word[j.val] = .west := by
    rcases turn with ⟨e, _, _⟩ | ⟨w, _, _⟩
    · exact Or.inl (Option.some.inj e)
    · exact Or.inr (Option.some.inj w)
  have reversed := turn_reverses_direction read
  refine ⟨j, read, qIndex, by simp [capEq], ?_⟩
  intro above
  rcases turn with ⟨code, before, after⟩ | ⟨code, before, after⟩
  · have east : word[j.val] = .east := Option.some.inj code
    have upIndex : up.gap.val = j.val := by omega
    have downIndex : down.gap.val = j.val + 1 := after.trans qIndex
    have upDir : goingRight word up.gap.val = m.rightward :=
      arriving_run_direction word upper m.rightward before
    have downDir : goingRight word down.gap.val = !m.rightward := by
      rw [downIndex, reversed, ← upIndex, upDir]
    have inner : innerTurnFace word j = !m.rightward := by
      simp only [innerTurnFace, east, ite_true]
      rw [← upIndex, upDir]
    have upPos : wallPosition up.gap (!m.rightward) true = 2 * (j.val + 1) := by
      unfold wallPosition
      rw [upDir, upIndex]
      cases m.rightward <;> rfl
    have downPos : wallPosition down.gap (!m.rightward) true = 2 * (j.val + 1) := by
      unfold wallPosition
      rw [downDir, downIndex]
      simp
    cases above
    · refine ⟨up.gap, by rw [capEq]; rfl, ?_⟩
      change onFace word.length (wallPosition up.gap cap.rightward true)
        (!goingRight word up.gap.val) = _
      rw [capEq, letterCode, inner, upDir]
      rw [upPos]
    · refine ⟨down.gap, by rw [capEq]; rfl, ?_⟩
      change onFace word.length (wallPosition down.gap cap.rightward true)
        (goingRight word down.gap.val) = _
      rw [capEq, letterCode, inner, downDir]
      rw [downPos]
  · have west : word[j.val] = .west := Option.some.inj code
    have downIndex : down.gap.val = j.val := by omega
    have upIndex : up.gap.val = j.val + 1 := after.trans qIndex
    have downDir : goingRight word down.gap.val = m.rightward :=
      arriving_run_direction word lower m.rightward (before.trans (congrArg Fin.val meet))
    have upDir : goingRight word up.gap.val = !m.rightward := by
      rw [upIndex, reversed, ← downIndex, downDir]
    have inner : innerTurnFace word j = m.rightward := by
      simp only [innerTurnFace, west, reduceCtorEq, ite_false]
      rw [← downIndex, downDir]
    have upPos : wallPosition up.gap (!m.rightward) true = 2 * (j.val + 1) := by
      unfold wallPosition
      rw [upDir, upIndex]
      simp
    have downPos : wallPosition down.gap (!m.rightward) true = 2 * (j.val + 1) := by
      unfold wallPosition
      rw [downDir, downIndex]
      cases m.rightward <;> rfl
    cases above
    · refine ⟨up.gap, by rw [capEq]; rfl, ?_⟩
      change onFace word.length (wallPosition up.gap cap.rightward true)
        (!goingRight word up.gap.val) = _
      rw [capEq, letterCode, inner, upDir]
      rw [upPos, Bool.not_not]
    · refine ⟨down.gap, by rw [capEq]; rfl, ?_⟩
      change onFace word.length (wallPosition down.gap cap.rightward true)
        (goingRight word down.gap.val) = _
      rw [capEq, letterCode, inner, downDir]
      rw [downPos]

private theorem rotated_wall_order {l r : Fin (word.length + 1)}
    (span : WallSpan word (some l) (some r)) (lIncident rIncident above : Bool)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (avoid : let L := rawWallPosition l true lIncident above
     let R := rawWallPosition r false rIncident above
     L ≠ origin ∧ R ≠ origin) :
    let L := rawWallPosition l true lIncident above
    let R := rawWallPosition r false rIncident above
    let period := 4 * (word.length + 1)
    (if above then rotated period origin L ≤ rotated period origin R
      else rotated period origin R ≤ rotated period origin L) ∧
    ∀ raw ≤ period, rotated period origin raw ∈
        Set.uIoo (rotated period origin L) (rotated period origin R) ↔ raw ∈ Set.uIoo L R := by
  let L := rawWallPosition l true lIncident above
  let R := rawWallPosition r false rIncident above
  let period := 4 * (word.length + 1)
  change L ≠ origin ∧ R ≠ origin at avoid
  have originBound : origin < period := (stationOnBoundary_bounds opened).1
  have lBound : L ≤ period := rawWallPosition_bound _ _ _ _
  have rBound : R ≤ period := rawWallPosition_bound _ _ _ _
  have clear : origin ∉ Set.uIoo L R := rawWallPosition_no_station span _ _ _ opened
  have order : if above then L ≤ R else R ≤ L := rawWallPosition_order span _ _ _
  refine ⟨?_, ?_⟩
  · cases above
    · exact (rotated_le_iff originBound avoid.2.symm avoid.1.symm
        (by simpa only [Set.uIoo_comm] using clear)).mpr order
    · exact (rotated_le_iff originBound avoid.1.symm avoid.2.symm clear).mpr order
  · intro raw bound
    exact rotated_uIoo_iff lBound rBound bound originBound avoid.1.symm avoid.2.symm clear

private theorem checked_facing_wallSpan {l r : Mouth word.length} {before after}
    (checked : checkFacingWithCoverage word l r before after = true) (above : Bool) :
    WallSpan word (l.wallGap above) (r.wallGap above) := by
  cases code : readStrip word l r with
  | none => simp [checkFacingWithCoverage, code] at checked
  | some rays =>
    obtain ⟨top, bottom⟩ := rays
    obtain ⟨upper, lower⟩ := readStrip_wall_spans code
    cases above
    · exact upper
    · exact lower

private theorem finite_cap_source_not_opening (v : Prepared word exterior) (p : Fin 3)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    {m cap : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (closed : finiteCap word m = some cap) : v.candidate.station ≠ exterior := by
  obtain ⟨up, down, upper, lower, _⟩ := finiteCap_target closed
  intro root
  obtain ⟨noTop, noBot⟩ := ExteriorCandidate.openContacts_opening_no_finite v.contacts_eq opened root
  obtain ⟨⟨side, incTop, incBot⟩, incident⟩ := v.incidentGaps_some
  cases kind : v.port p <;> simp only [mouth, kind, incident] at read <;> cases read
  · change v.candidate.gluing.topGap = some up at upper
    rw [noTop] at upper
    contradiction
  · change v.candidate.gluing.bottomGap = some down at lower
    rw [noBot] at lower
    contradiction
  · change v.candidate.gluing.topGap = some up at upper
    rw [noTop] at upper
    contradiction

theorem finite_cap_wall_half (v : Prepared word exterior) (p : Fin 3) {m cap : Mouth word.length}
    (read : mouth word v.state.gluing (v.port p) = some m) (closed : finiteCap word m = some cap)
    (checked : checkFiniteCap word v.state (v.port p) = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {g h : Fin (word.length + 1)}
    (source : m.wallGap above = some g) (target : cap.wallGap above = some h)
    {j : Fin word.length} (closing : word[j.val] = .east ∨ word[j.val] = .west)
    (rawTarget : rawWallPosition h cap.rightward true above = letterCode word j (innerTurnFace word j)) :
    let period := 4 * (word.length + 1)
    let a := v.contacts.wallFoot (v.port p) above
    let tip := rotated period origin (letterCode word j (innerTurnFace word j))
    (if above = m.rightward then a ≤ tip else tip ≤ a) ∧
      (∀ (k : Fin word.length) (face : Bool),
        IsStation word (⟨k.val + 1, by have := k.isLt; omega⟩ : WordPoint word) →
        rotated period origin (letterCode word k face) ∉ Set.uIoo a tip) ∧
      (∀ (k : Fin word.length) (face : Bool),
        rotated period origin (letterCode word k face) ∈ Set.uIoo a tip ↔
          min g.val h.val ≤ k.val ∧ k.val < max g.val h.val ∧
          face = (if above then goingRight word g.val else !goingRight word g.val)) ∧
      ∀ (k : Fin (word.length + 1)) (face : Bool),
        rotated period origin (gapOnBoundary word k face) ∈ Set.uIoo a tip → face = above := by
  obtain ⟨_, _, _, _, _, capEq, _⟩ := finiteCap_target closed
  have other := finite_cap_source_not_opening v p opened read closed
  let period := 4 * (word.length + 1)
  let a := v.contacts.wallFoot (v.port p) above
  let A := rawWallPosition g m.rightward ((v.port p).incidentWall above) above
  let B := rawWallPosition h cap.rightward true above
  have aCode := v.finite_foot_coordinate p opened read above source
  change a = rotated period origin (A % period) at aCode
  have aPos := v.wallFoot_above_opening p above other
  change 1 < a at aPos
  have originBound : origin < period := (stationOnBoundary_bounds opened).1
  have ABound : A ≤ period := rawWallPosition_bound _ _ _ _
  have modNe : A % period ≠ origin := by
    intro eq
    rw [aCode, eq] at aPos
    simp [rotated] at aPos
  rw [rotated_mod_of_ne originBound ABound modNe] at aCode
  have ANe : A ≠ origin := fun eq => modNe (by rw [eq, Nat.mod_eq_of_lt originBound])
  have BNe : B ≠ origin := by
    intro eq
    apply innerTurnCode_not_station closing exterior
    rwa [← rawTarget, show rawWallPosition h cap.rightward true above = origin from eq]
  have capDir : cap.rightward = !m.rightward := by simp [capEq]
  let tip := rotated period origin (letterCode word j (innerTurnFace word j))
  change (if above = m.rightward then a ≤ tip else tip ≤ a) ∧
    (∀ k face, _ → rotated period origin (letterCode word k face) ∉ Set.uIoo a tip) ∧
    (∀ k face, rotated period origin (letterCode word k face) ∈ Set.uIoo a tip ↔ _) ∧ _
  dsimp only [tip]
  rw [← rawTarget, aCode]
  have facts {l r : Fin (word.length + 1)} (span : WallSpan word (some l) (some r))
      (li ri : Bool)
      (avoid : rawWallPosition l true li above ≠ origin ∧ rawWallPosition r false ri above ≠ origin) :=
    rotated_wall_order span li ri above opened avoid
  have letterBound (k : Fin word.length) (face : Bool) : letterCode word k face ≤ period := by
    have bound := k.isLt
    cases face <;> simp [letterCode, onFace, period]
    omega
  cases dir : m.rightward
  · have facing : checkFacingWithCoverage word cap m none (endpointState v.state (v.port p)) = true :=
      by simpa [checkFiniteCap, read, closed, dir] using checked
    have span := checked_facing_wallSpan facing above
    rw [target, source] at span
    obtain ⟨order, inside⟩ := facts span true ((v.port p).incidentWall above)
      (by simpa [A, B, dir, capDir] using And.intro BNe ANe)
    simp only [A, dir, capDir, Bool.not_false]
    refine ⟨by cases above <;> simpa using order, ?_, ?_, ?_⟩
    · intro k face turn atWall
      exact rawWallPosition_no_station_face span _ _ _ turn face
        ((inside _ (letterBound k face)).mp (by rwa [Set.uIoo_comm]))
    · intro k face
      rw [Set.uIoo_comm, inside _ (letterBound k face), letterCode_inside_finite_wall span]
      have same := congrArg (fun n : Nat => n % 2 == 0) span.1
      change goingRight word h.val = goingRight word g.val at same
      rw [same, Nat.min_comm, Nat.max_comm]
    · intro k face atWall
      change rotated period origin (gapOnBoundary word k face) ∈
        Set.uIoo a (rotated period origin (rawWallPosition h true true above)) at atWall
      rw [aCode, show A = rawWallPosition g false ((v.port p).incidentWall above) above by simp [A, dir]] at atWall
      rw [Set.uIoo_comm] at atWall
      exact (rawWallPosition_gap_between span _ _ _
        ((inside _ (gapOnBoundary_bounds word k face).1.le).mp atWall)).2
  · have facing : checkFacingWithCoverage word m cap (endpointState v.state (v.port p)) none = true :=
      by simpa [checkFiniteCap, read, closed, dir] using checked
    have span := checked_facing_wallSpan facing above
    rw [target, source] at span
    obtain ⟨order, inside⟩ := facts span ((v.port p).incidentWall above) true
      (by simpa [A, B, dir, capDir] using And.intro ANe BNe)
    simp only [A, dir, capDir, Bool.not_true]
    refine ⟨by cases above <;> simpa using order, ?_, ?_, ?_⟩
    · intro k face turn atWall
      exact rawWallPosition_no_station_face span _ _ _ turn face ((inside _ (letterBound k face)).mp atWall)
    · intro k face
      rw [inside _ (letterBound k face), letterCode_inside_finite_wall span]
    · intro k face atWall
      change rotated period origin (gapOnBoundary word k face) ∈
        Set.uIoo a (rotated period origin (rawWallPosition h false true above)) at atWall
      rw [aCode, show A = rawWallPosition g true ((v.port p).incidentWall above) above by simp [A, dir]] at atWall
      exact (rawWallPosition_gap_between span _ _ _
        ((inside _ (gapOnBoundary_bounds word k face).1.le).mp atWall)).2

/-- The inner face of the terminal turn separates the two wall slices
of a finite cap in the opened boundary order. -/
theorem finite_cap_separates_wall_letters (v : Prepared word exterior) (p : Fin 3)
    {m cap : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (closed : finiteCap word m = some cap) (checked : checkFiniteCap word v.state (v.port p) = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    ∃ tip : Nat, ∀ (above : Bool) {g h : Fin (word.length + 1)},
      m.wallGap above = some g → cap.wallGap above = some h →
      ∀ (j : Fin word.length) (face : Bool),
        min g.val h.val ≤ j.val → j.val < max g.val h.val →
        face = (if above then goingRight word g.val else !goingRight word g.val) →
        let x := rotated (4 * (word.length + 1)) origin (letterCode word j face)
        if above = m.rightward then x < tip else tip < x := by
  obtain ⟨_, _, top, _, _⟩ := finiteCap_target closed
  obtain ⟨j, turn, _, _, wall⟩ := finiteCap_inner_wallCode closed top
  let tip := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
  refine ⟨tip, ?_⟩
  intro above g h source target k face lo hi side
  obtain ⟨endGap, atEnd, raw⟩ := wall above
  have eq : endGap = h := Option.some.inj (atEnd.symm.trans target)
  subst endGap
  obtain ⟨order, _, inside, _⟩ := finite_cap_wall_half v p read closed checked opened above source target turn raw
  have within := (inside k face).mpr ⟨lo, hi, side⟩
  let foot := v.contacts.wallFoot (v.port p) above
  let x := rotated (4 * (word.length + 1)) origin (letterCode word k face)
  change x ∈ Set.uIoo foot tip at within
  change (if above = m.rightward then foot ≤ tip else tip ≤ foot) at order
  change if above = m.rightward then x < tip else tip < x
  by_cases same : above = m.rightward
  · rw [if_pos same] at order ⊢
    rw [Set.uIoo_of_le order] at within
    exact within.2
  · rw [if_neg same] at order ⊢
    rw [Set.uIoo_comm, Set.uIoo_of_le order] at within
    exact within.1

/-- A letter on either wall of a finite cap occurs inside its trace interval. -/
theorem finite_cap_wall_letters (v : Prepared word exterior) (p : Fin 3) (orient : v.Oriented)
    {m cap : Mouth word.length} (read : mouth word v.state.gluing (v.port p) = some m)
    (closed : finiteCap word m = some cap) (checked : checkFiniteCap word v.state (v.port p) = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (above : Bool) {g h : Fin (word.length + 1)}
    (source : m.wallGap above = some g) (target : cap.wallGap above = some h)
    (k : Fin word.length) (face : Bool)
    (first : min g.val h.val ≤ k.val) (last : k.val < max g.val h.val)
    (side : face = if above then goingRight word g.val else !goingRight word g.val) :
    let x := rotated (4 * (word.length + 1)) origin (letterCode word k face)
    v.cut.start p < x ∧ x < v.cut.stop p := by
  obtain ⟨upper, lower, top, bottom, _⟩ := finiteCap_target closed
  obtain ⟨j, turn, _, _, wall⟩ := finiteCap_inner_wallCode closed top
  obtain ⟨endGap, atEnd, raw⟩ := wall above
  have eq : endGap = h := Option.some.inj (atEnd.symm.trans target)
  subst endGap
  obtain ⟨otherGap, otherEnd, otherRaw⟩ := wall (!above)
  have atWall := finite_cap_wall_half v p read closed checked opened above source target turn raw
  obtain ⟨start, stop⟩ := v.oriented_mouth_bounds p orient read
  let tip := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
  let x := rotated (4 * (word.length + 1)) origin (letterCode word k face)
  change v.cut.start p < x ∧ x < v.cut.stop p
  have inside := (atWall.2.2.1 k face).mpr ⟨first, last, side⟩
  change x ∈ Set.uIoo (v.contacts.wallFoot (v.port p) above) tip at inside
  have otherSource : ∃ other, m.wallGap (!above) = some other := by
    cases above
    · exact ⟨lower, bottom⟩
    · exact ⟨upper, top⟩
  obtain ⟨other, otherSource⟩ := otherSource
  have otherOrder := (finite_cap_wall_half v p read closed checked opened (!above)
    otherSource otherEnd turn otherRaw).1
  change (if (!above) = m.rightward then v.contacts.wallFoot (v.port p) (!above) ≤ tip
    else tip ≤ v.contacts.wallFoot (v.port p) (!above)) at otherOrder
  have order := atWall.1
  change (if above = m.rightward then v.contacts.wallFoot (v.port p) above ≤ tip
    else tip ≤ v.contacts.wallFoot (v.port p) above) at order
  rw [start, stop]
  cases above <;> cases dir : m.rightward <;>
    simp only [dir, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at order otherOrder ⊢
  · rw [Set.uIoo_of_le order] at inside
    exact ⟨inside.1, inside.2.trans_le otherOrder⟩
  · rw [Set.uIoo_comm, Set.uIoo_of_le order] at inside
    exact ⟨otherOrder.trans_lt inside.1, inside.2⟩
  · rw [Set.uIoo_comm, Set.uIoo_of_le order] at inside
    exact ⟨otherOrder.trans_lt inside.1, inside.2⟩
  · rw [Set.uIoo_of_le order] at inside
    exact ⟨inside.1, inside.2.trans_le otherOrder⟩


/-- The boundary interval of a checked finite cap contains its terminal
turn's inner face, and no other station face. -/
theorem finite_cap_covers_terminal_turn (v : Prepared word exterior) (p : Fin 3) (orient : v.Oriented)
    {m cap : Mouth word.length} {upper : Fin (word.length + 1)}
    (read : mouth word v.state.gluing (v.port p) = some m) (closed : finiteCap word m = some cap)
    (top : m.upper = some upper) (checked : checkFiniteCap word v.state (v.port p) = true)
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin) :
    ∃ j : Fin word.length, (runEnd word upper m.rightward).station.val = j.val + 1 ∧
      let period := 4 * (word.length + 1)
      let tip := rotated period origin (letterCode word j (innerTurnFace word j))
      v.cut.start p < tip ∧ tip < v.cut.stop p ∧
      ∀ (k : Fin word.length) (face : Bool),
        IsStation word (⟨k.val + 1, by have := k.isLt; omega⟩ : WordPoint word) →
        v.cut.start p < rotated period origin (letterCode word k face) →
        rotated period origin (letterCode word k face) < v.cut.stop p → k = j := by
  obtain ⟨_, lower, mTop, mBottom, _⟩ := finiteCap_target closed
  obtain ⟨j, turn, station, _, wall⟩ := finiteCap_inner_wallCode closed top
  obtain ⟨up, hu, upCode⟩ := wall false
  obtain ⟨down, hd, downCode⟩ := wall true
  have upperHalf := finite_cap_wall_half v p read closed checked opened false
    (show m.wallGap false = some upper from top) hu turn upCode
  have lowerHalf := finite_cap_wall_half v p read closed checked opened true
    (show m.wallGap true = some lower from mBottom) hd turn downCode
  let period := 4 * (word.length + 1)
  let tip := rotated period origin (letterCode word j (innerTurnFace word j))
  obtain ⟨start, stop⟩ := v.oriented_mouth_bounds p orient read
  have weak : v.cut.start p ≤ tip ∧ tip ≤ v.cut.stop p := by
    rw [start, stop]
    cases dir : m.rightward
    · exact ⟨by simpa [dir] using upperHalf.1, by simpa [dir] using lowerHalf.1⟩
    · exact ⟨by simpa [dir] using lowerHalf.1, by simpa [dir] using upperHalf.1⟩
  have noFoot : ¬ v.cut.OnCut tip :=
    letter_coordinate_off_cut v opened j _ (innerTurnCode_not_station turn)
  have lo : v.cut.start p < tip := lt_of_le_of_ne weak.1 (fun eq => noFoot (eq ▸
    BoundaryCut.JoinedByWalls.start_onCut v.cut p))
  have hi : tip < v.cut.stop p := lt_of_le_of_ne weak.2 (fun eq => noFoot (eq.symm ▸
    BoundaryCut.JoinedByWalls.stop_onCut v.cut p))
  refine ⟨j, station, lo, hi, ?_⟩
  intro k face kStation a b
  let probe := rotated period origin (letterCode word k face)
  have before : probe ∉ Set.uIoo (v.cut.start p) tip := by
    rw [start]
    cases dir : m.rightward
    · exact upperHalf.2.1 k face kStation
    · exact lowerHalf.2.1 k face kStation
  have after : probe ∉ Set.uIoo tip (v.cut.stop p) := by
    rw [stop, Set.uIoo_comm]
    cases dir : m.rightward
    · exact lowerHalf.2.1 k face kStation
    · exact upperHalf.2.1 k face kStation
  have agree : probe = tip := by
    rcases lt_trichotomy probe tip with beforeTip | equal | afterTip
    · exact (before (Set.Ioo_subset_uIoo ⟨a, beforeTip⟩)).elim
    · exact equal
    · exact (after (Set.Ioo_subset_uIoo ⟨afterTip, b⟩)).elim
  have codeBound (n : Fin word.length) (f : Bool) : letterCode word n f < period := by
    have h := n.isLt
    cases f <;> simp [letterCode, onFace, period]
    omega
  have codes : letterCode word k face = letterCode word j (innerTurnFace word j) :=
    rotated_injective (stationOnBoundary_bounds opened).1 (codeBound k face)
      (codeBound j (innerTurnFace word j)) agree
  apply Fin.ext
  have hk := k.isLt
  have hj := j.isLt
  cases face <;> cases hf : innerTurnFace word j <;> simp [letterCode, onFace, hf] at codes
  all_goals omega

/-- The finite cap containing the inner face of a turn actually terminates
at that turn, with the two incident runs as its walls. -/
theorem Trace.inner_turn_has_terminal_cap
    {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace (fun v p => checkCap word exterior v.state (v.port p)) root child)
    (valid : ValidTree (searchOracles word exterior (fun v p => checkCap word exterior v.state (v.port p)))
      (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    ∃ i : Fin trace.beforeLast.length,
      let a := (trace.segment i).1
      let v := (Prepared.all word exterior).get a.1
      (Tree.node root child).Contains a.1 ∧ v.active a.2 = false ∧
        checkFiniteCap word v.state (v.port a.2) = true ∧
        ∃ (m cap : Mouth word.length) (upper : Fin (word.length + 1)),
          mouth word v.state.gluing (v.port a.2) = some m ∧ finiteCap word m = some cap ∧
          m.upper = some upper ∧ (runEnd word upper m.rightward).station.val = j.val + 1 := by
  obtain ⟨i, cover, mem, off, checked⟩ := trace.inner_turn_in_finite_cap valid opened j turn
  let a := (trace.segment i).1
  let v := (Prepared.all word exterior).get a.1
  have arrive := trace.inactive_arrival i (v := a.1) (p := a.2) (by rfl) off
  change checkFiniteCap word v.state (v.port a.2) = true at checked
  cases read : mouth word v.state.gluing (v.port a.2) with
  | none => simp [checkFiniteCap, read] at checked
  | some m =>
    cases closed : finiteCap word m with
    | none => simp [checkFiniteCap, read, closed] at checked
    | some cap =>
      obtain ⟨upper, _, top, _, _⟩ := finiteCap_target closed
      have orient := accepted_cut_orientation (fun v p => checkCap word exterior v.state (v.port p))
        valid a.1 mem
      obtain ⟨target, atTarget, lo, _, only⟩ := finite_cap_covers_terminal_turn v a.2 orient read closed top checked opened
      have turnStation : IsStation word (⟨j.val + 1, by have := j.isLt; omega⟩ : WordPoint word) := by
        rcases turn with east | west
        · exact Or.inr (Or.inr (Or.inl (by simp [east])))
        · exact Or.inr (Or.inr (Or.inr (by simp [west])))
      let raw := letterCode word j (innerTurnFace word j)
      let x := rotated (4 * (word.length + 1)) origin raw
      have over : v.cut.start a.2 ≤ x ∧ x < v.cut.stop a.2 :=
        ⟨cover.1, by
          have last := cover.2
          rw [arrive, coordinate_arrival] at last
          exact last⟩
      have noFoot := letter_coordinate_off_cut v opened j _ (innerTurnCode_not_station turn)
      have strict : v.cut.start a.2 < x := by
        refine lt_of_le_of_ne over.1 (fun eq => noFoot ?_)
        change v.cut.OnCut x
        rw [← eq]
        exact BoundaryCut.JoinedByWalls.start_onCut _ _
      have same := only j _ turnStation strict over.2
      exact ⟨i, mem, off, checked, m, cap, upper, read, closed, top, by rwa [same]⟩


/-- An inactive port accounts for a particular turn when its finite cap
passes the strip check and ends at that word index. -/
def FiniteCapAt (v : Prepared word exterior) (p : Fin 3) (j : Fin word.length) : Prop :=
  checkFiniteCap word v.state (v.port p) = true ∧
    ∃ (m cap : Mouth word.length) (upper : Fin (word.length + 1)),
      mouth word v.state.gluing (v.port p) = some m ∧ finiteCap word m = some cap ∧
        m.upper = some upper ∧ (runEnd word upper m.rightward).station.val = j.val + 1

/-- Each turn is supplied by exactly one checked finite cap of the
accepted tree. -/
theorem Trace.existsUnique_terminal_cap
    {root : Fin (Prepared.all word exterior).length} {child}
    (trace : Trace (fun v p => checkCap word exterior v.state (v.port p)) root child)
    (valid : ValidTree (searchOracles word exterior (fun v p => checkCap word exterior v.state (v.port p)))
      (.node root child))
    {origin : Nat} (opened : stationOnBoundary word exterior = some origin)
    (j : Fin word.length) (turn : word[j.val] = .east ∨ word[j.val] = .west) :
    let cs := (Prepared.all word exterior).get
    ∃! a : Visit word exterior, (Tree.node root child).Contains a.1 ∧ (cs a.1).active a.2 = false ∧
      FiniteCapAt (cs a.1) a.2 j := by
  let cs := (Prepared.all word exterior).get
  let caps := fun (v : Prepared word exterior) p => checkCap word exterior v.state (v.port p)
  let x := rotated (4 * (word.length + 1)) origin (letterCode word j (innerTurnFace word j))
  obtain ⟨i, mem, off, cap⟩ := trace.inner_turn_has_terminal_cap valid opened j turn
  let a := (trace.segment i).1
  have covers (b : Visit word exterior) (memB : (Tree.node root child).Contains b.1)
      (finite : FiniteCapAt (cs b.1) b.2 j) :
      b ∈ trace.beforeLast ∧ (cs b.1).cut.start b.2 ≤ x ∧ x < (cs b.1).cut.stop b.2 := by
    obtain ⟨checked, m, tip, upper, read, closed, top, target⟩ := finite
    have other := finite_cap_source_not_opening (cs b.1) b.2 opened read closed
    have beforeLast : b ∈ trace.beforeLast := by
      rcases List.mem_append.mp ((trace.covers b).mpr memB) with hx | last
      · exact hx
      · have atRoot : b.1 = root := congrArg Prod.fst (List.mem_singleton.mp last)
        exact (other (atRoot.symm ▸ (accepted_root caps valid).1)).elim
    obtain ⟨q, atTarget, lo, hi, _⟩ := finite_cap_covers_terminal_turn (cs b.1) b.2
      (accepted_cut_orientation caps valid b.1 memB) read closed top checked opened
    have eq : q = j := Fin.ext (Nat.succ.inj (atTarget.symm.trans target))
    subst q
    exact ⟨beforeLast, lo.le, hi⟩
  refine ⟨a, ⟨mem, off, cap⟩, ?_⟩
  rintro b ⟨bMem, bOff, bCap⟩
  obtain ⟨aBefore, aInside⟩ := covers a mem cap
  obtain ⟨bBefore, bInside⟩ := covers b bMem bCap
  exact trace.inactive_port_covering_injective valid
    (letterCoordinate_before_end opened j (innerTurnFace word j))
    bBefore aBefore bOff off bInside aInside

end MapFolding.GluingCandidate.AcceptedBoundary
