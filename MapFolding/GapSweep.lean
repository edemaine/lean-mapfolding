import MapFolding.VerticalSlab

/-! Following an active gap in the horizontal sweep gives a strip that
ends at a station port or at the connector of a turn. -/

namespace MapFolding.RayDiagram

open GluingCandidate

namespace ActiveGap

variable {runs active : List Run} {top bottom otherTop otherBottom : Option Run}

/-- Two gaps with overlapping vertical interiors have the same bounds.
The inequalities express the overlap even when a bound is at infinity. -/
theorem eq_of_overlap (valid : check runs = true) (subset : active ⊆ runs)
    (gap : ActiveGap active top bottom) (other : ActiveGap active otherTop otherBottom)
    (above : ∀ t ∈ top, ∀ b ∈ otherBottom, b.height < t.height)
    (below : ∀ t ∈ otherTop, ∀ b ∈ bottom, b.height < t.height) :
    top = otherTop ∧ bottom = otherBottom := by
  have unique := List.inj_on_of_nodup_map (heights_nodup_of_check valid)
  constructor
  · cases top with
    | none =>
      cases otherTop with
      | none => rfl
      | some t => exact (gap.clear t (other.top_mem t (by simp)) (below t (by simp)) (by simp)).elim
    | some t =>
      cases otherTop with
      | none => exact (other.clear t (gap.top_mem t (by simp)) (above t (by simp)) (by simp)).elim
      | some u =>
        have ht : t ∈ some t := by simp
        have hu : u ∈ some u := by simp
        rcases Nat.lt_trichotomy t.height u.height with h | h | h
        · exact (other.clear t (gap.top_mem t ht) (above t ht) (by simpa using h)).elim
        · exact congrArg some (unique (subset (gap.top_mem t ht)) (subset (other.top_mem u hu)) h)
        · exact (gap.clear u (other.top_mem u hu) (below u hu) (by simpa using h)).elim
  · cases bottom with
    | none =>
      cases otherBottom with
      | none => rfl
      | some b => exact (gap.clear b (other.bottom_mem b (by simp)) (by simp)
          (fun t ht => above t ht b (by simp))).elim
    | some b =>
      cases otherBottom with
      | none => exact (other.clear b (gap.bottom_mem b (by simp)) (by simp)
          (fun t ht => below t ht b (by simp))).elim
      | some c =>
        have hb : b ∈ some b := by simp
        have hc : c ∈ some c := by simp
        rcases Nat.lt_trichotomy b.height c.height with h | h | h
        · exact (gap.clear c (other.bottom_mem c hc) (by simpa using h) (fun t ht => above t ht c hc)).elim
        · exact congrArg some (unique (subset (gap.bottom_mem b hb)) (subset (other.bottom_mem c hc)) h)
        · exact (other.clear b (gap.bottom_mem b hb) (by simpa using h) (fun t ht => below t ht b hb)).elim

theorem eq_of_shared_bound (valid : check runs = true) (subset : active ⊆ runs)
    (gap : ActiveGap active top bottom) (other : ActiveGap active otherTop otherBottom)
    (shared : top = otherTop ∨ bottom = otherBottom) :
    top = otherTop ∧ bottom = otherBottom := by
  apply gap.eq_of_overlap valid subset other
  · rcases shared with h | h
    · simpa only [h] using other.order
    · simpa only [← h] using gap.order
  · rcases shared with h | h
    · simpa only [← h] using gap.order
    · simpa only [h] using other.order

end ActiveGap

/-- At a turn the gap between the two incident runs ends at the connector. -/
theorem Site.turn_activeGap {runs : List Run} (valid : check runs = true) {a b : Run} {i : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) :
    let s := Site.turn a b
    ActiveGap (activeOn runs s.x s.incidentRightward) (some s.upperIncident) (some s.lowerIncident) := by
  let s := Site.turn a b
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs station
  have upActive := (s.activeOn_iff_incident valid station up ui s.incidentRightward).mpr rfl
  have lowActive := (s.activeOn_iff_incident valid station low li s.incidentRightward).mpr rfl
  refine ⟨by simpa using upActive, by simpa using lowActive, ?_, ?_⟩
  · simpa using Site.turn_height_lt valid station
  · intro r active above below
    obtain ⟨mem, cover, _⟩ := mem_activeOn.mp active
    have free := Site.turn_clear valid station mem
      (above _ (by simp)) (below _ (by simp))
    exact (Bool.eq_false_iff.mp free) cover

/-- How a strip meets the station at one end of its sweep. -/
inductive Site.GapEnd (runs : List Run) (side : Bool) (top bottom : Option Run) : Site → Prop where
  | port {s : Site} (p : Port) (direction : side = s.portRightward p)
      (upper : top = s.portTop runs p) (lower : bottom = s.portBottom runs p) : GapEnd runs side top bottom s
  | cap {a b : Run} (direction : side = (Site.turn a b).incidentRightward)
      (upper : top = some (Site.turn a b).upperIncident)
      (lower : bottom = some (Site.turn a b).lowerIncident) : GapEnd runs side top bottom (.turn a b)

private theorem Site.gapEnd_of_incident_bound {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} {side : Bool} {top bottom : Option Run}
    (station : (s, i) ∈ indexedSites runs) (gap : ActiveGap (activeOn runs s.x side) top bottom)
    (bound : ∃ r, s.Incident r ∧ (r ∈ top ∨ r ∈ bottom)) : s.GapEnd runs side top bottom := by
  have subset : activeOn runs s.x side ⊆ runs := fun _ h => (mem_activeOn.mp h).1
  obtain ⟨r, inc, bound⟩ := bound
  have active : r ∈ activeOn runs s.x side := bound.elim (gap.top_mem r) (gap.bottom_mem r)
  have direction := (s.activeOn_iff_incident valid station (subset active) inc side).mp active
  have portEnd (p : Port) (dir : s.portRightward p = s.incidentRightward)
      (shared : top = s.portTop runs p ∨ bottom = s.portBottom runs p) :
      s.GapEnd runs side top bottom := by
    have other := s.port_activeGap valid station p
    rw [dir, ← direction] at other
    obtain ⟨upper, lower⟩ := gap.eq_of_shared_bound valid subset other shared
    exact .port p (direction.trans dir.symm) upper lower
  by_cases low : top = some s.lowerIncident
  · exact portEnd .lower rfl (Or.inl low)
  by_cases high : bottom = some s.upperIncident
  · exact portEnd .upper rfl (Or.inr high)
  have capBound : top = some s.upperIncident ∨ bottom = some s.lowerIncident := by
    rcases bound with inTop | inBottom
    · rcases Site.incident_cases inc with eq | eq
      · exact Or.inl (by simpa [Option.mem_def, eq] using inTop)
      · exact (low (by simpa [Option.mem_def, eq] using inTop)).elim
    · rcases Site.incident_cases inc with eq | eq
      · exact (high (by simpa [Option.mem_def, eq] using inBottom)).elim
      · exact Or.inr (by simpa [Option.mem_def, eq] using inBottom)
  cases s with
  | start a | finish a =>
    rcases capBound with h | h
    · exact (low h).elim
    · exact (high h).elim
  | turn a b =>
    have cap := Site.turn_activeGap valid station
    dsimp only at cap
    rw [← direction] at cap
    obtain ⟨upper, lower⟩ := gap.eq_of_shared_bound valid subset cap capBound
    exact .cap direction upper lower

private theorem Site.gapEnd_of_incident_inside {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} {side : Bool} {top bottom : Option Run}
    (station : (s, i) ∈ indexedSites runs) (gap : ActiveGap (activeOn runs s.x side) top bottom)
    {r : Run} (inc : s.Incident r) (above : ∀ b ∈ bottom, b.height < r.height)
    (below : ∀ t ∈ top, r.height < t.height) : s.GapEnd runs side top bottom := by
  have subset : activeOn runs s.x side ⊆ runs := fun _ h => (mem_activeOn.mp h).1
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs station
  have mem : r ∈ runs := (Site.incident_cases inc).elim (· ▸ up) (· ▸ low)
  have wrong : side ≠ s.incidentRightward := fun h =>
    gap.clear r ((s.activeOn_iff_incident valid station mem inc side).mpr h) above below
  have direction : side = s.portRightward .opposite := by
    cases side <;> cases d : s.incidentRightward <;> simp_all [Site.portRightward]
  have other := s.port_activeGap valid station .opposite
  rw [← direction] at other
  have topHigher := (s.above_active_spec valid station side).1
  have bottomLower := (s.below_active_spec valid station side).1
  have ⟨lo, hi⟩ := inc.height_bounds
  obtain ⟨upper, lower⟩ := gap.eq_of_overlap valid subset other
    (fun t ht b hb => Nat.lt_trans (Nat.lt_of_lt_of_le (bottomLower b hb).2 lo) (below t ht))
    (fun t ht b hb => Nat.lt_trans (above b hb) (Nat.lt_of_le_of_lt hi (topHigher t ht).2))
  exact .port .opposite direction upper lower

/-- When a gap disappears across a station, it meets one of its ports or
ends at the connector between the two incident runs of a turn. -/
theorem Site.gapEnd_of_change {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} {side : Bool} {top bottom : Option Run}
    (station : (s, i) ∈ indexedSites runs) (gap : ActiveGap (activeOn runs s.x side) top bottom)
    (lost : ¬ ActiveGap (activeOn runs s.x (!side)) top bottom) :
    s.GapEnd runs side top bottom := by
  by_cases bound : ∃ r, s.Incident r ∧ (r ∈ top ∨ r ∈ bottom)
  · exact s.gapEnd_of_incident_bound valid station gap bound
  by_cases inside : ∃ r, s.Incident r ∧ (∀ b ∈ bottom, b.height < r.height) ∧
      (∀ t ∈ top, r.height < t.height)
  · obtain ⟨r, inc, above, below⟩ := inside
    exact s.gapEnd_of_incident_inside valid station gap inc above below
  have mem : s ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem station
  have stable := s.activeGap_iff valid mem (top := top) (bottom := bottom) fun r inc =>
    ⟨fun h => bound ⟨r, inc, Or.inl h⟩, fun h => bound ⟨r, inc, Or.inr h⟩,
      fun above below => inside ⟨r, inc, above, below⟩⟩
  cases side
  · exact (lost (stable.mp gap)).elim
  · exact (lost (stable.mpr gap)).elim

private theorem Site.no_gap_of_incidentBound {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {r : Run}
    (mem : r ∈ runs) (incident : s.Incident r) {top bottom : Option Run} {side : Bool}
    (direction : side = s.incidentRightward) (bound : r ∈ top ∨ r ∈ bottom) :
    ¬ ActiveGap (activeOn runs s.x (!side)) top bottom := by
  intro gap
  have active := bound.elim (gap.top_mem r) (gap.bottom_mem r)
  have notSide := (s.activeOn_iff_incident valid station mem incident (!side)).mp active
  rw [← direction] at notSide
  cases side <;> contradiction

/-- A port or a turn connector stops the gap. The gap with these exact
boundaries never continues across its endpoint. -/
theorem Site.GapEnd.no_otherSide {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {top bottom : Option Run} {side : Bool}
    (endpoint : s.GapEnd runs side top bottom) :
    ¬ ActiveGap (activeOn runs s.x (!side)) top bottom := by
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs station
  cases endpoint with
  | port p direction upper lower =>
    cases p with
    | upper =>
      exact s.no_gap_of_incidentBound valid station up ui direction (Or.inr (by simp [lower, Site.portBottom]))
    | lower =>
      exact s.no_gap_of_incidentBound valid station low li direction (Or.inl (by simp [upper, Site.portTop]))
    | opposite =>
      have dir : (!side) = s.incidentRightward := by simp [direction, Site.portRightward]
      have active := (s.activeOn_iff_incident valid station up ui (!side)).mpr dir
      have above := (s.above_active_spec valid station (!side)).1
      have below := (s.below_active_spec valid station (!side)).1
      intro gap
      refine gap.clear s.upperIncident active ?_ ?_
      · intro r rm
        rw [lower] at rm
        exact Nat.lt_of_lt_of_le (below r rm).2 ui.height_bounds.1
      · intro r rm
        rw [upper] at rm
        simpa using (above r rm).2
  | cap direction upper lower =>
    exact Site.no_gap_of_incidentBound valid station up ui direction (Or.inl (by simp [upper]))

/-- A positive-length range over which the same gap is active. -/
structure GapRange (runs : List Run) (top bottom : Option Run) (left right : Nat) : Prop where
  width : left < right
  gap : ∀ x, left ≤ x → x < right → ActiveGap (activeRuns runs x) top bottom

private theorem activeRunsBefore_succ (runs : List Run) (x : Nat) :
    activeRunsBefore runs (x + 1) = activeRuns runs x := by
  unfold activeRunsBefore activeRuns
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem activeRunsBefore_zero (runs : List Run) : activeRunsBefore runs 0 = [] := by
  simp [activeRunsBefore]

private theorem exists_station_of_change {runs : List Run} (valid : check runs = true) {x : Nat}
    (changeAt : activeRunsBefore runs x ≠ activeRuns runs x) :
    ∃ q : {p // p ∈ indexedSites runs}, q.val.1.x = x := by
  by_contra! missing
  apply changeAt
  unfold activeRunsBefore activeRuns
  apply List.filter_congr
  intro r mem
  obtain ⟨⟨a, ma, ax, _⟩, ⟨b, mb, bx, _⟩⟩ := Site.endpoint_sites mem valid
  rw [← indexedSites_sites, List.mem_map] at ma mb
  obtain ⟨p, pm, pa⟩ := ma
  obtain ⟨q, qm, qb⟩ := mb
  have start : r.start ≠ x := by
    rw [← ax, ← pa]
    exact missing ⟨p, pm⟩
  have finish : r.finish ≠ x := by
    rw [← bx, ← qb]
    exact missing ⟨q, qm⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Run.left, Run.right, Nat.min_def, Nat.max_def]
  split <;> simp only [decide_eq_true_eq] <;> omega

/-- Following a gap to the right reaches its first closing station, provided
at least one boundary is finite. -/
theorem GapRange.findRightEnd {runs : List Run} (valid : check runs = true)
    {top bottom : Option Run} {left : Nat} (initial : ActiveGap (activeRuns runs left) top bottom)
    (bounded : top ≠ none ∨ bottom ≠ none) :
    ∃ q : {p // p ∈ indexedSites runs},
      GapRange runs top bottom left q.val.1.x ∧ q.val.1.GapEnd runs false top bottom := by
  classical
  let fails := fun x => left ≤ x ∧ ¬ ActiveGap (activeRuns runs x) top bottom
  have failsEventually : ∃ x, fails x := by
    rcases bounded with upper | lower
    · cases top with
      | none => contradiction
      | some r =>
        have hit : r ∈ some r := by simp
        have before := (mem_activeRuns.mp (initial.top_mem r hit)).2.2
        exact ⟨r.right, Nat.le_of_lt before, fun h =>
          Nat.lt_irrefl _ (mem_activeRuns.mp (h.top_mem r hit)).2.2⟩
    · cases bottom with
      | none => contradiction
      | some r =>
        have hit : r ∈ some r := by simp
        have before := (mem_activeRuns.mp (initial.bottom_mem r hit)).2.2
        exact ⟨r.right, Nat.le_of_lt before, fun h =>
          Nat.lt_irrefl _ (mem_activeRuns.mp (h.bottom_mem r hit)).2.2⟩
  let right := Nat.find failsEventually
  obtain ⟨order, lost⟩ := Nat.find_spec failsEventually
  change left ≤ right at order
  change ¬ ActiveGap (activeRuns runs right) top bottom at lost
  have width : left < right := Nat.lt_of_le_of_ne order fun eq => lost (by rwa [← eq])
  have interval : GapRange runs top bottom left right :=
    ⟨width, fun x lo hi => Classical.byContradiction fun missing => Nat.find_min failsEventually hi ⟨lo, missing⟩⟩
  have atEnd : ActiveGap (activeRunsBefore runs right) top bottom := by
    have succ : right - 1 + 1 = right := by omega
    rw [← succ, activeRunsBefore_succ]
    exact interval.gap (right - 1) (by omega) (by omega)
  obtain ⟨q, eq⟩ := exists_station_of_change valid (fun h => lost (h ▸ atEnd))
  refine ⟨q, eq.symm ▸ interval, ?_⟩
  apply Site.gapEnd_of_change valid q.property
  · simpa [activeOn, eq] using atEnd
  · simpa [activeOn, eq] using lost

/-- Following a gap to the left reaches its first closing station, provided
at least one boundary is finite. -/
theorem GapRange.findLeftEnd {runs : List Run} (valid : check runs = true)
    {top bottom : Option Run} {right : Nat} (initial : ActiveGap (activeRunsBefore runs right) top bottom)
    (bounded : top ≠ none ∨ bottom ≠ none) :
    ∃ q : {p // p ∈ indexedSites runs},
      GapRange runs top bottom q.val.1.x right ∧ q.val.1.GapEnd runs true top bottom := by
  classical
  let fails := fun d => ¬ ActiveGap (activeRunsBefore runs (right - d)) top bottom
  have zero : fails right := by
    intro gap
    simp only [Nat.sub_self, activeRunsBefore_zero] at gap
    rcases bounded with upper | lower
    · cases top with
      | none => contradiction
      | some r => exact List.not_mem_nil (gap.top_mem r (by simp))
    · cases bottom with
      | none => contradiction
      | some r => exact List.not_mem_nil (gap.bottom_mem r (by simp))
  have failsEventually : ∃ d, fails d := ⟨right, zero⟩
  let d := Nat.find failsEventually
  let left := right - d
  have lost : ¬ ActiveGap (activeRunsBefore runs left) top bottom := Nat.find_spec failsEventually
  have within : d ≤ right := Nat.find_min' failsEventually zero
  have width : left < right := by
    have nonzero : d ≠ 0 := fun h => lost (by simpa [left, h] using initial)
    omega
  have interval : GapRange runs top bottom left right := by
    refine ⟨width, ?_⟩
    intro x lo hi
    have dist : right - (right - (x + 1)) = x + 1 := by omega
    have before : right - (x + 1) < d := by omega
    rw [← activeRunsBefore_succ, ← dist]
    exact Classical.byContradiction (Nat.find_min failsEventually before)
  have atEnd := interval.gap left (Nat.le_refl _) width
  obtain ⟨q, eq⟩ := exists_station_of_change valid (fun h => lost (h.symm ▸ atEnd))
  refine ⟨q, eq.symm ▸ interval, ?_⟩
  apply Site.gapEnd_of_change valid q.property
  · simpa [activeOn, eq] using atEnd
  · simpa [activeOn, eq] using lost

namespace GapRange

variable {runs : List Run} {left right : Nat}

private theorem boundary_bounds {r : Run} (width : left < right)
    (active : ∀ x, left ≤ x → x < right → r ∈ activeRuns runs x) :
    r ∈ runs ∧ r.left ≤ left ∧ right ≤ r.right := by
  obtain ⟨mem, lo, _⟩ := mem_activeRuns.mp (active left (Nat.le_refl _) width)
  have hi := (mem_activeRuns.mp (active (right - 1) (by omega) (by omega))).2.2
  exact ⟨mem, lo, by omega⟩

/-- At an interior cut of a traced strip, its gap persists on both sides. -/
theorem activeOn_interior {top bottom : Option Run} (range : GapRange runs top bottom left right)
    {x : Nat} (lo : left < x) (hi : x < right) (side : Bool) :
    ActiveGap (activeOn runs x side) top bottom := by
  cases side with
  | false =>
    change ActiveGap (activeRunsBefore runs x) top bottom
    have succ : x - 1 + 1 = x := by omega
    rw [← succ, activeRunsBefore_succ]
    exact range.gap (x - 1) (by omega) (by omega)
  | true => exact range.gap x (Nat.le_of_lt lo) hi

/-- A station strictly inside the strip's horizontal interval cannot have
its upper contact on the strip's upper wall. This includes an unbounded
upper wall. -/
theorem no_upper_contact {top bottom : Option Run} (range : GapRange runs top bottom left right)
    (valid : check runs = true) {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs)
    (lo : left < s.x) (hi : s.x < right) : s.above runs ≠ top := by
  intro above
  obtain ⟨up, _, ui, _⟩ := Site.incident_runs station
  have gap := range.activeOn_interior lo hi s.incidentRightward
  have port := s.port_activeGap valid station .upper
  have subset : activeOn runs s.x s.incidentRightward ⊆ runs := fun _ h => (mem_activeOn.mp h).1
  obtain ⟨_, lower⟩ := port.eq_of_shared_bound valid subset gap (Or.inl above)
  have opposite := range.activeOn_interior lo hi (!s.incidentRightward)
  have active := opposite.bottom_mem s.upperIncident (by rw [← lower]; simp [Site.portBottom])
  have impossible := (s.activeOn_iff_incident valid station up ui (!s.incidentRightward)).mp active
  cases h : s.incidentRightward <;> simp [h] at impossible

/-- A station strictly inside the strip's horizontal interval cannot have
its lower contact on the strip's lower wall. This includes an unbounded
lower wall. -/
theorem no_lower_contact {top bottom : Option Run} (range : GapRange runs top bottom left right)
    (valid : check runs = true) {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs)
    (lo : left < s.x) (hi : s.x < right) : s.below runs ≠ bottom := by
  intro below
  obtain ⟨_, low, _, li⟩ := Site.incident_runs station
  have gap := range.activeOn_interior lo hi s.incidentRightward
  have port := s.port_activeGap valid station .lower
  have subset : activeOn runs s.x s.incidentRightward ⊆ runs := fun _ h => (mem_activeOn.mp h).1
  obtain ⟨upper, _⟩ := port.eq_of_shared_bound valid subset gap (Or.inr below)
  have opposite := range.activeOn_interior lo hi (!s.incidentRightward)
  have active := opposite.top_mem s.lowerIncident (by rw [← upper]; simp [Site.portTop])
  have impossible := (s.activeOn_iff_incident valid station low li (!s.incidentRightward)).mp active
  cases h : s.incidentRightward <;> simp [h] at impossible

/-- A finite upper wall covers the whole closed range of a strip. -/
theorem top_bounds {top bottom : Option Run} {r : Run} (range : GapRange runs top bottom left right)
    (wall : top = some r) : r ∈ runs ∧ r.left ≤ left ∧ right ≤ r.right :=
  boundary_bounds range.width fun x lo hi => (range.gap x lo hi).top_mem r (by simp [wall])

/-- A finite lower wall covers the whole closed range of a strip. -/
theorem bottom_bounds {top bottom : Option Run} {r : Run} (range : GapRange runs top bottom left right)
    (wall : bottom = some r) : r ∈ runs ∧ r.left ≤ left ∧ right ≤ r.right :=
  boundary_bounds range.width fun x lo hi => (range.gap x lo hi).bottom_mem r (by simp [wall])

/-- The right endpoint of a traced gap is unique. -/
theorem right_eq {top bottom : Option Run} {otherRight : Nat}
    (range : GapRange runs top bottom left right) (other : GapRange runs top bottom left otherRight)
    (lost : ¬ ActiveGap (activeRuns runs right) top bottom)
    (otherLost : ¬ ActiveGap (activeRuns runs otherRight) top bottom) : right = otherRight := by
  rcases Nat.lt_trichotomy right otherRight with h | h | h
  · exact (lost (other.gap right (Nat.le_of_lt range.width) h)).elim
  · exact h
  · exact (otherLost (range.gap otherRight (Nat.le_of_lt other.width) h)).elim

/-- The left endpoint of a traced gap is unique. -/
theorem left_eq {top bottom : Option Run} {otherLeft : Nat}
    (range : GapRange runs top bottom left right) (other : GapRange runs top bottom otherLeft right)
    (lost : ¬ ActiveGap (activeRunsBefore runs left) top bottom)
    (otherLost : ¬ ActiveGap (activeRunsBefore runs otherLeft) top bottom) : left = otherLeft := by
  rcases Nat.lt_trichotomy left otherLeft with h | h | h
  · have gap := range.gap (otherLeft - 1) (by omega) (by have := other.width; omega)
    have succ : otherLeft - 1 + 1 = otherLeft := by omega
    rw [← activeRunsBefore_succ, succ] at gap
    exact (otherLost gap).elim
  · exact h
  · have gap := other.gap (left - 1) (by omega) (by have := range.width; omega)
    have succ : left - 1 + 1 = left := by omega
    rw [← activeRunsBefore_succ, succ] at gap
    exact (lost gap).elim

/-- A finite gap traced across any number of stations gives a facing strip. -/
theorem facing {top bottom : Run} (range : GapRange runs (some top) (some bottom) left right)
    (valid : check runs = true) : Facing runs top bottom left right := by
  have ht : top ∈ some top := by simp
  have hb : bottom ∈ some bottom := by simp
  obtain ⟨tm, tl, tr⟩ := boundary_bounds range.width fun x lo hi => (range.gap x lo hi).top_mem top ht
  obtain ⟨bm, bl, br⟩ := boundary_bounds range.width fun x lo hi => (range.gap x lo hi).bottom_mem bottom hb
  have order := (range.gap left (Nat.le_refl _) range.width).order top ht bottom hb
  refine ⟨tm, bm, order, tl, tr, bl, br, ?_⟩
  intro r mem above below x lo hi
  apply Bool.eq_false_iff.mpr
  intro covers
  obtain ⟨rl, rr⟩ : r.left ≤ x ∧ x ≤ r.right := by simpa [Run.covers] using covers
  have ordered := List.all_eq_true.mp (ordered_of_check valid) r mem
  have ne := r.start_ne_finish ordered
  have width : r.left < r.right := by
    simp only [Run.left, Run.right, Nat.min_def, Nat.max_def]
    split <;> omega
  by_cases active : x < r.right
  · exact (range.gap x (Nat.le_of_lt lo) hi).clear r
      (mem_activeRuns.mpr ⟨mem, rl, active⟩) (by simpa using above) (by simpa using below)
  · exact (range.gap (x - 1) (by omega) (by omega)).clear r
      (mem_activeRuns.mpr ⟨mem, by omega, by omega⟩) (by simpa using above) (by simpa using below)

/-- A traced gap with an unbounded lower boundary gives an exposed strip. -/
theorem exposed {top : Run} (range : GapRange runs (some top) none left right) :
    ExposedBelow runs top left right := by
  obtain ⟨mem, tl, tr⟩ := boundary_bounds range.width fun x lo hi => (range.gap x lo hi).top_mem top (by simp)
  refine ⟨mem, tl, tr, ?_⟩
  intro r rm below x lo hi covers
  exact (range.gap x lo hi).clear r (mem_activeRuns.mpr ⟨rm, covers⟩) (by simp) (by simpa using below)

/-- When a traced gap meets a port at each end, the encoded strip test
accepts those two ports in left-to-right order. -/
theorem checkEncodedPorts (valid : check runs = true) (p q : {p // p ∈ indexedSites runs})
    (a b : Port)
    (range : GapRange runs (p.val.1.portTop runs a) (p.val.1.portBottom runs a) p.val.1.x q.val.1.x)
    (pRight : p.val.1.portRightward a = true) (qLeft : q.val.1.portRightward b = false)
    (sameTop : q.val.1.portTop runs b = p.val.1.portTop runs a)
    (sameBottom : q.val.1.portBottom runs b = p.val.1.portBottom runs a) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b = true := by
  cases top : p.val.1.portTop runs a with
  | none =>
    refine checkEncodedPorts_unboundedAbove valid p q a b (Nat.le_of_lt range.width)
      pRight qLeft top (sameTop.trans top) rfl sameBottom ?_
    intro r h
    have active := (range.gap p.val.1.x (Nat.le_refl _) range.width).bottom_mem r
    exact (mem_activeRuns.mp (active (by simp [Option.mem_def, h]))).1
  | some t =>
    have qTop := sameTop.trans top
    cases bottom : p.val.1.portBottom runs a with
    | none =>
      have geometry : GapRange runs (some t) none p.val.1.x q.val.1.x := by rwa [top, bottom] at range
      exact geometry.exposed.checkEncodedPorts valid p q a b geometry.width
        pRight qLeft top qTop bottom (sameBottom.trans bottom)
    | some r =>
      have geometry : GapRange runs (some t) (some r) p.val.1.x q.val.1.x := by rwa [top, bottom] at range
      exact (geometry.facing valid).checkEncodedPorts valid p q a b (Nat.le_of_lt geometry.width)
        pRight qLeft top qTop bottom (sameBottom.trans bottom)

end GapRange

/-- Follow an active gap from a specified side of a station until that
gap ends. At least one wall must be finite. -/
theorem GapRange.trace {runs : List Run} (valid : check runs = true)
    {x : Nat} {side : Bool} {top bottom : Option Run}
    (gap : ActiveGap (activeOn runs x side) top bottom)
    (bounded : top ≠ none ∨ bottom ≠ none) :
    ∃ q : {p // p ∈ indexedSites runs}, q.val.1.GapEnd runs (!side) top bottom ∧
      (if side then GapRange runs top bottom x q.val.1.x else GapRange runs top bottom q.val.1.x x) := by
  cases side
  · obtain ⟨q, range, endpoint⟩ := GapRange.findLeftEnd valid gap bounded
    exact ⟨q, endpoint, range⟩
  · obtain ⟨q, range, endpoint⟩ := GapRange.findRightEnd valid gap bounded
    exact ⟨q, endpoint, range⟩

/-- Every bounded-on-one-side port traces to a station port or to a finite
cap, with the same two strip boundaries throughout the interval. -/
theorem Site.tracePort {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port)
    (bounded : p.val.1.portTop runs port ≠ none ∨ p.val.1.portBottom runs port ≠ none) :
    let top := p.val.1.portTop runs port
    let bottom := p.val.1.portBottom runs port
    let dir := p.val.1.portRightward port
    ∃ q : {p // p ∈ indexedSites runs}, q.val.1.GapEnd runs (!dir) top bottom ∧
      (if dir then GapRange runs top bottom p.val.1.x q.val.1.x
      else GapRange runs top bottom q.val.1.x p.val.1.x) :=
  GapRange.trace valid (p.val.1.port_activeGap valid p.property port) bounded

/-- The station reached from a gap is unique, whether the trace starts
or ends at a port or at a turn connector. -/
theorem GapRange.trace_same_site {runs : List Run} (valid : check runs = true)
    (q r : {p // p ∈ indexedSites runs}) {x : Nat} {dir : Bool} {top bottom : Option Run}
    (qe : q.val.1.GapEnd runs (!dir) top bottom) (re : r.val.1.GapEnd runs (!dir) top bottom)
    (qRange : if dir then GapRange runs top bottom x q.val.1.x else GapRange runs top bottom q.val.1.x x)
    (rRange : if dir then GapRange runs top bottom x r.val.1.x else GapRange runs top bottom r.val.1.x x) :
    q.val.1 = r.val.1 := by
  have qStop := qe.no_otherSide valid q.property
  have rStop := re.no_otherSide valid r.property
  have qMem : q.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem q.property
  have rMem : r.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem r.property
  apply Site.eq_of_x_eq valid qMem rMem
  cases dir
  · exact qRange.left_eq rRange qStop rStop
  · exact qRange.right_eq rRange qStop rStop

/-- Traces from one port end at the same station. -/
theorem Site.tracePort_sameSite {runs : List Run} (valid : check runs = true)
    (p q r : {p // p ∈ indexedSites runs}) (port : Port) :
    let top := p.val.1.portTop runs port
    let bottom := p.val.1.portBottom runs port
    let dir := p.val.1.portRightward port
    q.val.1.GapEnd runs (!dir) top bottom →
    r.val.1.GapEnd runs (!dir) top bottom →
    (if dir then GapRange runs top bottom p.val.1.x q.val.1.x
      else GapRange runs top bottom q.val.1.x p.val.1.x) →
    (if dir then GapRange runs top bottom p.val.1.x r.val.1.x
      else GapRange runs top bottom r.val.1.x p.val.1.x) →
    q.val.1 = r.val.1 :=
  GapRange.trace_same_site valid q r

/-- The local strip oracle is symmetric for encoded ports that face
from the left and right ends of a strip. -/
theorem checkEncodedPorts_reverse {runs : List Run} (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) (a b : Port)
    (pRight : p.val.1.portRightward a = true) (qLeft : q.val.1.portRightward b = false) :
    checkPortsWithCoverage (word runs) (encodeSiteState runs q) (encodeSiteState runs p) b a =
      checkPortsWithCoverage (word runs) (encodeSiteState runs p) (encodeSiteState runs q) a b := by
  obtain ⟨pm, pCode, pEnc⟩ := encodeSite_mouth valid p a
  obtain ⟨qm, qCode, qEnc⟩ := encodeSite_mouth valid q b
  rw [pRight] at pEnc
  rw [qLeft] at qEnc
  change mouth (word runs) (encodeSiteState runs p).gluing a = some pm at pCode
  change mouth (word runs) (encodeSiteState runs q).gluing b = some qm at qCode
  simp [checkPortsWithCoverage, pCode, qCode, pEnc.direction, qEnc.direction]

/-- For a traced gap that ends at a turn, the encoded port passes the
finite cap check in the direction of the trace. -/
theorem GapRange.checkEncodedCap {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port) {a b : Run} {i : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs)
    (direction : p.val.1.portRightward port = a.forward)
    (upper : p.val.1.portTop runs port = some (Site.turn a b).upperIncident)
    (lower : p.val.1.portBottom runs port = some (Site.turn a b).lowerIncident)
    (range : let t := (Site.turn a b).upperIncident
      let r := (Site.turn a b).lowerIncident
      if a.forward then GapRange runs (some t) (some r) p.val.1.x a.finish
      else GapRange runs (some t) (some r) a.finish p.val.1.x) :
    checkFiniteCap (word runs) (encodeSiteState runs p) port = true := by
  apply checkFiniteCap_of_geometry valid p port station direction upper lower
  cases h : a.forward
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at range ⊢
    exact ⟨range.facing valid, Nat.le_of_lt range.width⟩
  · simp only [h, ↓reduceIte] at range ⊢
    exact ⟨range.facing valid, Nat.le_of_lt range.width⟩

/-- A port with both boundaries unbounded is the empty side of an
extreme station, and its encoded cap check succeeds. -/
theorem Site.checkPort_unbounded {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) (port : Port)
    (exterior : Fin ((word runs).length + 2))
    (top : p.val.1.portTop runs port = none) (bottom : p.val.1.portBottom runs port = none) :
    checkCap (word runs) exterior (encodeSiteState runs p) port = true := by
  have opposite : port = .opposite := by cases port <;> simp_all [Site.portTop, Site.portBottom]
  subst port
  have mem : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  have extreme := (Site.unbounded_iff_extreme mem valid).mp ⟨top, bottom⟩
  exact checkCap_of_extreme valid p exterior .opposite extreme (Or.inl rfl)

end MapFolding.RayDiagram
