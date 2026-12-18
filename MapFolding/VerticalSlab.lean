import MapFolding.SiteMouth

/-! Between consecutive station coordinates the vertical order of the
horizontal runs is constant. Adjacent active runs there give a finite
strip, while the lowest active run gives an exposed strip. -/

namespace MapFolding.RayDiagram

/-- Runs covering the open unit interval to the right of `x`. -/
def activeRuns (runs : List Run) (x : Nat) : List Run :=
  runs.filter fun r => r.left ≤ x && x < r.right

theorem mem_activeRuns {runs : List Run} {r : Run} {x : Nat} :
    r ∈ activeRuns runs x ↔ r ∈ runs ∧ r.left ≤ x ∧ x < r.right := by
  simp [activeRuns, Bool.and_eq_true]

/-- A horizontal range of positive width with no station in its interior. -/
structure Slab (runs : List Run) (left right : Nat) : Prop where
  width : left < right
  noStation : ∀ s ∈ Site.ofRuns runs, s.x ≤ left ∨ right ≤ s.x

namespace Slab

variable {runs : List Run} {left right : Nat}

private theorem endpointsOutside (slab : Slab runs left right) (valid : check runs = true)
    {r : Run} (mem : r ∈ runs) :
    (r.left ≤ left ∨ right ≤ r.left) ∧ (r.right ≤ left ∨ right ≤ r.right) := by
  obtain ⟨⟨a, ma, ax, _⟩, ⟨b, mb, bx, _⟩⟩ := Site.endpoint_sites mem valid
  have start := slab.noStation a ma
  have finish := slab.noStation b mb
  rw [ax] at start
  rw [bx] at finish
  by_cases le : r.start ≤ r.finish
  · simpa [Run.left, Run.right, Nat.min_eq_left le, Nat.max_eq_right le] using And.intro start finish
  · have flipped : r.finish ≤ r.start := by omega
    simpa [Run.left, Run.right, Nat.min_eq_right flipped, Nat.max_eq_left flipped] using And.intro finish start

/-- The same runs are active at every unit position inside the slab. -/
theorem activeRuns_eq (slab : Slab runs left right) (valid : check runs = true)
    {x : Nat} (lx : left ≤ x) (xr : x < right) : activeRuns runs x = activeRuns runs left := by
  unfold activeRuns
  apply List.filter_congr
  intro r mem
  obtain ⟨lo, hi⟩ := slab.endpointsOutside valid mem
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · omega
  · omega

theorem covers_of_active (slab : Slab runs left right) (valid : check runs = true)
    {r : Run} (active : r ∈ activeRuns runs left) : r.left ≤ left ∧ right ≤ r.right := by
  obtain ⟨mem, lower, higher⟩ := mem_activeRuns.mp active
  have rightSide := (slab.endpointsOutside valid mem).2
  exact ⟨lower, by omega⟩

/-- Adjacent active runs in vertical order bound a finite strip throughout
the slab. -/
theorem facing (slab : Slab runs left right) (valid : check runs = true) {top bottom : Run}
    (topActive : top ∈ activeRuns runs left) (bottomActive : bottom ∈ activeRuns runs left)
    (height : bottom.height < top.height)
    (adjacent : ∀ r ∈ activeRuns runs left, bottom.height < r.height → ¬ r.height < top.height) :
    Facing runs top bottom left right := by
  obtain ⟨topLeft, topRight⟩ := slab.covers_of_active valid topActive
  obtain ⟨bottomLeft, bottomRight⟩ := slab.covers_of_active valid bottomActive
  refine ⟨(mem_activeRuns.mp topActive).1, (mem_activeRuns.mp bottomActive).1, height,
    topLeft, topRight, bottomLeft, bottomRight, ?_⟩
  intro r mem above below x lo hi
  apply Bool.eq_false_iff.mpr
  intro covers
  have ⟨lx, xr⟩ : r.left ≤ x ∧ x ≤ r.right := by simpa [Run.covers] using covers
  obtain ⟨outsideL, outsideR⟩ := slab.endpointsOutside valid mem
  exact adjacent r (mem_activeRuns.mpr ⟨mem, by omega, by omega⟩) above below

/-- If there is no active run below the chosen run, its entire lower
boundary in the slab is exposed. -/
theorem exposed (slab : Slab runs left right) (valid : check runs = true) {top : Run}
    (active : top ∈ activeRuns runs left) (lowest : ∀ r ∈ activeRuns runs left, ¬ r.height < top.height) :
    ExposedBelow runs top left right := by
  obtain ⟨lo, hi⟩ := slab.covers_of_active valid active
  refine ⟨(mem_activeRuns.mp active).1, lo, hi, ?_⟩
  intro r mem height x lx xr cover
  have present : r ∈ activeRuns runs x := mem_activeRuns.mpr ⟨mem, cover⟩
  rw [slab.activeRuns_eq valid lx xr] at present
  exact lowest r present height

end Slab

/-- Runs covering the open unit interval immediately to the left of `x`.
At `x = 0` this list is empty. -/
def activeRunsBefore (runs : List Run) (x : Nat) : List Run :=
  runs.filter fun r => r.left < x && x ≤ r.right

theorem mem_activeRunsBefore {runs : List Run} {r : Run} {x : Nat} :
    r ∈ activeRunsBefore runs x ↔ r ∈ runs ∧ r.left < x ∧ x ≤ r.right := by
  simp [activeRunsBefore, Bool.and_eq_true]

theorem Slab.activeRunsBefore_eq {runs : List Run} {left right : Nat}
    (slab : Slab runs left right) (valid : check runs = true) :
    activeRunsBefore runs right = activeRuns runs left := by
  rw [← slab.activeRuns_eq valid (show left ≤ right - 1 by have := slab.width; omega)
    (show right - 1 < right by have := slab.width; omega)]
  unfold activeRunsBefore activeRuns
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have := slab.width
  omega

/-- The active runs on the chosen side of a vertical cut. -/
def activeOn (runs : List Run) (x : Nat) (rightward : Bool) : List Run :=
  if rightward then activeRuns runs x else activeRunsBefore runs x

theorem mem_activeOn {runs : List Run} {x : Nat} {r : Run} {rightward : Bool} :
    r ∈ activeOn runs x rightward ↔
      r ∈ runs ∧ r.covers x = true ∧
        (if rightward then x < r.right else r.left < x) := by
  cases rightward <;>
    simp only [activeOn, Bool.false_eq_true, ↓reduceIte, mem_activeRuns, mem_activeRunsBefore,
      Run.covers, Bool.and_eq_true, decide_eq_true_eq] <;>
    constructor <;> rintro ⟨mem, _, _⟩ <;> exact ⟨mem, by omega, by omega⟩

/-- A gap between consecutive active runs. A missing boundary indicates
that the gap is unbounded in that direction. -/
structure ActiveGap (active : List Run) (top bottom : Option Run) : Prop where
  top_mem : ∀ r ∈ top, r ∈ active
  bottom_mem : ∀ r ∈ bottom, r ∈ active
  order : ∀ t ∈ top, ∀ b ∈ bottom, b.height < t.height
  clear : ∀ r ∈ active, (∀ b ∈ bottom, b.height < r.height) →
    (∀ t ∈ top, r.height < t.height) → False

theorem Site.incident_cases {s : Site} {r : Run} (h : s.Incident r) :
    r = s.upperIncident ∨ r = s.lowerIncident := by
  cases s with
  | start a => exact Or.inl h
  | finish a => exact Or.inl h
  | turn a b =>
    change r = a ∨ r = b at h
    by_cases e : b.height < a.height
    · simpa [Site.upperIncident, Site.lowerIncident, e] using h
    · simpa [Site.upperIncident, Site.lowerIncident, e, or_comm] using h

theorem Site.incident_of_endpoint {runs : List Run} (valid : check runs = true)
    {s : Site} (station : s ∈ Site.ofRuns runs) {r : Run} (mem : r ∈ runs)
    (endpoint : s.x = r.left ∨ s.x = r.right) : s.Incident r := by
  obtain ⟨⟨a, ma, ax, ai⟩, ⟨b, mb, bx, bi⟩⟩ := Site.endpoint_sites mem valid
  have matchEnd : s.x = a.x ∨ s.x = b.x := by
    rw [ax, bx]
    rcases endpoint with h | h
    · by_cases le : r.start ≤ r.finish
      · exact Or.inl (by simpa [Run.left, Nat.min_eq_left le] using h)
      · exact Or.inr (by simpa [Run.left, Nat.min_eq_right (by omega : r.finish ≤ r.start)] using h)
    · by_cases le : r.start ≤ r.finish
      · exact Or.inr (by simpa [Run.right, Nat.max_eq_right le] using h)
      · exact Or.inl (by simpa [Run.right, Nat.max_eq_left (by omega : r.finish ≤ r.start)] using h)
  rcases matchEnd with sa | sb
  · have eq := Site.eq_of_x_eq valid station ma sa
    simpa [eq] using ai
  · have eq := Site.eq_of_x_eq valid station mb sb
    simpa [eq] using bi

/-- Crossing a station changes only its incident runs. -/
theorem Site.active_unchanged {runs : List Run} (valid : check runs = true)
    {s : Site} (station : s ∈ Site.ofRuns runs) {r : Run} (other : ¬ s.Incident r) :
    r ∈ activeRunsBefore runs s.x ↔ r ∈ activeRuns runs s.x := by
  simp only [mem_activeRunsBefore, mem_activeRuns]
  constructor
  · rintro ⟨mem, lo, hi⟩
    have ne : s.x ≠ r.right := fun eq => other (s.incident_of_endpoint valid station mem (Or.inr eq))
    exact ⟨mem, Nat.le_of_lt lo, Nat.lt_of_le_of_ne hi ne⟩
  · rintro ⟨mem, lo, hi⟩
    have ne : s.x ≠ r.left := fun eq => other (s.incident_of_endpoint valid station mem (Or.inl eq))
    exact ⟨mem, Nat.lt_of_le_of_ne lo (Ne.symm ne), Nat.le_of_lt hi⟩

/-- All incident runs enter together at a right-facing station and leave
together at a left-facing station. -/
theorem Site.active_incident {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {r : Run} (mem : r ∈ runs)
    (incident : s.Incident r) :
    (r ∈ activeRunsBefore runs s.x ↔ s.incidentRightward = false) ∧
      (r ∈ activeRuns runs s.x ↔ s.incidentRightward = true) := by
  have ordered := List.all_eq_true.mp (ordered_of_check valid) r mem
  have ne := r.start_ne_finish ordered
  have width : r.left < r.right := by simp [Run.left, Run.right, Nat.min_def, Nat.max_def]; split <;> omega
  have ⟨top, bottom⟩ := Site.incident_endpoints valid station
  have endpoint : s.x = if s.incidentRightward then r.left else r.right := by
    rcases Site.incident_cases incident with eq | eq
    · simpa [eq] using top
    · simpa [eq] using bottom
  cases d : s.incidentRightward <;> simp [d, mem_activeRunsBefore, mem_activeRuns, mem] at endpoint ⊢ <;>
    rw [endpoint] <;> simp [width, Nat.le_of_lt width]

/-- No run between the two incident heights reaches the turn's vertical
connector. -/
theorem Site.turn_clear {runs : List Run} (valid : check runs = true) {a b : Run} {i : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) {r : Run} (mem : r ∈ runs)
    (above : (Site.turn a b).lowerIncident.height < r.height)
    (below : r.height < (Site.turn a b).upperIncident.height) : r.covers a.finish = false := by
  obtain ⟨pre, post, eq, _⟩ := indexedSites_shape station
  have conn := joins_of_check valid ((adjacent_iff ..).mpr ⟨pre, post, eq⟩)
  have free := List.all_eq_true.mp (Bool.and_eq_true_iff.mp conn).2 r mem
  by_cases east : b.height < a.height
  · simp only [Site.lowerIncident, Site.upperIncident, east, ↓reduceIte] at above below
    simpa [Nat.min_eq_right (Nat.le_of_lt east), Nat.max_eq_left (Nat.le_of_lt east), above, below] using free
  · simp only [Site.lowerIncident, Site.upperIncident, east, ↓reduceIte] at above below
    have le : a.height ≤ b.height := by omega
    simpa [Nat.min_eq_left le, Nat.max_eq_right le, above, below] using free

private theorem Site.incident_runs_of_turn {runs : List Run} {a b : Run} {i : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) :
    let s := Site.turn a b
    s.upperIncident ∈ runs ∧ s.lowerIncident ∈ runs ∧
      s.Incident s.upperIncident ∧ s.Incident s.lowerIncident := by
  obtain ⟨pre, post, eq, _⟩ := indexedSites_shape station
  have ha : a ∈ runs := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  have hb : b ∈ runs := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  by_cases east : b.height < a.height <;> simp [Site.upperIncident, Site.lowerIncident, Site.Incident, east, ha, hb]

theorem Site.incident_runs {runs : List Run} {s : Site} {i : Nat}
    (station : (s, i) ∈ indexedSites runs) :
    s.upperIncident ∈ runs ∧ s.lowerIncident ∈ runs ∧
      s.Incident s.upperIncident ∧ s.Incident s.lowerIncident := by
  cases s with
  | start r =>
    obtain ⟨⟨rest, eq⟩, _⟩ := indexedSites_shape station
    simp [eq, Site.upperIncident, Site.lowerIncident, Site.Incident]
  | finish r =>
    obtain ⟨pre, eq, _⟩ := indexedSites_shape station
    simp [eq, Site.upperIncident, Site.lowerIncident, Site.Incident]
  | turn a b => exact Site.incident_runs_of_turn station

@[simp] theorem Site.height_upperIncident (s : Site) : s.upperIncident.height = s.high := by
  cases s with
  | start | finish => rfl
  | turn a b =>
    by_cases h : b.height < a.height
    · simp [Site.upperIncident, Site.high, h, Nat.max_eq_left (Nat.le_of_lt h)]
    · simp [Site.upperIncident, Site.high, h, Nat.max_eq_right (Nat.le_of_not_gt h)]

@[simp] theorem Site.height_lowerIncident (s : Site) : s.lowerIncident.height = s.low := by
  cases s with
  | start | finish => rfl
  | turn a b =>
    by_cases h : b.height < a.height
    · simp [Site.lowerIncident, Site.low, h, Nat.min_eq_right (Nat.le_of_lt h)]
    · simp [Site.lowerIncident, Site.low, h, Nat.min_eq_left (Nat.le_of_not_gt h)]

private theorem Site.activeOn_iff_covers {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {r : Run} (other : ¬ s.Incident r)
    (side : Bool) : r ∈ activeOn runs s.x side ↔ r ∈ runs ∧ r.covers s.x = true := by
  rw [mem_activeOn]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨mem, cover⟩
  have stationMem : s ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem station
  have notLeft : s.x ≠ r.left := fun eq => other (s.incident_of_endpoint valid stationMem mem (Or.inl eq))
  have notRight : s.x ≠ r.right := fun eq => other (s.incident_of_endpoint valid stationMem mem (Or.inr eq))
  have ⟨lo, hi⟩ : r.left ≤ s.x ∧ s.x ≤ r.right := by simpa [Run.covers] using cover
  exact ⟨mem, cover, by cases side <;> simp <;> omega⟩

theorem Site.activeOn_iff_incident {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {r : Run} (mem : r ∈ runs)
    (incident : s.Incident r) (side : Bool) :
    r ∈ activeOn runs s.x side ↔ side = s.incidentRightward := by
  cases side
  · exact (s.active_incident valid station mem incident).1.trans eq_comm
  · exact (s.active_incident valid station mem incident).2.trans eq_comm

private theorem Site.incident_of_cover_between {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) {r : Run}
    (mem : r ∈ runs) (covers : r.covers s.x = true) (lower : s.low ≤ r.height)
    (upper : r.height ≤ s.high) : s.Incident r := by
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs station
  have eq_of_height := List.inj_on_of_nodup_map (heights_nodup_of_check valid)
  by_cases hi : r.height = s.high
  · exact (eq_of_height mem up (hi.trans s.height_upperIncident.symm)).symm ▸ ui
  by_cases lo : r.height = s.low
  · exact (eq_of_height mem low (lo.trans s.height_lowerIncident.symm)).symm ▸ li
  cases s with
  | start | finish => simp [Site.low, Site.high] at lower upper hi lo; omega
  | turn a b =>
    have no := Site.turn_clear valid station mem
      (by rw [Site.height_lowerIncident]; omega)
      (by rw [Site.height_upperIncident]; omega)
    rw [Site.x] at covers
    simp [covers] at no

theorem Site.above_active_spec {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) (side : Bool) :
    (∀ t ∈ s.above runs, t ∈ activeOn runs s.x side ∧ s.high < t.height) ∧
      (∀ r ∈ activeOn runs s.x side, s.high < r.height →
        (∀ t ∈ s.above runs, r.height < t.height) → False) := by
  have spec := s.above_spec runs
  cases h : s.above runs with
  | none =>
    rw [h] at spec
    refine ⟨by simp, ?_⟩
    intro r active above _
    obtain ⟨mem, cover, _⟩ := mem_activeOn.mp active
    rw [spec r mem above] at cover
    contradiction
  | some t =>
    rw [h] at spec
    obtain ⟨mem, above, cover, nearest⟩ := spec
    have other : ¬ s.Incident t := fun inc => Nat.not_lt_of_ge inc.height_bounds.2 above
    have active := (s.activeOn_iff_covers valid station other side).mpr ⟨mem, cover⟩
    refine ⟨by simpa using And.intro active above, ?_⟩
    intro r present high below
    obtain ⟨rm, rc, _⟩ := mem_activeOn.mp present
    exact Nat.not_lt_of_ge (nearest r rm high rc) (below t (by simp))

theorem Site.below_active_spec {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) (side : Bool) :
    (∀ b ∈ s.below runs, b ∈ activeOn runs s.x side ∧ b.height < s.low) ∧
      (∀ r ∈ activeOn runs s.x side, r.height < s.low →
        (∀ b ∈ s.below runs, b.height < r.height) → False) := by
  have spec := s.below_spec runs
  cases h : s.below runs with
  | none =>
    rw [h] at spec
    refine ⟨by simp, ?_⟩
    intro r active below _
    obtain ⟨mem, cover, _⟩ := mem_activeOn.mp active
    rw [spec r mem below] at cover
    contradiction
  | some b =>
    rw [h] at spec
    obtain ⟨mem, below, cover, nearest⟩ := spec
    have other : ¬ s.Incident b := fun inc => Nat.not_lt_of_ge inc.height_bounds.1 below
    have active := (s.activeOn_iff_covers valid station other side).mpr ⟨mem, cover⟩
    refine ⟨by simpa using And.intro active below, ?_⟩
    intro r present low above
    obtain ⟨rm, rc, _⟩ := mem_activeOn.mp present
    exact Nat.not_lt_of_ge (nearest r rm low rc) (above b (by simp))

/-- Each port leaves the station along an actual gap between active runs.
The two incident ports lie on one side and the opposite port on the other. -/
theorem Site.port_activeGap {runs : List Run} (valid : check runs = true)
    {s : Site} {i : Nat} (station : (s, i) ∈ indexedSites runs) (port : GluingCandidate.Port) :
    ActiveGap (activeOn runs s.x (s.portRightward port)) (s.portTop runs port) (s.portBottom runs port) := by
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs station
  have upActive := (s.activeOn_iff_incident valid station up ui s.incidentRightward).mpr rfl
  have lowActive := (s.activeOn_iff_incident valid station low li s.incidentRightward).mpr rfl
  cases port with
  | upper =>
    obtain ⟨above, noGap⟩ := s.above_active_spec valid station s.incidentRightward
    refine ⟨fun t ht => (above t ht).1, by simpa [Site.portBottom, Site.portRightward],
      ?_, ?_⟩
    · intro t ht b hb
      have eq : b = s.upperIncident := by simpa [Site.portBottom, eq_comm] using hb
      simpa [eq] using (above t ht).2
    · intro r active high below
      exact noGap r active (by simpa using high s.upperIncident (by simp [Site.portBottom])) below
  | lower =>
    obtain ⟨below, noGap⟩ := s.below_active_spec valid station s.incidentRightward
    refine ⟨by simpa [Site.portTop, Site.portRightward], fun b hb => (below b hb).1,
      ?_, ?_⟩
    · intro t ht b hb
      have eq : t = s.lowerIncident := by simpa [Site.portTop, eq_comm] using ht
      simpa [eq] using (below b hb).2
    · intro r active above low
      exact noGap r active (by simpa using low s.lowerIncident (by simp [Site.portTop])) above
  | opposite =>
    obtain ⟨above, noAbove⟩ := s.above_active_spec valid station (!s.incidentRightward)
    obtain ⟨below, noBelow⟩ := s.below_active_spec valid station (!s.incidentRightward)
    refine ⟨fun t ht => (above t ht).1, fun b hb => (below b hb).1, ?_, ?_⟩
    · intro t ht b hb
      have hi := (above t ht).2
      have lo := (below b hb).2
      exact Nat.lt_trans lo (Nat.lt_of_le_of_lt (ui.height_bounds.1.trans ui.height_bounds.2) hi)
    · intro r active lo hi
      by_cases high : s.high < r.height
      · exact noAbove r active high hi
      by_cases low : r.height < s.low
      · exact noBelow r active low lo
      obtain ⟨mem, cover, _⟩ := mem_activeOn.mp active
      have inc := s.incident_of_cover_between valid station mem cover
        (Nat.le_of_not_gt low) (Nat.le_of_not_gt high)
      have eq := (s.activeOn_iff_incident valid station mem inc (!s.incidentRightward)).mp active
      cases s.incidentRightward <;> simp_all

/-- A gap persists across a station when its connector lies strictly
outside the gap and away from both boundary runs. -/
theorem Site.activeGap_iff {runs : List Run} (valid : check runs = true)
    {s : Site} (station : s ∈ Site.ofRuns runs) {top bottom : Option Run}
    (disjoint : ∀ r, s.Incident r →
      r ∉ top ∧ r ∉ bottom ∧
        ((∀ b ∈ bottom, b.height < r.height) → (∀ t ∈ top, r.height < t.height) → False)) :
    ActiveGap (activeRunsBefore runs s.x) top bottom ↔ ActiveGap (activeRuns runs s.x) top bottom := by
  have topOther (r : Run) (mem : r ∈ top) : ¬ s.Incident r :=
    fun incident => (disjoint r incident).1 mem
  have bottomOther (r : Run) (mem : r ∈ bottom) : ¬ s.Incident r :=
    fun incident => (disjoint r incident).2.1 mem
  have insideOther (r : Run) (lo : ∀ b ∈ bottom, b.height < r.height)
      (hi : ∀ t ∈ top, r.height < t.height) : ¬ s.Incident r :=
    fun incident => (disjoint r incident).2.2 lo hi
  constructor
  · intro gap
    exact ⟨fun r mem => (s.active_unchanged valid station (topOther r mem)).mp (gap.top_mem r mem),
      fun r mem => (s.active_unchanged valid station (bottomOther r mem)).mp (gap.bottom_mem r mem),
      gap.order, fun r mem lo hi => gap.clear r
        ((s.active_unchanged valid station (insideOther r lo hi)).mpr mem) lo hi⟩
  · intro gap
    exact ⟨fun r mem => (s.active_unchanged valid station (topOther r mem)).mpr (gap.top_mem r mem),
      fun r mem => (s.active_unchanged valid station (bottomOther r mem)).mpr (gap.bottom_mem r mem),
      gap.order, fun r mem lo hi => gap.clear r
        ((s.active_unchanged valid station (insideOther r lo hi)).mp mem) lo hi⟩

/-- Convert a gap with two finite boundaries to a facing strip. -/
theorem Slab.facing_of_gap {runs : List Run} {left right : Nat}
    (slab : Slab runs left right) (valid : check runs = true) {top bottom : Run}
    (gap : ActiveGap (activeRuns runs left) (some top) (some bottom)) :
    Facing runs top bottom left right := by
  refine slab.facing valid (gap.top_mem top (by simp)) (gap.bottom_mem bottom (by simp))
    (gap.order top (by simp) bottom (by simp)) ?_
  intro r active above below
  exact gap.clear r active (by simpa using above) (by simpa using below)

/-- Convert a gap without a lower boundary to an exposed strip. -/
theorem Slab.exposed_of_gap {runs : List Run} {left right : Nat}
    (slab : Slab runs left right) (valid : check runs = true) {top : Run}
    (gap : ActiveGap (activeRuns runs left) (some top) none) :
    ExposedBelow runs top left right := by
  refine slab.exposed valid (gap.top_mem top (by simp)) ?_
  intro r active below
  exact gap.clear r active (by simp) (by simpa using below)

theorem Site.turn_height_lt {runs : List Run} (valid : check runs = true) {a b : Run} {i : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) :
    (Site.turn a b).lowerIncident.height < (Site.turn a b).upperIncident.height := by
  obtain ⟨pre, post, eq, _⟩ := indexedSites_shape station
  have distinct := heights_nodup_of_check valid
  rw [eq, List.map_append, List.map_cons, List.map_cons] at distinct
  have ne := (List.nodup_cons.mp (distinct.sublist (List.sublist_append_right _ _))).1
  have heights : a.height ≠ b.height := fun same => ne (same ▸ List.mem_cons_self)
  by_cases east : b.height < a.height <;> simp [Site.lowerIncident, Site.upperIncident, east]
  omega

/-- The first slab on the incident side of a turn contains the beginning
of its finite cap. -/
theorem Slab.facing_at_rightward_turn {runs : List Run} (valid : check runs = true) {a b : Run} {i right : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) (slab : Slab runs a.finish right)
    (direction : (Site.turn a b).incidentRightward = true) :
    Facing runs (Site.turn a b).upperIncident (Site.turn a b).lowerIncident a.finish right := by
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs_of_turn station
  apply slab.facing valid ((Site.active_incident valid station up ui).2.mpr direction)
    ((Site.active_incident valid station low li).2.mpr direction) (Site.turn_height_lt valid station)
  intro r rm above below
  obtain ⟨mem, lo, hi⟩ := mem_activeRuns.mp rm
  have clear := Site.turn_clear valid station mem above below
  exact (Bool.eq_false_iff.mp clear) (by simp [Run.covers, lo, Nat.le_of_lt hi])

theorem Slab.facing_at_leftward_turn {runs : List Run} (valid : check runs = true) {a b : Run} {i left : Nat}
    (station : (.turn a b, i) ∈ indexedSites runs) (slab : Slab runs left a.finish)
    (direction : (Site.turn a b).incidentRightward = false) :
    Facing runs (Site.turn a b).upperIncident (Site.turn a b).lowerIncident left a.finish := by
  obtain ⟨up, low, ui, li⟩ := Site.incident_runs_of_turn station
  refine slab.facing valid ?_ ?_ (Site.turn_height_lt valid station) ?_
  · rw [← slab.activeRunsBefore_eq valid]
    exact (Site.active_incident valid station up ui).1.mpr direction
  · rw [← slab.activeRunsBefore_eq valid]
    exact (Site.active_incident valid station low li).1.mpr direction
  · intro r rm above below
    rw [← slab.activeRunsBefore_eq valid] at rm
    obtain ⟨mem, lo, hi⟩ := mem_activeRunsBefore.mp rm
    have clear := Site.turn_clear valid station mem above below
    exact (Bool.eq_false_iff.mp clear) (by simp [Run.covers, Nat.le_of_lt lo, hi])

end MapFolding.RayDiagram
