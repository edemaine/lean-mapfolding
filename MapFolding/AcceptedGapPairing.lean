import MapFolding.TurnCoverage
import MapFolding.RunEndpoints
import MapFolding.IndexedMatching

/-! The gap ends of an accepted gluing tree are its ports, the inner gap
at every turn, and the two unbounded exterior ends. -/

namespace MapFolding.GluingCandidate.AcceptedGap

open HiddenTree

variable {word : List Junction} {exterior : WordPoint word}

private abbrev Size (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).length

private abbrev prepared (word : List Junction) (exterior : WordPoint word) :=
  (Prepared.all word exterior).get

/-- The word solver checks all three types of inactive port. -/
abbrev caps (v : Prepared word exterior) (p : Fin 3) : Bool :=
  checkCap word exterior v.state (v.port p)

variable {t : Tree (Size word exterior) 3}

/-- A prepared port of one of the stations used by the accepted tree. -/
abbrev TreePort (t : Tree (Size word exterior) 3) :=
  {v // t.Contains v} × Fin 3

/-- A turn index, independent of which cut occupies the station. -/
abbrev Turn (word : List Junction) :=
  {j : Fin word.length // word[j.val] = .east ∨ word[j.val] = .west}

/-- Slots belonging to the same station or with identical walls are
distinct when they represent different ends of gaps. -/
inductive Slot (t : Tree (Size word exterior) 3) where
  | port (a : TreePort t)
  | inner (j : Turn word)
  | leftExterior
  | rightExterior

namespace TreePort

def cut (a : TreePort t) : Prepared word exterior := prepared word exterior a.1.val

private theorem exists_mouth (a : TreePort t) :
    ∃ m, mouth word a.cut.state.gluing (a.cut.port a.2) = some m := by
  obtain ⟨⟨d, u, l⟩, read⟩ := a.cut.incidentGaps_some
  cases a.cut.port a.2 <;> simp [mouth, read]

def openedMouth (a : TreePort t) : Mouth word.length :=
  (mouth word a.cut.state.gluing (a.cut.port a.2)).get (Option.isSome_iff_exists.mpr a.exists_mouth)

theorem openedMouth_read (a : TreePort t) :
    mouth word a.cut.state.gluing (a.cut.port a.2) = some a.openedMouth :=
  (Option.some_get _).symm

/-- An active strip between adjacent station ports. -/
def Strip (a b : TreePort t) : Prop :=
  (t.Edge a.1.val a.2 b.1.val ∨ t.Edge b.1.val b.2 a.1.val) ∧
    Connection (searchOracles word exterior caps) a.1.val a.2 b.1.val b.2

theorem Strip.symm {a b : TreePort t} (h : a.Strip b) : b.Strip a :=
  ⟨h.1.symm, h.2.symm⟩

def Finite (a : TreePort t) (j : Turn word) : Prop :=
  a.cut.active a.2 = false ∧ AcceptedBoundary.FiniteCapAt a.cut a.2 j.val

def OpeningTip (a : TreePort t) : Prop :=
  a.cut.active a.2 = false ∧ checkOpeningStrip word exterior a.cut.state (a.cut.port a.2) = true

def OpeningLower (a : TreePort t) : Prop :=
  a.cut.candidate.station = exterior ∧ a.cut.port a.2 = .lower

def OpeningOpposite (a : TreePort t) : Prop :=
  a.cut.candidate.station = exterior ∧ a.cut.port a.2 = .opposite

def ClosingOpposite (a : TreePort t) : Prop :=
  a.cut.candidate.station ≠ exterior ∧ a.cut.port a.2 = .opposite ∧
    a.cut.candidate.gluing.topGap = none ∧ a.cut.candidate.gluing.bottomGap = none

theorem ext_of_vertex_port {a b : TreePort t}
    (vertex : a.1.val = b.1.val) (port : a.2 = b.2) : a = b :=
  Prod.ext (Subtype.ext vertex) port

private theorem opening_unique_at_port (valid : ValidTree (searchOracles word exterior caps) t) (kind : Port) :
    ∃! a : TreePort t, a.cut.candidate.station = exterior ∧ a.cut.port a.2 = kind := by
  obtain ⟨v, vAt⟩ : ∃ v : {v // t.Contains v}, (prepared word exterior v.val).candidate.station = exterior := by
    cases t with
    | node root child => exact ⟨⟨root, .root⟩, (accepted_root caps valid).1⟩
  obtain ⟨p, hp⟩ := (prepared word exterior v.val).port_surjective kind
  refine ⟨(v, p), ⟨vAt, hp⟩, ?_⟩
  intro a ⟨station, port⟩
  have same := (accepted_distinct_stations caps valid).label_injective (station.trans vAt.symm)
  have samePort : (prepared word exterior v.val).port a.2 = kind := by
    change (prepared word exterior a.1.val).port a.2 = kind at port
    rwa [← same]
  exact Prod.ext same ((prepared word exterior v.val).port_injective (samePort.trans hp.symm))

theorem existsUnique_openingLower (valid : ValidTree (searchOracles word exterior caps) t) :
    ∃! a : TreePort t, a.OpeningLower := opening_unique_at_port valid .lower

theorem existsUnique_openingOpposite (valid : ValidTree (searchOracles word exterior caps) t) :
    ∃! a : TreePort t, a.OpeningOpposite := opening_unique_at_port valid .opposite

theorem existsUnique_strip (valid : ValidTree (searchOracles word exterior caps) t)
    (a : TreePort t) (on : a.cut.active a.2 = true) :
    ∃! b : TreePort t, a.Strip b := by
  obtain ⟨⟨u, q⟩, ⟨joined, pair⟩, unique⟩ := accepted_unique_port_neighbor caps valid a.1.property a.2 on
  have mem : t.Contains u := joined.elim (fun h => h.endpoints.2) (fun h => h.endpoints.1)
  refine ⟨(⟨u, mem⟩, q), ⟨joined, pair⟩, fun b related => ?_⟩
  have eq := unique (b.1.val, b.2) related
  exact ext_of_vertex_port (congrArg Prod.fst eq) (congrArg (fun b : AcceptedBoundary.Visit word exterior => b.2) eq)

theorem Strip.active {a b : TreePort t} (h : a.Strip b) : a.cut.active a.2 = true :=
  (searchOracles_active_eq caps _ _) ▸ h.2.active

private theorem opening_port_off (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (opening : a.cut.candidate.station = exterior) (kind : a.cut.port a.2 ≠ .upper) :
    a.cut.active a.2 = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨b, related, _⟩ := existsUnique_strip valid a on
  exact kind (separation_at_opening (prepared word exterior) opening related.2.out)

theorem OpeningLower.inactive (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.OpeningLower) : a.cut.active a.2 = false :=
  opening_port_off valid h.1 (by rw [h.2]; decide)

theorem OpeningOpposite.inactive (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.OpeningOpposite) : a.cut.active a.2 = false :=
  opening_port_off valid h.1 (by rw [h.2]; decide)

theorem existsUnique_openingTip (valid : ValidTree (searchOracles word exterior caps) t) :
    ∃! a : TreePort t, a.OpeningTip := by
  cases t with
  | node root child =>
    obtain ⟨trace⟩ := AcceptedBoundary.exists_trace caps valid
    obtain ⟨⟨u, q⟩, ⟨mem, off, checked⟩, unique⟩ := trace.existsUnique_opening_tip valid
    refine ⟨(⟨u, mem⟩, q), ⟨off, checked⟩, fun a ha => ?_⟩
    have eq := unique (a.1.val, a.2) ⟨a.1.property, ha.1, ha.2⟩
    exact ext_of_vertex_port (congrArg Prod.fst eq) (congrArg (fun b : AcceptedBoundary.Visit word exterior => b.2) eq)

theorem existsUnique_closingOpposite (valid : ValidTree (searchOracles word exterior caps) t) :
    ∃! a : TreePort t, a.ClosingOpposite := by
  cases t with
  | node root child =>
    obtain ⟨trace⟩ := AcceptedBoundary.exists_trace caps valid
    obtain ⟨u, ⟨mem, other, top, bottom⟩, unique⟩ := trace.existsUnique_right_exterior valid
    obtain ⟨p, port⟩ := (prepared word exterior u).port_surjective .opposite
    refine ⟨(⟨u, mem⟩, p), ⟨other, port, top, bottom⟩, fun a ha => ?_⟩
    have eq : a.1.val = u := unique a.1.val ⟨a.1.property, ha.1, ha.2.2⟩
    have pa : (prepared word exterior a.1.val).port a.2 = .opposite := ha.2.1
    rw [eq] at pa
    have portEq := pa.trans port.symm
    exact ext_of_vertex_port eq ((prepared word exterior u).port_injective portEq)

theorem existsUnique_finite (valid : ValidTree (searchOracles word exterior caps) t) (j : Turn word) :
    ∃! a : TreePort t, a.Finite j := by
  cases t with
  | node root child =>
    obtain ⟨trace⟩ := AcceptedBoundary.exists_trace caps valid
    have rootStation := (openStation_isStation (ExteriorCandidate.openContacts_station_eq
      (prepared word exterior root).contacts_eq)).1
    obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp rootStation
    obtain ⟨⟨u, q⟩, ⟨mem, off, checked⟩, unique⟩ :=
      trace.existsUnique_terminal_cap valid opened j.val j.property
    refine ⟨(⟨u, mem⟩, q), ⟨off, checked⟩, fun a ha => ?_⟩
    have eq := unique (a.1.val, a.2) ⟨a.1.property, ha.1, ha.2⟩
    exact ext_of_vertex_port (congrArg Prod.fst eq) (congrArg (fun b : AcceptedBoundary.Visit word exterior => b.2) eq)

private theorem root_walls {a : TreePort t} (root : a.cut.candidate.station = exterior) :
    a.cut.candidate.gluing.topGap = none ∧ a.cut.candidate.gluing.bottomGap = none := by
  obtain ⟨_, opened⟩ := stationOnBoundary_exists.mp (openStation_isStation
    (ExteriorCandidate.openContacts_station_eq a.cut.contacts_eq)).1
  exact ExteriorCandidate.openContacts_opening_no_finite a.cut.contacts_eq opened root

theorem finite_mouth_not_opening (a : TreePort t)
    (upper : a.openedMouth.upper.isSome = true) (lower : a.openedMouth.lower.isSome = true) :
    a.cut.candidate.station ≠ exterior := by
  intro opening
  obtain ⟨noTop, noBottom⟩ := root_walls opening
  obtain ⟨⟨d, u, l⟩, incident⟩ := a.cut.incidentGaps_some
  have read := a.openedMouth_read
  cases port : a.cut.port a.2 <;> simp only [mouth, port, incident] at read
  all_goals rw [← Option.some.inj read] at upper lower
  · change a.cut.candidate.gluing.topGap.isSome = true at upper
    simp [noTop] at upper
  · change a.cut.candidate.gluing.bottomGap.isSome = true at lower
    simp [noBottom] at lower
  · change a.cut.candidate.gluing.topGap.isSome = true at upper
    simp [noTop] at upper

private theorem walls_at_opposite {a : TreePort t} (opp : a.cut.port a.2 = .opposite) :
    a.openedMouth.upper = a.cut.candidate.gluing.topGap ∧
      a.openedMouth.lower = a.cut.candidate.gluing.bottomGap := by
  obtain ⟨⟨d, u, l⟩, read⟩ := a.cut.incidentGaps_some
  have same := a.openedMouth_read
  simp [opp, mouth, read] at same
  rw [← same]
  exact ⟨rfl, rfl⟩

theorem OpeningLower.no_lower {a : TreePort t} (h : a.OpeningLower) :
    a.openedMouth.lower = none := by
  obtain ⟨⟨d, u, l⟩, read⟩ := a.cut.incidentGaps_some
  have same := a.openedMouth_read
  simp [h.2, mouth, read] at same
  rw [← same]
  exact (root_walls h.1).2

theorem OpeningOpposite.no_walls {a : TreePort t} (h : a.OpeningOpposite) :
    a.openedMouth.upper = none ∧ a.openedMouth.lower = none := by
  obtain ⟨up, lo⟩ := walls_at_opposite h.2
  exact ⟨up.trans (root_walls h.1).1, lo.trans (root_walls h.1).2⟩

theorem ClosingOpposite.no_walls {a : TreePort t} (h : a.ClosingOpposite) :
    a.openedMouth.upper = none ∧ a.openedMouth.lower = none := by
  obtain ⟨up, lo⟩ := walls_at_opposite h.2.1
  exact ⟨up.trans h.2.2.1, lo.trans h.2.2.2⟩

theorem ClosingOpposite.inactive (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.ClosingOpposite) : a.cut.active a.2 = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨b, link, _⟩ := existsUnique_strip valid a on
  obtain ⟨side, present⟩ := Prepared.mouth_has_finite_wall (prepared word exterior) link.2.out a.openedMouth_read
  obtain ⟨up, lo⟩ := h.no_walls
  cases side <;> simp [Mouth.wallGap, up, lo] at present

theorem OpeningTip.fields {a : TreePort t} (h : a.OpeningTip) :
    a.openedMouth.rightward = false ∧ a.openedMouth.lower = none ∧ ∃ g, a.openedMouth.upper = some g :=
  opening_tip_fields a.openedMouth_read h.2

theorem OpeningTip.other (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.OpeningTip) : a.cut.candidate.station ≠ exterior :=
  (a.cut.opening_tip_bounds a.2 (accepted_cut_orientation caps valid a.1.val a.1.property) h.2).1

private theorem terminal_of_finite_test (a : TreePort t)
    (checked : checkFiniteCap word a.cut.state (a.cut.port a.2) = true) :
    ∃ j : Turn word, AcceptedBoundary.FiniteCapAt a.cut a.2 j.val := by
  cases closed : finiteCap word a.openedMouth with
  | none => simp [checkFiniteCap, a.openedMouth_read, closed] at checked
  | some cap =>
    obtain ⟨up, _, top, _, _⟩ := finiteCap_target closed
    obtain ⟨j, turn, atStation, _, _⟩ := AcceptedBoundary.finiteCap_inner_wallCode closed top
    exact ⟨⟨j, turn⟩, checked, _, cap, up, a.openedMouth_read, closed, top, atStation⟩

theorem Finite.lower_some {a : TreePort t} {j : Turn word} (h : a.Finite j) :
    ∃ g, a.openedMouth.lower = some g := by
  obtain ⟨m, cap, _, read, closed, _, _⟩ := h.2.2
  have same := Option.some.inj (read.symm.trans a.openedMouth_read)
  obtain ⟨_, g, _, finite, _⟩ := finiteCap_target closed
  exact ⟨g, same ▸ finite⟩

theorem Finite.target_unique {a : TreePort t} {j k : Turn word} (h : a.Finite j) (other : a.Finite k) : j = k := by
  obtain ⟨m, _, g, read, _, top, station⟩ := h.2.2
  obtain ⟨n, _, l, read', _, top', station'⟩ := other.2.2
  cases Option.some.inj (read.symm.trans read')
  cases Option.some.inj (top.symm.trans top')
  exact Subtype.ext (Fin.ext (Nat.succ.inj (station.symm.trans station')))

private theorem inactive_cases (valid : ValidTree (searchOracles word exterior caps) t)
    (a : TreePort t) (off : a.cut.active a.2 = false) :
    (∃ j, a.Finite j) ∨ a.OpeningTip ∨ a.OpeningLower ∨ a.OpeningOpposite ∨ a.ClosingOpposite := by
  have checked := accepted_inactive_cap caps valid a.1.property a.2 off
  rcases a.cut.checked_cap_cases a.2 checked with finite | ⟨up, lo, opposite | lower⟩ | tip
  · obtain ⟨j, terminal⟩ := a.terminal_of_finite_test finite
    exact Or.inl ⟨j, off, terminal⟩
  · by_cases opening : a.cut.candidate.station = exterior
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨opening, opposite⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨opening, opposite, up, lo⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨lower.2, lower.1⟩))
  · exact Or.inr (Or.inl ⟨off, tip⟩)

end TreePort

/-- Two slots are paired by a checked strip or cap, the omitted lower
opening strip, or one of the two exterior gaps. -/
inductive Linked : Slot t → Slot t → Prop
  | strip {a b : TreePort t} (check : a.Strip b) : Linked (.port a) (.port b)
  | cap {a : TreePort t} {j : Turn word} (check : a.Finite j) : Linked (.port a) (.inner j)
  | capBack {a : TreePort t} {j : Turn word} (check : a.Finite j) : Linked (.inner j) (.port a)
  | opening {a b : TreePort t} (lower : a.OpeningLower) (tip : b.OpeningTip) : Linked (.port a) (.port b)
  | openingBack {a b : TreePort t} (lower : a.OpeningLower) (tip : b.OpeningTip) : Linked (.port b) (.port a)
  | start {a : TreePort t} (opposite : a.OpeningOpposite) : Linked .leftExterior (.port a)
  | startBack {a : TreePort t} (opposite : a.OpeningOpposite) : Linked (.port a) .leftExterior
  | finish {a : TreePort t} (opposite : a.ClosingOpposite) : Linked (.port a) .rightExterior
  | finishBack {a : TreePort t} (opposite : a.ClosingOpposite) : Linked .rightExterior (.port a)

theorem Linked.symm {a b : Slot t} (h : Linked a b) : Linked b a := by
  cases h with
  | strip h => exact .strip h.symm
  | cap h => exact .capBack h
  | capBack h => exact .cap h
  | opening a b => exact .openingBack a b
  | openingBack a b => exact .opening a b
  | start h => exact .startBack h
  | startBack h => exact .start h
  | finish h => exact .finishBack h
  | finishBack h => exact .finish h

private inductive PortRole where
  | strip | finite | openingLower | openingOpposite | openingTip | closingOpposite

private noncomputable def TreePort.role (a : TreePort t) : PortRole := by
  classical
  exact if a.cut.active a.2 then .strip
    else if a.openedMouth.lower.isSome then .finite
    else if a.cut.candidate.station = exterior then
      if a.cut.port a.2 = .lower then .openingLower else .openingOpposite
    else if a.openedMouth.upper.isSome then .openingTip else .closingOpposite

private def TreePort.Allows (a : TreePort t) (b : Slot t) : PortRole → Prop
  | .strip => ∃ u, b = .port u ∧ a.Strip u
  | .finite => ∃ j, b = .inner j ∧ a.Finite j
  | .openingLower => ∃ u, b = .port u ∧ u.OpeningTip
  | .openingOpposite => b = .leftExterior
  | .openingTip => ∃ u, b = .port u ∧ u.OpeningLower
  | .closingOpposite => b = .rightExterior

private theorem Linked.port_allows (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} {b : Slot t} (h : Linked (.port a) b) : a.Allows b a.role := by
  cases h with
  | strip strip =>
    simp [TreePort.role, strip.active, TreePort.Allows]
    exact strip
  | cap finite =>
    obtain ⟨g, lower⟩ := finite.lower_some
    simp [TreePort.role, finite.1, lower, TreePort.Allows]
    exact finite
  | opening lower tip =>
    simp [TreePort.role, lower.inactive valid, lower.no_lower, lower.1, lower.2, TreePort.Allows]
    exact tip
  | openingBack lower tip =>
    obtain ⟨_, lo, g, up⟩ := tip.fields
    simp [TreePort.role, tip.1, lo, tip.other valid, up, TreePort.Allows]
    exact lower
  | startBack opposite =>
    simp [TreePort.role, opposite.inactive valid, opposite.no_walls.2, opposite.1, opposite.2, TreePort.Allows]
  | finish opposite =>
    simp [TreePort.role, opposite.inactive valid, opposite.no_walls.2, opposite.no_walls.1, opposite.1, TreePort.Allows]

private theorem Slot.has_partner (valid : ValidTree (searchOracles word exterior caps) t)
    (a : Slot t) : ∃ b, Linked a b := by
  cases a with
  | inner j =>
    obtain ⟨b, cap, _⟩ := TreePort.existsUnique_finite valid j
    exact ⟨.port b, .capBack cap⟩
  | leftExterior =>
    obtain ⟨b, opening, _⟩ := TreePort.existsUnique_openingOpposite valid
    exact ⟨.port b, .start opening⟩
  | rightExterior =>
    obtain ⟨b, closing, _⟩ := TreePort.existsUnique_closingOpposite valid
    exact ⟨.port b, .finishBack closing⟩
  | port a =>
    cases on : a.cut.active a.2 with
    | true =>
      obtain ⟨b, strip, _⟩ := TreePort.existsUnique_strip valid a on
      exact ⟨.port b, .strip strip⟩
    | false =>
      rcases a.inactive_cases valid on with ⟨j, cap⟩ | tip | lower | first | last
      · exact ⟨.inner j, .cap cap⟩
      · obtain ⟨b, lower, _⟩ := TreePort.existsUnique_openingLower valid
        exact ⟨.port b, .openingBack lower tip⟩
      · obtain ⟨b, tip, _⟩ := TreePort.existsUnique_openingTip valid
        exact ⟨.port b, .opening lower tip⟩
      · exact ⟨.leftExterior, .startBack first⟩
      · exact ⟨.rightExterior, .finish last⟩

private theorem Linked.unique (valid : ValidTree (searchOracles word exterior caps) t)
    {a b c : Slot t} (h : Linked a b) (other : Linked a c) : b = c := by
  cases a with
  | inner j =>
    cases h with
    | capBack finite =>
      cases other with
      | capBack another => exact congrArg Slot.port ((TreePort.existsUnique_finite valid j).unique finite another)
  | leftExterior =>
    cases h with
    | start opening =>
      cases other with
      | start another => exact congrArg Slot.port ((TreePort.existsUnique_openingOpposite valid).unique opening another)
  | rightExterior =>
    cases h with
    | finishBack closing =>
      cases other with
      | finishBack another => exact congrArg Slot.port ((TreePort.existsUnique_closingOpposite valid).unique closing another)
  | port a =>
    have allowed := h.port_allows valid
    have otherAllowed := other.port_allows valid
    cases role : a.role <;> simp only [role, TreePort.Allows] at allowed otherAllowed
    · obtain ⟨u, rfl, strip⟩ := allowed
      obtain ⟨v, rfl, another⟩ := otherAllowed
      exact congrArg Slot.port ((TreePort.existsUnique_strip valid a strip.active).unique strip another)
    · obtain ⟨j, rfl, finite⟩ := allowed
      obtain ⟨k, rfl, another⟩ := otherAllowed
      exact congrArg Slot.inner (finite.target_unique another)
    · obtain ⟨u, rfl, tip⟩ := allowed
      obtain ⟨v, rfl, another⟩ := otherAllowed
      exact congrArg Slot.port ((TreePort.existsUnique_openingTip valid).unique tip another)
    · exact allowed.trans otherAllowed.symm
    · obtain ⟨u, rfl, lower⟩ := allowed
      obtain ⟨v, rfl, another⟩ := otherAllowed
      exact congrArg Slot.port ((TreePort.existsUnique_openingLower valid).unique lower another)
    · exact allowed.trans otherAllowed.symm

/-- Every gap end of the accepted tree has one partner. -/
theorem Slot.existsUnique_partner (valid : ValidTree (searchOracles word exterior caps) t)
    (a : Slot t) : ∃! b, Linked a b := by
  obtain ⟨b, link⟩ := a.has_partner valid
  exact ⟨b, link, fun _ other => other.unique valid link⟩

namespace Turn

def upperGap (j : Turn word) : Fin (word.length + 1) :=
  if word[j.val.val] = .east then j.val.castSucc else j.val.succ

def lowerGap (j : Turn word) : Fin (word.length + 1) :=
  if word[j.val.val] = .east then j.val.succ else j.val.castSucc

def innerMouth (j : Turn word) : Mouth word.length :=
  ⟨!goingRight word j.val.val, some j.upperGap, some j.lowerGap, 0⟩

theorem read (j : Turn word) :
    incidentGaps word (markerPoint j.val) = some (j.innerMouth.rightward, j.upperGap, j.lowerGap) := by
  have atIndex : j.val.val < word.length := j.val.isLt
  rcases j.property with east | west
  · simp [incidentGaps, markerPoint, innerMouth, upperGap, lowerGap, east, atIndex.ne, Fin.ext_iff]
  · simp [incidentGaps, markerPoint, innerMouth, upperGap, lowerGap, west, atIndex.ne, Fin.ext_iff]

theorem isStation (j : Turn word) : IsStation word (markerPoint j.val) := by
  refine Or.inr (Or.inr ?_)
  change word[j.val.val + 1 - 1]? = some .east ∨ word[j.val.val + 1 - 1]? = some .west
  simpa [List.getElem?_eq_getElem j.val.isLt] using j.property

end Turn

theorem TreePort.isStation (a : TreePort t) : IsStation word a.cut.candidate.station :=
  (openStation_isStation (ExteriorCandidate.openContacts_station_eq a.cut.contacts_eq)).2

private theorem TreePort.Finite.cap_data {a : TreePort t} {j : Turn word} (h : a.Finite j) :
    ∃ (cap : Mouth word.length) (up : Fin (word.length + 1)),
      finiteCap word a.openedMouth = some cap ∧ a.openedMouth.upper = some up ∧
        (runEnd word up a.openedMouth.rightward).station = markerPoint j.val ∧
        cap.rightward = !a.openedMouth.rightward ∧
        cap.rightward = j.innerMouth.rightward ∧
        (a.openedMouth.slabGap : SlabWall word × SlabWall word) = j.innerMouth.slabGap ∧
        cap = j.innerMouth := by
  obtain ⟨m, cap, up, read, closed, top, target⟩ := h.2.2
  have same := Option.some.inj (read.symm.trans a.openedMouth_read)
  subst m
  have station : (runEnd word up a.openedMouth.rightward).station = markerPoint j.val := Fin.ext target
  obtain ⟨u, l, top', lower', _, _, arrived, walls⟩ := finiteCap_incidentGaps closed
  cases Option.some.inj (top'.symm.trans top)
  rw [station, j.read] at arrived
  have payload := Option.some.inj arrived
  have direction : j.innerMouth.rightward = cap.rightward := congrArg Prod.fst payload
  have upper : j.upperGap = (runEnd word up a.openedMouth.rightward).gap := congrArg (fun x => x.2.1) payload
  have lower : j.lowerGap = (runEnd word l a.openedMouth.rightward).gap := congrArg (fun x => x.2.2) payload
  obtain ⟨_, _, _, opposite, _⟩ := AcceptedBoundary.finiteCap_inner_wallCode closed top
  have shape : cap = j.innerMouth := by
    obtain ⟨u, d, hUp, hLo, _, defCap, _⟩ := finiteCap_target closed
    have uEq := Option.some.inj (top.symm.trans hUp)
    have dEq := Option.some.inj (lower'.symm.trans hLo)
    subst u
    subst d
    change cap = ⟨!a.openedMouth.rightward, some (runEnd word up a.openedMouth.rightward).gap,
      some (runEnd word l a.openedMouth.rightward).gap, 0⟩ at defCap
    rw [defCap, ← upper, ← lower, ← opposite, ← direction]
    rfl
  exact ⟨cap, up, closed, top, station, opposite, direction.symm, walls.symm.trans (congrArg Mouth.slabGap shape), shape⟩

/-- A finite cap closes in the mouth of its paired inner turn slot. -/
theorem TreePort.Finite.closes_at_inner {a : TreePort t} {j : Turn word} (h : a.Finite j) :
    finiteCap word a.openedMouth = some j.innerMouth := by
  obtain ⟨cap, _, closed, _, _, _, _, _, shape⟩ := h.cap_data
  rwa [← shape]

/-- The prepared lower opening mouth is the slit used in its strip check. -/
theorem TreePort.OpeningLower.mouth_eq {a : TreePort t} (h : a.OpeningLower)
    {up down : Fin (word.length + 1)} (read : incidentGaps word exterior = some (true, up, down)) :
    a.openedMouth = ⟨true, some down, none, 0⟩ := by
  have atOpening := a.openedMouth_read
  have onRoot : incidentGaps word a.cut.state.gluing.station = some (true, up, down) := by
    change incidentGaps word a.cut.candidate.station = _
    rwa [h.1]
  have noLower : a.cut.state.gluing.bottomGap = none := (TreePort.root_walls h.1).2
  simpa [mouth, h.2, onRoot, noLower] using atOpening.symm

private theorem TreePort.opening_side (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (opening : a.cut.candidate.station = exterior) :
    stationFacesRight word a.cut.candidate.station = true :=
  a.cut.oriented_opening_facesRight (accepted_cut_orientation caps valid a.1.val a.1.property) opening

theorem TreePort.OpeningOpposite.direction (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.OpeningOpposite) : a.openedMouth.rightward = false := by
  simpa [h.2, a.opening_side valid h.1] using a.cut.mouth_direction a.2 a.openedMouth_read

theorem TreePort.ClosingOpposite.direction (valid : ValidTree (searchOracles word exterior caps) t)
    {a : TreePort t} (h : a.ClosingOpposite) : a.openedMouth.rightward = true := by
  let c := a.cut
  have orientation := accepted_cut_orientation caps valid a.1.val a.1.property
  change c.Oriented at orientation
  obtain ⟨origin, opened⟩ := stationOnBoundary_exists.mp (openStation_isStation
    (ExteriorCandidate.openContacts_station_eq c.contacts_eq)).1
  have station := (openStation_bounds (ExteriorCandidate.openContacts_station_eq c.contacts_eq)).2
  have lower := ExteriorCandidate.openContacts_lowerExterior c.contacts_eq opened h.1 h.2.2.2
  obtain ⟨_, _, upper⟩ := ExteriorCandidate.openContacts_upper_last c.contacts_eq opened h.1 h.2.2.1
  have notRightward : ¬ c.contacts.rightwardOrder := by
    unfold OpenCut.rightwardOrder
    omega
  have leftward : stationFacesRight word c.candidate.station = false := by
    cases side : stationFacesRight word c.candidate.station
    · rfl
    · exact (notRightward (by simpa [Prepared.Oriented, side] using orientation)).elim
  change stationFacesRight word a.cut.candidate.station = false at leftward
  simpa [h.2.1, leftward] using a.cut.mouth_direction a.2 a.openedMouth_read

open SlabSweep

/-- A port is located at its cut and an inner gap at its turn. The
unbounded exterior slots have no centerline station. -/
def Slot.station? : Slot t → Option {s // IsStation word s}
  | .port a => some ⟨a.cut.candidate.station, a.isStation⟩
  | .inner j => some ⟨markerPoint j.val, j.isStation⟩
  | .leftExterior | .rightExterior => none

/-- The labels of a slot in the sweep. Station positions are positive,
and the two exterior slots lie just outside all the station positions. -/
def Slot.gapEnd (position : WordPoint word → Nat) (last : Nat) : Slot t → GapEnd (SlabWall word)
  | .port a => ⟨position a.cut.candidate.station, a.openedMouth.rightward, a.openedMouth.slabGap⟩
  | .inner j => ⟨position (markerPoint j.val), j.innerMouth.rightward, j.innerMouth.slabGap⟩
  | .leftExterior => ⟨0, true, (.bottom, .top)⟩
  | .rightExterior => ⟨last + 1, false, (.bottom, .top)⟩

theorem Slot.gapEnd_position {a : Slot t} {s : {s // IsStation word s}} (atStation : a.station? = some s)
    (position : WordPoint word → Nat) (last : Nat) : (a.gapEnd position last).position = position s.val := by
  cases a <;> cases atStation <;> rfl

private structure Aligned {α : Type*} (a b : GapEnd α) : Prop where
  facing : a.rightward = !b.rightward
  walls : a.walls = b.walls
  order : if a.rightward then a.position < b.position else b.position < a.position

private theorem Aligned.symm {α : Type*} {a b : GapEnd α} (h : Aligned a b) : Aligned b a := by
  refine ⟨by rw [h.facing, Bool.not_not], h.walls.symm, ?_⟩
  have order := h.order
  rw [h.facing] at order
  cases direction : b.rightward <;> simpa [direction] using order

private theorem TreePort.Strip.aligned {a b : TreePort t} (h : a.Strip b)
    {position : WordPoint word → Nat} {last : Nat}
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u) :
    Aligned ((Slot.port a).gapEnd position last) ((Slot.port b).gapEnd position last) := by
  obtain ⟨strip⟩ := connection_portStrip caps h.2
  have stripDir := readStrip_fields strip.read
  have wallEq := strip.slabGap_eq
  rcases strip.mouths with forward | backward
  · obtain ⟨atA, atB, _⟩ := forward
    have aEq := Option.some.inj (a.openedMouth_read.symm.trans atA)
    have bEq := Option.some.inj (b.openedMouth_read.symm.trans atB)
    have before := Horizontal.Before.strip h.1 h.2.out h.2.back strip atA
    exact ⟨by simp [Slot.gapEnd, aEq, bEq, stripDir.1, stripDir.2.1],
      by simpa [Slot.gapEnd, aEq, bEq] using wallEq,
      by simpa [Slot.gapEnd, aEq, stripDir.1] using order _ _ a.isStation b.isStation before⟩
  · obtain ⟨atA, atB, _⟩ := backward
    have aEq := Option.some.inj (a.openedMouth_read.symm.trans atA)
    have bEq := Option.some.inj (b.openedMouth_read.symm.trans atB)
    have before := Horizontal.Before.strip h.1.symm h.2.back h.2.out strip.swap atB
    exact ⟨by simp [Slot.gapEnd, aEq, bEq, stripDir.1, stripDir.2.1],
      by simpa [Slot.gapEnd, aEq, bEq] using wallEq.symm,
      by simpa [Slot.gapEnd, aEq, stripDir.2.1] using order _ _ b.isStation a.isStation before⟩

private theorem TreePort.Finite.aligned {a : TreePort t} {j : Turn word} (h : a.Finite j)
    {position : WordPoint word → Nat} {last : Nat}
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u) :
    Aligned ((Slot.port a).gapEnd position last) ((Slot.inner j : Slot t).gapEnd position last) := by
  obtain ⟨cap, up, closed, top, target, opposite, direction, walls, _⟩ := h.cap_data
  have before := Horizontal.Before.cap a.1.property h.1 a.openedMouth_read closed top
  rw [target] at before
  change Horizontal.Before t
    (if a.openedMouth.rightward then a.cut.candidate.station else markerPoint j.val)
    (if a.openedMouth.rightward then markerPoint j.val else a.cut.candidate.station) at before
  refine ⟨?_, walls, ?_⟩
  · simp [Slot.gapEnd, ← direction, opposite]
  · cases dir : a.openedMouth.rightward with
    | true =>
      simpa [Slot.gapEnd, dir] using order _ _ a.isStation j.isStation (by simpa [dir] using before)
    | false =>
      simpa [Slot.gapEnd, dir] using order _ _ j.isStation a.isStation (by simpa [dir] using before)

private theorem opening_aligned (valid : ValidTree (searchOracles word exterior caps) t)
    {a b : TreePort t} (lower : a.OpeningLower) (tip : b.OpeningTip)
    {position x : WordPoint word → Nat} {last : Nat}
    (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u) :
    Aligned ((Slot.port a).gapEnd position last) ((Slot.port b).gapEnd position last) := by
  obtain ⟨up, down, piece, incident, slit, gap, _, _, leftward⟩ :=
    opening_gap_interval coords b.cut b.2 (tip.other valid) b.openedMouth_read tip.2
  have atOpening := lower.mouth_eq incident
  have face : a.openedMouth.rightward = true := by rw [atOpening]
  have walls : (a.openedMouth.slabGap : SlabWall word × SlabWall word) = (.bottom, .run (gapRun word down)) := by
    rw [atOpening]
    rfl
  have before : Horizontal.Before t a.cut.candidate.station b.cut.candidate.station := by
    rw [lower.1]
    exact .opening b.isStation (tip.other valid)
  exact ⟨by simp [Slot.gapEnd, face, leftward],
    walls.trans (slit.symm.trans gap), by simpa [Slot.gapEnd, face] using order _ _ a.isStation b.isStation before⟩

private theorem Linked.aligned (valid : ValidTree (searchOracles word exterior caps) t)
    {a b : Slot t} (linked : Linked a b)
    {position x : WordPoint word → Nat} {last : Nat}
    (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u)
    (bounds : ∀ s, IsStation word s → 0 < position s ∧ position s ≤ last) :
    Aligned (a.gapEnd position last) (b.gapEnd position last) := by
  have walls {m : Mouth word.length} (up : m.upper = none) (lo : m.lower = none) :
      (m.slabGap : SlabWall word × SlabWall word) = (.bottom, .top) := by
    cases m
    cases up
    cases lo
    rfl
  have left {a : TreePort t} (h : a.OpeningOpposite) :
      Aligned ((Slot.leftExterior : Slot t).gapEnd position last) ((Slot.port a).gapEnd position last) :=
    ⟨by simp [Slot.gapEnd, h.direction valid], (walls h.no_walls.1 h.no_walls.2).symm, (bounds _ a.isStation).1⟩
  have right {a : TreePort t} (h : a.ClosingOpposite) :
      Aligned ((Slot.port a).gapEnd position last) ((Slot.rightExterior : Slot t).gapEnd position last) :=
    ⟨by simp [Slot.gapEnd, h.direction valid], walls h.no_walls.1 h.no_walls.2,
      by simpa [Slot.gapEnd, h.direction valid] using Nat.lt_succ_of_le (bounds _ a.isStation).2⟩
  cases linked with
  | strip h => exact h.aligned order
  | cap h => exact h.aligned order
  | capBack h => exact (h.aligned order).symm
  | opening h tip => exact opening_aligned valid h tip coords order
  | openingBack h tip => exact (opening_aligned valid h tip coords order).symm
  | start h => exact left h
  | startBack h => exact (left h).symm
  | finish h => exact right h
  | finishBack h => exact (right h).symm

/-- The accepted gluing checks pair all gap ends and determine their
intervals in any station order compatible with the horizontal coordinates. -/
noncomputable def pairing (valid : ValidTree (searchOracles word exterior caps) t)
    {position x : WordPoint word → Nat} {last : Nat}
    (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u)
    (bounds : ∀ s, IsStation word s → 0 < position s ∧ position s ≤ last) :
    GapEnd.Pairing (Slot.gapEnd (t := t) position last) :=
  GapEnd.Pairing.ofRelation Linked (fun ⦃_ _⦄ h => h.symm) (Slot.existsUnique_partner valid)
    (fun h => (h.aligned valid coords order bounds).facing)
    (fun h d => by simpa only [d, ite_true] using (h.aligned valid coords order bounds).order)
    (fun h => (h.aligned valid coords order bounds).walls)

/-- Each checked link occurs in the interval list with its own starting
and ending positions and the common wall labels. -/
theorem interval_of_link [Fintype (Slot t)] (valid : ValidTree (searchOracles word exterior caps) t)
    {position x : WordPoint word → Nat} {last : Nat}
    (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u)
    (bounds : ∀ s, IsStation word s → 0 < position s ∧ position s ≤ last)
    {a b : Slot t} (link : Linked a b) (rightward : (a.gapEnd position last).rightward = true) :
    ∃ p ∈ (pairing valid coords order bounds).intervals,
      p.left = (a.gapEnd position last).position ∧ p.right = (b.gapEnd position last).position ∧
        p.walls = (a.gapEnd position last).walls ∧ p.walls = (b.gapEnd position last).walls := by
  let pairs := pairing valid coords order bounds
  let start : {s : Slot t // (s.gapEnd position last).rightward = true} := ⟨a, rightward⟩
  have mate : (pairs.mate start).val = b := by
    unfold pairs pairing
    exact GapEnd.Pairing.ofRelation_mate Linked (fun ⦃_ _⦄ h => h.symm) (Slot.existsUnique_partner valid)
      (fun h => (h.aligned valid coords order bounds).facing)
      (fun h d => by simpa only [d, ite_true] using (h.aligned valid coords order bounds).order)
      (fun h => (h.aligned valid coords order bounds).walls) start link
  exact ⟨pairs.interval start, pairs.interval_mem start, rfl,
    congrArg (fun s => (Slot.gapEnd position last s).position) mate, rfl,
    (link.aligned valid coords order bounds).walls⟩

/-- Every interval in the inventory arose from a checked link. -/
theorem link_of_interval [Fintype (Slot t)] (valid : ValidTree (searchOracles word exterior caps) t)
    {position x : WordPoint word → Nat} {last : Nat}
    (coords : ∀ s u, Horizontal.Before t s u → x s < x u)
    (order : ∀ s u, IsStation word s → IsStation word u → Horizontal.Before t s u → position s < position u)
    (bounds : ∀ s, IsStation word s → 0 < position s ∧ position s ≤ last)
    {p : GapInterval (SlabWall word)} (mem : p ∈ (pairing valid coords order bounds).intervals) :
    ∃ a b : Slot t, Linked a b ∧ (a.gapEnd position last).rightward = true ∧
      p.left = (a.gapEnd position last).position ∧ p.right = (b.gapEnd position last).position ∧
        p.walls = (a.gapEnd position last).walls ∧ p.walls = (b.gapEnd position last).walls := by
  let pairs := pairing valid coords order bounds
  change p ∈ Finset.univ.toList.map pairs.interval at mem
  obtain ⟨start, _, rfl⟩ := List.mem_map.mp mem
  have link : Linked start.val (pairs.mate start).val := by
    unfold pairs pairing
    exact GapEnd.Pairing.ofRelation_link Linked (fun ⦃_ _⦄ h => h.symm) (Slot.existsUnique_partner valid)
      (fun h => (h.aligned valid coords order bounds).facing)
      (fun h d => by simpa only [d, ite_true] using (h.aligned valid coords order bounds).order)
      (fun h => (h.aligned valid coords order bounds).walls) start
  exact ⟨start.val, (pairs.mate start).val, link, start.property, rfl, rfl, rfl, pairs.sameWalls start⟩

end MapFolding.GluingCandidate.AcceptedGap
