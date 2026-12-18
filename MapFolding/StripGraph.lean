import MapFolding.StripAdjacency
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Counting the finitely many port incidences of the geometric strip
graph, with caps and the opening slit removed. -/

namespace MapFolding.RayDiagram

open GluingCandidate

/-- The three ports at every indexed station. -/
noncomputable def stationPorts (runs : List Run) : Finset ((Site × Nat) × Port) := by
  classical
  exact (indexedSites runs).toFinset.product {Port.upper, Port.lower, Port.opposite}

@[simp] theorem mem_stationPorts {runs : List Run} {p : (Site × Nat) × Port} :
    p ∈ stationPorts runs ↔ p.1 ∈ indexedSites runs := by
  classical
  obtain ⟨p, port⟩ := p
  cases port <;> simp [stationPorts]

theorem stationPorts_card {runs : List Run} (nonempty : runs ≠ []) :
    (stationPorts runs).card = 3 * (runs.length + 1) := by
  classical
  rw [stationPorts, Finset.product_eq_sprod, Finset.card_product, List.toFinset_card_of_nodup (indexedSites_nodup runs),
    indexedSites_length nonempty]
  simp [Finset.card_insert_of_notMem, Nat.mul_comm]

/-- Ports whose strips terminate at a finite turn connector. -/
noncomputable def finiteCapPorts (runs : List Run) : Finset ((Site × Nat) × Port) := by
  classical
  exact (stationPorts runs).filter fun p =>
    ∃ a b i, (Site.turn a b, i) ∈ indexedSites runs ∧ StripEndsAtCap runs p.1.1 p.2 a b

@[simp] theorem mem_finiteCapPorts {runs : List Run} {p : (Site × Nat) × Port} :
    p ∈ finiteCapPorts runs ↔ p.1 ∈ indexedSites runs ∧
      ∃ a b i, (Site.turn a b, i) ∈ indexedSites runs ∧ StripEndsAtCap runs p.1.1 p.2 a b := by
  classical
  simp [finiteCapPorts]

/-- There is exactly one finite cap port per turn in the centerline. -/
theorem finiteCapPorts_card {runs : List Run} (valid : check runs = true) :
    (finiteCapPorts runs).card = runs.length - 1 := by
  classical
  rw [← indexedTurns_length runs, ← List.toFinset_card_of_nodup (indexedTurns_nodup runs)]
  symm
  let turns := (indexedTurns runs).toFinset
  have partner (t : Site × Nat) (ht : t ∈ turns) :
      ∃ p : (Site × Nat) × Port, p.1 ∈ indexedSites runs ∧
        ∃ a b, t.1 = .turn a b ∧ StripEndsAtCap runs p.1.1 p.2 a b := by
    obtain ⟨mem, a, b, eq⟩ := mem_indexedTurns.mp (List.mem_toFinset.mp ht)
    have atTurn : (Site.turn a b, t.2) ∈ indexedSites runs := eq ▸ mem
    obtain ⟨p, port, cap⟩ := StripEndsAtCap.exists_at_turn valid atTurn
    exact ⟨(p.val, port), p.property, a, b, eq, cap⟩
  let port (t : Site × Nat) (ht : t ∈ turns) := (partner t ht).choose
  have data (t : Site × Nat) (ht : t ∈ turns) := (partner t ht).choose_spec
  apply Finset.card_bij port
  · intro t ht
    obtain ⟨mem, a, b, eq, cap⟩ := data t ht
    have turnMem := (mem_indexedTurns.mp (List.mem_toFinset.mp ht)).1
    exact mem_finiteCapPorts.mpr ⟨mem, a, b, t.2, eq ▸ turnMem, cap⟩
  · intro t ht u hu eq
    obtain ⟨mem, a, b, ta, first⟩ := data t ht
    obtain ⟨_, c, d, uc, second⟩ := data u hu
    change StripEndsAtCap runs (port u hu).1.1 (port u hu).2 c d at second
    rw [← eq] at second
    have tMem := (mem_indexedTurns.mp (List.mem_toFinset.mp ht)).1
    have uMem := (mem_indexedTurns.mp (List.mem_toFinset.mp hu)).1
    have left : (Site.turn a b, t.2) ∈ indexedSites runs := by rwa [← ta, Prod.eta]
    have right : (Site.turn c d, u.2) ∈ indexedSites runs := by rwa [← uc, Prod.eta]
    have same := StripEndsAtCap.unique_turn valid ⟨(port t ht).1, mem⟩ left right first second
    simpa [← ta, ← uc] using same
  · intro w hw
    obtain ⟨mem, a, b, i, turn, cap⟩ := mem_finiteCapPorts.mp hw
    let t : Site × Nat := (.turn a b, i)
    have ht : t ∈ turns := List.mem_toFinset.mpr (mem_indexedTurns.mpr ⟨turn, a, b, rfl⟩)
    refine ⟨t, ht, ?_⟩
    obtain ⟨otherMem, c, d, same, otherCap⟩ := data t ht
    change Site.turn a b = Site.turn c d at same
    cases same
    obtain ⟨stations, ports⟩ := StripEndsAtCap.unique_at_turn valid
      ⟨(port t ht).1, otherMem⟩ ⟨w.1, mem⟩ otherCap cap
    exact Prod.ext (congrArg Subtype.val stations) ports

/-- Ports facing the unbounded gap at the two extreme stations. -/
noncomputable def exteriorCapPorts (runs : List Run) : Finset ((Site × Nat) × Port) := by
  classical
  exact (stationPorts runs).filter fun p =>
    p.1.1.portTop runs p.2 = none ∧ p.1.1.portBottom runs p.2 = none

@[simp] theorem mem_exteriorCapPorts {runs : List Run} {p : (Site × Nat) × Port} :
    p ∈ exteriorCapPorts runs ↔ p.1 ∈ indexedSites runs ∧
      p.1.1.portTop runs p.2 = none ∧ p.1.1.portBottom runs p.2 = none := by
  classical
  simp [exteriorCapPorts]

private theorem exterior_contacts {runs : List Run} (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) :
    p.val.1.above runs = none ∧ p.val.1.below runs = none ↔
      (∀ t ∈ indexedSites runs, p.val.1.x ≤ t.1.x) ∨ (∀ t ∈ indexedSites runs, t.1.x ≤ p.val.1.x) := by
  have mem : p.val.1 ∈ Site.ofRuns runs := by
    rw [← indexedSites_sites]
    exact List.mem_map_of_mem p.property
  have extreme := Site.unbounded_iff_extreme mem valid
  rw [← indexedSites_sites] at extreme
  simpa only [List.forall_mem_map] using extreme

theorem exteriorPort_opposite {runs : List Run} {p : Site} {port : Port}
    (top : p.portTop runs port = none) (bottom : p.portBottom runs port = none) :
    port = .opposite := by
  cases port <;> simp [Site.portTop, Site.portBottom] at top bottom ⊢

private theorem exists_greatest_station {runs : List Run} (p : {p // p ∈ indexedSites runs}) :
    ∃ q : {p // p ∈ indexedSites runs}, ∀ t ∈ indexedSites runs, t.1.x ≤ q.val.1.x := by
  have max (l : List (Site × Nat)) (nonempty : l ≠ []) :
      ∃ a ∈ l, ∀ b ∈ l, b.1.x ≤ a.1.x := by
    induction l with
    | nil => contradiction
    | cons a rest ih =>
      by_cases empty : rest = []
      · subst rest
        exact ⟨a, by simp, by simp⟩
      · obtain ⟨m, mem, greatest⟩ := ih empty
        by_cases am : a.1.x ≤ m.1.x
        · exact ⟨m, by simp [mem], by simpa [am] using greatest⟩
        · have ma : m.1.x ≤ a.1.x := le_of_lt (lt_of_not_ge am)
          exact ⟨a, by simp, by simpa using (fun t ht => (greatest t ht).trans ma)⟩
  obtain ⟨q, mem, greatest⟩ := max (indexedSites runs) (List.ne_nil_of_mem p.property)
  exact ⟨⟨q, mem⟩, greatest⟩

private noncomputable def exteriorPair (p q : Site × Nat) : Finset ((Site × Nat) × Port) := by
  classical
  exact {(p, .opposite), (q, .opposite)}

/-- The two outward-facing ports are exactly the exterior caps. -/
private theorem exteriorCapPorts_eq {runs : List Run} (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs})
    (least : ∀ t ∈ indexedSites runs, p.val.1.x ≤ t.1.x)
    (greatest : ∀ t ∈ indexedSites runs, t.1.x ≤ q.val.1.x) :
    exteriorCapPorts runs = exteriorPair p.val q.val := by
  classical
  unfold exteriorPair
  ext w
  obtain ⟨r, port⟩ := w
  constructor
  · intro cap
    obtain ⟨mem, top, bottom⟩ := mem_exteriorCapPorts.mp cap
    have eq := exteriorPort_opposite top bottom
    change port = .opposite at eq
    subst port
    let t : {p // p ∈ indexedSites runs} := ⟨r, mem⟩
    rcases (exterior_contacts valid t).mp ⟨top, bottom⟩ with min | max
    · have same : t = p := indexedSite_x_injective valid ((min p.val p.property).antisymm (least r mem))
      exact Finset.mem_insert.mpr (Or.inl (by rw [← same]))
    · have same : t = q := indexedSite_x_injective valid ((greatest r mem).antisymm (max q.val q.property))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [← same])))
  · intro h
    rcases Finset.mem_insert.mp h with eq | eq
    · rw [eq]
      exact mem_exteriorCapPorts.mpr ⟨p.property, (exterior_contacts valid p).mpr (Or.inl least)⟩
    · rw [Finset.mem_singleton.mp eq]
      exact mem_exteriorCapPorts.mpr ⟨q.property, (exterior_contacts valid q).mpr (Or.inr greatest)⟩

/-- Opening the boundary removes the strip of the lower port at the
leftmost station. -/
structure StripOpening (runs : List Run) where
  root : {p // p ∈ indexedSites runs}
  far : {p // p ∈ indexedSites runs}
  farPort : Port
  leftmost : stationRank runs root.val.1.x = 0
  lowerStrip : StripJoins runs root.val.1 far.val.1 .lower farPort

theorem StripOpening.nonempty {runs : List Run} (valid : check runs = true) :
    Nonempty (StripOpening runs) := by
  obtain ⟨root, left⟩ := exists_leftmost_site valid
  obtain ⟨q, port, strip, _, _⟩ := Site.opening_strip valid root left
  exact ⟨⟨root, q, port, left, strip⟩⟩

namespace StripOpening

variable {runs : List Run} (opening : StripOpening runs)

/-- The two station ports on the omitted lower slit. -/
noncomputable def slitPorts : Finset ((Site × Nat) × Port) := by
  classical
  exact {(opening.root.val, .lower), (opening.far.val, opening.farPort)}

/-- The incidences of the retained strips at stations. -/
noncomputable def retainedPorts : Finset ((Site × Nat) × Port) := by
  classical
  exact stationPorts runs \ (finiteCapPorts runs ∪ exteriorCapPorts runs ∪ opening.slitPorts)

private theorem least (t : Site × Nat) (mem : t ∈ indexedSites runs) :
    opening.root.val.1.x ≤ t.1.x := by
  apply (stationRank_zero_iff runs _).mp opening.leftmost
  rw [← indexedSites_sites]
  exact List.mem_map_of_mem mem

/-- Away from the opening, an exterior cap is at the rightmost
station and its incident runs extend to the left. -/
theorem exterior_incidentLeftward (valid : check runs = true)
    (p : {p // p ∈ indexedSites runs}) {port : Port}
    (exterior : (p.val, port) ∈ exteriorCapPorts runs) (other : p ≠ opening.root) :
    p.val.1.incidentRightward = false := by
  obtain ⟨_, top, bottom⟩ := mem_exteriorCapPorts.mp exterior
  have opposite : port = .opposite := exteriorPort_opposite top bottom
  subst port
  rcases (exterior_contacts valid p).mp ⟨top, bottom⟩ with min | max
  · exact (other (indexedSite_x_injective valid ((min _ opening.root.property).antisymm
      (opening.least _ p.property)))).elim
  · let r := p.val.1.lowerIncident
    have rm : r ∈ runs := (Site.incident_runs p.property).2.1
    have ord := List.all_eq_true.mp (ordered_of_check valid) r rm
    obtain ⟨⟨a, ha, ea, _⟩, ⟨b, hb, eb, _⟩⟩ := Site.endpoint_sites rm valid
    have greatest (t : Site) (mem : t ∈ Site.ofRuns runs) : t.x ≤ p.val.1.x := by
      rw [← indexedSites_sites] at mem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
      exact max q hq
    have start : r.start ≤ p.val.1.x := ea ▸ greatest a ha
    have finish : r.finish ≤ p.val.1.x := eb ▸ greatest b hb
    have endpoint := (Site.incident_endpoints valid p.property).2
    change p.val.1.x = (if p.val.1.incidentRightward then r.left else r.right) at endpoint
    cases dir : p.val.1.incidentRightward
    · rfl
    · have ne := r.start_ne_finish ord
      simp [dir, Run.left] at endpoint
      omega

private theorem slit_subset : opening.slitPorts ⊆ stationPorts runs := by
  classical
  intro p mem
  simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact mem_stationPorts.mpr opening.root.property
  · exact mem_stationPorts.mpr opening.far.property

private theorem slit_card : opening.slitPorts.card = 2 := by
  classical
  have distinct : opening.root.val ≠ opening.far.val :=
    fun h => opening.lowerStrip.distinct (congrArg (fun s : Site × Nat => s.1.x) h)
  simp [slitPorts, Finset.card_insert_of_notMem, distinct]

private theorem exterior_card (opening : StripOpening runs) (valid : check runs = true) : (exteriorCapPorts runs).card = 2 := by
  classical
  obtain ⟨q, max⟩ := exists_greatest_station opening.root
  have distinct : opening.root.val ≠ q.val := by
    intro eq
    have lo := opening.least _ opening.far.property
    have hi := max _ opening.far.property
    rw [← eq] at hi
    exact opening.lowerStrip.distinct (lo.antisymm hi)
  rw [exteriorCapPorts_eq valid opening.root q opening.least max]
  simp [exteriorPair, Finset.card_insert_of_notMem, distinct]

private theorem finite_disjoint_exterior : Disjoint (finiteCapPorts runs) (exteriorCapPorts runs) := by
  apply Finset.disjoint_left.mpr
  intro p finite exterior
  obtain ⟨_, a, b, _, _, cap⟩ := mem_finiteCapPorts.mp finite
  have top := (mem_exteriorCapPorts.mp exterior).2.1
  rw [cap.top] at top
  contradiction

private theorem slit_disjoint_exterior : Disjoint opening.slitPorts (exteriorCapPorts runs) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p slit exterior
  have top := (mem_exteriorCapPorts.mp exterior).2.1
  simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton] at slit
  rcases slit with rfl | rfl
  · simp [Site.portTop] at top
  · change opening.far.val.1.portTop runs opening.farPort = none at top
    have same := opening.lowerStrip.top
    rw [top] at same
    simp [Site.portTop] at same

private theorem slit_disjoint_finite (valid : check runs = true) :
    Disjoint opening.slitPorts (finiteCapPorts runs) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p slit finite
  obtain ⟨_, a, b, i, turn, cap⟩ := mem_finiteCapPorts.mp finite
  simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton] at slit
  rcases slit with rfl | rfl
  · exact cap.not_strip valid opening.root opening.far turn opening.lowerStrip
  · exact cap.not_strip valid opening.far opening.root turn opening.lowerStrip.symm

/-- After opening, the geometric strip graph has two retained port
incidences per run. -/
theorem retainedPorts_card (valid : check runs = true) :
    opening.retainedPorts.card = 2 * runs.length := by
  classical
  have subset : finiteCapPorts runs ∪ exteriorCapPorts runs ∪ opening.slitPorts ⊆ stationPorts runs :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      opening.slit_subset
  have apart : Disjoint (finiteCapPorts runs ∪ exteriorCapPorts runs) opening.slitPorts :=
    Finset.disjoint_union_left.mpr ⟨(opening.slit_disjoint_finite valid).symm, opening.slit_disjoint_exterior.symm⟩
  have nonempty : runs ≠ [] := by
    rintro rfl
    have mem := opening.root.property
    simp [indexedSites] at mem
  rw [retainedPorts, Finset.card_sdiff_of_subset subset, Finset.card_union_of_disjoint apart,
    Finset.card_union_of_disjoint finite_disjoint_exterior, finiteCapPorts_card valid, opening.exterior_card valid,
    opening.slit_card, stationPorts_card nonempty]
  cases runs with
  | nil => contradiction
  | cons r rest => simp; omega

theorem mem_retainedPorts {p : (Site × Nat) × Port} :
    p ∈ opening.retainedPorts ↔ p.1 ∈ indexedSites runs ∧ p ∉ finiteCapPorts runs ∧
      p ∉ exteriorCapPorts runs ∧ p ∉ opening.slitPorts := by
  classical
  simp [retainedPorts, not_or]

private theorem not_strip_at_exterior (opening : StripOpening runs) (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) {u v : Port}
    (exterior : (p.val, u) ∈ exteriorCapPorts runs) : ¬ StripJoins runs p.val.1 q.val.1 u v := by
  classical
  intro strip
  obtain ⟨_, top, bottom⟩ := mem_exteriorCapPorts.mp exterior
  have opp : u = .opposite := exteriorPort_opposite top bottom
  subst u
  have range := strip.range
  by_cases root : p = opening.root
  · subst p
    have right := stationFacesRight_of_leftmost valid opening.root opening.leftmost
    have siteRight : opening.root.val.1.incidentRightward = true := by
      obtain ⟨_, _, code, _, _⟩ := encodeSite_incidentGaps valid opening.root
      simpa [stationFacesRight, code] using right
    simp [Site.portRightward, siteRight] at range
    exact (opening.least q.val q.property).not_gt range.width
  · have left := opening.exterior_incidentLeftward valid p exterior root
    simp [Site.portRightward, left] at range
    rcases (exterior_contacts valid p).mp ⟨top, bottom⟩ with min | max
    · exact (root (indexedSite_x_injective valid ((min _ opening.root.property).antisymm
        (opening.least _ p.property)))).elim
    · exact (max q.val q.property).not_gt range.width

/-- A joined port is retained unless the strip is the lower opening.
The port on either end of the lower opening identifies that strip. -/
theorem strip_port_retained (valid : check runs = true)
    (p q : {p // p ∈ indexedSites runs}) {u v : Port}
    (strip : StripJoins runs p.val.1 q.val.1 u v)
    (atP : ¬ (p = opening.root ∧ u = .lower)) (atQ : ¬ (q = opening.root ∧ v = .lower)) :
    (p.val, u) ∈ opening.retainedPorts := by
  classical
  apply opening.mem_retainedPorts.mpr
  refine ⟨p.property, ?_, fun h => opening.not_strip_at_exterior valid p q h strip, ?_⟩
  · intro h
    obtain ⟨_, a, b, i, turn, cap⟩ := mem_finiteCapPorts.mp h
    exact cap.not_strip valid p q turn strip
  · intro h
    simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨same, port⟩ | ⟨same, port⟩
    · exact atP ⟨Subtype.ext same, port⟩
    · have self : p = opening.far := Subtype.ext same
      subst p
      subst u
      obtain ⟨same, port⟩ := StripJoins.unique valid opening.far q opening.root strip opening.lowerStrip.symm
      exact atQ ⟨indexedSite_x_injective valid (congrArg Site.x same), port⟩

/-- The other port of a retained strip is also retained. -/
theorem exists_retained_partner (valid : check runs = true) (p : opening.retainedPorts) :
    ∃ q : opening.retainedPorts, StripJoins runs p.val.1.1 q.val.1.1 p.val.2 q.val.2 := by
  obtain ⟨mem, noFinite, noExterior, noSlit⟩ := opening.mem_retainedPorts.mp p.property
  let station : {p // p ∈ indexedSites runs} := ⟨p.val.1, mem⟩
  rcases Site.tracePort_cases valid station p.val.2 with ⟨a, b, i, turn, cap⟩ | ⟨q, port, strip⟩ | exterior
  · exact (noFinite (mem_finiteCapPorts.mpr ⟨mem, a, b, i, turn, cap⟩)).elim
  · refine ⟨⟨(q.val, port), opening.mem_retainedPorts.mpr ⟨q.property, ?_, ?_, ?_⟩⟩, strip⟩
    · intro finite
      obtain ⟨_, a, b, i, turn, cap⟩ := mem_finiteCapPorts.mp finite
      exact cap.not_strip valid q station turn strip.symm
    · intro h
      obtain ⟨_, top, bottom⟩ := mem_exteriorCapPorts.mp h
      exact noExterior (mem_exteriorCapPorts.mpr ⟨mem, strip.top.symm.trans top, strip.bottom.symm.trans bottom⟩)
    · classical
      intro slit
      simp only [slitPorts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at slit
      have contradict (r : {p // p ∈ indexedSites runs}) (other : Port)
          (sameSite : station = r) (samePort : p.val.2 = other)
          (onSlit : (r.val, other) ∈ opening.slitPorts) : False := by
        apply noSlit
        have eq : p.val = (r.val, other) := Prod.ext (congrArg Subtype.val sameSite) samePort
        rwa [eq]
      rcases slit with ⟨site, dir⟩ | ⟨site, dir⟩
      · have atRoot : q = opening.root := Subtype.ext site
        subst q
        subst port
        obtain ⟨same, samePort⟩ := StripJoins.unique valid opening.root station opening.far strip.symm opening.lowerStrip
        exact contradict opening.far opening.farPort (indexedSite_x_injective valid (congrArg Site.x same))
          samePort (by simp [slitPorts])
      · have atFar : q = opening.far := Subtype.ext site
        subst q
        subst port
        obtain ⟨same, samePort⟩ := StripJoins.unique valid opening.far station opening.root strip.symm opening.lowerStrip.symm
        exact contradict opening.root .lower (indexedSite_x_injective valid (congrArg Site.x same))
          samePort (by simp [slitPorts])
  · exact (noExterior (mem_exteriorCapPorts.mpr ⟨mem, exterior⟩)).elim

/-- The involution of retained ports that takes a port across its strip. -/
noncomputable def partner (valid : check runs = true) (p : opening.retainedPorts) : opening.retainedPorts :=
  (opening.exists_retained_partner valid p).choose

theorem joins_partner (valid : check runs = true) (p : opening.retainedPorts) :
    StripJoins runs p.val.1.1 (opening.partner valid p).val.1.1 p.val.2 (opening.partner valid p).val.2 :=
  (opening.exists_retained_partner valid p).choose_spec

theorem partner_eq_of_strip (valid : check runs = true) (p q : opening.retainedPorts)
    (strip : StripJoins runs p.val.1.1 q.val.1.1 p.val.2 q.val.2) : opening.partner valid p = q := by
  have pm := (opening.mem_retainedPorts.mp p.property).1
  have qm := (opening.mem_retainedPorts.mp q.property).1
  have other := (opening.mem_retainedPorts.mp (opening.partner valid p).property).1
  obtain ⟨same, port⟩ := StripJoins.unique valid ⟨p.val.1, pm⟩ ⟨(opening.partner valid p).val.1, other⟩
    ⟨q.val.1, qm⟩ (opening.joins_partner valid p) strip
  apply Subtype.ext
  refine Prod.ext ?_ port
  let t : {p // p ∈ indexedSites runs} := ⟨(opening.partner valid p).val.1, other⟩
  let u : {p // p ∈ indexedSites runs} := ⟨q.val.1, qm⟩
  have sameStation : t = u := indexedSite_x_injective valid (congrArg Site.x same)
  exact congrArg Subtype.val sameStation

theorem partner_involutive (valid : check runs = true) : Function.Involutive (opening.partner valid) :=
  fun p => opening.partner_eq_of_strip valid (opening.partner valid p) p (opening.joins_partner valid p).symm

/-- Each retained strip is represented by the port at its left station. -/
noncomputable def rightwardPorts : Finset ((Site × Nat) × Port) :=
  opening.retainedPorts.filter fun p => p.1.1.portRightward p.2 = true

/-- The opened strip graph has one retained strip per run, and one
more station than runs. -/
theorem rightwardPorts_card (valid : check runs = true) :
    opening.rightwardPorts.card = runs.length := by
  classical
  let left := opening.retainedPorts.filter fun p => ¬ p.1.1.portRightward p.2 = true
  let partner := opening.partner valid
  have turn (t : opening.retainedPorts) :
      (partner t).val.1.1.portRightward (partner t).val.2 = !t.val.1.1.portRightward t.val.2 :=
    (opening.joins_partner valid t).direction
  let fromRight (p : (Site × Nat) × Port) (h : p ∈ opening.rightwardPorts) : opening.retainedPorts :=
    ⟨p, (Finset.mem_filter.mp h).1⟩
  have equal : opening.rightwardPorts.card = left.card := by
    apply Finset.card_bij (fun p h => (partner (fromRight p h)).val)
    · intro p h
      have dir := turn (fromRight p h)
      have right := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨(partner (fromRight p h)).property, by simp [fromRight, right] at dir ⊢; simp [dir]⟩
    · intro p hp q hq same
      have samePartner : partner (fromRight p hp) = partner (fromRight q hq) := Subtype.ext same
      exact congrArg Subtype.val ((opening.partner_involutive valid).injective samePartner)
    · intro q hq
      obtain ⟨mem, notRight⟩ := Finset.mem_filter.mp hq
      let t : opening.retainedPorts := ⟨q, mem⟩
      have dir := turn t
      have leftDir : t.val.1.1.portRightward t.val.2 = false := Bool.eq_false_iff.mpr notRight
      have h : (partner t).val ∈ opening.rightwardPorts :=
        Finset.mem_filter.mpr ⟨(partner t).property, by simpa [leftDir] using dir⟩
      refine ⟨(partner t).val, h, ?_⟩
      change (partner (partner t)).val = t.val
      exact congrArg Subtype.val (opening.partner_involutive valid t)
  have sum : opening.rightwardPorts.card + left.card = opening.retainedPorts.card :=
    Finset.card_filter_add_card_filter_not _
  rw [opening.retainedPorts_card valid, ← equal] at sum
  omega

/-- Stations are adjacent when two of their retained ports share a strip. -/
def graph : SimpleGraph {p // p ∈ indexedSites runs} where
  Adj p q := ∃ u v, (p.val, u) ∈ opening.retainedPorts ∧ (q.val, v) ∈ opening.retainedPorts ∧
    StripJoins runs p.val.1 q.val.1 u v
  symm.symm _ _ := fun ⟨u, v, pm, qm, strip⟩ => ⟨v, u, qm, pm, strip.symm⟩
  loopless.irrefl _ := fun ⟨_, _, _, _, strip⟩ => strip.distinct rfl

private def stationAt (p : opening.retainedPorts) : {p // p ∈ indexedSites runs} :=
  ⟨p.val.1, (opening.mem_retainedPorts.mp p.property).1⟩

private def retainedOfRight (p : opening.rightwardPorts) : opening.retainedPorts :=
  ⟨p.val, (Finset.mem_filter.mp p.property).1⟩

/-- The left port of a retained strip selects an edge of the station graph. -/
noncomputable def edgeAt (valid : check runs = true) (p : opening.rightwardPorts) : opening.graph.edgeSet := by
  let l := opening.retainedOfRight p
  let r := opening.partner valid l
  refine ⟨s(opening.stationAt l, opening.stationAt r), ?_⟩
  rw [SimpleGraph.mem_edgeSet]
  exact ⟨l.val.2, r.val.2, l.property, r.property, opening.joins_partner valid l⟩

private theorem edgeAt_of_right (valid : check runs = true) {l r : opening.retainedPorts}
    (strip : StripJoins runs (opening.stationAt l).val.1 (opening.stationAt r).val.1 l.val.2 r.val.2)
    (right : (opening.stationAt l).val.1.portRightward l.val.2 = true) :
    ∃ p : opening.rightwardPorts, (opening.edgeAt valid p).val = s(opening.stationAt l, opening.stationAt r) := by
  refine ⟨⟨l.val, Finset.mem_filter.mpr ⟨l.property, right⟩⟩, ?_⟩
  change s(opening.stationAt l, opening.stationAt (opening.partner valid l)) = _
  rw [opening.partner_eq_of_strip valid l r strip]

theorem edgeAt_surjective (valid : check runs = true) : Function.Surjective (opening.edgeAt valid) := by
  rintro ⟨edge, mem⟩
  induction edge using Sym2.inductionOn with
  | mk p q =>
    rw [SimpleGraph.mem_edgeSet] at mem
    obtain ⟨u, v, pm, qm, strip⟩ := mem
    let l : opening.retainedPorts := ⟨(p.val, u), pm⟩
    let r : opening.retainedPorts := ⟨(q.val, v), qm⟩
    cases right : p.val.1.portRightward u
    · have qRight : q.val.1.portRightward v = true := by simpa [right] using strip.direction
      obtain ⟨j, eq⟩ := opening.edgeAt_of_right valid (l := r) (r := l) strip.symm qRight
      exact ⟨j, Subtype.ext (eq.trans Sym2.eq_swap)⟩
    · obtain ⟨j, eq⟩ := opening.edgeAt_of_right valid (l := l) (r := r) strip right
      exact ⟨j, Subtype.ext eq⟩

private noncomputable def stationFinset (runs : List Run) : Finset (Site × Nat) := by
  classical
  exact (indexedSites runs).toFinset

private def stationEquiv (runs : List Run) :
    {p // p ∈ indexedSites runs} ≃ stationFinset runs := by
  classical
  exact Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)

theorem card_stations (opening : StripOpening runs) : Nat.card {p // p ∈ indexedSites runs} = runs.length + 1 := by
  classical
  have nonempty : runs ≠ [] := by
    rintro rfl
    have mem := opening.root.property
    simp [indexedSites] at mem
  rw [Nat.card_congr (stationEquiv runs), Nat.card_eq_fintype_card, Fintype.card_coe, stationFinset,
    List.toFinset_card_of_nodup (indexedSites_nodup runs), indexedSites_length nonempty]

/-- For the retained strip graph, connectivity suffices for the tree
property. The port count bounds its number of edges from above. -/
theorem graph_isTree_of_connected (valid : check runs = true) (connected : opening.graph.Connected) :
    opening.graph.IsTree := by
  let : Finite {p // p ∈ indexedSites runs} := Finite.of_equiv (stationFinset runs) (stationEquiv runs).symm
  have edgeBound := Nat.card_le_card_of_surjective (opening.edgeAt valid) (opening.edgeAt_surjective valid)
  rw [Nat.card_eq_fintype_card (α := opening.rightwardPorts), Fintype.card_coe,
    opening.rightwardPorts_card valid] at edgeBound
  have vertBound := connected.card_vert_le_card_edgeSet_add_one
  rw [opening.card_stations] at vertBound
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected, by rw [opening.card_stations]; omega⟩

/-- A walk that advances along a bounded boundary order up to a single
last position connects all the stations it visits. Each step may cross
a retained strip or stay at the same station. -/
theorem connected_of_boundary_walk {Foot : Type} {n : Nat}
    (station : Foot → {p // p ∈ indexedSites runs}) (covers : Function.Surjective station)
    (step : Foot → Foot) (last : Foot) (position : Foot → Fin n)
    (advance : ∀ x, x ≠ last → position x < position (step x))
    (cross : ∀ x, station x = station (step x) ∨ opening.graph.Adj (station x) (station (step x))) :
    opening.graph.Connected := by
  have reachesLast (x : Foot) : opening.graph.Reachable (station x) (station last) := by
    induction x using (measure (fun x => n - (position x).val)).wf.induction with
    | h x ih =>
      by_cases eq : x = last
      · subst x
        exact .rfl
      · have increase := advance x eq
        have bound := (position (step x)).isLt
        have smaller : n - (position (step x)).val < n - (position x).val := by
          have lt : (position x).val < (position (step x)).val := increase
          omega
        have following := ih (step x) smaller
        rcases cross x with same | adjacent
        · rwa [same]
        · exact adjacent.reachable.trans following
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := opening.graph)).mpr ⟨station last, ?_⟩
  intro p
  obtain ⟨x, rfl⟩ := covers p
  exact (reachesLast x).symm

/-- Connectivity also rules out two retained strips between the same
pair of stations. -/
theorem edgeAt_bijective_of_connected (valid : check runs = true) (connected : opening.graph.Connected) :
    Function.Bijective (opening.edgeAt valid) := by
  have edges := connected.card_vert_le_card_edgeSet_add_one
  rw [opening.card_stations] at edges
  apply (opening.edgeAt_surjective valid).bijective_of_nat_card_le
  rw [Nat.card_eq_fintype_card (α := opening.rightwardPorts), Fintype.card_coe,
    opening.rightwardPorts_card valid]
  omega

end StripOpening
end MapFolding.RayDiagram
