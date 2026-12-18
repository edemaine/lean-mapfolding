import MapFolding.GluingOracle
import MapFolding.HiddenTreeWitness

/-! The executable separation and strip oracles on opened boundary cuts.
The cap checker supplies the local rule for ports without a tree edge. -/

namespace MapFolding.GluingCandidate

/-- Candidate data prepared for the recurrence. The mask specifies which
of the three boundary arcs require an adjacent tree vertex. -/
structure Prepared (word : List Junction) (exterior : Fin (word.length + 2)) where
  candidate : ExteriorCandidate word.length
  covered : Bool
  contacts : OpenCut
  contacts_eq : ExteriorCandidate.openContacts word exterior candidate = some contacts
  cut : BoundaryCut
  cut_eq : contacts.boundaryCut = some cut
  mask : Fin 8

variable {word : List Junction} {exterior : Fin (word.length + 2)}

def Prepared.state (v : Prepared word exterior) : CandidateState word.length :=
  ⟨v.candidate.gluing, v.covered⟩

def Prepared.active (v : Prepared word exterior) (i : Fin 3) : Bool :=
  v.mask.val.testBit i.val

/-- The two ends of an arc determine which of the three mouths bounds it. -/
def Prepared.port (v : Prepared word exterior) (i : Fin 3) : Port :=
  let (a, b) :=
    if i = 0 then (v.cut.first, v.cut.middle)
    else if i = 1 then (v.cut.middle, v.cut.last)
    else (v.cut.last, v.cut.first)
  if a == v.contacts.station || b == v.contacts.station then
    if a == v.contacts.upper || b == v.contacts.upper then .upper else .lower
  else .opposite

private def prepare (word : List Junction) (exterior : Fin (word.length + 2))
    (candidate : ExteriorCandidate word.length) : Option (Prepared word exterior) :=
  match h : ExteriorCandidate.openContacts word exterior candidate with
  | none => none
  | some contacts =>
    match k : contacts.boundaryCut with
    | none => none
    | some cut => some ⟨candidate, false, contacts, h, cut, k, 0⟩

/-- Prepare a specific candidate and availability mask for the local checks. -/
def Prepared.withMask (word : List Junction) (exterior : Fin (word.length + 2))
    (candidate : ExteriorCandidate word.length) (covered : Bool) (mask : Fin 8) :
    Option (Prepared word exterior) :=
  (prepare word exterior candidate).map fun v => {v with covered := covered, mask := mask}

theorem Prepared.withMask_exists {g : ExteriorCandidate word.length} {c : OpenCut}
    {cut : BoundaryCut} (contacts : ExteriorCandidate.openContacts word exterior g = some c)
    (ordered : c.boundaryCut = some cut) (covered : Bool) (mask : Fin 8) :
    ∃ v, Prepared.withMask word exterior g covered mask = some v := by
  unfold Prepared.withMask prepare
  split
  · rename_i h
    rw [contacts] at h
    contradiction
  · rename_i actual h
    have eq := Option.some.inj (h.symm.trans contacts)
    subst actual
    split
    · rename_i k
      rw [ordered] at k
      contradiction
    · exact ⟨_, rfl⟩

/-- Preparing a cut retains the candidate data, coverage flag, and mask. -/
theorem Prepared.withMask_fields {g : ExteriorCandidate word.length} {covered : Bool} {mask : Fin 8}
    {v : Prepared word exterior} (h : Prepared.withMask word exterior g covered mask = some v) :
    v.candidate = g ∧ v.covered = covered ∧ v.mask = mask := by
  unfold Prepared.withMask prepare at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- Enumerate the candidates that have three distinct boundary coordinates,
and all choices of the subset of ports with tree edges. -/
def Prepared.all (word : List Junction) (exterior : Fin (word.length + 2)) :
    List (Prepared word exterior) :=
  let states := (ExteriorCandidate.all word.length).filterMap (prepare word exterior)
  states.flatMap fun v => [false, true].flatMap fun covered =>
    (List.finRange 8).map fun mask => {v with covered := covered, mask := mask}

/-- Each raw candidate is checked once before enumerating its coverage
and active-port choices. -/
theorem Prepared.all_eq_withDefault (word : List Junction) (exterior : Fin (word.length + 2)) :
    Prepared.all word exterior =
      ((ExteriorCandidate.all word.length).filterMap
        (fun g => Prepared.withMask word exterior g false 0)).flatMap fun v =>
        [false, true].flatMap fun covered =>
          (List.finRange 8).map fun mask => {v with covered := covered, mask := mask} := by
  unfold Prepared.all
  have prepareEq (g : ExteriorCandidate word.length) :
      Prepared.withMask word exterior g false 0 = prepare word exterior g := by
    unfold Prepared.withMask prepare
    split <;> try rfl
    split <;> rfl
  simp only [prepareEq]

theorem Prepared.length_all_bound (word : List Junction) (exterior : Fin (word.length + 2)) :
    (Prepared.all word exterior).length ≤ 576 * (word.length + 1) ^ 4 := by
  have candidates := ExteriorCandidate.length_all_bound word.length
  have filtered := List.length_filterMap_le (f := prepare word exterior)
    (l := ExteriorCandidate.all word.length)
  simp [Prepared.all, List.length_flatMap, List.map_const']
  omega

@[simp] theorem Prepared.mem_all (v : Prepared word exterior) : v ∈ Prepared.all word exterior := by
  simp only [Prepared.all, List.mem_flatMap]
  refine ⟨{v with covered := false, mask := 0}, ?_, v.covered, by cases v.covered <;> simp,
    List.mem_map.mpr ⟨v.mask, List.mem_finRange _, rfl⟩⟩
  rw [List.mem_filterMap]
  refine ⟨v.candidate, ExteriorCandidate.mem_all _, ?_⟩
  unfold prepare
  split
  · rename_i h
    rw [v.contacts_eq] at h
    contradiction
  · rename_i contact h
    have eq : contact = v.contacts := Option.some.inj (h.symm.trans v.contacts_eq)
    subst contact
    split
    · rename_i k
      rw [v.cut_eq] at k
      contradiction
    · rename_i cut k
      have eq : cut = v.cut := Option.some.inj (k.symm.trans v.cut_eq)
      subst cut
      rfl

private structure Prepared.Table (word : List Junction) (exterior : Fin (word.length + 2)) where
  entries : Array (Prepared word exterior)
  size : entries.size = (Prepared.all word exterior).length

private def Prepared.table (word : List Junction) (exterior : Fin (word.length + 2)) :
    Prepared.Table word exterior := ⟨(Prepared.all word exterior).toArray, by simp⟩

private def Prepared.Table.lookup (table : Prepared.Table word exterior)
    (i : Fin (Prepared.all word exterior).length) : Prepared word exterior :=
  table.entries[i.val]'(by rw [table.size]; exact i.isLt)

private theorem Prepared.lookup_eq_get (word : List Junction) (exterior : Fin (word.length + 2)) :
    (Prepared.table word exterior).lookup = (Prepared.all word exterior).get := by
  funext i
  simp [Prepared.table, Prepared.Table.lookup]

/-- The separation oracle on the prepared boundary cuts keeps each neighbour
station in the interior of its port. -/
def separation {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) :
    HiddenTree.Separation vertices 3 :=
  BoundaryCut.stationSeparation (fun v => (candidate v).cut)
    (fun v => (candidate v).contacts.station)

/-- At the leftmost station a tree edge must use the upper port. Both the
omitted lower port and the empty side of the opening contain no station. -/
theorem separation_at_opening {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p : Fin 3} (root : (candidate v).candidate.station = exterior)
    (out : (separation candidate).portOf v u = some p) : (candidate v).port p = .upper := by
  have coord := ExteriorCandidate.openContacts_at_opening (candidate v).contacts_eq root
  let top := 4 * (word.length + 1) + 2 * (word.length + 2)
  have high : 1 < top := by dsimp [top]; omega
  have bounds := openStation_bounds (ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq)
  have cut := (candidate v).cut_eq
  rw [coord] at cut
  change (OpenCut.boundaryCut ⟨1, top, 0⟩) = _ at cut
  have sorted : OpenCut.boundaryCut ⟨1, top, 0⟩ = some ⟨0, 1, top, by decide, high⟩ := by
    simp [OpenCut.boundaryCut, Nat.le_of_lt high, high]
  rw [sorted] at cut
  have eqCut := (Option.some.inj cut).symm
  have inside := (BoundaryCut.stationSeparation_eq_some.mp out).2
  rw [eqCut] at inside
  by_cases first : p = 0
  · simp [BoundaryCut.Interior, first] at inside
    omega
  by_cases middle : p = 1
  · simp [Prepared.port, middle, eqCut, coord, top]
  · simp [BoundaryCut.Interior, first, middle] at inside
    dsimp [top] at *
    omega

theorem separation_distinguishes {vertices : Nat} (candidate : Fin vertices → Prepared word exterior) :
    (separation candidate).Distinguishes (fun v => (candidate v).state.gluing.station) where
  other := by
    intro v u p hu eq
    have hx := (BoundaryCut.stationSeparation_eq_some.mp hu).2
    rw [← openContacts_station (candidate v).contacts_eq (candidate u).contacts_eq eq.symm] at hx
    exact BoundaryCut.not_interior_of_endpoint (OpenCut.station_on_cut (candidate v).cut_eq) hx
  uniquePort := by
    intro v u w p q hp hq eq
    have hx := (BoundaryCut.stationSeparation_eq_some.mp hp).2
    have hy := (BoundaryCut.stationSeparation_eq_some.mp hq).2
    rw [← openContacts_station (candidate u).contacts_eq (candidate w).contacts_eq eq] at hy
    exact BoundaryCut.interior_port_unique hx hy

/-- Edge compatibility needs mutual separation, and the two mouth descriptions
must produce an accepted strip. -/
def edge {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (v u : Fin vertices) : Bool :=
  match (separation candidate).portOf v u, (separation candidate).portOf u v with
  | some p, some q =>
    let a := candidate v
    let b := candidate u
    let rankOrder := match a.candidate.rank?, b.candidate.rank?, mouth word a.state.gluing (a.port p) with
      | some i, some j, some m => if m.rightward then decide (i < j) else decide (j < i)
      | _, _, _ => true
    rankOrder && checkPortsWithCoverage word a.state b.state (a.port p) (b.port q)
  | _, _ => false

/-- The required station labels and their coordinates on the opened boundary.
This table is shared across oracle calls. -/
def stationEntries (word : List Junction) (exterior : Fin (word.length + 2)) :
    List (Fin (word.length + 2) × Nat) :=
  (List.finRange (word.length + 2)).filterMap fun s =>
    (openStation word exterior s).map fun x => (s, x)

@[simp] theorem mem_stationEntries {s : Fin (word.length + 2)} {x : Nat} :
    (s, x) ∈ stationEntries word exterior ↔ openStation word exterior s = some x := by
  unfold stationEntries
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, eq⟩
    cases h : openStation word exterior v with
    | none => simp [h] at eq
    | some y =>
      have both : v = s ∧ y = x := by simpa [h] using eq
      simpa [both.1, both.2] using h
  · intro h
    exact ⟨s, by simp [h]⟩

private theorem stationEntries_labels_nodup (word : List Junction) (exterior : Fin (word.length + 2)) :
    ((stationEntries word exterior).map Prod.fst).Nodup := by
  let key := fun s => (openStation word exterior s).map fun x => (s, x)
  have subset (ss : List (Fin (word.length + 2))) :
      ((ss.filterMap key).map Prod.fst).Sublist ss := by
    induction ss with
    | nil => exact .slnil
    | cons s ss ih =>
      cases e : openStation word exterior s <;>
        simp only [List.filterMap_cons, key, e, Option.map_none, Option.map_some,
          List.map_cons] <;> first | exact ih.cons _ | exact ih.cons_cons _
  exact List.Nodup.sublist (subset _) (List.nodup_finRange _)

private theorem countLabel {α β : Type} [DecidableEq α] (entries : List (α × β)) {key : α}
    (nodup : (entries.map Prod.fst).Nodup) (present : key ∈ entries.map Prod.fst) :
    entries.countP (fun e => key == e.1) = 1 := by
  induction entries with
  | nil => simp at present
  | cons p entries ih =>
    have ⟨outside, tail⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp present with eq | inTail
    · subst key
      have empty : (entries.filter (fun e => p.1 == e.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e mem
        have different : p.1 ≠ e.1 := fun h => outside (h ▸ List.mem_map_of_mem mem)
        simp [different]
      simp [List.countP_eq_length_filter, empty]
    · have ne : key ≠ p.1 := fun e => outside (e ▸ inTail)
      simp [ne, ih tail inTail]

private theorem countP_or_disjoint {α : Type} (items : List α) (f g : α → Bool)
    (disjoint : ∀ x ∈ items, f x = true → g x = false) :
    items.countP (fun x => f x || g x) = items.countP f + items.countP g := by
  induction items with
  | nil => rfl
  | cons x items ih =>
    have step := ih (fun y hy => disjoint y (List.mem_cons_of_mem _ hy))
    cases h : f x
    · simp [List.countP_cons, h, step]; omega
    · have off := disjoint x List.mem_cons_self h
      simp [h, off, step]; omega

/-- A selected cut accounts for its own station and for stations in
its retained ports, except the port to its parent. -/
def accountsFrom (v : Prepared word exterior) (excluded : Option (Fin 3))
    (entry : Fin (word.length + 2) × Nat) : Bool :=
  v.candidate.station == entry.1 ||
    (List.finRange 3).any (fun p => some p != excluded && v.active p &&
      decide (v.cut.Interior p entry.2))

private theorem accountsFrom_iff (v : Prepared word exterior) (excluded : Option (Fin 3))
    (s : Fin (word.length + 2)) (x : Nat) :
    accountsFrom v excluded (s, x) = true ↔ v.state.gluing.station = s ∨
      ∃ p, some p ≠ excluded ∧ v.active p = true ∧ v.cut.Interior p x := by
  simp [accountsFrom, Prepared.state, ExteriorCandidate.gluing, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, and_assoc]

private def accountCount (table : BoundaryCut.StationCounts) (v : Prepared word exterior)
    (excluded : Fin 3) : Nat :=
  1 + ((List.finRange 3).map fun p =>
    if p != excluded && v.active p then table.interior v.cut p else 0).sum

private theorem count_accountsFrom (v : Prepared word exterior) (excluded : Fin 3) :
    let entries := stationEntries word exterior
    accountCount (BoundaryCut.StationCounts.build (entries.map Prod.snd)) v excluded =
      entries.countP (accountsFrom v (some excluded)) := by
  let entries := stationEntries word exterior
  let own := fun e : Fin (word.length + 2) × Nat => v.candidate.station == e.1
  let region := fun (p : Fin 3) (e : Fin (word.length + 2) × Nat) =>
    p != excluded && v.active p && decide (v.cut.Interior p e.2)
  change accountCount (BoundaryCut.StationCounts.build (entries.map Prod.snd)) v excluded = _
  have ports : List.finRange 3 = [0, 1, 2] := by decide
  have eq : accountsFrom v (some excluded) = fun e => own e || region 0 e || region 1 e || region 2 e := by
    funext e
    have someNe (p : Fin 3) : (some p != some excluded) = (p != excluded) := rfl
    simp [accountsFrom, ports, own, region, Bool.or_assoc, someNe]
  have ownCount : entries.countP own = 1 := by
    apply countLabel entries (stationEntries_labels_nodup word exterior)
    exact List.mem_map_of_mem (mem_stationEntries.mpr
      (ExteriorCandidate.openContacts_station_eq v.contacts_eq))
  have disjoint {p q : Fin 3} (ne : p ≠ q) {e} (hit : region p e = true) : region q e = false := by
    cases h : region q e
    · rfl
    · have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
      have hq := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      exact (ne (BoundaryCut.interior_port_unique hp hq)).elim
  have ownDisjoint {p : Fin 3} {e} (mem : e ∈ entries) (hit : own e = true) : region p e = false := by
    cases h : region p e
    · rfl
    · have inside := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      have coord := mem_stationEntries.mp mem
      have label : v.candidate.station = e.1 := beq_iff_eq.mp hit
      rw [← label, ExteriorCandidate.openContacts_station_eq v.contacts_eq] at coord
      rw [← Option.some.inj coord] at inside
      exact (BoundaryCut.not_interior_of_endpoint (OpenCut.station_on_cut v.cut_eq) inside).elim
  rw [eq, countP_or_disjoint entries (fun e => own e || region 0 e || region 1 e) (region 2) (by
        intro e he hit
        rcases Bool.or_eq_true_iff.mp hit with hit | hit
        · rcases Bool.or_eq_true_iff.mp hit with hit | hit
          · exact ownDisjoint he hit
          · exact disjoint (by decide : (0 : Fin 3) ≠ 2) hit
        · exact disjoint (by decide : (1 : Fin 3) ≠ 2) hit),
      countP_or_disjoint entries (fun e => own e || region 0 e) (region 1) (by
        intro e he hit
        rcases Bool.or_eq_true_iff.mp hit with hit | hit
        · exact ownDisjoint he hit
        · exact disjoint (by decide : (0 : Fin 3) ≠ 1) hit),
      countP_or_disjoint entries own (region 0) (fun _ he hit => ownDisjoint he hit), ownCount]
  have count (p : Fin 3) :
      entries.countP (region p) = if p != excluded && v.active p then
        (BoundaryCut.StationCounts.build (entries.map Prod.snd)).interior v.cut p else 0 := by
    rw [BoundaryCut.StationCounts.interior_build]
    by_cases h : (p != excluded && v.active p) = true
    · simp [region, h, List.countP_map, Function.comp_def]
    · have off : (p != excluded && v.active p) = false := Bool.eq_false_iff.mpr h
      simp [region, off]
  simp only [accountCount, ports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count]
  omega

/-- Compare the parent port's station count with the stations accounted
for by the child and its remaining active ports. -/
def edgeAccounts {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (counts : BoundaryCut.StationCounts) (v u : Fin vertices) : Bool :=
  match (separation candidate).portOf v u, (separation candidate).portOf u v with
  | some p, some q => counts.interior (candidate v).cut p == accountCount counts (candidate u) q
  | _, _ => false

private theorem countP_eq_iff_covers {α : Type} (entries : List α) (region covered : α → Bool)
    (subset : ∀ e ∈ entries, covered e = true → region e = true) :
    entries.countP region = entries.countP covered ↔
      ∀ e ∈ entries, region e = true → covered e = true := by
  let required := entries.filter region
  have eq : required.filter covered = entries.filter covered := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e mem
    cases h : covered e
    · simp
    · simp [subset e mem h]
  simp only [List.countP_eq_length_filter, ← eq]
  constructor
  · intro counts e mem hregion
    change required.length = (required.filter covered).length at counts
    cases h : covered e
    · have less : (required.filter covered).length < required.length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨e, List.mem_filter.mpr ⟨mem, hregion⟩, by simp [h]⟩
      exact (Nat.ne_of_lt less counts.symm).elim
    · rfl
  · intro covers
    have all : required.filter covered = required := List.filter_eq_self.mpr fun e he =>
      covers e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2
    rw [all]

private theorem edgeAccounts_iff {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q) :
    let entries := stationEntries word exterior
    edgeAccounts candidate (BoundaryCut.StationCounts.build (entries.map Prod.snd)) v u = true ↔
      ∀ e ∈ entries, (candidate v).cut.Interior p e.2 → accountsFrom (candidate u) (some q) e = true := by
  let entries := stationEntries word exterior
  have subset (e) (mem : e ∈ entries) (hit : accountsFrom (candidate u) (some q) e = true) :
      decide ((candidate v).cut.Interior p e.2) = true := by
    apply decide_eq_true
    rcases (accountsFrom_iff _ _ e.1 e.2).mp hit with atNode | ⟨r, other, _, inside⟩
    · have station := ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq
      have coordinate := mem_stationEntries.mp mem
      have same : (candidate u).candidate.station = e.1 := atNode
      rw [same, coordinate] at station
      rw [Option.some.inj station]
      exact (BoundaryCut.stationSeparation_eq_some.mp out).2
    · exact BoundaryCut.interior_nested (BoundaryCut.stationSeparation_eq_some.mp out).1
        (BoundaryCut.stationSeparation_eq_some.mp back).1
        (fun eq => other (congrArg some eq)) inside
  simp only [edgeAccounts, out, back, beq_iff_eq, BoundaryCut.StationCounts.interior_build,
    count_accountsFrom, List.countP_map, Function.comp_def]
  simpa only [decide_eq_true_eq, entries] using (countP_eq_iff_covers entries _ _ subset)

/-- Station coverage is exactly the executable accounting test once the
two ports have been identified. -/
theorem edgeAccounts_coverage_iff {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q) :
    edgeAccounts candidate (BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)) v u = true ↔
      ∀ {s x}, openStation word exterior s = some x → (candidate v).cut.Interior p x →
        (candidate u).candidate.station = s ∨
          ∃ r, r ≠ q ∧ (candidate u).active r = true ∧ (candidate u).cut.Interior r x := by
  have check := edgeAccounts_iff candidate out back
  dsimp only at check
  rw [check]
  constructor
  · intro cover s x entry inside
    have h := (accountsFrom_iff (candidate u) (some q) s x).mp
      (cover (s, x) (mem_stationEntries.mpr entry) inside)
    simpa [Prepared.state, ExteriorCandidate.gluing] using h
  · rintro cover ⟨s, x⟩ entry inside
    apply (accountsFrom_iff (candidate u) (some q) s x).mpr
    simpa [Prepared.state, ExteriorCandidate.gluing] using cover (mem_stationEntries.mp entry) inside

/-- The common interior of the two facing arcs contains no station
when the edge accounts for all the stations on its parent side. -/
theorem edgeAccounts_no_common_station {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q)
    (accounts : edgeAccounts candidate (BoundaryCut.StationCounts.build
      ((stationEntries word exterior).map Prod.snd)) v u = true)
    {s x} (opened : openStation word exterior s = some x)
    (here : (candidate v).cut.Interior p x) : ¬ (candidate u).cut.Interior q x := by
  intro there
  rcases (edgeAccounts_coverage_iff candidate out back).mp accounts opened here with atNode | otherPort
  · have station := ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq
    rw [atNode, opened] at station
    have ends := OpenCut.station_on_cut (candidate u).cut_eq
    rw [← Option.some.inj station] at ends
    exact BoundaryCut.not_interior_of_endpoint ends there
  · obtain ⟨r, other, _, inside⟩ := otherPort
    exact other (BoundaryCut.interior_port_unique inside there)

/-- The search oracles with their shared data supplied explicitly. -/
def oraclesFromTables (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (entries : List (Fin (word.length + 2) × Nat)) (counts : BoundaryCut.StationCounts)
    (capOK : Prepared word exterior → Fin 3 → Bool) : HiddenTree.Oracles vertices 3 :=
  let vertexOK := fun v =>
    (List.finRange 3).all fun p => (candidate v).active p || capOK (candidate v) p
  let join := fun v u => vertexOK v && vertexOK u && edge candidate v u &&
    edgeAccounts candidate counts v u
  HiddenTree.Oracles.ofSeparation (separation candidate)
    (fun v => (candidate v).active) join join
    (fun v => (candidate v).state.gluing.station == exterior && stationFacesRight word exterior && vertexOK v &&
      entries.all (accountsFrom (candidate v) none))

private def localOracles (word : List Junction) (exterior : Fin (word.length + 2))
    {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (capOK : Prepared word exterior → Fin 3 → Bool) : HiddenTree.Oracles vertices 3 :=
  let entries := stationEntries word exterior
  let counts := BoundaryCut.StationCounts.build (entries.map Prod.snd)
  oraclesFromTables word exterior candidate entries counts capOK

/-- The recurrence combines separation, facing-strip checks, station
coverage, and a test for each cap at a port without a tree edge. -/
def searchOracles (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) :
    HiddenTree.Oracles (Prepared.all word exterior).length 3 :=
  localOracles word exterior (Prepared.table word exterior).lookup capOK

/-- Once the cached lookups are rewritten to the indexed enumeration,
the executable and table-supplied oracles coincide. -/
theorem searchOracles_eq_fromTables (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) :
    let entries := stationEntries word exterior
    searchOracles word exterior capOK =
      oraclesFromTables word exterior (Prepared.all word exterior).get entries
        (BoundaryCut.StationCounts.build (entries.map Prod.snd)) capOK := by
  simp only [searchOracles, localOracles, Prepared.lookup_eq_get]

/-- Run the hidden-tree recurrence with the local strip and separation
oracles and a supplied cap checker. -/
def solve (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) : Bool :=
  HiddenTree.solve (searchOracles word exterior capOK)

/-- Run the recurrence with both finite and exterior cap checks. -/
def solveAt (word : List Junction) (exterior : Fin (word.length + 2)) : Bool :=
  solve word exterior fun v p => checkCap word exterior v.state (v.port p)

/-- Local oracles restricted to a supplied table of candidates. -/
def selectedOracles (candidates : Array (Prepared word exterior)) :
    HiddenTree.Oracles candidates.size 3 :=
  localOracles word exterior (fun i => candidates[i.val]'i.isLt)
    (fun v p => checkCap word exterior v.state (v.port p))

/-- A designated root passes the executable root oracle when its inactive
ports pass their cap checks and its active ports account for the other
stations. -/
theorem selectedOracles_rootOK_of_coverage (candidates : Array (Prepared word exterior))
    (i : Fin candidates.size) :
    let v := candidates[i.val]
    v.candidate.station = exterior → stationFacesRight word exterior = true →
    (∀ p, v.active p = true ∨ checkCap word exterior v.state (v.port p) = true) →
    (∀ {s x}, openStation word exterior s = some x →
      exterior = s ∨ ∃ p, v.active p = true ∧ v.cut.Interior p x) →
    (selectedOracles candidates).rootOK i = true := by
  dsimp only
  intro root right ports cover
  let v := candidates[i.val]
  change (v.state.gluing.station == exterior && stationFacesRight word exterior &&
      (List.finRange 3).all (fun p => v.active p || checkCap word exterior v.state (v.port p)) &&
      (stationEntries word exterior).all (accountsFrom v none)) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨root, right⟩, List.all_eq_true.mpr (fun p _ => Bool.or_eq_true_iff.mpr (ports p))⟩, ?_⟩
  apply List.all_eq_true.mpr
  rintro ⟨s, x⟩ mem
  rcases cover (mem_stationEntries.mp mem) with atRoot | ⟨p, active, inside⟩
  · exact (accountsFrom_iff v none s x).mpr (Or.inl (root.trans atRoot))
  · exact (accountsFrom_iff v none s x).mpr (Or.inr ⟨p, by simp, active, inside⟩)

/-- Both recurrence edge tests use the same port, cap, and station
checks on a supplied table of prepared candidates. -/
theorem selectedOracles_edges_of_checks (candidates : Array (Prepared word exterior))
    {i j : Fin candidates.size}
    (pPorts : ∀ p, candidates[i.val].active p = true ∨
      checkCap word exterior candidates[i.val].state (candidates[i.val].port p) = true)
    (qPorts : ∀ p, candidates[j.val].active p = true ∨
      checkCap word exterior candidates[j.val].state (candidates[j.val].port p) = true)
    (compat : edge (fun t : Fin candidates.size => candidates[t.val]'t.isLt) i j = true)
    (accounts : edgeAccounts (fun t : Fin candidates.size => candidates[t.val]'t.isLt)
      (BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)) i j = true) :
    (selectedOracles candidates).leafEdge i j = true ∧ (selectedOracles candidates).openEdge i j = true := by
  have left := List.all_eq_true.mpr (fun p (_ : p ∈ List.finRange 3) => Bool.or_eq_true_iff.mpr (pPorts p))
  have right := List.all_eq_true.mpr (fun p (_ : p ∈ List.finRange 3) => Bool.or_eq_true_iff.mpr (qPorts p))
  simp [selectedOracles, localOracles, oraclesFromTables, HiddenTree.Oracles.ofSeparation, left, right, compat, accounts]

/-- Use just a supplied table of candidates. A diagram can supply its
contacts and use the same recurrence to check its proposed tree. -/
def solveSelected (candidates : Array (Prepared word exterior)) : Bool :=
  HiddenTree.solve (selectedOracles candidates)

private theorem localOracles_transfer {n m : Nat} {a : Fin n → Prepared word exterior}
    {b : Fin m → Prepared word exterior} (f : Fin n → Fin m) (same : ∀ v, b (f v) = a v)
    (cap : Prepared word exterior → Fin 3 → Bool)
    (accepted : HiddenTree.HasSolution (localOracles word exterior a cap)) :
    HiddenTree.HasSolution (localOracles word exterior b cap) := by
  let small := localOracles word exterior a cap
  let large := localOracles word exterior b cap
  have sep (v u : Fin n) : large.separate (f v) (f u) = small.separate v u := by
    simp [small, large, localOracles, oraclesFromTables, HiddenTree.Oracles.ofSeparation,
      separation, BoundaryCut.stationSeparation, same]
  have act (v : Fin n) (p : Fin 3) : large.active (f v) p = small.active v p := by
    simp [small, large, localOracles, oraclesFromTables, HiddenTree.Oracles.ofSeparation, same]
  have comp (v u : Fin n) : large.leafEdge (f v) (f u) = small.leafEdge v u := by
    simp [small, large, localOracles, oraclesFromTables, HiddenTree.Oracles.ofSeparation, edge, edgeAccounts,
      separation, BoundaryCut.stationSeparation, same]
  have root (v : Fin n) : large.rootOK (f v) = small.rootOK v := by
    simp [small, large, localOracles, oraclesFromTables, HiddenTree.Oracles.ofSeparation, same]
  have branch {s : HiddenTree.State n 3} (h : HiddenTree.Branch small s) :
      HiddenTree.Branch large (f s.1, s.2) := by
    induction h with
    | leaf out back active closed ok =>
      exact .leaf (by rwa [sep]) (by rwa [sep]) (by rwa [act])
        (fun r ne => by rw [act]; exact closed r ne) (by rwa [comp])
    | join out back active ok nonempty children ih =>
      apply HiddenTree.Branch.join (by rwa [sep]) (by rwa [sep]) (by rwa [act])
      · change large.leafEdge _ _ = true
        rw [comp]
        exact ok
      · simpa only [act] using nonempty
      · intro r ne active
        exact ih r ne (by rwa [act] at active)
  obtain ⟨v, ok, branches⟩ := accepted
  exact ⟨f v, by rwa [root], fun p hp => branch (branches p (by rwa [act] at hp))⟩

/-- A locally validated tree of supplied candidates gives a certificate
for the full candidate search. -/
theorem solveAt_of_selected_solution (candidates : Array (Prepared word exterior))
    (accepted : HiddenTree.HasSolution (selectedOracles candidates)) : solveAt word exterior = true := by
  let a := fun i : Fin candidates.size => candidates[i.val]'i.isLt
  let b := (Prepared.table word exterior).lookup
  have present (i) : ∃ j, b j = a i := by
    rw [show b = (Prepared.all word exterior).get from Prepared.lookup_eq_get word exterior]
    exact List.get_of_mem (Prepared.mem_all _)
  let f := fun i => Classical.choose (present i)
  have same (i) : b (f i) = a i := Classical.choose_spec (present i)
  exact (HiddenTree.solve_iff _).mpr (localOracles_transfer f same _ accepted)

theorem solveAt_of_solveSelected (candidates : Array (Prepared word exterior))
    (accepted : solveSelected candidates = true) : solveAt word exterior = true :=
  solveAt_of_selected_solution candidates ((HiddenTree.solve_iff _).mp accepted)

theorem solve_iff (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) :
    solve word exterior capOK = true ↔
      ∃ t, HiddenTree.ValidTree (searchOracles word exterior capOK) t ∧ t.Distinct := by
  unfold solve searchOracles localOracles oraclesFromTables
  exact HiddenTree.solve_iff_validTree _ _ _ _ _

private def requiredStation (word : List Junction) (exterior : Fin (word.length + 2))
    (s : Fin (word.length + 2)) : Prop := ∃ x, openStation word exterior s = some x

private def region {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    (v : Fin vertices) (p : Fin 3) (s : Fin (word.length + 2)) : Prop :=
  ∃ x, openStation word exterior s = some x ∧ (candidate v).cut.Interior p x

private theorem search_accounts (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) :
    let candidate := (Prepared.all word exterior).get
    HiddenTree.AccountsFor (searchOracles word exterior capOK)
      (fun v => (candidate v).state.gluing.station) (region candidate)
      (requiredStation word exterior) := by
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get]
  let candidate := (Prepared.all word exterior).get
  constructor
  · intro v s root hs
    obtain ⟨x, hm⟩ := hs
    have accepted := (Bool.and_eq_true_iff.mp root).2
    have decision := List.all_eq_true.mp accepted (s, x) (mem_stationEntries.mpr hm)
    rcases (accountsFrom_iff _ _ s x).mp decision with atRoot | ⟨p, _, active, inside⟩
    · exact Or.inl atRoot
    · exact Or.inr ⟨p, active, x, hm, inside⟩
  · intro v u p q s out back check ins
    have accepted : edgeAccounts candidate
        (BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)) v u = true := by
      rcases check with h | h <;> exact (Bool.and_eq_true_iff.mp h).2
    obtain ⟨x, hm, inside⟩ := ins
    change (separation candidate).portOf v u = some p at out
    change (separation candidate).portOf u v = some q at back
    have step := (edgeAccounts_iff candidate out back).mp accepted (s, x)
      (mem_stationEntries.mpr hm) inside
    rcases (accountsFrom_iff _ _ s x).mp step with atNode | ⟨r, other, active, hit⟩
    · exact Or.inl atNode
    · exact Or.inr ⟨r, fun h => other (congrArg some h), active, x, hm, hit⟩

/-- The root and branch checks account for every E/W junction and endpoint. -/
theorem accepted_covers (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {s : Fin (word.length + 2)} (hs : ∃ x, openStation word exterior s = some x) :
    ∃ v, t.Contains v ∧ ((Prepared.all word exterior).get v).state.gluing.station = s :=
  valid.covers (search_accounts word exterior capOK) hs

/-- The accepted root is the designated opening. -/
theorem accepted_root (capOK : Prepared word exterior → Fin 3 → Bool)
    {v : Fin (Prepared.all word exterior).length} {child : Fin 3 → Option (HiddenTree.Tree (Prepared.all word exterior).length 3)}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) (.node v child)) :
    ((Prepared.all word exterior).get v).candidate.station = exterior ∧ stationFacesRight word exterior = true := by
  have checked := valid.1
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
    Bool.and_eq_true, beq_iff_eq] at checked
  exact checked.1.1

theorem accepted_tree_distinct (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t) : t.Distinct := by
  unfold searchOracles localOracles oraclesFromTables at valid
  exact valid.distinct

theorem searchOracles_active_eq (capOK : Prepared word exterior → Fin 3 → Bool)
    (v : Fin (Prepared.all word exterior).length) (p : Fin 3) :
    (searchOracles word exterior capOK).active v p = ((Prepared.all word exterior).get v).active p := by
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation]

/-- Distinct choices of contacts cannot repeat an E/W station or endpoint
in a tree accepted by the executable candidate search. -/
theorem accepted_distinct_stations (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t) :
    t.DistinctBy (fun v => ((Prepared.all word exterior).get v).state.gluing.station) := by
  apply valid.distinctBy
  simp only [Prepared.lookup_eq_get]
  exact separation_distinguishes _

/-- An accepting run has a valid tree that uses every required station
exactly once. -/
theorem solve_accounts (capOK : Prepared word exterior → Fin 3 → Bool)
    (accepted : solve word exterior capOK = true) :
    let station := fun v => ((Prepared.all word exterior).get v).state.gluing.station
    ∃ t, HiddenTree.ValidTree (searchOracles word exterior capOK) t ∧ t.DistinctBy station ∧
      ∀ s x, openStation word exterior s = some x → ∃ v, t.Contains v ∧ station v = s := by
  obtain ⟨t, valid, _⟩ := (solve_iff word exterior capOK).mp accepted
  exact ⟨t, valid, accepted_distinct_stations capOK valid,
    fun _ x hx => accepted_covers capOK valid ⟨x, hx⟩⟩

/-- In an accepted tree each inactive port passes its cap test. -/
theorem accepted_inactive_cap (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (inactive : ((Prepared.all word exterior).get v).active p = false) :
    capOK ((Prepared.all word exterior).get v) p = true := by
  let candidate := (Prepared.all word exterior).get
  have ports : (List.finRange 3).all (fun k => (candidate v).active k || capOK (candidate v) k) = true := by
    rcases valid.checked_vertex mem with root | ⟨u, edgeCheck | edgeCheck⟩
    · simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
        Bool.and_eq_true] at root
      exact root.1.2
    · simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
        Bool.and_eq_true] at edgeCheck
      exact edgeCheck.1.1.2
    · simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
        Bool.and_eq_true] at edgeCheck
      exact edgeCheck.1.1.2
  have check := List.all_eq_true.mp ports p (List.mem_finRange p)
  change (candidate v).active p = false at inactive
  rwa [inactive, Bool.false_or] at check

/-- An unused arc of a cut in an accepted tree contains no station.
The tree accounts for every station, and a path to any other station
leaves this vertex through an active port. -/
theorem accepted_inactive_empty (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (inactive : ((Prepared.all word exterior).get v).active p = false)
    {s x} (station : openStation word exterior s = some x) :
    ¬ ((Prepared.all word exterior).get v).cut.Interior p x := by
  intro inside
  let candidate := (Prepared.all word exterior).get
  obtain ⟨u, occurs, label⟩ := accepted_covers capOK valid ⟨x, station⟩
  change (candidate u).candidate.station = s at label
  have contacts := ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq
  rw [label, station] at contacts
  have eq : (candidate u).contacts.station = x := (Option.some.inj contacts).symm
  have different : v ≠ u := by
    intro same
    subst u
    exact BoundaryCut.not_interior_of_endpoint (eq ▸ OpenCut.station_on_cut (candidate v).cut_eq) inside
  have verified := valid
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get] at verified
  obtain ⟨r, active, separates⟩ := verified.active_separates mem occurs different
  have uInside := (BoundaryCut.stationSeparation_eq_some.mp separates).2
  change (candidate v).cut.Interior r (candidate u).contacts.station at uInside
  rw [eq] at uInside
  have port := BoundaryCut.interior_port_unique uInside inside
  subst r
  rw [inactive] at active
  contradiction

/-- The accepted tree assigns a checked adjacent candidate to every
active port, including the port leading back to a parent. -/
theorem accepted_port_neighbor (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    let candidate := (Prepared.all word exterior).get
    ∃ u q, (t.Edge v p u ∨ t.Edge u q v) ∧ t.Contains u ∧ (candidate u).active q = true ∧
      (separation candidate).portOf v u = some p ∧ (separation candidate).portOf u v = some q ∧
      (edge candidate v u = true ∨ edge candidate u v = true) := by
  obtain ⟨u, q, joined, connection⟩ := valid.neighbor mem p (by
    simpa only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation] using active)
  have ⟨out, back, _, on, checks⟩ := connection
  have occurs : t.Contains u := joined.elim (fun h => h.endpoints.2) (fun h => h.endpoints.1)
  refine ⟨u, q, joined, occurs, on, out, back, ?_⟩
  rcases checks with (h | h) | (h | h)
  all_goals simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get,
    HiddenTree.Oracles.ofSeparation, Bool.and_eq_true] at h
  all_goals first | exact Or.inl h.1.2 | exact Or.inr h.1.2

/-- The adjacent port of an active accepted port is uniquely determined. -/
theorem accepted_unique_port_neighbor (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    ∃! b : HiddenTree.State (Prepared.all word exterior).length 3,
      (t.Edge v p b.1 ∨ t.Edge b.1 b.2 v) ∧
      HiddenTree.Connection (searchOracles word exterior capOK) v p b.1 b.2 := by
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get] at valid ⊢
  exact valid.unique_neighbor mem p active

/-- The active mask in an accepted tree records exactly the arcs
that contain a station. -/
theorem accepted_active_iff_station (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3) :
    let cut := (Prepared.all word exterior).get v
    cut.active p = true ↔ ∃ s x, openStation word exterior s = some x ∧ cut.cut.Interior p x := by
  let candidate := (Prepared.all word exterior).get
  constructor
  · intro active
    obtain ⟨u, q, _, _, _, out, _, _⟩ := accepted_port_neighbor capOK valid mem p active
    exact ⟨(candidate u).candidate.station, (candidate u).contacts.station,
      ExteriorCandidate.openContacts_station_eq (candidate u).contacts_eq,
      (BoundaryCut.stationSeparation_eq_some.mp out).2⟩
  · rintro ⟨s, x, opened, inside⟩
    cases active : (candidate v).active p
    · exact (accepted_inactive_empty capOK valid mem p active opened inside).elim
    · rfl

/-- The port separating two accepted cuts contains every foot of the
other cut, with its station strictly in the port. -/
theorem accepted_separating_port (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (uMem : t.Contains u) (different : v ≠ u) :
    let candidate := (Prepared.all word exterior).get
    ∃ p, (candidate v).active p = true ∧
      (candidate v).cut.InPort p (candidate u).cut ∧
      (candidate v).cut.Interior p (candidate u).contacts.station := by
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get] at valid
  obtain ⟨p, hp, out⟩ := valid.active_separates vMem uMem different
  exact ⟨p, hp, BoundaryCut.stationSeparation_eq_some.mp out⟩

/-- Any two distinct cuts in the accepted tree lie in each other's
ports, even when their vertices are not adjacent in the tree. -/
theorem accepted_cuts_separate (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (uMem : t.Contains u) (different : v ≠ u) :
    let candidate := (Prepared.all word exterior).get
    ∃ p q, (candidate v).active p = true ∧ (candidate u).active q = true ∧
      (candidate v).cut.InPort p (candidate u).cut ∧ (candidate u).cut.InPort q (candidate v).cut := by
  obtain ⟨p, hp, out, _⟩ := accepted_separating_port capOK valid vMem uMem different
  obtain ⟨q, hq, back, _⟩ := accepted_separating_port capOK valid uMem vMem different.symm
  exact ⟨p, q, hp, hq, out, back⟩

/-- A cut foot in the interior of one port puts its station strictly in
that same port. Other cut feet may lie at the ends of the port. -/
theorem accepted_foot_interior (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v w : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (wMem : t.Contains w)
    {p : Fin 3} {x : Nat} :
    let candidate := (Prepared.all word exterior).get
    (x = (candidate w).cut.first ∨ x = (candidate w).cut.middle ∨ x = (candidate w).cut.last) →
    (candidate v).cut.Interior p x → (candidate v).cut.Interior p (candidate w).contacts.station := by
  let candidate := (Prepared.all word exterior).get
  dsimp only
  intro onCut inside
  have different : v ≠ w := by
    intro eq
    subst w
    exact BoundaryCut.not_interior_of_endpoint onCut inside
  simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get] at valid
  obtain ⟨q, _, separated⟩ := valid.active_separates vMem wMem different
  obtain ⟨ports, station⟩ := BoundaryCut.stationSeparation_eq_some.mp separated
  have foot : (candidate v).cut.Arc q x := by
    rcases onCut with h | h | h
    · exact h.symm ▸ ports.1
    · exact h.symm ▸ ports.2.1
    · exact h.symm ▸ ports.2.2
  exact (BoundaryCut.interior_arc_port_unique inside foot).symm ▸ station

/-- The open arc at an inactive port of an accepted tree has no cut foot. -/
theorem accepted_inactive_open_arc (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v w : Fin (Prepared.all word exterior).length} (vMem : t.Contains v) (wMem : t.Contains w)
    (p : Fin 3) (inactive : ((Prepared.all word exterior).get v).active p = false) {x : Nat} :
    let candidate := (Prepared.all word exterior).get
    (x = (candidate w).cut.first ∨ x = (candidate w).cut.middle ∨ x = (candidate w).cut.last) →
    ¬ (candidate v).cut.Interior p x := by
  dsimp only
  intro foot inside
  have station := ExteriorCandidate.openContacts_station_eq ((Prepared.all word exterior).get w).contacts_eq
  exact accepted_inactive_empty capOK valid vMem p inactive station
    (accepted_foot_interior capOK valid vMem wMem foot inside)

/-- The common interior of the two facing arcs of a checked connection
in the accepted tree has no cut foot. -/
theorem accepted_connection_open_walls (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v u : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (uMem : t.Contains u)
    {p q : Fin 3} (connection : HiddenTree.Connection (searchOracles word exterior capOK) v p u q) :
    let candidate := (Prepared.all word exterior).get
    (separation candidate).portOf v u = some p ∧ (separation candidate).portOf u v = some q ∧
      ∀ {w x}, t.Contains w →
        (x = (candidate w).cut.first ∨ x = (candidate w).cut.middle ∨ x = (candidate w).cut.last) →
        (candidate v).cut.Interior p x → ¬ (candidate u).cut.Interior q x := by
  let candidate := (Prepared.all word exterior).get
  obtain ⟨out, back, _, _, checked⟩ := connection
  change (separation candidate).portOf v u = some p at out
  change (separation candidate).portOf u v = some q at back
  refine ⟨out, back, ?_⟩
  intro w x wMem onCut hv hu
  have vInside := accepted_foot_interior capOK valid mem wMem onCut hv
  have uInside := accepted_foot_interior capOK valid uMem wMem onCut hu
  have station := ExteriorCandidate.openContacts_station_eq (candidate w).contacts_eq
  rcases checked with (h | h) | (h | h)
  all_goals simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get,
    HiddenTree.Oracles.ofSeparation, Bool.and_eq_true] at h
  all_goals first
    | exact edgeAccounts_no_common_station candidate out back h.2 station vInside uInside
    | exact edgeAccounts_no_common_station candidate back out h.2 station uInside vInside

/-- An active port supplies an adjacent checked connection. Contacts
may share a marker-gap code at the ends of its open walls. -/
theorem accepted_port_open_walls (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    let candidate := (Prepared.all word exterior).get
    ∃ u q, (t.Edge v p u ∨ t.Edge u q v) ∧
      (separation candidate).portOf v u = some p ∧ (separation candidate).portOf u v = some q ∧
      ∀ {w x}, t.Contains w →
        (x = (candidate w).cut.first ∨ x = (candidate w).cut.middle ∨ x = (candidate w).cut.last) →
        (candidate v).cut.Interior p x → ¬ (candidate u).cut.Interior q x := by
  obtain ⟨u, q, joined, connection⟩ := valid.neighbor mem p (by
    simpa only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation] using active)
  have uMem : t.Contains u := joined.elim (fun h => h.endpoints.2) (fun h => h.endpoints.1)
  exact ⟨u, q, joined, accepted_connection_open_walls capOK valid mem uMem connection⟩

/-- The executable edge check supplies the checked ray strip at the
two ports it identifies. -/
theorem edge_portStrip {vertices : Nat} (candidate : Fin vertices → Prepared word exterior)
    {v u : Fin vertices} {p q : Fin 3}
    (out : (separation candidate).portOf v u = some p)
    (back : (separation candidate).portOf u v = some q)
    (checked : edge candidate v u = true) :
    Nonempty (PortStrip word (candidate v).state (candidate u).state ((candidate v).port p) ((candidate u).port q)) := by
  simp only [edge, out, back, Bool.and_eq_true] at checked
  exact checkPortsWithCoverage_strip checked.2

/-- Recover the strip of a connection in either orientation, without
reselecting a neighbor at the starting port. -/
theorem connection_portStrip (capOK : Prepared word exterior → Fin 3 → Bool)
    {v u : Fin (Prepared.all word exterior).length} {p q : Fin 3}
    (connection : HiddenTree.Connection (searchOracles word exterior capOK) v p u q) :
    let cs := (Prepared.all word exterior).get
    Nonempty (PortStrip word (cs v).state (cs u).state ((cs v).port p) ((cs u).port q)) := by
  let cs := (Prepared.all word exterior).get
  have out : (separation cs).portOf v u = some p := connection.out
  have back : (separation cs).portOf u v = some q := connection.back
  rcases connection.checked with (h | h) | (h | h)
  all_goals
    simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get,
      HiddenTree.Oracles.ofSeparation, Bool.and_eq_true] at h
    first
      | exact edge_portStrip cs out back h.1.2
      | exact (edge_portStrip cs back out h.1.2).map PortStrip.swap

/-- Every active port of the accepted tree supplies an adjacent
station and a strip with local geometric placement data. -/
theorem accepted_port_strip (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {v : Fin (Prepared.all word exterior).length} (mem : t.Contains v) (p : Fin 3)
    (active : ((Prepared.all word exterior).get v).active p = true) :
    let candidate := (Prepared.all word exterior).get
    ∃ u q, (t.Edge v p u ∨ t.Edge u q v) ∧ t.Contains u ∧ (candidate u).active q = true ∧
      Nonempty (PortStrip word (candidate v).state (candidate u).state ((candidate v).port p) ((candidate u).port q)) := by
  obtain ⟨u, q, joined, occurs, otherActive, out, back, forward | backward⟩ :=
    accepted_port_neighbor capOK valid mem p active
  · exact ⟨u, q, joined, occurs, otherActive, edge_portStrip _ out back forward⟩
  · simp only [edge, out, back, Bool.and_eq_true] at backward
    have checked := backward.2
    rw [checkPortsWithCoverage_symm] at checked
    exact ⟨u, q, joined, occurs, otherActive, checkPortsWithCoverage_strip checked⟩

/-- A property of prepared cuts propagates through the accepted tree
from its opening along each checked edge. -/
theorem accepted_cut_induction (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    (P : Prepared word exterior → Prop)
    (atOpening : ∀ v, v.candidate.station = exterior → stationFacesRight word exterior = true → P v)
    (step : let candidate := (Prepared.all word exterior).get
      ∀ {v u p q}, stationFacesRight word exterior = true →
        (separation candidate).portOf v u = some p → (separation candidate).portOf u v = some q →
        edge candidate v u = true → P (candidate v) → P (candidate u)) :
    ∀ v, t.Contains v → P ((Prepared.all word exterior).get v) := by
  let candidate := (Prepared.all word exterior).get
  cases t with
  | node root child =>
    obtain ⟨rootLabel, openingRight⟩ := accepted_root capOK valid
    have propRoot : P (candidate root) := atOpening _ rootLabel openingRight
    have propagate {state branch}
        (realized : HiddenTree.Realizes (searchOracles word exterior capOK) state branch)
        (propParent : P (candidate state.1)) : ∀ u, branch.Contains u → P (candidate u) := by
      induction realized with
      | leaf out back _ _ checked =>
        simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
          Bool.and_eq_true] at out back checked
        intro u mem
        cases mem with
        | root => exact step openingRight out back checked.1.2 propParent
        | child impossible _ => contradiction
      | join out back _ checked _ _ _ ih =>
        simp only [searchOracles, localOracles, oraclesFromTables, Prepared.lookup_eq_get, HiddenTree.Oracles.ofSeparation,
          Bool.and_eq_true] at out back checked
        have propChild := step openingRight out back checked.1.2 propParent
        intro u mem
        cases mem with
        | root => exact propChild
        | child present below => exact ih _ _ present propChild _ below
    intro v mem
    cases mem with
    | root => exact propRoot
    | child present below => exact propagate (valid.2.2 _ _ present) propRoot _ below

/-- The vertices of an accepted tree are indexed exactly by the word's
turns and endpoints, so one can refer to the chosen candidate by its
station index. -/
noncomputable def acceptedStationEquiv (capOK : Prepared word exterior → Fin 3 → Bool)
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t) :
    {v // t.Contains v} ≃ {s // IsStation word s} := by
  let candidate := (Prepared.all word exterior).get
  have station (v : Fin (Prepared.all word exterior).length) :
      IsStation word exterior ∧ IsStation word (candidate v).candidate.station :=
    openStation_isStation (ExteriorCandidate.openContacts_station_eq (candidate v).contacts_eq)
  let label (v : {v // t.Contains v}) : {s // IsStation word s} :=
    ⟨(candidate v.val).candidate.station, (station v.val).2⟩
  apply Equiv.ofBijective label
  constructor
  · intro v u eq
    exact (accepted_distinct_stations capOK valid).label_injective (congrArg Subtype.val eq)
  · intro s
    have root : IsStation word exterior := by
      cases t with
      | node v child => exact (station v).1
    obtain ⟨v, occurs, eq⟩ := accepted_covers capOK valid (openStation_exists root |>.mp s.property)
    exact ⟨⟨v, occurs⟩, Subtype.ext eq⟩

/-- A single search with a designated exterior station uses at most a
quadratic number of oracle calls in the number of candidates. The quartic
candidate bound makes this eighth-degree in the word length. -/
theorem search_query_bound (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) :
    let o := searchOracles word exterior capOK
    (HiddenTree.solveQueries o).countQueries o.answer ≤ (1728 * (word.length + 1) ^ 4) ^ 2 := by
  let o := searchOracles word exterior capOK
  have calls := HiddenTree.solveQueries_bound o
  have vertices := Prepared.length_all_bound word exterior
  have factor : (Prepared.all word exterior).length * 3 ≤ 1728 * (word.length + 1) ^ 4 := by
    calc
      _ ≤ (576 * (word.length + 1) ^ 4) * 3 := Nat.mul_le_mul_right _ vertices
      _ = _ := by
        rw [Nat.mul_assoc, Nat.mul_comm ((word.length + 1) ^ 4) 3, ← Nat.mul_assoc]
  exact Nat.le_trans calls (by rw [Nat.pow_two]; exact Nat.mul_le_mul factor factor)

/-- Try each possible opening of the exterior. -/
def solveWord (word : List Junction) : Bool :=
  (List.finRange (word.length + 2)).any (solveAt word)

theorem solveWord_iff (word : List Junction) :
    solveWord word = true ↔ ∃ exterior, solveAt word exterior = true := by
  simp [solveWord, List.any_eq_true]

/-- Each query names the exterior opening whose candidate table it uses. -/
inductive ExteriorQuery (word : List Junction) : Type → Type 1 where
  | atOpening (exterior : Fin (word.length + 2)) {α : Type}
      (query : HiddenTree.Query (Prepared.all word exterior).length 3 α) : ExteriorQuery word α

namespace ExteriorQuery

def answer (word : List Junction) {α : Type} : ExteriorQuery word α → α
  | .atOpening exterior query =>
    (searchOracles word exterior (fun v p => checkCap word exterior v.state (v.port p))).answer query

private def atSearch (word : List Junction) (exterior : Fin (word.length + 2)) :=
  searchOracles word exterior fun v p => checkCap word exterior v.state (v.port p)

private def register (exterior : Fin (word.length + 2)) {α : Type}
    (program : Cslib.FreeM (HiddenTree.Query (Prepared.all word exterior).length 3) α) :
    Cslib.FreeM (ExteriorQuery word) α :=
  program.liftM (fun op => Cslib.FreeM.lift (.atOpening exterior op))

private theorem eval_register {α : Type} (exterior : Fin (word.length + 2))
    (p : Cslib.FreeM (HiddenTree.Query (Prepared.all word exterior).length 3) α) :
    (register exterior p).eval (answer word) = p.eval (atSearch word exterior).answer := by
  induction p with
  | pure a => rfl
  | lift_bind op rest ih =>
    simp [register, answer, atSearch]
    exact ih _

private theorem count_register {α : Type} (exterior : Fin (word.length + 2))
    (p : Cslib.FreeM (HiddenTree.Query (Prepared.all word exterior).length 3) α) :
    (register exterior p).countQueries (answer word) = p.countQueries (atSearch word exterior).answer := by
  induction p with
  | pure a => rfl
  | lift_bind op rest ih =>
    simp [register, answer, atSearch]
    exact ih _

/-- The CSLib query program for the sequence of exterior searches. -/
def solveQueries (word : List Junction) : Cslib.FreeM (ExteriorQuery word) Bool :=
  (List.finRange (word.length + 2)).anyM fun exterior =>
    register exterior (HiddenTree.solveQueries (atSearch word exterior))

theorem eval_solveQueries (word : List Junction) :
    (solveQueries word).eval (answer word) = solveWord word := by
  let trial := fun exterior => register exterior (HiddenTree.solveQueries (atSearch word exterior))
  have eval (exterior) : (trial exterior).eval (answer word) = solveAt word exterior := by
    rw [show trial exterior = register exterior (HiddenTree.solveQueries (atSearch word exterior)) from rfl,
      eval_register, HiddenTree.eval_solveQueries]
    rfl
  have search (exteriors : List (Fin (word.length + 2))) :
      (exteriors.anyM trial).eval (answer word) = exteriors.any (solveAt word) := by
    induction exteriors with
    | nil => rfl
    | cons exterior rest ih =>
      simp only [List.anyM_cons, List.any_cons, Cslib.FreeM.eval_bind, eval]
      cases solveAt word exterior <;> simp [ih]
  exact search _

/-- Trying all exterior openings takes at most ninth-degree oracle queries.
This counts the calls, with the costs of the underlying operations separate. -/
theorem count_solveQueries (word : List Junction) :
    (solveQueries word).countQueries (answer word) ≤
      (word.length + 2) * (1728 * (word.length + 1) ^ 4) ^ 2 := by
  let limit := (1728 * (word.length + 1) ^ 4) ^ 2
  let trial := fun exterior => register exterior (HiddenTree.solveQueries (atSearch word exterior))
  have test (exterior) : (trial exterior).countQueries (answer word) ≤ limit := by
    exact (count_register exterior _).trans_le (search_query_bound word exterior _)
  have search (exteriors : List (Fin (word.length + 2))) :
      (exteriors.anyM trial).countQueries (answer word) ≤ exteriors.length * limit := by
    induction exteriors with
    | nil => simp
    | cons exterior rest ih =>
      have first := test exterior
      simp only [List.anyM_cons, Cslib.FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
      cases (trial exterior).eval (answer word) <;> simp <;> omega
  simpa [solveQueries, trial, limit] using search (List.finRange (word.length + 2))

end ExteriorQuery

/-- The concrete work performed by each recurrence query. The array
lookup in the executable search returns the same prepared candidate as
the indexed enumeration. -/
theorem searchOracles_answer_eq (word : List Junction) (exterior : Fin (word.length + 2))
    (capOK : Prepared word exterior → Fin 3 → Bool) {α : Type}
    (query : HiddenTree.Query (Prepared.all word exterior).length 3 α) :
    let candidate := (Prepared.all word exterior).get
    let vertexOK := fun v =>
      (List.finRange 3).all fun p => (candidate v).active p || capOK (candidate v) p
    let counts := BoundaryCut.StationCounts.build ((stationEntries word exterior).map Prod.snd)
    let join := fun v u =>
      vertexOK v && vertexOK u && edge candidate v u && edgeAccounts candidate counts v u
    (searchOracles word exterior capOK).answer query =
      match query with
      | .separate v u => (separation candidate).portOf v u
      | .leafEdge v u => join v u
      | .openEdge v u => join v u := by
  cases query <;> simp [HiddenTree.Oracles.answer, searchOracles, localOracles, oraclesFromTables,
    HiddenTree.Oracles.ofSeparation, Prepared.lookup_eq_get]

end MapFolding.GluingCandidate
