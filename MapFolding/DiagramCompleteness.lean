import MapFolding.BoundaryWalk

/-! A valid diagram supplies a certified candidate at every station.
The active mask consists exactly of the retained ports. -/

namespace MapFolding.RayDiagram

open GluingCandidate

namespace StripOpening

variable {runs : List Run} (opening : StripOpening runs)

private def maskFor (active : Fin 3 → Bool) : Fin 8 :=
  ⟨(active 0).toNat + 2 * (active 1).toNat + 4 * (active 2).toNat, by
    have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have a := bound (active 0)
    have b := bound (active 1)
    have c := bound (active 2)
    omega⟩

private theorem maskFor_bit (active : Fin 3 → Bool) (p : Fin 3) :
    (maskFor active).val.testBit p.val = active p := by
  rcases BoundaryCut.cases_port p with rfl | rfl | rfl <;>
    cases a : active 0 <;> cases b : active 1 <;> cases c : active 2 <;> simp [maskFor, a, b, c] <;> decide

private theorem port_eq_of_candidate {word : List Junction} {exterior : Fin (word.length + 2)}
    {a b : Prepared word exterior} (same : a.candidate = b.candidate) (k : Fin 3) : a.port k = b.port k := by
  have contacts := a.contacts_eq
  rw [same] at contacts
  have eq := Option.some.inj (contacts.symm.trans b.contacts_eq)
  have cut := a.cut_eq
  rw [eq] at cut
  have cuts := Option.some.inj (cut.symm.trans b.cut_eq)
  simp [Prepared.port, eq, cuts]

private structure Represents {runs : List Run} (opening : StripOpening runs)
    (p : {p // p ∈ indexedSites runs}) (v : Prepared (word runs) (encodeSite runs opening.root).station) : Prop where
  encoded : v.candidate = encodeExteriorSite runs p
  covered : v.covered = p.val.1.cutCovered runs
  retained : ∀ k, v.active k = true ↔ (p.val, v.port k) ∈ opening.retainedPorts

private theorem exists_representative (valid : check runs = true) (p : {p // p ∈ indexedSites runs}) :
    let candidates := diagramCandidates runs (encodeSite runs opening.root).station
    ∃ i : Fin candidates.size, Represents opening p candidates[i.val] := by
  classical
  let exterior := (encodeSite runs opening.root).station
  let candidates := diagramCandidates runs exterior
  let base := opening.prepared valid p
  let active := fun k => decide ((p.val, base.port k) ∈ opening.retainedPorts)
  let mask := maskFor active
  obtain ⟨v, found⟩ := prepareExteriorSite_exists valid opening.root p opening.leftmost mask
  obtain ⟨encoded, covered, maskEq⟩ := Prepared.withMask_fields found
  have member : v ∈ candidates.toList := by
    simp only [candidates, diagramCandidates, List.toList_toArray, List.mem_flatMap, List.mem_filterMap]
    exact ⟨p, List.mem_attach _ _, mask, List.mem_finRange _, found⟩
  obtain ⟨idx, eq⟩ := List.get_of_mem member
  have bound : idx.val < candidates.size := by simpa only [Array.length_toList] using idx.isLt
  have atIndex : candidates[idx.val]'bound = v := by simpa only [List.get_eq_getElem, Array.getElem_toList] using eq
  change ∃ i : Fin candidates.size, Represents opening p candidates[i.val]
  refine ⟨⟨idx.val, bound⟩, ?_⟩
  rw [atIndex]
  refine ⟨encoded, covered, fun k => ?_⟩
  have port := port_eq_of_candidate (encoded.trans (opening.prepared_candidate valid p).symm) k
  simp only [Prepared.active, maskEq, mask, maskFor_bit, active, base, port, decide_eq_true_eq]

private theorem Represents.port_checks {opening : StripOpening runs}
    (valid : check runs = true) {p : {p // p ∈ indexedSites runs}}
    {v : Prepared (word runs) (encodeSite runs opening.root).station}
    (rep : Represents opening p v) :
    ∀ k, v.active k = true ∨ checkCap (word runs) (encodeSite runs opening.root).station v.state (v.port k) = true := by
  intro k
  by_cases active : v.active k = true
  · exact Or.inl active
  · exact Or.inr (opening.inactive_port_cap valid p v rep.encoded rep.covered k
      (fun h => active ((rep.retained k).mpr h))).1

private theorem Represents.active_of_station {opening : StripOpening runs}
    (valid : check runs = true) {p : {p // p ∈ indexedSites runs}}
    {v : Prepared (word runs) (encodeSite runs opening.root).station}
    (rep : Represents opening p v) {s x k}
    (station : openStation (word runs) (encodeSite runs opening.root).station s = some x)
    (inside : v.cut.Interior k x) : v.active k = true := by
  by_contra inactive
  exact (opening.inactive_port_cap valid p v rep.encoded rep.covered k
    (fun h => inactive ((rep.retained k).mpr h))).2 station inside

/-- The candidates read from a valid diagram supply a solution of the
hidden-tree recurrence at the leftmost opening. -/
theorem diagramCandidates_hasSolution (valid : check runs = true) :
    HiddenTree.HasSolution
      (selectedOracles (diagramCandidates runs (encodeSite runs opening.root).station)) := by
  let exterior := (encodeSite runs opening.root).station
  let candidates := diagramCandidates runs exterior
  let read := fun i : Fin candidates.size => candidates[i.val]'i.isLt
  let oracles := selectedOracles candidates
  let allowed := fun i : Fin candidates.size => ∃ p, Represents opening p (read i)
  apply HiddenTree.HasSolution.of_local oracles allowed
  · obtain ⟨i, rep⟩ := opening.exists_representative valid opening.root
    refine ⟨i, ⟨opening.root, rep⟩, ?_⟩
    apply selectedOracles_rootOK_of_coverage candidates i
    · exact rep.encoded ▸ rfl
    · exact stationFacesRight_of_leftmost valid opening.root opening.leftmost
    · exact rep.port_checks valid
    · intro s x station
      by_cases root : exterior = s
      · exact Or.inl root
      · have coord := (read i).cut.onCut_or_interior x
        rcases coord with on | ⟨k, inside⟩
        · have eq := (read i).station_of_onCut station on
          have atRoot : (read i).candidate.station = exterior := rep.encoded ▸ rfl
          exact (root (atRoot.symm.trans eq.symm)).elim
        · exact Or.inr ⟨k, rep.active_of_station valid station inside, inside⟩
  · intro i k admitted active
    obtain ⟨p, rep⟩ := admitted
    change (read i).active k = true at active
    let u : opening.retainedPorts := ⟨(p.val, (read i).port k), (rep.retained k).mp active⟩
    let v := opening.partner valid u
    let q : {p // p ∈ indexedSites runs} := ⟨v.val.1, (opening.mem_retainedPorts.mp v.property).1⟩
    obtain ⟨j, other⟩ := opening.exists_representative valid q
    obtain ⟨l, port⟩ := (read j).port_surjective v.val.2
    have strip : StripJoins runs p.val.1 q.val.1 ((read i).port k) ((read j).port l) := by
      rw [port]
      exact opening.joins_partner valid u
    have child : (q.val, (read j).port l) ∈ opening.retainedPorts := by
      rw [port]
      exact v.property
    obtain ⟨out, back, compat, accounts⟩ :=
      opening.strip_edge_checks valid p q read rep.encoded other.encoded rep.covered other.covered
        u.property child strip (fun station _ inside => other.active_of_station valid station inside)
    have edges := selectedOracles_edges_of_checks candidates (rep.port_checks valid) (other.port_checks valid)
      compat accounts
    exact ⟨j, l, ⟨q, other⟩, out, back, (other.retained l).mpr child, fun _ => edges.1, fun _ => edges.2⟩

/-- Running the recurrence on diagram candidates accepts a valid diagram. -/
theorem solveSelected_diagramCandidates (valid : check runs = true) :
    solveSelected (diagramCandidates runs (encodeSite runs opening.root).station) = true :=
  (HiddenTree.solve_iff _).mpr (opening.diagramCandidates_hasSolution valid)

end StripOpening

/-- The gluing search accepts the word of every valid ray diagram. -/
theorem solveWord_of_diagram {runs : List Run} (valid : check runs = true) :
    solveWord (word runs) = true := by
  obtain ⟨opening⟩ := StripOpening.nonempty valid
  exact (solveWord_iff _).mpr ⟨_, solveAt_of_selected_solution _ (opening.diagramCandidates_hasSolution valid)⟩

end MapFolding.RayDiagram
