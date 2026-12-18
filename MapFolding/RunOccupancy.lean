import MapFolding.StationSweep

/-! Interval endpoint certificates suffice to recover live runs in every slab
and to check that a newly inserted run has not appeared in an earlier slab. -/

namespace MapFolding.GluingCandidate

open SlabSweep GapInterval

/-- The two endpoint events of every run. A station at sweep step `i`
separates slabs `i` and `i + 1`. The extent includes both its first and
its last occupied slab. A run incident to a patch starts or ends at
that station according to the direction of the patch. -/
structure StationPatch.RunExtents {word : List Junction} {last : Nat}
    (patch : Fin last → StationPatch word) (left right : RunIndex word → Nat) : Prop where
  extent : ∀ a, 0 < left a ∧ left a ≤ right a ∧ right a < last
  incidentRuns : ∀ i, ∀ w ∈ (patch i).incident, ∃ a, w = SlabWall.run a
  distinct : ∀ i, (patch i).incident.Nodup
  starts : ∀ i a, (patch i).rightward = true ∧ SlabWall.run a ∈ (patch i).incident ↔
    left a = i.val + 1
  finishes : ∀ i a, (patch i).rightward = false ∧ SlabWall.run a ∈ (patch i).incident ↔
    right a = i.val

private theorem StationPatch.IntervalEnds.endpoint_step {word : List Junction}
    {patch : StationPatch word} {pieces : List (GapInterval (SlabWall word))} {i : Nat}
    (ends : patch.IntervalEnds pieces i) (a : SlabWall word) :
    endpointCount a (atSlab pieces (i + 1)) +
        2 * (if patch.rightward then [] else patch.incident).count a =
      endpointCount a (atSlab pieces i) +
        2 * (if patch.rightward then patch.incident else []).count a := by
  have step := endpointCount_step pieces i a
  rw [endpointCount_perm a ends.leaving, endpointCount_perm a ends.entering,
    endpointCount_gaps, endpointCount_gaps] at step
  omega

/-- A run contributes two gap endpoints in each slab of its extent and
zero outside. This follows from the endpoint permutations and the events
at the two ends of the run. -/
theorem StationPatch.RunExtents.endpoint_count {word : List Junction} {last : Nat}
    {patch : Fin last → StationPatch word} {left right : RunIndex word → Nat}
    (runs : StationPatch.RunExtents patch left right)
    {pieces : List (GapInterval (SlabWall word))}
    (initial : (atSlab pieces 0).Perm [(.bottom, .top)])
    (ends : ∀ i : Fin last, (patch i).IntervalEnds pieces i.val) (a : RunIndex word) :
    ∀ i ≤ last, endpointCount (.run a) (atSlab pieces i) =
      if left a ≤ i ∧ i ≤ right a then 2 else 0 := by
  intro i bound
  obtain ⟨pos, ordered, _⟩ := runs.extent a
  induction i with
  | zero =>
    rw [endpointCount_perm (.run a) initial, ite_eq_right (by omega)]
    simp [endpointCount]
  | succ i ih =>
    let j : Fin last := ⟨i, by omega⟩
    have prev := ih (by omega)
    have changeCount := (ends j).endpoint_step (.run a)
    have incidentCount : (patch j).incident.count (.run a) =
        if SlabWall.run a ∈ (patch j).incident then 1 else 0 := by
      split
      · exact List.count_eq_one_of_mem (runs.distinct j) ‹_›
      · exact List.count_eq_zero.mpr ‹_›
    have starts := runs.starts j a
    have finishes := runs.finishes j a
    cases direction : (patch j).rightward <;>
      simp only [direction, Bool.false_eq_true, ite_false, ite_true, List.count_nil,
        Nat.mul_zero, Nat.add_zero, Bool.true_eq_false,
        false_and, true_and] at changeCount starts finishes
    · have noStart : left a ≠ i + 1 := (not_congr starts).mp (by simp)
      rw [incidentCount] at changeCount
      simp only [finishes] at changeCount
      dsimp only [j] at changeCount
      clear starts finishes incidentCount
      split_ifs at prev changeCount ⊢ <;> omega
    · have noFinish : right a ≠ i := (not_congr finishes).mp (by simp)
      rw [incidentCount] at changeCount
      simp only [starts] at changeCount
      dsimp only [j] at changeCount
      clear starts finishes incidentCount
      split_ifs at prev changeCount ⊢ <;> omega

/-- All the hypotheses of the vertical sweep that concern fresh and
occupied runs follow from the station endpoint data. -/
theorem StationPatch.RunExtents.fits_and_occurs {word : List Junction} {last : Nat}
    {patch : Fin last → StationPatch word} {left right : RunIndex word → Nat}
    (runs : StationPatch.RunExtents patch left right)
    {pieces : List (GapInterval (SlabWall word))}
    (initial : (atSlab pieces 0).Perm [(.bottom, .top)])
    (ends : ∀ i : Fin last, (patch i).IntervalEnds pieces i.val) :
    (∀ i : Fin last, (patch i).FitsIntervals pieces i.val) ∧
    ∀ i ≤ last, ∀ a : RunIndex word,
      (∃ edge ∈ atSlab pieces i, edge.1 = .run a ∨ edge.2 = .run a) ↔
        left a ≤ i ∧ i ≤ right a := by
  have occupied (i : Nat) (bound : i ≤ last) (a : RunIndex word) :
      (∃ edge ∈ atSlab pieces i, edge.1 = .run a ∨ edge.2 = .run a) ↔
        left a ≤ i ∧ i ≤ right a := by
    rw [← endpointCount_pos, runs.endpoint_count initial ends a i bound]
    split <;> simp_all
  refine ⟨fun i => ⟨ends i, runs.distinct i, ?_⟩, occupied⟩
  intro wall member dir edge live
  obtain ⟨a, rfl⟩ := runs.incidentRuns i wall member
  have start : left a = i.val + 1 := (runs.starts i a).mp ⟨dir, member⟩
  have absent : ¬ (left a ≤ i.val ∧ i.val ≤ right a) := by omega
  have impossible : ¬ (edge.1 = .run a ∨ edge.2 = .run a) := fun eq =>
    absent ((occupied i.val i.isLt.le a).mp ⟨edge, live, eq⟩)
  exact ⟨fun eq => impossible (.inl eq), fun eq => impossible (.inr eq)⟩

/-- For the vertical reconstruction it suffices to verify the interval
endpoint lists and identify the paired ends of each run in sweep order. -/
theorem Vertical.exists_heights_of_station_endpoints {word : List Junction} {exterior : WordPoint word}
    {t : HiddenTree.Tree (Prepared.all word exterior).length 3}
    (capOK : Prepared word exterior → Fin 3 → Bool)
    (valid : HiddenTree.ValidTree (searchOracles word exterior capOK) t)
    {pieces : List (GapInterval (SlabWall word))} {last : Nat}
    (stationAt : Fin last → {v // t.Contains v}) (complete : Function.Surjective stationAt)
    (patch : Fin last → StationPatch word)
    (decoded : ∀ i : Fin last,
      stationPatch word ((Prepared.all word exterior).get (stationAt i).val).state.gluing = some (patch i))
    (ends : ∀ i : Fin last, (patch i).IntervalEnds pieces i.val)
    (left right : RunIndex word → Nat) (runs : StationPatch.RunExtents patch left right)
    (initial : (atSlab pieces 0).Perm [(.bottom, .top)]) :
    ∃ height : RunIndex word → Nat, Function.Injective height ∧
      (∀ a, height a < (runNumber word word.length + 1) ^ 2) ∧
      (∀ a b, Below t a b → height a < height b) ∧
      ∀ i ≤ last, ∀ a b, (.run a, .run b) ∈ atSlab pieces i →
        height a < height b ∧ ∀ c, left c ≤ i → i ≤ right c → ¬ (height a < height c ∧ height c < height b) := by
  obtain ⟨fits, occurs⟩ := runs.fits_and_occurs initial ends
  exact exists_heights_of_accepted_gap_intervals capOK valid pieces last stationAt complete
    (fun i => ⟨patch i, decoded i, fits i⟩) left right
    (fun a => ⟨(runs.extent a).2.1, (runs.extent a).2.2.le⟩) initial occurs

end MapFolding.GluingCandidate
