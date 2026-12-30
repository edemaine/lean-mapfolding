import MapFolding.Horn
import MapFolding.FastCorrectness

/-! The Horn criterion for two-row maps. Each opening has its own set
of candidate cuts and hence its own propositions. We use the existing
cached solver to decide entailment without materializing the clauses. -/

namespace MapFolding.GluingCandidate

open HiddenTree.Horn

/-- The rules at an opening use the actual finite and exterior cap checks. -/
def hornOracles (w : List Junction) (e : Fin (w.length + 2)) :
    HiddenTree.Oracles (Prepared.all w e).length 3 :=
  searchOracles w e fun v p => checkCap w e v.state (v.port p)

/-- Both kinds of attachment use exactly the same joining-edge test. -/
theorem horn_edgeGuard (w : List Junction) (e : Fin (w.length + 2))
    (v u : Fin (Prepared.all w e).length) (q : Fin 3) :
    edgeGuard (hornOracles w e) v u q = (hornOracles w e).openEdge v u := by
  unfold edgeGuard
  split <;> rfl

/-- An attachment reads only smaller station counts. In particular, the
station-count buckets in the guide give a valid order of evaluation. -/
theorem edgeAccounts_premise_lt {w : List Junction} {e : Fin (w.length + 2)}
    {n : Nat} (c : Fin n → Prepared w e) (counts : BoundaryCut.StationCounts)
    {v u : Fin n} {p q r : Fin 3}
    (out : (separation c).portOf v u = some p)
    (back : (separation c).portOf u v = some q)
    (ok : edgeAccounts c counts v u = true)
    (other : r ≠ q) (active : (c u).active r = true) :
    counts.interior (c u).cut r < counts.interior (c v).cut p := by
  let contribution := fun i : Fin 3 =>
    if i != q && (c u).active i then counts.interior (c u).cut i else 0
  simp only [edgeAccounts, out, back, beq_iff_eq] at ok
  change counts.interior (c v).cut p = 1 + ((List.finRange 3).map contribution).sum at ok
  have mem : counts.interior (c u).cut r ∈ (List.finRange 3).map contribution := by
    exact List.mem_map.mpr ⟨r, by simp, by simp [contribution, other, active]⟩
  rw [ok, Nat.add_comm]
  exact Nat.lt_succ_of_le (List.le_sum_of_mem mem)

theorem solveAt_iff_horn (w : List Junction) (e : Fin (w.length + 2)) :
    solveAt w e = true ↔ Entails (hornOracles w e) .accept :=
  solve_iff_entails_accept (hornOracles w e)

/-- Openings are alternatives. No inference can mix their hypotheses. -/
def HornAccepts (w : List Junction) : Prop :=
  ∃ e, Entails (hornOracles w e) .accept

theorem solveWordCached_iff_horn (w : List Junction) :
    solveWordCached w = true ↔ HornAccepts w := by
  rw [solveWordCached_eq, solveWord_iff]
  exact exists_congr (solveAt_iff_horn w)

theorem horn_iff_diagram (w : List Junction) :
    HornAccepts w ↔ ∃ runs, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  (solveWordCached_iff_horn w).symm.trans (AcceptedGap.solveWordCached_iff_diagram w)

/-- A map folds exactly when it decodes and some opening of the reduced
word forces acceptance in every model of its local rules. -/
theorem flatFoldable_iff_horn {n : Nat} (mv : Assignment (n + 1)) :
    FlatFoldable mv ↔ ∃ w, mv.junctions = some w ∧ HornAccepts (Preprocess.core w) := by
  constructor
  · intro h
    obtain ⟨runs, decoded, _⟩ := (flatFoldable_iff_decoded_diagram mv).mp h
    exact ⟨_, decoded, (horn_iff_diagram _).mpr ((flatFoldable_iff_core_diagram decoded).mp h)⟩
  · rintro ⟨w, decoded, yes⟩
    exact (flatFoldable_iff_core_diagram decoded).mpr ((horn_iff_diagram _).mp yes)

end MapFolding.GluingCandidate
