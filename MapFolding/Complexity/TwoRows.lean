import MapFolding.Common.Encoding
import MapFolding.Common.TwoRows
import MapFolding.Complexity.Blocks
import MapFolding.HornCNF
import MapFolding.HornCorrectness

/-! Compile two-row instances to Horn unsatisfiability. The formula uses
a private range of variables for every possible opening, including its
own negated acceptance literal. It is satisfiable exactly when every
opening fails. This module proves correctness and the clause count.
The cost of generating the clauses is a separate obligation. -/

namespace MapFolding.Common

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GluingCandidate HiddenTree.Horn

private def number {n : Nat} : Atom n 3 → Nat
  | .accept => 0
  | .branch v p => 1 + 3 * v.val + p.val

private theorem number_injective {n : Nat} : Function.Injective (number (n := n)) := by
  intro a b
  cases a <;> cases b <;> simp only [number, Atom.branch.injEq, Fin.ext_iff]
  all_goals first | exact id | omega

def wordCNF (w : List Junction) : CNF Nat :=
  Blocks.combine fun e => refutationCNFMap number (hornOracles w e)

theorem wordCNF_isHorn (w : List Junction) : (wordCNF w).IsHorn :=
  Blocks.isHorn fun _ => refutationCNFMap_isHorn _ _

theorem wordCNF_length_le (w : List Junction) :
    let N := 576 * (w.length + 1)^4
    (wordCNF w).length ≤ (w.length + 2) * (N * N + N + 1) := by
  apply Blocks.length_le
  intro e
  unfold refutationCNFMap CNF.relabel
  rw [List.length_map]
  have h := Prepared.length_all_bound w e
  exact (refutationCNF_length_le _).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h h) h) 1)

theorem wordCNF_correct (w : List Junction) :
    ¬ (wordCNF w).Satisfiable ↔ HornAccepts w := by
  rw [wordCNF, Blocks.satisfiable, ← solveWordCached_iff_horn, solveWordCached_eq, solveWord_iff]
  simp only [refutationCNFMap_satisfiable_iff_solve_eq_false number_injective, not_forall,
    Bool.not_eq_false]
  rfl

/-- Malformed instances produce the empty, satisfiable formula. Use the
unreduced word to avoid computing the optional linear-time shortcuts. -/
def twoRowsCNF : Input → CNF Nat
  | (0, _) => []
  | (n+1, bits) =>
    if bits.length = labelCount 2 (n+1) then
      match (toTwoRows (readGrid 2 (n+1,bits))).junctions with
      | some w => wordCNF w
      | none => []
    else []

theorem twoRowsCNF_isHorn (x : Input) : (twoRowsCNF x).IsHorn := by
  rcases x with ⟨_ | n, bits⟩
  · exact cnf_isHorn_nil
  rw [twoRowsCNF]
  split
  · split
    · exact wordCNF_isHorn _
    · exact cnf_isHorn_nil
  · exact cnf_isHorn_nil

private theorem decoded_iff {n : Nat} (a : Assignment 2 (n+1)) :
    FlatFoldable a ↔ ¬ CNF.Satisfiable
      (match (toTwoRows a).junctions with
      | some w => wordCNF w
      | none => []) := by
  have h := twoRows_iff (toTwoRows a)
  rw [of_to_twoRows] at h
  rw [← h, ← solveAssignment_correct, solveAssignment]
  cases (toTwoRows a).junctions with
  | none => simp [CNF.Satisfiable]
  | some w => exact solveWordCached_iff_horn w |>.trans (wordCNF_correct w).symm

theorem twoRowsCNF_correct (x : Input) :
    language 2 x ↔ ¬ (twoRowsCNF x).Satisfiable := by
  rcases x with ⟨_ | n, bits⟩
  · simp [language, twoRowsCNF, CNF.Satisfiable]
  · by_cases h : bits.length = labelCount 2 (n+1)
    · simpa [language, twoRowsCNF, h] using decoded_iff (readGrid 2 (n+1,bits))
    · simp [language, twoRowsCNF, h, CNF.Satisfiable]

/-- An executable decision procedure using the library's Horn SAT solver. -/
def decideTwoRows (x : Input) : Bool := !HornSAT.solve (twoRowsCNF x)

theorem decideTwoRows_correct (x : Input) : decideTwoRows x = true ↔ language 2 x := by
  rw [twoRowsCNF_correct, decideTwoRows, Bool.not_eq_true', Bool.eq_false_iff]
  simp [HornSAT.solve_eq_true_iff, twoRowsCNF_isHorn]

theorem twoRows_mem_P_of_compiler
    (poly : ComputableInPolyTime twoRowsCNF encInput encCNF) :
    {x | language 2 x} ∈ P encInput := by
  apply PolyTimeReducible.mem_P (B := HornSATᶜ) (encB := encCNF) _ (compl_mem_P HornSAT.mem_P)
  exact ⟨twoRowsCNF, poly, fun x => by
    change language 2 x ↔ ¬ ((twoRowsCNF x).IsHorn ∧ (twoRowsCNF x).Satisfiable)
    simp [twoRowsCNF_correct, twoRowsCNF_isHorn]⟩

end MapFolding.Common
